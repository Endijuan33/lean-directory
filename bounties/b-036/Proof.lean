import AmmMath.TickMath

open AmmMath.TickMath

/-!
Proof of `sqrtPriceAtTick_strictMono`.

Strategy: it suffices to show the price strictly increases at every successor
tick.  For the ratio `ratioAtAbsTick a`, compare `a` and `a + 1` while
scanning the factor list, following the carry of the increment:

* while the carry propagates (lower bits of `a` are all `1`), the value for
  `a + 1` is still `Q64` and the value for `a` is the product of the factors
  seen so far; the `pending` check below verifies, for every possible
  position where the carry stops, that the resulting pair `(x, y)` (value
  for `a + 1`, value for `a`) satisfies the gap invariant
  `21000 * (y - x) + 21000 * (18 - remaining) ≥ y` with `x ≤ y`;
* once the carry has stopped, both sides apply the same factors.  A
  `mulShift` step `r ↦ r * c / Q64` shrinks the gap by at most the same
  factor as the value itself, plus less than `1` of flooring, so the gap
  invariant is preserved if the slack term grows by `21000` per step, which
  is exactly what `18 - remaining` does.

At the end the invariant gives `21000 * (y - x) + 21000 * 18 ≥ y`, and
`y ≥ 76162531 > 21000 * 18` (every factor applied to `BIT0_FACTOR`), so
`x < y`: the ratio strictly decreases.  The successor step for the price
itself then splits by sign; on the positive side strictness of
`U128_MAX / ratio` follows from `ratio (a+1) < ratio a ≤ Q64`.
-/

/-- One `mulShift` step preserves the gap invariant, at the cost of `21000`
of extra slack (the flooring in the division loses less than `1` of gap). -/
private theorem mulShift_gap (γ x y c : Nat) (hc : c ≤ Q64) (hx : x ≤ y)
    (h : 21000 * (y - x) + γ ≥ y) :
    21000 * (mulShift y c - mulShift x c) + (γ + 21000) ≥ mulShift y c := by
  have hQ : 0 < Q64 := by decide
  unfold mulShift
  have e1 : (y - x) * c < (y * c / Q64 - x * c / Q64) * Q64 + Q64 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
    have hY : (x + d) * c < (x + d) * c / Q64 * Q64 + Q64 := Nat.lt_div_mul_add hQ
    have hX : x * c / Q64 * Q64 ≤ x * c := Nat.div_mul_le_self _ _
    have hsub : ((x + d) * c / Q64 - x * c / Q64) * Q64
        = (x + d) * c / Q64 * Q64 - x * c / Q64 * Q64 := Nat.sub_mul _ _ _
    have hexp : (x + d) * c = x * c + d * c := by grind
    have hd : x + d - x = d := by omega
    rw [hd]
    omega
  have key : Q64 * (y * c / Q64)
      ≤ Q64 * (21000 * (y * c / Q64 - x * c / Q64) + (γ + 21000)) := by
    have e2 : 21000 * ((y - x) * c)
        ≤ 21000 * ((y * c / Q64 - x * c / Q64) * Q64 + Q64) :=
      Nat.mul_le_mul_left 21000 (Nat.le_of_lt e1)
    have e3 : y * c ≤ (21000 * (y - x) + γ) * c := Nat.mul_le_mul_right c h
    have e4 : γ * c ≤ γ * Q64 := Nat.mul_le_mul_left γ hc
    have e5 : y * c / Q64 * Q64 ≤ y * c := Nat.div_mul_le_self _ _
    have r1 : (21000 * (y - x) + γ) * c = 21000 * ((y - x) * c) + γ * c := by grind
    have r2 : 21000 * ((y * c / Q64 - x * c / Q64) * Q64 + Q64)
        = Q64 * (21000 * (y * c / Q64 - x * c / Q64)) + 21000 * Q64 := by grind
    have r3 : Q64 * (21000 * (y * c / Q64 - x * c / Q64) + (γ + 21000))
        = Q64 * (21000 * (y * c / Q64 - x * c / Q64)) + γ * Q64 + 21000 * Q64 := by grind
    have r4 : Q64 * (y * c / Q64) = y * c / Q64 * Q64 := by grind
    omega
  exact Nat.le_of_mul_le_mul_left key hQ

private theorem mulShift_mono' {x y c : Nat} (h : x ≤ y) :
    mulShift x c ≤ mulShift y c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem mulShift_le_self' {r c : Nat} (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

/-- Carry into bit `i` when computing `a + 1`: all lower bits of `a` are `1`. -/
private def carryInto (a : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => carryInto a i && a.testBit i

private theorem carryInto_succ (a i : Nat) :
    carryInto a (i + 1) = (a.testBit 0 && carryInto (a / 2) i) := by
  induction i generalizing a with
  | zero => simp [carryInto, Bool.and_comm]
  | succ i ih =>
    have h1 : carryInto a (i + 1 + 1) = (carryInto a (i + 1) && a.testBit (i + 1)) := rfl
    rw [h1, ih, Nat.testBit_succ]
    simp [carryInto, Bool.and_assoc]

private theorem testBit_succ_eq (a i : Nat) :
    (a + 1).testBit i = xor (a.testBit i) (carryInto a i) := by
  induction i generalizing a with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero]
    rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h | h <;> simp [carryInto, h] <;> omega
  | succ i ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ, carryInto_succ]
    cases hb : a.testBit 0 with
    | false =>
      have hmod : a % 2 = 0 := by
        rw [Nat.testBit_zero] at hb
        simp at hb
        omega
      have hdiv : (a + 1) / 2 = a / 2 := by omega
      rw [hdiv]
      simp
    | true =>
      have hmod : a % 2 = 1 := by
        rw [Nat.testBit_zero] at hb
        simpa using hb
      have hdiv : (a + 1) / 2 = a / 2 + 1 := by omega
      rw [hdiv, ih]
      simp

/-- While the carry is still propagating, the value `y` for `a` must satisfy
the gap invariant against the factor `c` at every position where the carry
could stop (there the value for `a + 1` becomes `c`). -/
private def pending : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (_, c) :: rest, y =>
      decide (21000 * (y - c) + 21000 * (18 - rest.length) ≥ y ∧ c ≤ y)
        && pending rest (mulShift y c)

/-- The bits of `a + 1` along a factor list whose indices start at `i` and
increase by one: each bit is the bit of `a` xor the carry into it. -/
private def CarryRelFrom (a : Nat) : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | i, (j, _) :: rest =>
      j = i ∧ (a + 1).testBit j = xor (a.testBit j) (carryInto a j)
        ∧ CarryRelFrom a (i + 1) rest

/-- Scanning the factor list, the value for `a + 1` stays strictly below the
value for `a`, provided the carry stops somewhere in the list (or has
already stopped) and the final value for `a` exceeds the total slack. -/
private theorem applyBits_succ_lt (a : Nat) :
    ∀ (l : List (Nat × Nat)) (i x y : Nat),
      l.length ≤ 18 →
      (∀ p ∈ l, p.2 ≤ Q64) →
      CarryRelFrom a i l →
      (if carryInto a i = true then x = Q64 ∧ pending l y = true
       else 21000 * (y - x) + 21000 * (18 - l.length) ≥ y ∧ x ≤ y) →
      (carryInto a i = true → ∃ p ∈ l, a.testBit p.1 = false) →
      21000 * 18 < applyBits a l y →
      applyBits (a + 1) l x < applyBits a l y := by
  intro l
  induction l with
  | nil =>
    intro i x y _ _ _ hstate hnotall hlow
    cases hc : carryInto a i with
    | true =>
      obtain ⟨p, hp, -⟩ := hnotall hc
      simp at hp
    | false =>
      rw [ite_eq_right (by simp [hc])] at hstate
      simp only [List.length_nil] at hstate
      simp only [applyBits] at hlow ⊢
      omega
  | cons p rest ih =>
    obtain ⟨j, c⟩ := p
    intro i x y hlen hfac hrel hstate hnotall hlow
    obtain ⟨rfl, hbit, hrel⟩ := hrel
    have hc_le : c ≤ Q64 := hfac (j, c) (List.mem_cons_self ..)
    have hfac_rest : ∀ p ∈ rest, p.2 ≤ Q64 :=
      fun p hp => hfac p (List.mem_cons_of_mem _ hp)
    have hlen_rest : rest.length ≤ 18 := by
      simp only [List.length_cons] at hlen
      omega
    have hlen17 : rest.length ≤ 17 := by
      have hlen' := hlen
      simp only [List.length_cons] at hlen'
      omega
    have hnext : carryInto a (j + 1) = (carryInto a j && a.testBit j) := rfl
    cases hc : carryInto a j with
    | false =>
      rw [ite_eq_right (by simp [hc])] at hstate
      have hbit' : (a + 1).testBit j = a.testBit j := by
        rw [hbit, hc]
        simp
      cases hb : a.testBit j with
      | true =>
        have hbit'' : (a + 1).testBit j = true := by rw [hbit', hb]
        simp only [applyBits, hb, hbit'', ↓reduceIte] at hlow ⊢
        refine ih (j + 1) (mulShift x c) (mulShift y c) hlen_rest hfac_rest hrel ?_ ?_ hlow
        · rw [ite_eq_right (by simp [hnext, hc])]
          have hstep := mulShift_gap (21000 * (18 - (rest.length + 1))) x y c hc_le
            hstate.2 hstate.1
          constructor
          · simp only [List.length_cons] at hstate
            omega
          · exact mulShift_mono' hstate.2
        · intro hcon
          simp [hnext, hc] at hcon
      | false =>
        have hbit'' : (a + 1).testBit j = false := by rw [hbit', hb]
        simp only [applyBits, hb, hbit''] at hlow ⊢
        refine ih (j + 1) x y hlen_rest hfac_rest hrel ?_ ?_ hlow
        · rw [ite_eq_right (by simp [hnext, hc])]
          constructor
          · simp only [List.length_cons] at hstate
            omega
          · exact hstate.2
        · intro hcon
          simp [hnext, hc] at hcon
    | true =>
      rw [ite_eq_left hc] at hstate
      obtain ⟨hx, hpend⟩ := hstate
      simp only [pending, Bool.and_eq_true, decide_eq_true_eq] at hpend
      obtain ⟨⟨hgap, hc_le_y⟩, hpend_rest⟩ := hpend
      cases hb : a.testBit j with
      | true =>
        have hbit' : (a + 1).testBit j = false := by
          rw [hbit, hb, hc]
          rfl
        simp only [applyBits, hb, hbit', ↓reduceIte] at hlow ⊢
        refine ih (j + 1) x (mulShift y c) hlen_rest hfac_rest hrel ?_ ?_ hlow
        · rw [ite_eq_left (by simp [hnext, hc, hb])]
          exact ⟨hx, hpend_rest⟩
        · intro _
          obtain ⟨p, hp, hfalse⟩ := hnotall hc
          rcases List.mem_cons.mp hp with rfl | hp
          · simp [hb] at hfalse
          · exact ⟨p, hp, hfalse⟩
      | false =>
        have hbit' : (a + 1).testBit j = true := by
          rw [hbit, hb, hc]
          rfl
        simp only [applyBits, hb, hbit', ↓reduceIte] at hlow ⊢
        refine ih (j + 1) (mulShift x c) y hlen_rest hfac_rest hrel ?_ ?_ hlow
        · rw [ite_eq_right (by simp [hnext, hc, hb])]
          have hmul : mulShift x c = c := by
            rw [hx]
            exact Nat.mul_div_cancel_left c (by decide)
          rw [hmul]
          exact ⟨hgap, hc_le_y⟩
        · intro hcon
          simp [hnext, hc, hb] at hcon

/-- Applying every factor gives a lower bound for any subset of them. -/
private theorem applyBits_ge (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r r' : Nat) (h : r' ≤ r) :
    applyAll l r' ≤ applyBits a l r := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    apply ih hrest
    split
    · exact mulShift_mono' h
    · exact Nat.le_trans (mulShift_le_self' hc) h

/-- The ratio strictly decreases at every successor step in range. -/
private theorem ratio_succ_lt (a : Nat) (ha : a ≤ 443635) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  unfold ratioAtAbsTick
  refine applyBits_succ_lt a FACTORS 1 _ _ (by decide) (by decide) ?_ ?_ ?_ ?_
  · exact ⟨rfl, testBit_succ_eq a 1, rfl, testBit_succ_eq a 2, rfl, testBit_succ_eq a 3,
      rfl, testBit_succ_eq a 4, rfl, testBit_succ_eq a 5, rfl, testBit_succ_eq a 6,
      rfl, testBit_succ_eq a 7, rfl, testBit_succ_eq a 8, rfl, testBit_succ_eq a 9,
      rfl, testBit_succ_eq a 10, rfl, testBit_succ_eq a 11, rfl, testBit_succ_eq a 12,
      rfl, testBit_succ_eq a 13, rfl, testBit_succ_eq a 14, rfl, testBit_succ_eq a 15,
      rfl, testBit_succ_eq a 16, rfl, testBit_succ_eq a 17, rfl, testBit_succ_eq a 18,
      trivial⟩
  · cases hb : a.testBit 0 with
    | true =>
      have hb1 : (a + 1).testBit 0 = false := by
        have h := testBit_succ_eq a 0
        rw [hb] at h
        exact h
      have hc : carryInto a 1 = true := by simp [carryInto, hb]
      rw [ite_eq_left hc]
      simp only [hb1, ↓reduceIte]
      decide
    | false =>
      have hb1 : (a + 1).testBit 0 = true := by
        have h := testBit_succ_eq a 0
        rw [hb] at h
        exact h
      have hc : carryInto a 1 = false := by simp [carryInto, hb]
      rw [ite_eq_right (by simp [hc])]
      simp only [hb1, ↓reduceIte]
      decide
  · intro hc
    have hb : a.testBit 0 = true := by
      simpa [carryInto] using hc
    apply Classical.byContradiction
    intro h
    have h : ∀ p ∈ FACTORS, ¬ a.testBit p.1 = false :=
      fun p hp hfalse => h ⟨p, hp, hfalse⟩
    have hle : 2 ^ 19 - 1 ≤ a := by
      apply Nat.le_of_testBit
      intro i hi
      rw [Nat.testBit_two_pow_sub_one] at hi
      simp at hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7
          ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15
          ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [FACTORS]
    omega
  · have hseed : BIT0_FACTOR ≤ (if a.testBit 0 then BIT0_FACTOR else Q64) := by
      cases a.testBit 0 <;> simp <;> decide
    have hge := applyBits_ge a FACTORS (by decide) _ BIT0_FACTOR hseed
    have hall : applyAll FACTORS BIT0_FACTOR = 76162531 := rfl
    omega

/-- The price strictly increases at every successor tick in range. -/
private theorem sqrtPrice_succ_lt (t : Int) (hlo : -443636 ≤ t) (hhi : t < 443636) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t + 1) := by
  rcases (by omega : t ≤ -2 ∨ t = -1 ∨ t = 0 ∨ 1 ≤ t) with h | h | h | h
  · have hnat : t.natAbs = (t + 1).natAbs + 1 := by omega
    have hle : (t + 1).natAbs ≤ 443635 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hnat]
    exact ratio_succ_lt _ hle
  · subst h
    decide
  · subst h
    decide
  · have hnat : (t + 1).natAbs = t.natAbs + 1 := by omega
    have hle : t.natAbs ≤ 443635 := by omega
    have hr := ratio_succ_lt t.natAbs hle
    have hrle : ratioAtAbsTick t.natAbs ≤ Q64 :=
      (sqrt_price_at_tick_well_defined t).2.1
    have hpos : 0 < ratioAtAbsTick (t.natAbs + 1) := by
      have hpos := (sqrt_price_at_tick_well_defined (t + 1)).1
      rwa [hnat] at hpos
    unfold sqrtPriceAtTick
    rw [ite_eq_left (by omega), ite_eq_left (by omega), hnat]
    have hrpos : 0 < ratioAtAbsTick t.natAbs := by omega
    have hq1 : ratioAtAbsTick (t.natAbs + 1) ≤ U128_MAX / ratioAtAbsTick t.natAbs := by
      rw [Nat.le_div_iff_mul_le hrpos]
      have hmul : ratioAtAbsTick (t.natAbs + 1) * ratioAtAbsTick t.natAbs
          ≤ (Q64 - 1) * Q64 := Nat.mul_le_mul (by omega) hrle
      have hU : (Q64 - 1) * Q64 < U128_MAX := by decide
      omega
    have hq2 : (U128_MAX / ratioAtAbsTick t.natAbs + 1)
        * ratioAtAbsTick (t.natAbs + 1) ≤ U128_MAX := by
      have h1 : U128_MAX / ratioAtAbsTick t.natAbs * ratioAtAbsTick t.natAbs
          ≤ U128_MAX := Nat.div_mul_le_self _ _
      have h2 : U128_MAX / ratioAtAbsTick t.natAbs * ratioAtAbsTick (t.natAbs + 1)
          + U128_MAX / ratioAtAbsTick t.natAbs
          ≤ U128_MAX / ratioAtAbsTick t.natAbs * ratioAtAbsTick t.natAbs := by
        have hmul := Nat.mul_le_mul_left (U128_MAX / ratioAtAbsTick t.natAbs)
          (show ratioAtAbsTick (t.natAbs + 1) + 1 ≤ ratioAtAbsTick t.natAbs by omega)
        have e : U128_MAX / ratioAtAbsTick t.natAbs
            * (ratioAtAbsTick (t.natAbs + 1) + 1)
            = U128_MAX / ratioAtAbsTick t.natAbs * ratioAtAbsTick (t.natAbs + 1)
              + U128_MAX / ratioAtAbsTick t.natAbs := by grind
        omega
      have e : (U128_MAX / ratioAtAbsTick t.natAbs + 1)
          * ratioAtAbsTick (t.natAbs + 1)
          = U128_MAX / ratioAtAbsTick t.natAbs * ratioAtAbsTick (t.natAbs + 1)
            + ratioAtAbsTick (t.natAbs + 1) := by grind
      omega
    have hlt := (Nat.le_div_iff_mul_le hpos).2 hq2
    omega

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have hlo' : -443636 ≤ t := hlo
  have hhi' : t' ≤ 443636 := hhi
  have key : ∀ n : Nat, 1 ≤ n → t + n ≤ 443636 →
      sqrtPriceAtTick t < sqrtPriceAtTick (t + n) := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ n ih =>
      intro _ hmax
      cases n with
      | zero =>
        have h := sqrtPrice_succ_lt t hlo' (by omega)
        simpa using h
      | succ m =>
        have h1 := ih (by omega) (by omega)
        have h2 := sqrtPrice_succ_lt (t + (m + 1)) (by omega) (by omega)
        have heq : t + ((m + 1 + 1 : Nat) : Int) = (t + ((m + 1 : Nat) : Int)) + 1 := by
          omega
        rw [heq]
        exact Nat.lt_trans h1 h2
  have h := key (t' - t).toNat (by omega) (by omega)
  have heq : t + ((t' - t).toNat : Int) = t' := by omega
  rwa [heq] at h
