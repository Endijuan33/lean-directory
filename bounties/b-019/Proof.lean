import LeanBunker.Action

open LeanSVM

/-- A successful `takeOpt` leaves the state unchanged, the flag byte at `p + off`
    is `1` iff the field is present (and `0` otherwise), and the next offset is
    `off + 1` plus the value size when present. -/
theorem B019_takeOpt_ok {p len off size : UInt64} {s s' : SvmState}
    {r : Bool × UInt64 × UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
    s' = s ∧ s.readU8 (p + off) = (if r.1 then 1 else 0) ∧
      r.2.2 = off + 1 + (if r.1 then size else 0) := by
  unfold LeanBunker.Action.takeOpt at h
  by_cases hlen : off < len
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
      loadU8, rawLoadU8, hlen, decide_true, ↓reduceIte] at h
    by_cases hflag : s.readU8 (p + off) = 0
    · have hbeq : (s.readU8 (p + off) == 0) = true := beq_iff_eq.mpr hflag
      simp only [hbeq, ↓reduceIte, SolanaM.pure] at h
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj h
      exact ⟨rfl, by simp [hflag], by simp⟩
    · have hbeq : (s.readU8 (p + off) == 0) = false := beq_false_of_ne hflag
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hreq : (s.readU8 (p + off) == 1) && (off + 1 + size ≤ len)
      · simp only [SolanaM.require, hreq, ↓reduceIte, SolanaM.pure, SolanaM.bind] at h
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj h
        have h1 : s.readU8 (p + off) = 1 :=
          beq_iff_eq.mp (Bool.and_eq_true_iff.mp hreq).1
        exact ⟨rfl, by simp [h1], by simp⟩
      · simp only [SolanaM.require, hreq, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
        cases h
  · simp only [SolanaM.bind, SolanaM.require, SolanaM.fail, hlen, decide_false,
      Bool.false_eq_true, ↓reduceIte] at h
    cases h

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  by_cases hlen : len ≥ 1
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
      loadU8, loadU64, rawLoadU8, rawLoadU64, hlen, decide_true, ↓reduceIte] at h
    by_cases htag : s.readU8 (p + 0) = 0
    · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = true :=
        beq_iff_eq.mpr htag
      simp only [hb, ↓reduceIte] at h
      by_cases h73 : len = 73
      · have hb2 : (len == LeanBunker.Action.WITHDRAW_LEN) = true := beq_iff_eq.mpr h73
        simp only [hb2, ↓reduceIte, SolanaM.pure, SolanaM.bind, rawLoadU64] at h
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj h
        exact Or.inl ⟨htag, h73⟩
      · have hb2 : (len == LeanBunker.Action.WITHDRAW_LEN) = false := beq_false_of_ne h73
        simp only [hb2, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
        cases h
    · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = false :=
        beq_false_of_ne htag
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases htag : s.readU8 (p + 0) = 1
      · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true :=
          beq_iff_eq.mpr htag
        simp only [hb, ↓reduceIte] at h
        by_cases h65 : len = 65
        · have hb2 : (len == LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN) = true :=
            beq_iff_eq.mpr h65
          simp only [hb2, ↓reduceIte, SolanaM.pure, SolanaM.bind] at h
          obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj h
          exact Or.inr (Or.inl ⟨htag, h65⟩)
        · have hb2 : (len == LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN) = false :=
            beq_false_of_ne h65
          simp only [hb2, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
          cases h
      · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = false :=
          beq_false_of_ne htag
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        by_cases htag : s.readU8 (p + 0) = 2
        · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_LOCKUP) = true :=
            beq_iff_eq.mpr htag
          simp only [hb, ↓reduceIte] at h
          cases h1 : LeanBunker.Action.takeOpt p len 33 8 s with
          | err c s1 =>
              simp only [SolanaM.bind, h1] at h
              cases h
          | ok r1 s1 =>
              simp only [SolanaM.bind, h1] at h
              cases h2 : LeanBunker.Action.takeOpt p len r1.2.2 8 s1 with
              | err c s2 =>
                  simp only [SolanaM.bind, h2] at h
                  cases h
              | ok r2 s2 =>
                  simp only [SolanaM.bind, h2] at h
                  cases h3 : LeanBunker.Action.takeOpt p len r2.2.2 32 s2 with
                  | err c s3 =>
                      simp only [SolanaM.bind, h3] at h
                      cases h
                  | ok r3 s3 =>
                      simp only [SolanaM.bind, h3] at h
                      by_cases ho3 : r3.2.2 = len
                      · have hb2 : (r3.2.2 == len) = true := beq_iff_eq.mpr ho3
                        simp only [hb2, ↓reduceIte, SolanaM.pure, SolanaM.bind, rawLoadU64] at h
                        have ha : a.tag = s.readU8 (p + 0) ∧ a.hasUnixTs = r1.1 ∧
                            a.hasEpoch = r2.1 ∧ a.hasCustodian = r3.1 := by
                          split at h <;> split at h <;>
                            simp only [SolanaM.bind, rawLoadU64, SolanaM.pure] at h <;>
                            obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj h <;>
                            exact ⟨rfl, rfl, rfl, rfl⟩
                        obtain ⟨hs1, hflag1, hoff1⟩ := B019_takeOpt_ok h1
                        obtain ⟨hs2, hflag2, hoff2⟩ := B019_takeOpt_ok h2
                        obtain ⟨-, hflag3, hoff3⟩ := B019_takeOpt_ok h3
                        rw [ha.2.1, ha.2.2.1, ha.2.2.2]
                        refine Or.inr (Or.inr (Or.inl ⟨by rw [ha.1]; exact htag, hflag1, ?_, ?_, ?_⟩))
                        · rw [hoff1, hs1] at hflag2
                          have harith : p + (33 + 1 + (if r1.1 then 8 else 0)) =
                              p + 34 + (if r1.1 then 8 else 0) :=
                            (UInt64.add_assoc p 34 (if r1.1 then 8 else 0)).symm
                          rw [harith] at hflag2
                          exact hflag2
                        · rw [hoff2, hoff1, hs2, hs1] at hflag3
                          have harith : p + ((33 + 1 + (if r1.1 then 8 else 0)) + 1 +
                                (if r2.1 then 8 else 0)) =
                              p + 35 + (if r1.1 then 8 else 0) + (if r2.1 then 8 else 0) := by
                            apply UInt64.toNat.inj
                            cases hts : r1.1 <;> cases hep : r2.1 <;>
                              simp only [hts, hep, ↓reduceIte, UInt64.toNat_add,
                                UInt64.reduceToNat] <;>
                              have hp := UInt64.toNat_lt p <;> omega
                          rw [harith] at hflag3
                          exact hflag3
                        · rw [← ho3, hoff3, hoff2, hoff1]
                          cases hts : r1.1 <;> cases hep : r2.1 <;> cases hcu : r3.1 <;>
                            simp [hts, hep, hcu]
                      · have hb2 : (r3.2.2 == len) = false := beq_false_of_ne ho3
                        simp only [hb2, Bool.false_eq_true, ↓reduceIte, SolanaM.fail,
                          SolanaM.bind] at h
                        cases h
        · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_LOCKUP) = false :=
            beq_false_of_ne htag
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
          by_cases htag : s.readU8 (p + 0) = 3
          · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_REPLACE_KEY) = true :=
              beq_iff_eq.mpr htag
            simp only [hb, ↓reduceIte] at h
            by_cases h899 : len = 899
            · have hb2 : (len == LeanBunker.Action.REPLACE_KEY_LEN) = true :=
                beq_iff_eq.mpr h899
              simp only [hb2, ↓reduceIte, SolanaM.pure, SolanaM.bind, rawLoadU8] at h
              obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj h
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨htag, h899⟩)))
            · have hb2 : (len == LeanBunker.Action.REPLACE_KEY_LEN) = false :=
                beq_false_of_ne h899
              simp only [hb2, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
              cases h
          · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_REPLACE_KEY) = false :=
              beq_false_of_ne htag
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
            by_cases htag : s.readU8 (p + 0) = 4
            · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_THRESHOLD) = true :=
                beq_iff_eq.mpr htag
              simp only [hb, ↓reduceIte] at h
              by_cases h2len : len = 2
              · have hb2 : (len == LeanBunker.Action.SET_THRESHOLD_LEN) = true :=
                  beq_iff_eq.mpr h2len
                simp only [hb2, ↓reduceIte, SolanaM.pure, SolanaM.bind, rawLoadU8] at h
                obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj h
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨htag, h2len⟩)))
              · have hb2 : (len == LeanBunker.Action.SET_THRESHOLD_LEN) = false :=
                  beq_false_of_ne h2len
                simp only [hb2, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
                cases h
            · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_THRESHOLD) = false :=
                beq_false_of_ne htag
              simp only [hb, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
              cases h
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, hlen, decide_false,
      Bool.false_eq_true, ↓reduceIte] at h
    cases h
