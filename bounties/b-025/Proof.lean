import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    simp only [addLiq, removeLiq, hs, hr0, hr1, ↓reduceIte, Nat.zero_add,
      Nat.min_self]
    constructor <;> apply Nat.div_le_of_le_mul <;> simp [Nat.mul_comm]
  · have aux : ∀ m : Nat, m * p.r0 ≤ a0 * p.shares → m * p.r1 ≤ a1 * p.shares →
        m * (p.r0 + a0) / (p.shares + m) ≤ a0 ∧
        m * (p.r1 + a1) / (p.shares + m) ≤ a1 := by
      intro m key0 key1
      constructor
      · apply Nat.div_le_of_le_mul
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a0]
        exact Nat.add_le_add_right key0 _
      · apply Nat.div_le_of_le_mul
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a1]
        exact Nat.add_le_add_right key1 _
    have hm0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤
        a0 * p.shares / p.r0 := Nat.min_le_left _ _
    have hm1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤
        a1 * p.shares / p.r1 := Nat.min_le_right _ _
    have key0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0 ≤
        a0 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul_right p.r0 hm0) (Nat.div_mul_le_self _ _)
    have key1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1 ≤
        a1 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul_right p.r1 hm1) (Nat.div_mul_le_self _ _)
    have hmin : min (min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
        (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) =
        min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) :=
      Nat.min_eq_left (Nat.le_add_left _ _)
    simp only [addLiq, removeLiq, hs, ↓reduceIte]
    rw [hmin]
    exact aux _ key0 key1
