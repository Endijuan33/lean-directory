import Geppetto

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- Nat-level address facts (no wrap for target+0..96, recipient lamport word).
  have ht : target.toNat ≤ 2 ^ 64 - 256 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hr : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have h1 := UInt64.le_iff_toNat_le.mp hrec
    have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have addNat : ∀ (x c : UInt64), x.toNat + c.toNat < 2 ^ 64 →
      (x + c).toNat = x.toNat + c.toNat := by
    intro x c hc
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hc]
  have hT : ∀ c : UInt64, c.toNat ≤ 96 → (target + c).toNat = target.toNat + c.toNat :=
    fun c hc => addNat target c (by omega)
  have hdisjNat : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
    rcases hdisj with hd | hd
    · left
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have e1 : (recipient + ABI.accLamportsOffset + 8).toNat =
          (recipient + ABI.accLamportsOffset).toNat + 8 :=
        addNat _ 8 (by have : (8 : UInt64).toNat = 8 := rfl; omega)
      have e2 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
        have htmp := hT ABI.accOwnerOffset (by decide)
        exact htmp
      omega
    · right
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have e1 : (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 := by
        have e : (target + ABI.accDataOffset).toNat = target.toNat + 88 := by
          have htmp := hT ABI.accDataOffset (by decide)
          exact htmp
        have htmp := addNat (target + ABI.accDataOffset) 8
          (by rw [e]; have : (8 : UInt64).toNat = 8 := rfl; omega)
        rw [e] at htmp
        exact htmp
      omega
  -- Read-over-write for disjoint 8-byte words, at Nat level.
  have rdDisj : ∀ (t : SvmState) (a b v : UInt64),
      a.toNat + 8 < 2 ^ 64 → b.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      (t.writeU64 a v).readU64 b = t.readU64 b := by
    intro t a b v ha hb hd
    apply SvmState.readU64_writeU64_disjoint
    · rcases hd with hd | hd
      · left
        apply UInt64.le_iff_toNat_le.mpr
        rw [addNat a 8 (by have : (8 : UInt64).toNat = 8 := rfl; omega)]
        simpa using hd
      · right
        apply UInt64.le_iff_toNat_le.mpr
        rw [addNat b 8 (by have : (8 : UInt64).toNat = 8 := rfl; omega)]
        simpa using hd
    · apply UInt64.le_iff_toNat_le.mpr
      have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
    · apply UInt64.le_iff_toNat_le.mpr
      have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
  
  have h40 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
    have htmp := hT ABI.accOwnerOffset (by decide); exact htmp
  have h48 : (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48 := by
    have e := addNat (target + ABI.accOwnerOffset) 8
      (by rw [h40]; have h8 : (8 : UInt64).toNat = 8 := rfl; omega)
    rw [h40] at e; simpa using e
  have h56 : (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56 := by
    have e := addNat (target + ABI.accOwnerOffset) 16
      (by rw [h40]; have h16 : (16 : UInt64).toNat = 16 := rfl; omega)
    rw [h40] at e; simpa using e
  have h64 : (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64 := by
    have e := addNat (target + ABI.accOwnerOffset) 24
      (by rw [h40]; have h24 : (24 : UInt64).toNat = 24 := rfl; omega)
    rw [h40] at e; simpa using e
  have h72 : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := by
    have htmp := hT ABI.accLamportsOffset (by decide); exact htmp
  have h80 : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := by
    have htmp := hT ABI.accDataLenOffset (by decide); exact htmp
  have h88 : (target + ABI.accDataOffset).toNat = target.toNat + 88 := by
    have htmp := hT ABI.accDataOffset (by decide); exact htmp
  have memOut : ∀ (t : SvmState) (a x v : UInt64),
      a.toNat + 8 < 2 ^ 64 → (x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) →
      (t.writeU64 a v).mem x = t.mem x :=
    fun t a x v ha hd => LeanSVM.CPI.mem_writeU64_outside_nat t a x v ha hd
  -- Peel `close` exactly as in `close_requires_writable_and_no_overflow`, then continue.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rw [hadd] at h; dsimp only at h; rw [hspec.2.2.2] at h
            -- The five final stores (data_len, owner ×4) over any intermediate state.
            have key : (∀ s3 : SvmState,
                s3.readU64 (target + ABI.accLamportsOffset) = 0 →
                s3.readU64 (recipient + ABI.accLamportsOffset) = newRec →
                let sf := ((((s3.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
                    (target + ABI.accOwnerOffset) 0).writeU64
                    (target + ABI.accOwnerOffset + 8) 0).writeU64
                    (target + ABI.accOwnerOffset + 16) 0).writeU64
                    (target + ABI.accOwnerOffset + 24) 0;
                sf.readU64 (target + ABI.accLamportsOffset) = 0 ∧
                sf.readU64 (recipient + ABI.accLamportsOffset) = newRec ∧
                sf.readU64 (target + ABI.accDataLenOffset) = 0 ∧
                ∀ k : UInt64, k < 32 → sf.mem (target + ABI.accOwnerOffset + k) = 0) := by
              intro s3 h3a h3b
              dsimp only []
              refine ⟨?_, ?_, ?_, ?_⟩
              ·
                rw [rdDisj _ (target + ABI.accOwnerOffset + 24)
                      (target + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (target + ABI.accOwnerOffset + 16)
                      (target + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (target + ABI.accOwnerOffset + 8)
                      (target + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (target + ABI.accOwnerOffset)
                      (target + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (target + ABI.accDataLenOffset)
                      (target + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega)]
                exact h3a
              · rw [rdDisj _ (target + ABI.accOwnerOffset + 24)
                      (recipient + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (target + ABI.accOwnerOffset + 16)
                      (recipient + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (target + ABI.accOwnerOffset + 8)
                      (recipient + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (target + ABI.accOwnerOffset)
                      (recipient + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (target + ABI.accDataLenOffset)
                      (recipient + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega)]
                exact h3b
              ·
                rw [rdDisj _ (target + ABI.accOwnerOffset + 24)
                      (target + ABI.accDataLenOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (target + ABI.accOwnerOffset + 16)
                      (target + ABI.accDataLenOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (target + ABI.accOwnerOffset + 8)
                      (target + ABI.accDataLenOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (target + ABI.accOwnerOffset)
                      (target + ABI.accDataLenOffset) 0 (by omega) (by omega) (by omega)]
                exact SvmState.readU64_writeU64_same _ _ _
              · intro k hk
                have hkNat : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have hx : (target + ABI.accOwnerOffset + k).toNat =
                    target.toNat + 40 + k.toNat := by
                  have e := addNat (target + ABI.accOwnerOffset) k
                    (by rw [h40]; omega)
                  rw [h40] at e; omega
                by_cases hk8 : k.toNat < 8
                · rw [memOut _ (target + ABI.accOwnerOffset + 24)
                        (target + ABI.accOwnerOffset + k) 0 (by omega) (by omega),
                      memOut _ (target + ABI.accOwnerOffset + 16)
                        (target + ABI.accOwnerOffset + k) 0 (by omega) (by omega),
                      memOut _ (target + ABI.accOwnerOffset + 8)
                        (target + ABI.accOwnerOffset + k) 0 (by omega) (by omega)]
                  exact LeanSVM.CPI.mem_writeU64_zero_inside _ (target + ABI.accOwnerOffset)
                    (target + ABI.accOwnerOffset + k) (by omega) (by omega) (by omega)
                · by_cases hk16 : k.toNat < 16
                  · rw [memOut _ (target + ABI.accOwnerOffset + 24)
                          (target + ABI.accOwnerOffset + k) 0 (by omega) (by omega),
                        memOut _ (target + ABI.accOwnerOffset + 16)
                          (target + ABI.accOwnerOffset + k) 0 (by omega) (by omega)]
                    exact LeanSVM.CPI.mem_writeU64_zero_inside _
                      (target + ABI.accOwnerOffset + 8)
                      (target + ABI.accOwnerOffset + k) (by omega) (by omega) (by omega)
                  · by_cases hk24 : k.toNat < 24
                    · rw [memOut _ (target + ABI.accOwnerOffset + 24)
                            (target + ABI.accOwnerOffset + k) 0 (by omega) (by omega)]
                      exact LeanSVM.CPI.mem_writeU64_zero_inside _
                        (target + ABI.accOwnerOffset + 16)
                        (target + ABI.accOwnerOffset + k) (by omega) (by omega) (by omega)
                    · exact LeanSVM.CPI.mem_writeU64_zero_inside _
                        (target + ABI.accOwnerOffset + 24)
                        (target + ABI.accOwnerOffset + k) (by omega) (by omega) (by omega)
            -- Reduce the remaining stores in `h` to an explicit final state.
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawLoadU64 LeanSVM.rawStoreU64 at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
            by_cases hdlen : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset) newRec).readU64
                (target + ABI.accDataLenOffset) ≥ 8
            · simp only [hdlen, ↓reduceIte] at h
              cases h
              have h3a : (((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                    (recipient + ABI.accLamportsOffset) newRec).writeU64
                    (target + ABI.accDataOffset) 0).readU64
                    (target + ABI.accLamportsOffset) = 0 := by
                rw [rdDisj _ (target + ABI.accDataOffset)
                      (target + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega),
                    rdDisj _ (recipient + ABI.accLamportsOffset)
                      (target + ABI.accLamportsOffset) newRec (by omega) (by omega) (by omega)]
                exact SvmState.readU64_writeU64_same _ _ _
              have h3b : (((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                    (recipient + ABI.accLamportsOffset) newRec).writeU64
                    (target + ABI.accDataOffset) 0).readU64
                    (recipient + ABI.accLamportsOffset) = newRec := by
                rw [rdDisj _ (target + ABI.accDataOffset)
                      (recipient + ABI.accLamportsOffset) 0 (by omega) (by omega) (by omega)]
                exact SvmState.readU64_writeU64_same _ _ _
              have hk := key _ h3a h3b
              exact ⟨hk.1, by rw [hk.2.1, hspec.2.1], hk.2.2.1, hk.2.2.2⟩
            · simp only [hdlen, ↓reduceIte] at h
              cases h
              have h3a : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                    (recipient + ABI.accLamportsOffset) newRec).readU64
                    (target + ABI.accLamportsOffset) = 0 := by
                rw [rdDisj _ (recipient + ABI.accLamportsOffset)
                      (target + ABI.accLamportsOffset) newRec (by omega) (by omega) (by omega)]
                exact SvmState.readU64_writeU64_same _ _ _
              have h3b : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                    (recipient + ABI.accLamportsOffset) newRec).readU64
                    (recipient + ABI.accLamportsOffset) = newRec :=
                SvmState.readU64_writeU64_same _ _ _
              have hk := key _ h3a h3b
              exact ⟨hk.1, by rw [hk.2.1, hspec.2.1], hk.2.2.1, hk.2.2.2⟩
        · unfold SolanaM.require SolanaM.fail at h; simp at h
