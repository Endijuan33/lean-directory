import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hRange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold Memory.RegionTable.containsWritable at writable
    unfold Memory.RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    rcases writable with ⟨r, hr, hw⟩
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hw ⊢
    exact ⟨hw.1.1, hw.2⟩
  have hstx : step (.stx w dst off src) s =
      { s with mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w), pc := s.pc + 1 } := by
    simp only [step, writable, ↓reduceIte]
  rw [hstx]
  have hldx : step (.ldx w dst' src' off')
        { s with mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
            (s.regs.get src % 2 ^ (w.bytes * 8)) w), pc := s.pc + 1 } =
      { s with
          mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
            (s.regs.get src % 2 ^ (w.bytes * 8)) w),
          pc := s.pc + 1 + 1,
          regs := (s.regs.set dst'
            (readByWidth (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
              (s.regs.get src % 2 ^ (w.bytes * 8)) w)
              (effectiveAddr (s.regs.get dst) off) w)) } := by
    simp only [step, sameAddr, hRange, ↓reduceIte]
  rw [hldx]
  simp only []
  rw [RegFile.get_set_self _ _ _ notFp]
  cases w with
  | byte =>
    show readU8 (writeU8 s.mem _ (s.regs.get src % 2 ^ (1 * 8))) _ = s.regs.get src % 2 ^ (1 * 8)
    exact Memory.readU8_writeU8_same _ _ _ (Nat.mod_lt _ (Nat.pow_pos (show 0 < 2 from by decide)))
  | half =>
    show readU16 (writeU16 s.mem _ (s.regs.get src % 2 ^ (2 * 8))) _ = s.regs.get src % 2 ^ (2 * 8)
    unfold Memory.readU16
    show (writeU16 s.mem _ _).read _ % 256 + (writeU16 s.mem _ _).read (_ + 1) % 256 * 0x100 = _
    rw [Memory.writeU16_read_at_0, Memory.writeU16_read_at_1]
    omega
  | word =>
    show readU32 (writeU32 s.mem _ (s.regs.get src % 2 ^ (4 * 8))) _ = s.regs.get src % 2 ^ (4 * 8)
    exact Memory.readU32_writeU32_same _ _ _ (Nat.mod_lt _ (Nat.pow_pos (show 0 < 2 from by decide)))
  | dword =>
    show readU64 (writeU64 s.mem _ (s.regs.get src % 2 ^ (8 * 8))) _ = s.regs.get src % 2 ^ (8 * 8)
    exact Memory.readU64_writeU64_same _ _ _ (Nat.mod_lt _ (Nat.pow_pos (show 0 < 2 from by decide)))
