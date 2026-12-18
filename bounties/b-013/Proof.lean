import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

/-- Every error code produced by this computation is nonzero. -/
private def ErrNZ {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (code : UInt64) (s' : SvmState), m s = .err code s' → code ≠ 0

private theorem ErrNZ.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNZ m) (hf : ∀ a, ErrNZ (f a)) : ErrNZ (m >>= f) := by
  intro s code s' h
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st =>
    rw [hm_eq] at h
    have hne := hm s c st hm_eq
    cases h
    exact hne
  | ok a s1 =>
    rw [hm_eq] at h
    exact hf a s1 code s' h

private theorem ErrNZ.pure {α : Type} (a : α) : ErrNZ (Pure.pure a : SolanaM α) := by
  intro s code s' h
  cases h

private theorem ErrNZ.solanaPure {α : Type} (a : α) : ErrNZ (SolanaM.pure a) := by
  intro s code s' h
  cases h

private theorem ErrNZ.fail {α : Type} {code : UInt64} (hcode : code ≠ 0) :
    ErrNZ (SolanaM.fail code : SolanaM α) := by
  intro s c s' h
  cases h
  exact hcode

private theorem ErrNZ.require {cond : Bool} {code : UInt64} (hcode : code ≠ 0) :
    ErrNZ (SolanaM.require cond code) := by
  intro s c s' h
  unfold SolanaM.require at h
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h
    exact hcode
  | true =>
    simp only [↓reduceIte] at h
    cases h

private theorem ErrNZ.ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → ErrNZ t) (he : ¬ c → ErrNZ e) : ErrNZ (if c then t else e) := by
  intro s code s' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact ht hc s code s' h
  · simp only [hc, ↓reduceIte] at h
    exact he hc s code s' h

private theorem ErrNZ.cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → ErrNZ t) (he : b = false → ErrNZ e) :
    ErrNZ (if b then t else e) :=
  ErrNZ.ite (b = true) ht (fun h => he (Bool.eq_false_iff.mpr h))

private theorem ErrNZ.rawLoadU8 (ptr : Ptr) : ErrNZ (rawLoadU8 ptr) := by
  intro s code s' h
  cases h

private theorem ErrNZ.rawLoadU64 (ptr : Ptr) : ErrNZ (rawLoadU64 ptr) := by
  intro s code s' h
  cases h

private theorem ErrNZ.loadU64 (ptr off : UInt64) : ErrNZ (loadU64 ptr off) :=
  ErrNZ.rawLoadU64 _

private theorem ErrNZ.rawStoreU64 (ptr val : UInt64) : ErrNZ (rawStoreU64 ptr val) := by
  intro s code s' h
  cases h

private theorem ErrNZ.pubkeyEq (p1 p2 : Ptr) : ErrNZ (pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  exact ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.cond _ (fun _ => ErrNZ.pure _) fun _ =>
    ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.cond _ (fun _ => ErrNZ.pure _) fun _ =>
    ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.cond _ (fun _ => ErrNZ.pure _) fun _ =>
    ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.pure _

private theorem ErrNZ.pubkeyCopy (dst src : Ptr) : ErrNZ (pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  exact ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.bind (ErrNZ.rawStoreU64 _ _) fun _ =>
    ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.bind (ErrNZ.rawStoreU64 _ _) fun _ =>
    ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.bind (ErrNZ.rawStoreU64 _ _) fun _ =>
    ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ =>
    ErrNZ.rawStoreU64 _ _

private theorem ErrNZ.requireKeyEq (p1 p2 : Ptr) {err : UInt64} (herr : err ≠ 0) :
    ErrNZ (requireKeyEq p1 p2 err) := by
  unfold LeanSVM.requireKeyEq
  exact ErrNZ.bind (ErrNZ.pubkeyEq _ _) fun _ => ErrNZ.require herr

private theorem ErrNZ.isSigner (acc : AccountView) : ErrNZ (AccountView.isSigner acc) := by
  unfold AccountView.isSigner
  exact ErrNZ.bind (ErrNZ.rawLoadU8 _) fun _ => ErrNZ.pure _

private theorem ErrNZ.isWritable (acc : AccountView) : ErrNZ (AccountView.isWritable acc) := by
  unfold AccountView.isWritable
  exact ErrNZ.bind (ErrNZ.rawLoadU8 _) fun _ => ErrNZ.pure _

private theorem ErrNZ.requireSigner (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    ErrNZ (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner
  exact ErrNZ.bind (ErrNZ.isSigner _) fun _ => ErrNZ.require herr

private theorem ErrNZ.requireWritable (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    ErrNZ (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable
  exact ErrNZ.bind (ErrNZ.isWritable _) fun _ => ErrNZ.require herr

private theorem ErrNZ.requireNonDup (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    ErrNZ (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  exact ErrNZ.bind (ErrNZ.rawLoadU8 _) fun _ => ErrNZ.require herr

private theorem ErrNZ.dataLen (acc : AccountView) : ErrNZ (AccountView.dataLen acc) :=
  ErrNZ.rawLoadU64 _

private theorem ErrNZ.readDataU64 (acc : AccountView) (off : UInt64) :
    ErrNZ (AccountView.readDataU64 acc off) :=
  ErrNZ.rawLoadU64 _

private theorem ErrNZ.writeDataU64 (acc : AccountView) (off val : UInt64) :
    ErrNZ (AccountView.writeDataU64 acc off val) :=
  ErrNZ.rawStoreU64 _ _

private theorem ErrNZ.nextCursor (acc : AccountView) :
    ErrNZ (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  exact ErrNZ.bind (ErrNZ.rawLoadU8 _) fun _ =>
    ErrNZ.cond _ (fun _ => ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ => ErrNZ.pure _)
      (fun _ => ErrNZ.pure _)

private theorem ErrNZ.skipAccounts (cursor : Ptr) (rem : UInt64) :
    ErrNZ (Input.skipAccounts cursor rem) := by
  intro s code s' h
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      Input.skipAccounts c r s = .err code s' → code ≠ 0 from
    this rem.toNat rem cursor rfl h
  intro n
  induction n with
  | zero =>
    intro r c hr hok
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0] at hok
    unfold Input.skipAccounts at hok
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok
  | succ k ih =>
    intro r c hr hok
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at hok
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind] at hok
    cases hnc : AccountView.nextCursor c s with
    | err e st =>
      rw [hnc] at hok
      have hne := ErrNZ.nextCursor c s e st hnc
      cases hok
      exact hne
    | ok nxt s1 =>
      rw [hnc] at hok
      have hs1 : s1 = s := PureM.nextCursor c s nxt s1 hnc
      rw [hs1] at hok
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (r - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
      exact ih (r - 1) nxt hrsub hok

private theorem ErrNZ.numAccounts (input : Ptr) : ErrNZ (Input.numAccounts input) :=
  ErrNZ.rawLoadU64 _

private theorem ErrNZ.parse2 (input : Ptr) : ErrNZ (Input.parse2 input) := by
  unfold Input.parse2
  refine ErrNZ.bind (ErrNZ.numAccounts _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.require (by decide)) fun _ => ?_
  try dsimp only
  refine ErrNZ.bind (ErrNZ.nextCursor _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.nextCursor _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.skipAccounts _ _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.rawLoadU64 _) fun _ => ?_
  try dsimp only
  exact ErrNZ.pure _

private theorem ErrNZ.reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrNZ (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  exact ErrNZ.ite _ (fun _ => ErrNZ.fail (by decide)) fun _ =>
    ErrNZ.ite _ (fun _ => ErrNZ.fail (by decide)) fun _ =>
    ErrNZ.ite _ (fun _ => ErrNZ.fail (by decide)) fun _ =>
    ErrNZ.ite _ (fun _ => ErrNZ.fail (by decide)) fun _ =>
    ErrNZ.solanaPure _

private theorem ErrNZ.initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64) :
    ErrNZ (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  exact ErrNZ.bind (ErrNZ.requireSigner _ (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.readDataU64 _ _) fun _ =>
    ErrNZ.bind (ErrNZ.require (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.require (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.pubkeyCopy _ _) fun _ =>
    ErrNZ.bind (ErrNZ.writeDataU64 _ _ _) fun _ =>
    ErrNZ.bind (ErrNZ.writeDataU64 _ _ _) fun _ =>
    ErrNZ.bind (ErrNZ.writeDataU64 _ _ _) fun _ =>
    ErrNZ.bind (ErrNZ.writeDataU64 _ _ _) fun _ =>
    ErrNZ.writeDataU64 _ _ _

private theorem ErrNZ.reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64) :
    ErrNZ (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine ErrNZ.bind (ErrNZ.readDataU64 _ _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.require (by decide)) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.requireKeyEq _ _ (by decide)) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.readDataU64 _ _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.readDataU64 _ _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.readDataU64 _ _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.readDataU64 _ _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.reserve _ _ _ _ _ _) fun values => ?_
  rcases values with ⟨total, following⟩
  try dsimp only
  refine ErrNZ.bind (ErrNZ.writeDataU64 _ _ _) fun _ => ?_
  exact ErrNZ.writeDataU64 _ _ _

private theorem ErrNZ.entrypoint (input : Ptr) :
    ErrNZ (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine ErrNZ.bind (ErrNZ.numAccounts _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.require (by decide)) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.parse2 _) fun parsed => ?_
  rcases parsed with ⟨quota, auth, ix, pid⟩
  try dsimp only
  refine ErrNZ.bind (ErrNZ.require (by decide)) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.requireNonDup _ (by decide)) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.requireNonDup _ (by decide)) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.requireWritable _ (by decide)) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.requireSigner _ (by decide)) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.requireKeyEq _ _ (by decide)) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.dataLen _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.require (by decide)) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.loadU64 _ _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.loadU64 _ _) fun _ => ?_
  refine ErrNZ.bind (ErrNZ.loadU64 _ _) fun _ => ?_
  refine ErrNZ.cond _ (fun _ => ErrNZ.initializeQuota _ _ _ _) fun _ => ?_
  refine ErrNZ.cond _ (fun _ => ErrNZ.reserveQuota _ _ _ _) fun _ => ?_
  exact ErrNZ.fail (by decide)

/-- A `writeDataU64` whose 8-byte field lies inside the 72-byte quota data
    writes only within that span. -/
private theorem ww_writeData (quota : AccountView) (off val : UInt64)
    (hoff : off.toNat + 8 ≤ 72)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off val) := by
  have haddr : (quota + (ABI.accDataOffset + off)).toNat
      = (AccountView.dataPtr quota).toNat + off.toNat := by
    have h1 : quota + (ABI.accDataOffset + off)
        = AccountView.dataPtr quota + off := by
      unfold AccountView.dataPtr
      rw [← UInt64.add_assoc]
    rw [h1, u64_add_toNat_noWrap (by omega)]
  refine WritesWithin.weaken (fun x hx => ?_)
    (WritesWithin.writeDataU64 quota off val (by rw [haddr]; omega))
  unfold inSpan at hx ⊢
  rw [haddr] at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  omega

/-- The authority-key copy into bytes `[8, 40)` writes only within the
    72-byte quota data span. -/
private theorem ww_pubkeyCopy (quota authority : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset)
        (AccountView.keyPtr authority)) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hdst : (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset).toNat
      = (AccountView.dataPtr quota).toNat + 8 := by
    have hoff : Foundra.SpendQuota.authorityOffset.toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), h8]
  refine WritesWithin.weaken (fun x hx => ?_)
    (WritesWithin.pubkeyCopy _ _ (by rw [hdst]; omega))
  unfold inSpan at hx ⊢
  rw [hdst] at hx
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  omega

private theorem ww_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireSigner _)) fun _ => ?_
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 _ _)) fun _ => ?_
  refine WritesWithin.bind (WritesWithin.require _ _ _) fun _ => ?_
  refine WritesWithin.bind (WritesWithin.require _ _ _) fun _ => ?_
  refine WritesWithin.bind (ww_pubkeyCopy quota authority fits) fun _ => ?_
  refine WritesWithin.bind (ww_writeData quota _ _ (by decide) fits) fun _ => ?_
  refine WritesWithin.bind (ww_writeData quota _ _ (by decide) fits) fun _ => ?_
  refine WritesWithin.bind (ww_writeData quota _ _ (by decide) fits) fun _ => ?_
  refine WritesWithin.bind (ww_writeData quota _ _ (by decide) fits) fun _ => ?_
  exact ww_writeData quota _ _ (by decide) fits

private theorem pureM_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  exact PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.solanaPure _

private theorem ww_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 _ _)) fun _ => ?_
  refine WritesWithin.bind (WritesWithin.require _ _ _) fun _ => ?_
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireKeyEq _ _ Err.incorrectProgramId)) fun _ => ?_
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 _ _)) fun _ => ?_
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 _ _)) fun _ => ?_
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 _ _)) fun _ => ?_
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 _ _)) fun _ => ?_
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (pureM_reserve _ _ _ _ _ _)) fun values => ?_
  rcases values with ⟨total, following⟩
  try dsimp only
  refine WritesWithin.bind (ww_writeData quota _ _ (by decide) fits) fun _ => ?_
  exact ww_writeData quota _ _ (by decide) fits

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hnot : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    unfold inSpan
    have h72 : (72 : UInt64).toNat = 72 := rfl
    omega
  have hok : entrypoint input state = .ok () result := by
    cases h : entrypoint input state with
    | ok u s' =>
      cases u
      simp only [SolanaM.runEntry, h, Prod.mk.injEq] at accepted
      cases accepted.2
      rfl
    | err code s' =>
      simp only [SolanaM.runEntry, h, Prod.mk.injEq] at accepted
      exact absurd accepted.1 (ErrNZ.entrypoint input state code s' h)
  -- Peel the entrypoint binds one step at a time; every step before the
  -- dispatch is pure, so the state is unchanged throughout.
  unfold entrypoint at hok
  rw [bind_ok_iff] at hok
  rcases hok with ⟨count, s1, hstep, hok⟩
  have hs1 : state = s1 := (PureM.numAccounts input state count s1 hstep).symm
  subst hs1
  try dsimp only at hok
  rw [bind_ok_iff] at hok
  rcases hok with ⟨_, s1, hstep, hok⟩
  have hs1 : state = s1 := ((require_ok_iff _ _ _ _ _).mp hstep |>.2).symm
  subst hs1
  try dsimp only at hok
  rw [bind_ok_iff] at hok
  rcases hok with ⟨parsed, s1, hparse, hok⟩
  have hs1 : state = s1 := (PureM.parse2 input state parsed s1 hparse).symm
  subst hs1
  rcases parsed with ⟨quota, auth2, ix, programId⟩
  try dsimp only at hok
  -- The parsed quota account is the first account in the input buffer.
  have hquota : quota = Input.firstAccount input := by
    unfold Input.parse2 at hparse
    rw [bind_ok_iff] at hparse
    rcases hparse with ⟨n, t1, hstep, hparse⟩
    have ht1 : state = t1 := (PureM.numAccounts input state n t1 hstep).symm
    subst ht1
    try dsimp only at hparse
    rw [bind_ok_iff] at hparse
    rcases hparse with ⟨_, t1, hstep, hparse⟩
    have ht1 : state = t1 := ((require_ok_iff _ _ _ _ _).mp hstep |>.2).symm
    subst ht1
    try dsimp only at hparse
    rw [bind_ok_iff] at hparse
    rcases hparse with ⟨acc1, t1, hnext, hparse⟩
    have ht1 : state = t1 := (PureM.nextCursor _ state acc1 t1 hnext).symm
    subst ht1
    try dsimp only at hparse
    rw [bind_ok_iff] at hparse
    rcases hparse with ⟨after1, t1, hstep, hparse⟩
    have ht1 : state = t1 := (PureM.nextCursor _ state after1 t1 hstep).symm
    subst ht1
    try dsimp only at hparse
    rw [bind_ok_iff] at hparse
    rcases hparse with ⟨after, t1, hstep, hparse⟩
    have ht1 : state = t1 := (PureM.skipAccounts _ _ state after t1 hstep).symm
    subst ht1
    try dsimp only at hparse
    rw [bind_ok_iff] at hparse
    rcases hparse with ⟨ixLen, t1, hstep, hparse⟩
    have ht1 : state = t1 := (((rawLoadU64_ok_iff _ ixLen state t1).mp hstep).2).symm
    subst ht1
    try dsimp only at hparse
    simp only [pure_ok_iff, Prod.mk.injEq] at hparse
    exact hparse.1.1
  subst hquota
  -- require ix.len == 24
  rw [bind_ok_iff] at hok
  rcases hok with ⟨_, s1, hstep, hok⟩
  have hs1 : state = s1 := ((require_ok_iff _ _ _ _ _).mp hstep |>.2).symm
  subst hs1
  try dsimp only at hok
  -- requireNonDup quota
  rw [bind_ok_iff] at hok
  rcases hok with ⟨_, s1, hstep, hok⟩
  have hs1 : state = s1 := ((AccountView.requireNonDup_ok_iff _ _ _ _).mp hstep |>.2).symm
  subst hs1
  try dsimp only at hok
  -- requireNonDup authority
  rw [bind_ok_iff] at hok
  rcases hok with ⟨_, s1, hstep, hok⟩
  have hs1 : state = s1 := ((AccountView.requireNonDup_ok_iff _ _ _ _).mp hstep |>.2).symm
  subst hs1
  try dsimp only at hok
  -- requireWritable quota
  rw [bind_ok_iff] at hok
  rcases hok with ⟨_, s1, hstep, hok⟩
  have hs1 : state = s1 := ((requireWritable_ok_iff _ _ _ _).mp hstep |>.2).symm
  subst hs1
  try dsimp only at hok
  -- requireSigner authority
  rw [bind_ok_iff] at hok
  rcases hok with ⟨_, s1, hstep, hok⟩
  have hs1 : state = s1 := ((requireSigner_ok_iff _ _ _ _).mp hstep |>.2).symm
  subst hs1
  try dsimp only at hok
  -- requireKeyEq owner programId
  rw [bind_ok_iff] at hok
  rcases hok with ⟨_, s1, hstep, hok⟩
  have hs1 : state = s1 := ((requireKeyEq_ok_iff _ _ _ _ _).mp hstep |>.2).symm
  subst hs1
  try dsimp only at hok
  -- dataLen quota
  rw [bind_ok_iff] at hok
  rcases hok with ⟨size, s1, hstep, hok⟩
  have hs1 : state = s1 := by
    unfold AccountView.dataLen at hstep
    exact (((rawLoadU64_ok_iff _ size state s1).mp hstep).2).symm
  subst hs1
  try dsimp only at hok
  -- require size == quotaSize
  rw [bind_ok_iff] at hok
  rcases hok with ⟨_, s1, hstep, hok⟩
  have hs1 : state = s1 := ((require_ok_iff _ _ _ _ _).mp hstep |>.2).symm
  subst hs1
  try dsimp only at hok
  -- loadU64 ix.ptr 0
  rw [bind_ok_iff] at hok
  rcases hok with ⟨operation, s1, hstep, hok⟩
  have hs1 : state = s1 := (((loadU64_ok_iff _ _ operation state s1).mp hstep).2).symm
  subst hs1
  try dsimp only at hok
  -- loadU64 ix.ptr 8
  rw [bind_ok_iff] at hok
  rcases hok with ⟨first, s1, hstep, hok⟩
  have hs1 : state = s1 := (((loadU64_ok_iff _ _ first state s1).mp hstep).2).symm
  subst hs1
  try dsimp only at hok
  -- loadU64 ix.ptr 16
  rw [bind_ok_iff] at hok
  rcases hok with ⟨secondArg, s1, hstep, hok⟩
  have hs1 : state = s1 := (((loadU64_ok_iff _ _ secondArg state s1).mp hstep).2).symm
  subst hs1
  try dsimp only at hok
  -- Dispatch on operation; both instructions write only inside the
  -- quota's 72 data bytes.
  by_cases hop1 : operation == 1
  · simp only [hop1, ↓reduceIte] at hok
    exact WritesWithin.readU8_outside (ww_initializeQuota _ _ _ _ fits) hok hnot
  · have hop1f : (operation == 1) = false := Bool.eq_false_iff.mpr hop1
    simp only [hop1f, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hop2 : operation == 2
    · simp only [hop2, ↓reduceIte] at hok
      exact WritesWithin.readU8_outside (ww_reserveQuota _ _ _ _ fits) hok hnot
    · have hop2f : (operation == 2) = false := Bool.eq_false_iff.mpr hop2
      simp only [hop2f, Bool.false_eq_true, ↓reduceIte] at hok
      cases hok
