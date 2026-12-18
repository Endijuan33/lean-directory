import LeanMultisig.Model.Proofs

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  -- invariant predicate
  let Inv : Proposal → Prop := fun q =>
    q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ t, q.status = .approved t → ms.threshold ≤ q.approved.length)
  have hstep : ∀ (q : Proposal) (v : Bool × Pubkey × Int) (q' : Proposal),
      Inv q →
      (if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2) = .ok q' →
      Inv q' := by
    intro q v q' hinv h
    obtain ⟨b, member, now⟩ := v
    obtain ⟨hndA, hndR, hdisj, hvote, hthr⟩ := hinv
    by_cases hb : b = true
    · rw [if_pos hb] at h
      have hpres := LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
      have hmemvote := (LeanMultisig.Model.Proofs.proposalApprove_requires_vote ms q q' member now h).2
      -- characterize q'.approved membership
      have hmem : ∀ k ∈ q'.approved, k = member ∨ k ∈ q.approved := by
        intro k hk
        unfold proposalApprove at h
        split at h; · cases h
        split at h; · cases h
        cases hst : q.status with
        | active _ =>
            rw [hst] at h
            dsimp only at h
            split at h; · cases h
            split at h; · cases h
            cases h
            dsimp only at hk
            rw [LeanMultisig.Model.Proofs.mem_insertKeySorted] at hk
            exact hk
        | _ => rw [hst] at h; cases h
      refine ⟨hpres.1, hpres.2.1, hpres.2.2, ?_, ?_⟩
      · intro k hk
        rcases hmem k hk with rfl | hkq
        · exact hmemvote
        · exact hvote k hkq
      · intro t ht
        exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold ms q q' member now t h ht
    · rw [if_neg hb] at h
      have hpres := LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
      have hmem : ∀ k ∈ q'.approved, k ∈ q.approved := by
        intro k hk
        unfold proposalReject at h
        split at h; · cases h
        split at h; · cases h
        cases hst : q.status with
        | active _ =>
            rw [hst] at h
            dsimp only at h
            split at h; · cases h
            split at h; · cases h
            cases h
            dsimp only at hk
            exact LeanMultisig.Model.Proofs.mem_removeKey_imp member k q.approved hk
        | _ => rw [hst] at h; cases h
      have hstatus : ∀ t, q'.status = .approved t → False := by
        intro t ht
        unfold proposalReject at h
        split at h; · cases h
        split at h; · cases h
        cases hst : q.status with
        | active _ =>
            rw [hst] at h
            dsimp only at h
            split at h; · cases h
            split at h; · cases h
            cases h
            dsimp only at ht
            split at ht
            · cases ht
            · cases ht
        | _ => rw [hst] at h; cases h
      refine ⟨hpres.1, hpres.2.1, hpres.2.2, ?_, ?_⟩
      · intro k hk; exact hvote k (hmem k hk)
      · intro t ht; exact absurd ht (fun h' => hstatus t h')
  have hinit : Inv p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro t ht; simp at ht
  have hfold : ∀ (vs : List (Bool × Pubkey × Int)) (q q' : Proposal),
      Inv q →
      vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        q = .ok q' →
      Inv q' := by
    intro vs
    induction vs with
    | nil =>
        intro q q' hinv h
        simp only [List.foldlM_nil] at h
        have : q = q' := Except.ok.inj h
        subst this; exact hinv
    | cons v vs ih =>
        intro q q' hinv h
        rw [List.foldlM_cons] at h
        cases hstepv : (if v.1 then proposalApprove ms q v.2.1 v.2.2
                        else proposalReject ms q v.2.1 v.2.2) with
        | error e => rw [hstepv] at h; cases h
        | ok q1 =>
            rw [hstepv] at h
            exact ih q1 q' (hstep q v q1 hinv hstepv) h
  have hfin := hfold votes p0 p hinit hrun
  exact ⟨hfin.1, hfin.2.2.2.1, hfin.2.2.2.2 ts happ⟩
