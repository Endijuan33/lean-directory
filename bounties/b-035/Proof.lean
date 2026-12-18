import LeanGuard

open LeanGuard

private theorem encLE_decLE (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, decLE, encLE]
    have hb : b.toNat < 256 := b.toNat_lt
    have h1 : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    rw [h1, h2, ih]
    congr 1
    exact UInt8.ofNat_toNat

private theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    simp only [List.length_cons, decLE, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    omega

private theorem takeN_spec {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ bs = k ++ r := by
  unfold takeN at h
  split at h
  · cases h
    constructor
    · exact List.length_take_of_le (by assumption)
    · exact (List.take_append_drop w bs).symm
  · cases h

private theorem readLE_spec {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : n < 256 ^ w ∧ bs = encLE w n ++ r := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some x =>
    obtain ⟨k, r'⟩ := x
    simp [ht] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hklen, hbs⟩ := takeN_spec ht
    constructor
    · have := decLE_lt k; rw [hklen] at this; exact this
    · rw [hbs]
      have : encLE w (decLE k) = k := by rw [← hklen]; exact encLE_decLE k
      rw [this]

private theorem done_spec {α : Type} {a op : α} {r : Bytes} (h : done a r = some op) :
    r = [] ∧ a = op := by
  unfold done at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

private theorem decodeOptKey_spec {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    bs = (match k with | none => [0] | some key => 1 :: key) ++ r ∧
    (∀ key, k = some key → key.length = 32) := by
  unfold decodeOptKey at h
  split at h
  · cases h; exact ⟨rfl, by simp⟩
  · -- 1 :: r, takeN map
    rename_i r0
    obtain ⟨⟨key, r'⟩, ht, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    obtain ⟨hklen, hbs⟩ := takeN_spec ht
    exact ⟨by simp [hbs], by simp [hklen]⟩
  · cases h

private theorem canon_token (d : Bytes) (op : Op) (h : decodeToken d = some op) :
    op.kind = .token ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeToken at h
  split at h
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr2, rfl⟩ := done_spec h
    obtain ⟨ha, hd⟩ := readLE_spec hr
    subst hr2
    simp [Op.kind, Op.WellFormed, encodeOp, hd]
    omega
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨dec, r2⟩, hr2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr3, rfl⟩ := done_spec h
    obtain ⟨ha, hd⟩ := readLE_spec hr
    obtain ⟨hdec, hd2⟩ := readLE_spec hr2
    subst hr3
    simp [Op.kind, Op.WellFormed, encodeOp, hd, hd2]
    constructor <;> omega
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr2, rfl⟩ := done_spec h
    obtain ⟨ha, hd⟩ := readLE_spec hr
    subst hr2
    simp [Op.kind, Op.WellFormed, encodeOp, hd]
    omega
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨dec, r2⟩, hr2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr3, rfl⟩ := done_spec h
    obtain ⟨ha, hd⟩ := readLE_spec hr
    obtain ⟨hdec, hd2⟩ := readLE_spec hr2
    subst hr3
    simp [Op.kind, Op.WellFormed, encodeOp, hd, hd2]
    constructor <;> omega
  · obtain ⟨⟨t, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨k, r2⟩, hr2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr3, rfl⟩ := done_spec h
    obtain ⟨ht, hd⟩ := readLE_spec hr
    obtain ⟨hkbs, hklen⟩ := decodeOptKey_spec hr2
    subst hr3
    cases k with
    | none =>
      simp [Op.kind, Op.WellFormed, encodeOp, hd, hkbs]
      omega
    | some key =>
      simp [Op.kind, Op.WellFormed, encodeOp, hd, hkbs, hklen key rfl]
      omega
  · obtain ⟨hr2, rfl⟩ := done_spec h
    subst hr2
    simp [Op.kind, Op.WellFormed, encodeOp]
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr2, rfl⟩ := done_spec h
    obtain ⟨ha, hd⟩ := readLE_spec hr
    subst hr2
    simp [Op.kind, Op.WellFormed, encodeOp, hd]
    omega
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨dec, r2⟩, hr2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr3, rfl⟩ := done_spec h
    obtain ⟨ha, hd⟩ := readLE_spec hr
    obtain ⟨hdec, hd2⟩ := readLE_spec hr2
    subst hr3
    simp [Op.kind, Op.WellFormed, encodeOp, hd, hd2]
    constructor <;> omega
  · cases h

private theorem canon_system (d : Bytes) (op : Op) (h : decodeSystem d = some op) :
    op.kind = .system ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeSystem at h
  split at h
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr2, rfl⟩ := done_spec h
    obtain ⟨ha, hd⟩ := readLE_spec hr
    subst hr2
    simp [Op.kind, Op.WellFormed, encodeOp, hd]
    omega
  · cases h

private theorem canon_compute (d : Bytes) (op : Op) (h : decodeComputeBudget d = some op) :
    op.kind = .computeBudget ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeComputeBudget at h
  split at h
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr2, rfl⟩ := done_spec h
    obtain ⟨ha, hd⟩ := readLE_spec hr
    subst hr2
    simp [Op.kind, Op.WellFormed, encodeOp, hd]
    omega
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr2, rfl⟩ := done_spec h
    obtain ⟨ha, hd⟩ := readLE_spec hr
    subst hr2
    simp [Op.kind, Op.WellFormed, encodeOp, hd]
    omega
  · cases h

private theorem canon_ata (d : Bytes) (op : Op) (h : decodeAta d = some op) :
    op.kind = .ata ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeAta at h
  split at h
  · cases h
    simp [Op.kind, Op.WellFormed, encodeOp]
  · cases h

private theorem canon_esc (d : Bytes) (e : EscOp) (h : decodeEsc d = some e) :
    (Op.esc e).kind = .escrow ∧ (Op.esc e).WellFormed ∧ encodeOp (.esc e) = d := by
  unfold decodeEsc at h
  split at h
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr2, rfl⟩ := done_spec h
    obtain ⟨hlen, hd⟩ := takeN_spec hr
    subst hr2
    simp [Op.kind, Op.WellFormed, encodeOp, hd, hlen]
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr2, rfl⟩ := done_spec h
    obtain ⟨hlen, hd⟩ := takeN_spec hr
    subst hr2
    simp [Op.kind, Op.WellFormed, encodeOp, hd, hlen]
  · obtain ⟨⟨ph, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨pay, r2⟩, hr2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨salt, r3⟩, hr3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n, r4⟩, hr4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨pr, r5⟩, hr5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨pv, r6⟩, hr6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr7, rfl⟩ := done_spec h
    obtain ⟨hph, hd⟩ := takeN_spec hr
    obtain ⟨hpay, hd2⟩ := takeN_spec hr2
    obtain ⟨hsalt, hd3⟩ := takeN_spec hr3
    obtain ⟨hn, hd4⟩ := readLE_spec hr4
    obtain ⟨hpr, hd5⟩ := takeN_spec hr5
    obtain ⟨hpv, hd6⟩ := takeN_spec hr6
    subst hr7
    subst hpr
    simp [Op.kind, Op.WellFormed, encodeOp, hd, hd2, hd3, hd4, hd5, hd6,
      hph, hpay, hsalt, hpv]
    omega
  · cases h
    simp [Op.kind, Op.WellFormed, encodeOp]
  · cases h
    simp [Op.kind, Op.WellFormed, encodeOp]
  · obtain ⟨⟨a, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr2, rfl⟩ := done_spec h
    obtain ⟨hlen, hd⟩ := takeN_spec hr
    subst hr2
    simp [Op.kind, Op.WellFormed, encodeOp, hd, hlen]
  · cases h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system => exact canon_system d op h
  | token => exact canon_token d op h
  | computeBudget => exact canon_compute d op h
  | escrow =>
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact canon_esc d e he
  | ata => exact canon_ata d op h
  | memo =>
    cases h
    simp [Op.kind, Op.WellFormed, encodeOp]
