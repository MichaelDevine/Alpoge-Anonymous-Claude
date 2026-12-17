module
public import Proofs.Derivation.DerivationMatrixSubmodule2

@[expose] public section

namespace aux_sym_5167.V.AuxNs1303

private theorem log_le_lem_79 (a : ℕ) : a + 3 ≤ 2 ^ (Nat.log 2 a + 3) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have h1 : 1 ≤ 2 ^ Nat.log 2 a := Nat.one_le_two_pow
  rw [pow_succ] at h
  rw [pow_add]
  omega

private theorem log_le_lem_139 (r a : ℕ) :
    Nat.log 2 (up r a) + 3 ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) := by
  have hu : up r a ≤ 2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2)) := by
    unfold up
    calc (a + 3) ^ (40 * (r + 1) ^ 2) ≤ (2 ^ (Nat.log 2 a + 3)) ^ (40 * (r + 1) ^ 2) :=
          Nat.pow_le_pow_left (log_le_lem_79 a) _
      _ = 2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2)) := (pow_mul 2 _ _).symm
  have hl : Nat.log 2 (up r a) ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2) := by
    calc Nat.log 2 (up r a) ≤ Nat.log 2 (2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2))) :=
          Nat.log_mono_right hu
      _ = _ := Nat.log_pow (by norm_num) _
  rw [Nat.mul_succ]
  omega

private theorem log_le_lem_505 (r a : ℕ) :
    Nat.log 2 (up r (up r a)) + 3 ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) ^ 2 := by
  calc Nat.log 2 (up r (up r a)) + 3 ≤ (Nat.log 2 (up r a) + 3) * (40 * (r + 1) ^ 2 + 1) :=
        log_le_lem_139 r _
    _ ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) * (40 * (r + 1) ^ 2 + 1) :=
        Nat.mul_le_mul_right _ (log_le_lem_139 r a)
    _ = _ := by ring

private theorem le_of_log_lem_4 (r b M : ℕ) (hM : 1 ≤ M) (hb : Nat.log 2 b + 3 ≤ M) :
    aux_sym_4185 (auxDef_4738 r b ^ 4) 13 ≤ 2 ^ (32 ^ (r + 8) * M) := by
  have hS : auxDef_4738 r b ≤ 2 ^ (32 ^ (r + 3) * M) := by
    unfold auxDef_4738
    apply Nat.pow_le_pow_right (by norm_num)
    calc 32 ^ (r + 2) * (Nat.log 2 b + 6) ≤ 32 ^ (r + 2) * (32 * M) := Nat.mul_le_mul_left _ (by omega)
      _ = 32 ^ (r + 3) * M := by ring
  set E := 32 ^ (r + 3) * M * 4 with hE
  have aux_sym_2784 : auxDef_4738 r b ^ 4 ≤ 2 ^ E := by
    calc auxDef_4738 r b ^ 4 ≤ (2 ^ (32 ^ (r + 3) * M)) ^ 4 := Nat.pow_le_pow_left hS 4
      _ = 2 ^ E := by rw [← pow_mul]
  have aux_sym_4735 : 1 ≤ E := Nat.mul_pos (by positivity) (by positivity)
  have h_step_26089 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hc : 1000 * (auxDef_4738 r b ^ 4 + 1) ≤ 2 ^ (E + 11) := by
    rw [pow_add]
    omega
  have he : (E + 11) * 13 ≤ 32 ^ (r + 8) * M := by
    have : 32 ^ (r + 8) * M = 8388608 * E := by rw [hE]; ring
    omega
  calc aux_sym_4185 (auxDef_4738 r b ^ 4) 13 ≤ (2 ^ (E + 11)) ^ 13 := Nat.pow_le_pow_left hc 13
    _ = 2 ^ ((E + 11) * 13) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) he

private theorem aux_lem_13978 (r : ℕ) :
    (32 ^ (r + 8) + (100 * (r + 1)) ^ (10 * (r + 1))) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤
      (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) := by
  set T := (100 * (r + 1)) ^ (10 * (r + 1)) with hT
  have h1 : 32 ^ (r + 8) ≤ T :=
    calc 32 ^ (r + 8) ≤ 32 ^ (10 * (r + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ T := Nat.pow_le_pow_left (by omega) _
  have h3 : T ≤ (100 * (r + 2)) ^ (10 * (r + 1)) := Nat.pow_le_pow_left (by omega) _
  have h4 : 2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤ (100 * (r + 2)) ^ 10 := by
    have hk : 40 * (r + 1) ^ 2 + 1 ≤ 41 * (r + 2) ^ 2 := by
      have h12 : (r + 1) ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : 1 ≤ (r + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have hs : 1 ≤ r + 2 := by omega
    calc 2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤ 2 * (41 * (r + 2) ^ 2) ^ 2 * (3 * (r + 2)) := by
          gcongr
          omega
      _ = (41 ^ 2 * 6) * (r + 2) ^ 5 := by ring
      _ ≤ 100 ^ 10 * (r + 2) ^ 10 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hs (by norm_num))
      _ = (100 * (r + 2)) ^ 10 := by ring
  calc (32 ^ (r + 8) + T) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6)
      ≤ (T + T) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) := by gcongr
    _ = T * (2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6)) := by ring
    _ ≤ (100 * (r + 2)) ^ (10 * (r + 1)) * (100 * (r + 2)) ^ 10 := Nat.mul_le_mul h3 h4
    _ = (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) := by rw [← pow_add]; ring_nf

private theorem log_le_lem_667 (r a : ℕ) :
    aux_sym_199 r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3)) := by
  induction r generalizing a with
  | zero => simpa [aux_sym_199] using Nat.one_le_two_pow
  | succ r ih =>
    set b := up r (up r a)
    set ℓ := Nat.log 2 a + 3 with hℓ
    set M := ℓ * (40 * (r + 1) ^ 2 + 1) ^ 2 with hM
    have hb : Nat.log 2 b + 3 ≤ M := log_le_lem_505 r a
    have hM1 : 1 ≤ M := Nat.mul_pos (by omega) (by positivity)
    have hC := le_of_log_lem_4 r b M hM1 hb
    have hm : aux_sym_199 r b ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * M) :=
      (ih b).trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left _ hb))
    have hx : (32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6) ≤
        (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) * ℓ := by
      calc (32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6)
          = ((32 ^ (r + 8) + (100 * (r + 1)) ^ (10 * (r + 1))) * (40 * (r + 1) ^ 2 + 1) ^ 2 *
              (2 * r + 6)) * ℓ := by rw [hM]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (aux_lem_13978 r)
    show (aux_sym_4185 (auxDef_4738 r b ^ 4) 13 * aux_sym_199 r b) ^ (2 * r + 6) ≤ _
    calc (aux_sym_4185 (auxDef_4738 r b ^ 4) 13 * aux_sym_199 r b) ^ (2 * r + 6)
        ≤ (2 ^ (32 ^ (r + 8) * M) * 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * M)) ^ (2 * r + 6) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hC hm) _
      _ = 2 ^ ((32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6)) := by
          rw [← pow_add, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hx

private theorem aux_le_lem_1913 {r r' a a' : ℕ} (hr : r ≤ r') (ha : a ≤ a') : up r a ≤ up r' a' := by
  unfold up
  calc (a + 3) ^ (40 * (r + 1) ^ 2) ≤ (a' + 3) ^ (40 * (r + 1) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a' + 3) ^ (40 * (r' + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by gcongr)

private theorem aux_le_lem_767 {r r' a a' : ℕ} (hr : r ≤ r') (ha : a ≤ a') :
    auxDef_4738 r a ≤ auxDef_4738 r' a' := by
  unfold auxDef_4738
  have hl : Nat.log 2 a ≤ Nat.log 2 a' := Nat.log_mono_right ha
  apply Nat.pow_le_pow_right (by norm_num)
  gcongr

private theorem aux_le_lem_6474 (r a : ℕ) : a ≤ auxDef_4738 r a := by
  unfold auxDef_4738
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  refine h.le.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc Nat.log 2 a + 1 ≤ Nat.log 2 a + 6 := by omega
    _ ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) := Nat.le_mul_of_pos_left _ (by positivity)

private theorem aux_lt_lem_5 (r a : ℕ) : 0 < aux_sym_199 r a := by
  induction r generalizing a with
  | zero => simp [aux_sym_199]
  | succ r ih =>
    show 0 < (aux_sym_4185 (auxDef_4738 r (up r (up r a)) ^ 4) 13 * aux_sym_199 r (up r (up r a))) ^ (2 * r + 6)
    have hc : 0 < aux_sym_4185 (auxDef_4738 r (up r (up r a)) ^ 4) 13 := by unfold aux_sym_4185; positivity
    exact pow_pos (Nat.mul_pos hc (ih _)) _

private theorem aux_le_lem_4338 (r : ℕ) {a a' : ℕ} (ha : a ≤ a') : aux_sym_199 r a ≤ aux_sym_199 r a' := by
  induction r generalizing a a' with
  | zero => simp [aux_sym_199]
  | succ r ih =>
    have hb : up r (up r a) ≤ up r (up r a') := aux_le_lem_1913 le_rfl (aux_le_lem_1913 le_rfl ha)
    show (aux_sym_4185 (auxDef_4738 r (up r (up r a)) ^ 4) 13 * aux_sym_199 r (up r (up r a))) ^ (2 * r + 6) ≤
      (aux_sym_4185 (auxDef_4738 r (up r (up r a')) ^ 4) 13 * aux_sym_199 r (up r (up r a'))) ^ (2 * r + 6)
    have hc : aux_sym_4185 (auxDef_4738 r (up r (up r a)) ^ 4) 13 ≤ aux_sym_4185 (auxDef_4738 r (up r (up r a')) ^ 4) 13 := by
      unfold aux_sym_4185
      have := aux_le_lem_767 (le_refl r) hb
      gcongr
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hc (ih hb)) _

private theorem aux_lem_32471 (r a : ℕ) : a ≤ up r a := by
  unfold up
  calc a ≤ a + 3 := by omega
    _ ≤ (a + 3) ^ (40 * (r + 1) ^ 2) := Nat.le_self_pow (by positivity) _

private theorem aux_le_lem_1881 (r a : ℕ) : aux_sym_199 r a ≤ aux_sym_199 (r + 1) a := by
  show aux_sym_199 r a ≤ (aux_sym_4185 (auxDef_4738 r (up r (up r a)) ^ 4) 13 * aux_sym_199 r (up r (up r a))) ^ (2 * r + 6)
  have hc : 0 < aux_sym_4185 (auxDef_4738 r (up r (up r a)) ^ 4) 13 := by unfold aux_sym_4185; positivity
  calc aux_sym_199 r a ≤ aux_sym_199 r (up r (up r a)) :=
        aux_le_lem_4338 r ((aux_lem_32471 r a).trans (aux_lem_32471 r _))
    _ ≤ aux_sym_4185 (auxDef_4738 r (up r (up r a)) ^ 4) 13 * aux_sym_199 r (up r (up r a)) := Nat.le_mul_of_pos_left _ hc
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem aux_sym_1789 : logDef_148 := by
  unfold logDef_148
  refine ⟨fun r r' a a' hr ha => ⟨aux_lem_32471 r a, aux_le_lem_1913 hr ha, aux_le_lem_6474 r a, aux_le_lem_767 hr ha,
    aux_lt_lem_5 r a, (aux_le_lem_4338 r ha).trans ?_⟩, log_le_lem_667⟩
  exact Nat.le_induction le_rfl (fun n _ h => h.trans (aux_le_lem_1881 n a')) r' hr

end aux_sym_5167.V.AuxNs1303
