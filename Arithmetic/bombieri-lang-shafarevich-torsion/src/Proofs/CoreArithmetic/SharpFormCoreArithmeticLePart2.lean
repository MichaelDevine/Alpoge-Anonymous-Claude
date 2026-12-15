module
public import Proofs.MatrixLinear.SharpFormLinIndepSubmodule

@[expose] public section

namespace Arithmetic2.V.SharpForm

private theorem core_arithmetic_le_lem_750 (a : ℕ) : a + 3 ≤ 2 ^ (Nat.log 2 a + 3) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have h1 : 1 ≤ 2 ^ Nat.log 2 a := Nat.one_le_two_pow
  rw [pow_succ] at h
  rw [pow_add]
  omega

private theorem core_arithmetic_le_lem_1172 (r a : ℕ) :
    Nat.log 2 (up r a) + 3 ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) := by
  have hu : up r a ≤ 2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2)) := by
    unfold up
    calc (a + 3) ^ (40 * (r + 1) ^ 2) ≤ (2 ^ (Nat.log 2 a + 3)) ^ (40 * (r + 1) ^ 2) :=
          Nat.pow_le_pow_left (core_arithmetic_le_lem_750 a) _
      _ = 2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2)) := (pow_mul 2 _ _).symm
  have hl : Nat.log 2 (up r a) ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2) := by
    calc Nat.log 2 (up r a) ≤ Nat.log 2 (2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2))) :=
          Nat.log_mono_right hu
      _ = _ := Nat.log_pow (by norm_num) _
  rw [Nat.mul_succ]
  omega

private theorem core_arithmetic_le_lem_3982 (r a : ℕ) :
    Nat.log 2 (up r (up r a)) + 3 ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) ^ 2 := by
  calc Nat.log 2 (up r (up r a)) + 3 ≤ (Nat.log 2 (up r a) + 3) * (40 * (r + 1) ^ 2 + 1) :=
        core_arithmetic_le_lem_1172 r _
    _ ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) * (40 * (r + 1) ^ 2 + 1) :=
        Nat.mul_le_mul_right _ (core_arithmetic_le_lem_1172 r a)
    _ = _ := by ring

private theorem core_arithmetic_le_lem_200 (r b M : ℕ) (hM : 1 ≤ M) (hb : Nat.log 2 b + 3 ≤ M) :
    sumDef_256 (polynomialRingsDef_442 r b ^ 4) 13 ≤ 2 ^ (32 ^ (r + 8) * M) := by
  have hS : polynomialRingsDef_442 r b ≤ 2 ^ (32 ^ (r + 3) * M) := by
    unfold polynomialRingsDef_442
    apply Nat.pow_le_pow_right (by norm_num)
    calc 32 ^ (r + 2) * (Nat.log 2 b + 6) ≤ 32 ^ (r + 2) * (32 * M) := Nat.mul_le_mul_left _ (by omega)
      _ = 32 ^ (r + 3) * M := by ring
  set E := 32 ^ (r + 3) * M * 4 with hE
  have val_fld_1558 : polynomialRingsDef_442 r b ^ 4 ≤ 2 ^ E := by
    calc polynomialRingsDef_442 r b ^ 4 ≤ (2 ^ (32 ^ (r + 3) * M)) ^ 4 := Nat.pow_le_pow_left hS 4
      _ = 2 ^ E := by rw [← pow_mul]
  have val_fld_2826 : 1 ≤ E := Nat.mul_pos (by positivity) (by positivity)
  have h_le_hyp_7282 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hc : 1000 * (polynomialRingsDef_442 r b ^ 4 + 1) ≤ 2 ^ (E + 11) := by
    rw [pow_add]
    omega
  have he : (E + 11) * 13 ≤ 32 ^ (r + 8) * M := by
    have : 32 ^ (r + 8) * M = 8388608 * E := by rw [hE]; ring
    omega
  calc sumDef_256 (polynomialRingsDef_442 r b ^ 4) 13 ≤ (2 ^ (E + 11)) ^ 13 := Nat.pow_le_pow_left hc 13
    _ = 2 ^ ((E + 11) * 13) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) he

private theorem submodule_le_of_witt_mvpoly_lem (r : ℕ) :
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

private theorem core_arithmetic_le_lem_5136 (r a : ℕ) :
    sumDef_10 r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3)) := by
  induction r generalizing a with
  | zero => simpa [sumDef_10] using Nat.one_le_two_pow
  | succ r ih =>
    set b := up r (up r a)
    set ℓ := Nat.log 2 a + 3 with hℓ
    set M := ℓ * (40 * (r + 1) ^ 2 + 1) ^ 2 with hM
    have hb : Nat.log 2 b + 3 ≤ M := core_arithmetic_le_lem_3982 r a
    have hM1 : 1 ≤ M := Nat.mul_pos (by omega) (by positivity)
    have hC := core_arithmetic_le_lem_200 r b M hM1 hb
    have hm : sumDef_10 r b ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * M) :=
      (ih b).trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left _ hb))
    have hx : (32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6) ≤
        (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) * ℓ := by
      calc (32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6)
          = ((32 ^ (r + 8) + (100 * (r + 1)) ^ (10 * (r + 1))) * (40 * (r + 1) ^ 2 + 1) ^ 2 *
              (2 * r + 6)) * ℓ := by rw [hM]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (submodule_le_of_witt_mvpoly_lem r)
    show (sumDef_256 (polynomialRingsDef_442 r b ^ 4) 13 * sumDef_10 r b) ^ (2 * r + 6) ≤ _
    calc (sumDef_256 (polynomialRingsDef_442 r b ^ 4) 13 * sumDef_10 r b) ^ (2 * r + 6)
        ≤ (2 ^ (32 ^ (r + 8) * M) * 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * M)) ^ (2 * r + 6) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hC hm) _
      _ = 2 ^ ((32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6)) := by
          rw [← pow_add, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hx

private theorem core_arithmetic_le_lem_1326 {r r' a a' : ℕ} (hr : r ≤ r') (ha : a ≤ a') : up r a ≤ up r' a' := by
  unfold up
  calc (a + 3) ^ (40 * (r + 1) ^ 2) ≤ (a' + 3) ^ (40 * (r + 1) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a' + 3) ^ (40 * (r' + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by gcongr)

private theorem core_arithmetic_le_lem_576 {r r' a a' : ℕ} (hr : r ≤ r') (ha : a ≤ a') :
    polynomialRingsDef_442 r a ≤ polynomialRingsDef_442 r' a' := by
  unfold polynomialRingsDef_442
  have hl : Nat.log 2 a ≤ Nat.log 2 a' := Nat.log_mono_right ha
  apply Nat.pow_le_pow_right (by norm_num)
  gcongr

private theorem polynomial_rings_le_lem_1210 (r a : ℕ) : a ≤ polynomialRingsDef_442 r a := by
  unfold polynomialRingsDef_442
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  refine h.le.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc Nat.log 2 a + 1 ≤ Nat.log 2 a + 6 := by omega
    _ ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) := Nat.le_mul_of_pos_left _ (by positivity)

private theorem abs_lt_lem (r a : ℕ) : 0 < sumDef_10 r a := by
  induction r generalizing a with
  | zero => simp [sumDef_10]
  | succ r ih =>
    show 0 < (sumDef_256 (polynomialRingsDef_442 r (up r (up r a)) ^ 4) 13 * sumDef_10 r (up r (up r a))) ^ (2 * r + 6)
    have hc : 0 < sumDef_256 (polynomialRingsDef_442 r (up r (up r a)) ^ 4) 13 := by unfold sumDef_256; positivity
    exact pow_pos (Nat.mul_pos hc (ih _)) _

private theorem abs_le_lem_976 (r : ℕ) {a a' : ℕ} (ha : a ≤ a') : sumDef_10 r a ≤ sumDef_10 r a' := by
  induction r generalizing a a' with
  | zero => simp [sumDef_10]
  | succ r ih =>
    have hb : up r (up r a) ≤ up r (up r a') := core_arithmetic_le_lem_1326 le_rfl (core_arithmetic_le_lem_1326 le_rfl ha)
    show (sumDef_256 (polynomialRingsDef_442 r (up r (up r a)) ^ 4) 13 * sumDef_10 r (up r (up r a))) ^ (2 * r + 6) ≤
      (sumDef_256 (polynomialRingsDef_442 r (up r (up r a')) ^ 4) 13 * sumDef_10 r (up r (up r a'))) ^ (2 * r + 6)
    have hc : sumDef_256 (polynomialRingsDef_442 r (up r (up r a)) ^ 4) 13 ≤ sumDef_256 (polynomialRingsDef_442 r (up r (up r a')) ^ 4) 13 := by
      unfold sumDef_256
      have := core_arithmetic_le_lem_576 (le_refl r) hb
      gcongr
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hc (ih hb)) _

private theorem core_arithmetic_le_lem_6642 (r a : ℕ) : a ≤ up r a := by
  unfold up
  calc a ≤ a + 3 := by omega
    _ ≤ (a + 3) ^ (40 * (r + 1) ^ 2) := Nat.le_self_pow (by positivity) _

private theorem core_arithmetic_le_lem_1302 (r a : ℕ) : sumDef_10 r a ≤ sumDef_10 (r + 1) a := by
  show sumDef_10 r a ≤ (sumDef_256 (polynomialRingsDef_442 r (up r (up r a)) ^ 4) 13 * sumDef_10 r (up r (up r a))) ^ (2 * r + 6)
  have hc : 0 < sumDef_256 (polynomialRingsDef_442 r (up r (up r a)) ^ 4) 13 := by unfold sumDef_256; positivity
  calc sumDef_10 r a ≤ sumDef_10 r (up r (up r a)) :=
        abs_le_lem_976 r ((core_arithmetic_le_lem_6642 r a).trans (core_arithmetic_le_lem_6642 r _))
    _ ≤ sumDef_256 (polynomialRingsDef_442 r (up r (up r a)) ^ 4) 13 * sumDef_10 r (up r (up r a)) := Nat.le_mul_of_pos_left _ hc
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem core_arithmetic_eq_lem_3758 : IsMatrixLinearLePred154 := by
  unfold IsMatrixLinearLePred154
  refine ⟨fun r r' a a' hr ha => ⟨core_arithmetic_le_lem_6642 r a, core_arithmetic_le_lem_1326 hr ha, polynomial_rings_le_lem_1210 r a, core_arithmetic_le_lem_576 hr ha,
    abs_lt_lem r a, (abs_le_lem_976 r ha).trans ?_⟩, core_arithmetic_le_lem_5136⟩
  exact Nat.le_induction le_rfl (fun n _ h => h.trans (core_arithmetic_le_lem_1302 n a')) r' hr

end Arithmetic2.V.SharpForm
