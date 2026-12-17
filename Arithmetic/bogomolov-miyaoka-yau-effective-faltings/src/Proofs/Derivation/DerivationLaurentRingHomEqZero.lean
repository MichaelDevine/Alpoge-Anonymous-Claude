import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace DerivationLaurentNs6

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem aux_eq_zero_lem_1343 (P : aux_sym_9762 k F) (z f : F) {i : ℤ} (h : i < P.aux_sym_61 f) :
    P.aux_decl_4 z i f = 0 := by
  unfold aux_sym_9762.aux_decl_4
  simp [h]

private theorem coeff_eq_lem_23 (P : aux_sym_9762 k F) (z f : F) (i : ℤ) :
    (P.aux_decl_412 z f).coeff i = P.aux_decl_4 z i f := by
  have hs : (Function.support fun i => P.aux_decl_4 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.aux_sym_61 f, ?_⟩).isPWO
    intro j hj
    by_contra hlt
    exact hj (aux_eq_zero_lem_1343 P z f (lt_of_not_ge hlt))
  unfold aux_sym_9762.aux_decl_412
  simp only [hs, ↓reduceDIte]

variable [AuxNs699 k F]

private theorem aux_lem_603 (hC : algHomDef_173) (P : aux_sym_9762 k F) : P.aux_sym_61 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private theorem aux_eq_lem_15486 (hC : algHomDef_173) (hM : auxDef_6758) (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) :
    P.aux_sym_61 a⁻¹ = -P.aux_sym_61 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_lem_603 hC] at h
  omega

private theorem aux_lem_108 (hC : algHomDef_173) (hM : auxDef_6758) (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) :
    ∀ n : ℕ, P.aux_sym_61 (a ^ n) = n * P.aux_sym_61 a
  | 0 => by simp [aux_lem_603 hC]
  | n + 1 => by
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, aux_lem_108 hC hM P ha n]
    push_cast
    ring

private theorem aux_eq_lem_11419 (hC : algHomDef_173) (hM : auxDef_6758) (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0)
    (n : ℤ) : P.aux_sym_61 (a ^ n) = n * P.aux_sym_61 a := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, aux_lem_108 hC hM P ha]
  | negSucc n =>
    rw [zpow_negSucc, aux_eq_lem_15486 hC hM P (pow_ne_zero _ ha), aux_lem_108 hC hM P ha, Int.negSucc_eq]
    push_cast
    ring

private theorem aux_ne_zero_lem_352 (hH : laurentAlgHomDef_11) (h_step_38058 : derivationAlgHomFinsetDef) (Φ : Frame k F)
    (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) : Φ.D z ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  have h_step_36023 : ∀ (i : ℤ) (f : F), P.aux_decl_4 z i f = (φ f).coeff i := fun i f => by
    rw [hφ, coeff_eq_lem_23]
  have h1 := (h_step_38058 k F P z (Φ.D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 Φ.x 0
  simp only [Derivation.restrictScalars_apply, Φ.hD, h0, Derivation.zero_apply] at h1
  simp [h_step_36023] at h1

end DerivationLaurentNs6

open DerivationLaurentNs6 in
theorem aux_lem_7992 : auxDef_14222 := by
  intro hH _ h_step_38058 _ _ hM hP _ hC hR k F _ _ _ _ Φ P g hg
  unfold Frame.aux_sym_81
  have hz : P.aux_sym_61 P.aux_sym_350 = 1 := by
    have h := hP k F P
    unfold aux_sym_9762.aux_sym_350
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec h
  set z := P.aux_sym_350
  have h_step_18726 : z ≠ 0 := fun h => by
    rw [h, P.aux_sym_210] at hz
    exact absurd hz (by norm_num)
  have hDz : Φ.D z ≠ 0 := aux_ne_zero_lem_352 hH h_step_38058 Φ P hz
  obtain ⟨φ, hφ, h_step_47166⟩ := hH k F P z hz
  set m := P.aux_sym_61 g
  have h_step_9658 : z ^ m ≠ 0 := zpow_ne_zero m h_step_18726
  set u := g * (z ^ m)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hg (inv_ne_zero h_step_9658)
  have hgu : g = u * z ^ m := by rw [hu, mul_assoc, inv_mul_cancel₀ h_step_9658, mul_one]
  have aux_sym_1189 : P.aux_sym_61 u = 0 := by
    rw [hu, hM k F P _ _ hg (inv_ne_zero h_step_9658), aux_eq_lem_15486 hC hM P h_step_9658, aux_eq_lem_11419 hC hM P h_step_18726, hz]
    ring
  set Y := (Φ.D z)⁻¹ * Φ.D u / u with h_step_47949
  have hY : -1 < P.aux_sym_61 Y := by
    let D' : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
    have hD' : ∀ f, D' f = (Φ.D z)⁻¹ * Φ.D f := fun f => rfl
    have h_step_27280 : D' z ∈ P.R := by
      rw [hD', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have h_step_1129 : u ∈ P.R := (hR k F P u).2 (Or.inr (by rw [aux_sym_1189]))
    have hdu : D' u ∈ P.R :=
      (h_step_38058 k F P z D' 0 hz (fun c => by simp [hD'])).1.2 h_step_27280 u h_step_1129
    rw [hD'] at hdu
    by_cases h0 : (Φ.D z)⁻¹ * Φ.D u = 0
    · rw [h_step_47949, h0, zero_div, P.aux_sym_210]
      norm_num
    · rcases (hR k F P _).1 hdu with h | h
      · exact absurd h h0
      · rw [h_step_47949, div_eq_mul_inv, hM k F P _ _ h0 (inv_ne_zero hu0), aux_eq_lem_15486 hC hM P hu0, aux_sym_1189]
        omega
  have hX : Φ.D g / g / Φ.D z = Y + (m : F) * z⁻¹ := by
    rw [h_step_47949]
    conv_lhs => rw [hgu, Derivation.leibniz, Derivation.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul]
    rw [zpow_sub_one₀ h_step_18726]
    field_simp
    ring
  have h_step_36023 : ∀ (i : ℤ) (f : F), P.aux_decl_4 z i f = (φ f).coeff i := fun i f => by
    rw [hφ, coeff_eq_lem_23]
  have hinv : (HahnSeries.single (1 : ℤ) (1 : k))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single]
    simp
  rw [h_step_36023, hX, map_add, map_mul, map_inv₀, h_step_47166, hinv, map_intCast, HahnSeries.coeff_add,
    ← h_step_36023, aux_eq_zero_lem_1343 P z Y hY, zero_add,
    ← map_intCast (HahnSeries.C : k →+* HahnSeries ℤ k), HahnSeries.C_apply,
    HahnSeries.single_mul_single]
  simp

end aux_sym_5167.AuxNs6291
