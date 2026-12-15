import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticNs2818

open Arithmetic2.CoreArithmeticNs3662

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

def coreArithmeticDef_2374 (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) : Derivation Ω F F where
  toFun f := τ (D (τ.symm f))
  map_add' a b := by simp
  map_smul' c f := by
    have hs : τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := by
      apply τ.injective; simp [hτ]
    simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply, Derivation.leibniz,
      Derivation.map_algebraMap]
    simp [hτ]
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

omit [MatrixLinearNs232 Ω F] in
theorem core_arithmetic_eq_lem_11412 (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) (f : F) :
    coreArithmeticDef_2374 D σ τ hτ f = τ (D (τ.symm f)) := rfl

theorem core_arithmetic_ne_zero_lem_452 (L : LinearRecurrenceNs64) (X : Frame Ω F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) :
    X.D (τ X.x) ≠ 0 ∧ ∀ q ∈ X.R 3 0, τ q * X.D (τ X.x) ^ 3 ∈ X.R 3 0 := by
  set d := X.D (τ X.x) with hd
  have hD' : coreArithmeticDef_2374 X.D σ τ hτ (τ X.x) = 1 := by simp [core_arithmetic_eq_lem_11412, X.hD]
  have matrix_linear_le_lem_796 := L.val_fld_2134 Ω F (coreArithmeticDef_2374 X.D σ τ hτ) X.D (τ X.x) hD'
  have hDf : ∀ f, X.D f = d * τ (X.D (τ.symm f)) := fun f => by
    conv_lhs => rw [matrix_linear_le_lem_796]
    rfl
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by
    intro h0
    have := hDf X.x
    rw [X.hD, h0, zero_mul] at this
    exact one_ne_zero this
  refine ⟨core_arithmetic_exists_lem_828, fun q hq => ?_⟩
  have hsymm : ∀ c, τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    apply τ.injective; simp [hτ]
  let φ : CoreArithmeticValuesNs2 Ω F F := ⟨τ.symm, σ.symm, hsymm⟩
  have hE : ∀ (P : Place Ω F), ((3 : ℤ) • X.K + 0 : SchemesCurvesNs8 Ω F) P = 3 * X.K P := fun P => by
    simp
  have hq' := (L.val_fld_2362 Ω F _ q).mp hq
  refine (L.val_fld_2362 Ω F _ _).mpr fun P' => ?_
  rw [hE]
  by_cases polynomial_rings_eq_lem_1442 : q = 0
  · rw [polynomial_rings_eq_lem_1442, map_zero, zero_mul]; exact Or.inl rfl
  set P := P'.convex_measure_le_lem_14 φ
  have h_step_hyp_30152 : ∀ g : F, P'.nat_deg_exists_lem (τ g) = P.nat_deg_exists_lem g := fun g => by
    have := (L.val_fld_4910 Ω F F φ P' (τ g)).1
    simpa [φ] using this.symm
  obtain ⟨z, hz⟩ := L.val_fld_3306 Ω F P
  have hz' : P'.nat_deg_exists_lem (τ z) = 1 := by rw [h_step_hyp_30152, hz]
  obtain ⟨hDz, hKP⟩ := X.matrix_linear_ne_zero_lem_864 L.val_fld_270 L.val_fld_2444 L.val_fld_2134 L.val_fld_2682 P hz
  obtain ⟨-, h_step_hyp_4576⟩ := X.matrix_linear_ne_zero_lem_864 L.val_fld_270 L.val_fld_2444 L.val_fld_2134 L.val_fld_2682 P' hz'
  have h_step_hyp_27910 : X.D (τ z) = d * τ (X.D z) := by rw [hDf]; simp
  have h_step_hyp_2674 : τ (X.D z) ≠ 0 := by simpa using hDz
  have h_ne_zero_hyp_1444 : τ q ≠ 0 := by simpa using polynomial_rings_eq_lem_1442
  have h1 : P'.nat_deg_exists_lem (X.D (τ z)) = P'.nat_deg_exists_lem d + P.nat_deg_exists_lem (X.D z) := by
    rw [h_step_hyp_27910, L.val_eq_lem_308 Ω F P' _ _ core_arithmetic_exists_lem_828 h_step_hyp_2674, h_step_hyp_30152]
  have h2 : P'.nat_deg_exists_lem (τ q * d ^ 3) = P.nat_deg_exists_lem q + 3 * P'.nat_deg_exists_lem d := by
    rw [L.val_eq_lem_308 Ω F P' _ _ h_ne_zero_hyp_1444 (pow_ne_zero 3 core_arithmetic_exists_lem_828), h_step_hyp_30152, P'.artin_galois_eq_lem_18 L.val_eq_lem_308 core_arithmetic_exists_lem_828]
    push_cast; ring
  have h3 := ((hq' P).resolve_left polynomial_rings_eq_lem_1442)
  rw [hE, hKP] at h3
  right
  rw [h_step_hyp_4576, h1, h2]
  linarith

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticNs2818
