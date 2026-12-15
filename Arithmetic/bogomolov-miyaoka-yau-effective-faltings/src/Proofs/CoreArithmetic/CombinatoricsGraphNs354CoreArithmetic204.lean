import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CombinatoricsGraphNs354

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

noncomputable def coreArithmeticDef_204 (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : ConvexMeasureNs256 d a) : Derivation Ω F F :=
  Derivation.mk'
    { toFun := fun f => X.D (a f) - a (X.D f)
      map_add' := fun f g => by simp only [map_add]; ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        simp only [Derivation.leibniz, smul_eq_mul, map_add, ha c, Derivation.map_algebraMap,
          mul_zero, add_zero]
        ring }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, map_add]
      ring

theorem core_arithmetic_eq_lem_15860 (hL : LinearRecurrenceNs64) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : ConvexMeasureNs256 d a) (f : F) : X.D (a f) = a (X.D f) + X.D (a X.x) * X.D f := by
  have h := hL.val_fld_2134 Ω F X.D (coreArithmeticDef_204 X ha) X.x X.hD
  have hf := congrArg (fun δ : Derivation Ω F F => δ f) h
  simp only [Derivation.smul_apply, smul_eq_mul] at hf
  change X.D (a f) - a (X.D f) = (X.D (a X.x) - a (X.D X.x)) * X.D f at hf
  rw [X.hD, Derivation.map_one_eq_zero, sub_zero] at hf
  linear_combination hf

theorem core_arithmetic_mem_lem_14 (hL : LinearRecurrenceNs64) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : ConvexMeasureNs256 d a) (matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ P : Place Ω F, P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18)) {q : F} (hq : q ∈ X.R 3 0) :
    a q + 3 * q * X.D (a X.x) ∈ X.R 3 0 := by
  have hM := hL.val_eq_lem_308
  unfold Frame.R at hq ⊢
  rw [hL.val_fld_2362] at hq ⊢
  intro P
  have h_ideal_hyp_104 := hq P
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul] at h_ideal_hyp_104 ⊢
  have hz : P.nat_deg_exists_lem P.polynomial_rings_exists_lem_18 = 1 := P.matrix_linear_exists_lem_1188 hL.val_fld_3306
  obtain ⟨hw, hK⟩ := X.matrix_linear_ne_zero_lem_864 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 hL.val_fld_2682 P hz
  have h_discr_eq_hyp_4 := core_arithmetic_eq_lem_15860 hL X ha P.polynomial_rings_exists_lem_18
  have h_eventually_hyp_194 : a P.polynomial_rings_exists_lem_18 ∈ P.R := (hL.val_fld_892 Ω F P _).mpr (matrix_linear_exists_of_mvpoly_poly_lem_80 P)
  rw [hK] at h_ideal_hyp_104 ⊢
  set z := P.polynomial_rings_exists_lem_18
  set w := X.D z
  have infPlaceFinPlaceDiscrDef : q / w ^ 3 ∈ P.R := by
    rw [hL.val_fld_892]
    rcases h_ideal_hyp_104 with h0 | h0
    · left; rw [h0, zero_div]
    · by_cases polynomial_rings_eq_lem_1442 : q = 0
      · left; rw [polynomial_rings_eq_lem_1442, zero_div]
      · right
        rw [P.sum_prod_ne_zero_lem_10 hM polynomial_rings_eq_lem_1442 (pow_ne_zero 3 hw), P.artin_galois_eq_lem_18 hM hw]
        push_cast
        linarith
  set h := q / w ^ 3 with hh
  have h_le_hyp_5456 : q = w ^ 3 * h := by rw [hh]; field_simp
  have h_witt_le_hyp := ((hL.val_fld_568 Ω F P z a d hz ha).1).mpr h_eventually_hyp_194
  let e : Derivation ℤ F F := w⁻¹ • X.D.restrictScalars ℤ
  have he : ∀ f, e f = w⁻¹ * X.D f := fun f => rfl
  have he0 : ∀ c : Ω, e (algebraMap Ω F c) = algebraMap Ω F ((0 : Derivation ℤ Ω Ω) c) := by
    intro c
    rw [he, Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
  have h_eq_hyp_8440 := ((hL.val_fld_568 Ω F P z e 0 hz he0).1).mpr
    (by rw [he, inv_mul_cancel₀ hw]; exact P.R.one_mem)
  have h_step_hyp_47926 : a h + 3 * h * e (a z) ∈ P.R := by
    refine add_mem (h_witt_le_hyp h infPlaceFinPlaceDiscrDef) (mul_mem (mul_mem ?_ infPlaceFinPlaceDiscrDef) (h_eq_hyp_8440 _ h_eventually_hyp_194))
    rw [show (3 : F) = 1 + 1 + 1 by norm_num]
    exact add_mem (add_mem P.R.one_mem P.R.one_mem) P.R.one_mem
  have heq : a q + 3 * q * X.D (a X.x) = w ^ 3 * (a h + 3 * h * e (a z)) := by
    rw [he, h_discr_eq_hyp_4, h_le_hyp_5456, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [heq, show -(3 * -P.nat_deg_exists_lem w) = 3 * P.nat_deg_exists_lem w + 0 by ring]
  refine P.matrix_linear_le_lem_176 hM ?_ ((hL.val_fld_892 Ω F P _).mp h_step_hyp_47926)
  right
  rw [P.artin_galois_eq_lem_18 hM hw]
  push_cast
  rfl

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CombinatoricsGraphNs354
