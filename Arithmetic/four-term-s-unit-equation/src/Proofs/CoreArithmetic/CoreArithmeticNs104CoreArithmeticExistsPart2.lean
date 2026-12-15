import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticExistsPart2

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs104
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "A" => coreArithmeticDef_1030 K t
local notation "T" => coeff_abs_eq_zero_lem K t

theorem core_arithmetic_exists_lem_826 (C : CoreArithmeticNs104 K t) {ev coreArithmeticDef_1900 IsCoreArithmeticLePred110 h_le_hyp_7074 : A} (IsNormLePred22 : ArtinGaloisNs2926 ev) (val_lt_lem_128 : ArtinGaloisNs2926 coreArithmeticDef_1900) (coreArithmeticDef_926 : ArtinGaloisNs2926 IsCoreArithmeticLePred110) (h_computable_hyp_40 : ArtinGaloisNs2926 h_le_hyp_7074) {m : ℝ}
    (v0 : ev ≠ 0) (hj : polynomial_rings_eq_lem_2 coreArithmeticDef_1900 ≤ polynomial_rings_eq_lem_2 ev) (hm : 0 ≤ m)
    (hA : polynomial_rings_eq_lem_2 ((C.z - 1) ^ 2 + coreArithmeticDef_1900 * (C.z - 1) - (ev * (1 + T)) ^ 2) < polynomial_rings_eq_lem_2 ev ^ 2)
    (hB : polynomial_rings_eq_lem_2 ((C.x - T) ^ 2 + coreArithmeticDef_1900 * (C.x - T) * T - (ev * (1 + T)) ^ 2) < polynomial_rings_eq_lem_2 ev ^ 2)
    (h12 : polynomial_rings_eq_lem_2 (T * C.x' - C.x * C.t' - IsCoreArithmeticLePred110 * C.x * T) ≤ m)
    (complex_analytic_lt_lem_12 : polynomial_rings_eq_lem_2 (C.z' - h_le_hyp_7074 * C.z) ≤ m) :
    ∃ γ, ArtinGaloisNs2926 γ ∧ polynomial_rings_eq_lem_2 (C.p - (γ + IsCoreArithmeticLePred110 - h_le_hyp_7074) * C.x * C.z) ≤ m / polynomial_rings_eq_lem_2 ev := by
  have vp : 0 < polynomial_rings_eq_lem_2 ev := schemes_curves_ne_zero_lem_188 v0
  have hT : ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v T ≠ 0 := fun R v e => R.core_arithmetic_mem_lem_348 v (by rw [e]; exact (R.G v).C.zero_mem)
  have core_arithmetic_exists_lem_718 : polynomial_rings_eq_lem_2 ((ev * (1 + T)) ^ 2) ≤ polynomial_rings_eq_lem_2 ev ^ 2 := by
    rw [abs_le_lem_1528]; exact pow_le_pow_left₀ (sum_exists_lem_68 _) (schemes_curves_le_lem_272 _ _) 2
  have convexMeasureDef_464 := C.convexMeasureDef_464
  have submoduleZmodDef_2 := C.submoduleZmodDef_2
  have subsetLogPrice : SchemesCurvesNs400 1 (C.z - 1) := by gg
  have gs' : SchemesCurvesNs400 1 (C.x - T) := by gg
  obtain ⟨S, coreArithmeticDef_1410, -, matrix_linear_mem_lem_962⟩ := IsNormLePred22.discr_finrank_dvd_lem (core_arithmetic_le_lem_2610 hj core_arithmetic_exists_lem_718 hA (sum_exists_lem_68 _))
  obtain ⟨S', h_step_hyp_33734, -, h_step_hyp_32072⟩ := IsNormLePred22.discr_finrank_dvd_lem (core_arithmetic_le_lem_2610 (f := C.x - T) (c := coreArithmeticDef_1900 * T) (w := (ev * (1 + T)) ^ 2)
    ((schemes_curves_le_lem_272 _ _).trans hj) core_arithmetic_exists_lem_718 ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt hB) (sum_exists_lem_68 _))
  obtain ⟨J, h_step_hyp_43616, linearRecurrenceDef_38, -⟩ := IsNormLePred22.discr_finrank_dvd_lem hj
  have linearRecurrenceDef_38 := linearRecurrenceDef_38 val_lt_lem_128
  have h_eq_hyp_1478 := matrix_linear_mem_lem_962 1 subsetLogPrice
  have h_eq_hyp_1410 := h_step_hyp_32072 1 gs'
  have c1 : polynomial_rings_eq_lem_2 (S ^ 2 + J * S - (1 + T) ^ 2) < 1 := (IsNormLePred22.pow 2).schemes_curves_lt_lem_130 (by
    rw [abs_le_lem_1528]; refine (congrArg polynomial_rings_eq_lem_2 ?_).trans_lt hA; rw [coreArithmeticDef_1410, h_step_hyp_43616]; ring)
  have c2 : polynomial_rings_eq_lem_2 (S' ^ 2 + J * S' * T - (1 + T) ^ 2) < 1 := (IsNormLePred22.pow 2).schemes_curves_lt_lem_130 (by
    rw [abs_le_lem_1528]; refine (congrArg polynomial_rings_eq_lem_2 ?_).trans_lt hB; rw [h_step_hyp_33734, h_step_hyp_43616]; ring)
  have gt' := C.gt'
  obtain ⟨γ, h_step_hyp_18350, -, h_step_hyp_51478⟩ := C.core_arithmetic_exists_lem_150 (k := 2) (f := T) (g := C.t') (SchemesCurvesNs400.mono SchemesCurvesNs400.coeff_abs_eq_zero_lem (by norm_num)) hT gt'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.t' - γ * T := ⟨_, rfl⟩
  have matrixDetDef_12 : SchemesCurvesNs400 2 Q := by rw [hQ]; gg
  have h_step_hyp_49034 : T * (C.x' - (γ + IsCoreArithmeticLePred110) * C.x - Q) = (C.x - T) * Q + (T * C.x' - C.x * C.t' - IsCoreArithmeticLePred110 * C.x * T) := by
    linear_combination (-C.x) * hQ
  have h_step_hyp_43428 : (C.z * C.t' - T * C.z') - (γ - h_le_hyp_7074) * T * C.z - Q = (C.z - 1) * Q - T * (C.z' - h_le_hyp_7074 * C.z) := by
    linear_combination (-C.z) * hQ
  have hN : polynomial_rings_eq_lem_2 Q * polynomial_rings_eq_lem_2 ev ≤ m := by
    by_contra hN
    push_neg at hN
    obtain ⟨c0, h_ne_zero_hyp_628, h_step_hyp_3720⟩ := schemes_curves_eq_lem_1730 Q
    have CoreArithmeticNs3418 : 0 < polynomial_rings_eq_lem_2 Q := by nlinarith [sum_exists_lem_68 Q]
    have h_le_hyp_2986 : c0 ≠ 0 := artin_galois_ne_zero_lem_640 (by rw [h_step_hyp_3720]; exact CoreArithmeticNs3418)
    obtain ⟨q, polynomial_rings_eq_lem_1442, -, submoduleDef_162⟩ := h_ne_zero_hyp_628.discr_finrank_dvd_lem h_step_hyp_3720.ge
    have h_eq_hyp_3252 := submoduleDef_162 2 matrixDetDef_12
    have euclid_norm_eq_lem_8 : polynomial_rings_eq_lem_2 q = 1 := by
      have h := h_ne_zero_hyp_628.abs_le_lem_2278 q
      rw [← polynomial_rings_eq_lem_1442, h_step_hyp_3720] at h
      exact mul_left_cancel₀ CoreArithmeticNs3418.ne' (h.symm.trans (mul_one _).symm)
    have val_fld_2010 : ArtinGaloisNs2926 (c0 * ev) := h_ne_zero_hyp_628.mul IsNormLePred22
    have h_step_hyp_9280 : polynomial_rings_eq_lem_2 (c0 * ev) = polynomial_rings_eq_lem_2 Q * polynomial_rings_eq_lem_2 ev := by rw [h_ne_zero_hyp_628.abs_le_lem_2278, h_step_hyp_3720]
    have h_le_hyp_4308 : m < polynomial_rings_eq_lem_2 (c0 * ev) := by rw [h_step_hyp_9280]; exact hN
    have val_fld_3040 := C.val_fld_3040
    have h_step_hyp_31630 : SchemesCurvesNs400 2 ((C.z * C.t' - T * C.z') - (γ - h_le_hyp_7074) * T * C.z - Q) := by gg
    have h_step_hyp_51658 : polynomial_rings_eq_lem_2 ((C.z * C.t' - T * C.z') - (γ - h_le_hyp_7074) * T * C.z - Q) ≤ polynomial_rings_eq_lem_2 (c0 * ev) := by
      rw [h_step_hyp_43428, coreArithmeticDef_1410, polynomial_rings_eq_lem_1442]
      exact schemes_curves_le_lem_358 ((congrArg polynomial_rings_eq_lem_2 (by ring : ev * S * (c0 * q) = (c0 * ev) * (S * q))).trans_le (schemes_curves_le_lem_272 _ _))
        ((schemes_curves_le_lem_254 _ _).trans (complex_analytic_lt_lem_12.trans h_le_hyp_4308.le))
    obtain ⟨e', ee', -, ge'⟩ := val_fld_2010.discr_finrank_dvd_lem h_step_hyp_51658
    have h_eq_hyp_4242 := ge' 2 h_step_hyp_31630
    have r1 : polynomial_rings_eq_lem_2 (e' - S * q) < 1 := val_fld_2010.schemes_curves_lt_lem_130 ((congrArg polynomial_rings_eq_lem_2 (show (c0 * ev) * (e' - S * q) =
        -(T * (C.z' - h_le_hyp_7074 * C.z)) by linear_combination h_step_hyp_43428 - ee' + Q * coreArithmeticDef_1410 + ev * S * polynomial_rings_eq_lem_1442)).trans_lt
      (by rw [schemes_curves_eq_lem_2264]; exact ((schemes_curves_le_lem_254 _ _).trans complex_analytic_lt_lem_12).trans_lt h_le_hyp_4308))
    have val_fld_28 := C.val_fld_28
    have mvpolyPolyDef_420 : SchemesCurvesNs400 2 (C.x' - (γ + IsCoreArithmeticLePred110) * C.x - Q) := by gg
    have card_ne_zero_lem_14 : polynomial_rings_eq_lem_2 (C.x' - (γ + IsCoreArithmeticLePred110) * C.x - Q) ≤ polynomial_rings_eq_lem_2 (c0 * ev) := by
      rw [← C.core_arithmetic_prop_of_tendsto_lem_2 hT, h_step_hyp_49034, h_step_hyp_33734, polynomial_rings_eq_lem_1442]
      exact polynomial_rings_eq_lem_2428 ((congrArg polynomial_rings_eq_lem_2 (by ring : ev * S' * (c0 * q) = (c0 * ev) * (S' * q))).trans_le (schemes_curves_le_lem_272 _ _))
        (h12.trans h_le_hyp_4308.le)
    obtain ⟨e, complexAnalyticDef_42, -, ge⟩ := val_fld_2010.discr_finrank_dvd_lem card_ne_zero_lem_14
    have h_eq_hyp_6478 := ge 2 mvpolyPolyDef_420
    have r2 : polynomial_rings_eq_lem_2 (T * e - S' * q) < 1 := val_fld_2010.schemes_curves_lt_lem_130 ((congrArg polynomial_rings_eq_lem_2 (show (c0 * ev) * (T * e - S' * q) =
        T * C.x' - C.x * C.t' - IsCoreArithmeticLePred110 * C.x * T by linear_combination (-T) * complexAnalyticDef_42 + h_step_hyp_49034 + Q * h_step_hyp_33734 + ev * S' * polynomial_rings_eq_lem_1442)).trans_lt
      (h12.trans_lt h_le_hyp_4308))
    obtain ⟨w, hw⟩ : ∃ w, w = e * (S' + J * T) + e' * (S + J) := ⟨_, rfl⟩
    have convexMeasureDef_860 : SchemesCurvesNs400 3 w := by rw [hw]; gg
    obtain ⟨R, ⟨o, core_arithmetic_prop_lem_698, hq, h_le_hyp_7358, he, matrix_linear_eq_zero_lem_1192, hS, hS'⟩⟩ := C.red [(2, q), (3, w), (2, e), (2, e'), (1, S), (1, S')]
      ⟨h_eq_hyp_3252, convexMeasureDef_860, h_eq_hyp_6478, h_eq_hyp_4242, h_eq_hyp_1478, h_eq_hyp_1410⟩
    have hq : R.CoreArithmeticNs3170 2 fun x => R.ρ x q := hq
    have h_le_hyp_7358 : R.CoreArithmeticNs3170 3 fun x => R.ρ x w := h_le_hyp_7358
    have he : R.CoreArithmeticNs3170 2 fun x => R.ρ x e := he
    have matrix_linear_eq_zero_lem_1192 : R.CoreArithmeticNs3170 2 fun x => R.ρ x e' := matrix_linear_eq_zero_lem_1192
    have hS : R.CoreArithmeticNs3170 1 fun x => R.ρ x S := hS
    have hS' : R.CoreArithmeticNs3170 1 fun x => R.ρ x S' := hS'
    have key : ∀ x, ∃ c ∈ (R.G x).C, R.ρ x q = c * R.T x ∧ R.ρ x e = c * R.ρ x S' := fun x => by
      have a1 := R.z r1 x
      have a2 := R.z r2 x
      have a3 := R.z c1 x
      have polynomial_rings_le_lem_1128 := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 a3 polynomial_rings_le_lem_1128
      exact PolynomialRingsNs712.core_arithmetic_exists_lem_348 (R.core_arithmetic_mem_lem_348 x) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 linearRecurrenceDef_38 x) (hS.1 x) (hS'.1 x) (hq.1 x) (he.1 x) (matrix_linear_eq_zero_lem_1192.1 x)
        (sub_eq_zero.1 a1) (sub_eq_zero.1 a2) (sub_eq_zero.1 a3) (sub_eq_zero.1 polynomial_rings_le_lem_1128)
    choose κ h_step_hyp_8326 hκ using key
    have hwx : ∀ x, R.ρ x w = κ x * (1 + R.T x) ^ 3 := fun x => by
      have a1 := R.z r1 x
      have a3 := R.z c1 x
      have polynomial_rings_le_lem_1128 := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a3 polynomial_rings_le_lem_1128
      rw [hw]
      simp only [map_add, map_mul]
      linear_combination (R.ρ x S' + R.ρ x J * R.T x) * (hκ x).2 + (R.ρ x S + R.ρ x J) * a1 +
        R.ρ x S * (R.ρ x S + R.ρ x J) * (hκ x).1 + κ x * polynomial_rings_le_lem_1128 + κ x * R.T x * a3
    obtain ⟨g, cg, hg⟩ := PolynomialRingsNs6.core_arithmetic_exists_lem_120 (j := 2) (k := 3) (y := fun x => R.T x) o core_arithmetic_prop_lem_698 h_step_hyp_8326 0 0
      (PolynomialRingsNs6.CoreArithmeticNs3170.up o core_arithmetic_prop_lem_698 (by norm_num))
      (fun x d h => by
        refine le_antisymm ?_ ?_
        · have := ((R.G x).v d).map_sub (1 + R.T x) 1
          rw [add_sub_cancel_left, map_one] at this
          exact this.trans (max_le h.le le_rfl)
        · have := ((R.G x).v d).map_sub (1 + R.T x) (R.T x)
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 h))
      (hq.congr fun x => by rw [(hκ x).1]; ring)
      (h_le_hyp_7358.congr fun x => by rw [hwx x]; ring)
    have matrix_linear_mem_lem_1776 : polynomial_rings_eq_lem_2 (q - g * T) < 1 := (R.ker _).2 fun x => by
      rw [map_sub, map_mul, (hκ x).1, ← hg x]; exact sub_self _
    exact (h_step_hyp_51478 c0 q g h_ne_zero_hyp_628 h_le_hyp_2986 (by rw [← hQ, polynomial_rings_eq_lem_1442]) cg matrix_linear_mem_lem_1776).ne euclid_norm_eq_lem_8
  have mm : m ≤ m / polynomial_rings_eq_lem_2 ev := by rw [le_div_iff₀ vp]; nlinarith [schemes_curves_le_lem_120 ev]
  have hQb : polynomial_rings_eq_lem_2 Q ≤ m / polynomial_rings_eq_lem_2 ev := by rw [le_div_iff₀ vp]; exact hN
  have h_mem_hyp_680 : polynomial_rings_eq_lem_2 (C.x' - (γ + IsCoreArithmeticLePred110) * C.x - Q) ≤ m / polynomial_rings_eq_lem_2 ev := by
    rw [← C.core_arithmetic_prop_of_tendsto_lem_2 hT, h_step_hyp_49034, h_step_hyp_33734]
    refine polynomial_rings_eq_lem_2428 ?_ (h12.trans mm)
    calc polynomial_rings_eq_lem_2 (ev * S' * Q) ≤ polynomial_rings_eq_lem_2 ev * polynomial_rings_eq_lem_2 Q := (abs_le_lem_2278 _ _).trans (mul_le_mul_of_nonneg_right (schemes_curves_le_lem_272 _ _) (sum_exists_lem_68 _))
      _ ≤ m := by rw [mul_comm]; exact hN
      _ ≤ m / polynomial_rings_eq_lem_2 ev := mm
  refine ⟨γ, h_step_hyp_18350, ?_⟩
  have val_fld_2604 : C.p - (γ + IsCoreArithmeticLePred110 - h_le_hyp_7074) * C.x * C.z =
      C.z * (Q + (C.x' - (γ + IsCoreArithmeticLePred110) * C.x - Q)) - C.x * (C.z' - h_le_hyp_7074 * C.z) := by
    rw [C.hp]; ring
  rw [val_fld_2604]
  exact schemes_curves_le_lem_358 ((schemes_curves_le_lem_254 _ _).trans (polynomial_rings_eq_lem_2428 hQb h_mem_hyp_680)) ((schemes_curves_le_lem_254 _ _).trans (complex_analytic_lt_lem_12.trans mm))

end Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs104
