module
public import Proofs.ArtinGalois.CurveReductionDegreesArtinGaloisLe
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart3
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart10
import all Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart3

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ} {Ω : Type} {ψ φ : Type}

theorem ArtinGaloisNs388.CoreArithmeticNs3446.artin_galois_prop_lem_2664 (hG : CoreArithmeticNs3170 G) (hs : s.MatrixLinearNs220) (hb : s.CoreArithmeticNs3446 b) (hd : d ≤ b)
    {V : ArtinGaloisNs388 hT s d Ω} (hV : V.CoreArithmeticNs3446 b) (c : CoreArithmeticNs2900 s ψ φ) (hp : c.power = s.artinGaloisDef_754) {δ : ℝ}
    (hδ : 0 < δ) (prop_fld_1140 : δ ≤ 1) (F : ∀ o, (V.C o).ArtinGaloisNs3190 c (V.lam o) (δ * V.J o)) :
    ∃ t : CoreArithmeticNs2456 s ψ φ V.PolynomialRingsNs28, ∀ o, (t.schemesCurvesDef_528 (V.value_2 o)).ArtinGaloisNs2492 c ∧
      (V.C o).WittSubspaceNs c (V.f o) (F o).U (F o).q (t.schemesCurvesDef_528 (V.value_2 o)) ∧
      (t.schemesCurvesDef_528 (V.value_2 o)).base.CoreArithmeticNs3446 (coreArithmeticDef_2662 _) (jump^[6] G b) ∧
      (∀ p, ((t.schemesCurvesDef_528 (V.value_2 o)).pair p).CoreArithmeticNs3446 (coreArithmeticDef_2662 _) (jump^[6] G b)) ∧
      ∀ p, ∀ z ∈ (t.schemesCurvesDef_528 (V.value_2 o)).core_arithmetic_le_lem_12 c (.inl p),
        (coreArithmeticDef_1356 (V.X o).F (V.J o)).size z ≤ jump^[6] G b := by
  classical
  have hB1 : ∀ o, 0 ≤ V.J o := fun o => zero_le_one.trans (V.matrix_linear_le_lem_14 o)
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (hB1 o)
  have hmax : ∀ o, δ * V.J o ≤ δ * max 1 (V.J o) := fun o =>
    mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  let SchemesCurvesNs752 : V.PolynomialRingsNs28 := ⟨fun o => ((F o).U : (V.X o).F),
    PolynomialRingsNs822.polynomial_rings_mem_of_log_lem (fun o => (F o).U) δ fun o => ((F o).log_le_lem_702 (hB o)).trans (hmax o)⟩
  let h_step_hyp_19558 : V.PolynomialRingsNs28 := ⟨fun o => ((F o).U : (V.X o).F)⁻¹, PolynomialRingsNs822.convex_measure_mem_lem_6 SchemesCurvesNs752.2⟩
  let submoduleMatrixMatrixDef_2 : V.PolynomialRingsNs28 := ⟨fun o => ((F o).q : (V.X o).F),
    PolynomialRingsNs822.polynomial_rings_mem_of_log_lem (fun o => (F o).q) δ fun o => (F o).log_eventually_lem_2.trans (hmax o)⟩
  let h_step_hyp_58568 : V.PolynomialRingsNs28 := ⟨fun o => ((F o).q : (V.X o).F)⁻¹, PolynomialRingsNs822.convex_measure_mem_lem_6 submoduleMatrixMatrixDef_2.2⟩
  have hU : SchemesCurvesNs752 * h_step_hyp_19558 = 1 := PolynomialRingsNs822.coeff_mem_lem_72.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).core_arithmetic_le_lem_5134; omega))
  have hq : submoduleMatrixMatrixDef_2 * h_step_hyp_58568 = 1 := PolynomialRingsNs822.coeff_mem_lem_72.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).prime_zmod_le_lem_6; omega))
  obtain ⟨e, h_subset_hyp_30, h_step_hyp_55126, hbq, h_le_hyp_1702, he, core_arithmetic_eq_lem_4516⟩ := V.artin_galois_eq_lem_9306 hG hs hb hU hq
  obtain ⟨cls, mvpoly_poly_supp_mem_lem_114, h_eq_hyp_6184, hcan⟩ := V.witt_subspace_eq_lem_1678 he fun f => c.tensorLiouvilleDef_6 submoduleMatrixMatrixDef_2 h_step_hyp_58568 f
  have h1 : 1 ≤ b := by have := s.σ.two_le; have := hb.model.genus; omega
  have hUs : ∀ o, (coreArithmeticDef_1356 (V.X o).F (V.J o)).size (V.value_2 o e.U) ≤ b := fun o => by
    rw [h_subset_hyp_30]
    exact ((F o).matrix_linear_le_lem_2 (hB o) (mul_le_of_le_one_left (hB1 o) prop_fld_1140)).1.trans h1
  choose P hP using fun p => hV.matrix_linear_nonempty_lem_18 hG hb hd he hUs (c.first p) (c.second p) fun o => (F o).used p
  let matrix_linear_le_lem_2338 : φ → V.PolynomialRingsNs28 := fun f => if c.ε f = 0 then SchemesCurvesNs752 else h_step_hyp_19558
  let h_step_hyp_46544 : φ → V.PolynomialRingsNs28 := fun f => if c.ε f = 0 then h_step_hyp_19558 else SchemesCurvesNs752
  let ar : Fin s.β.r → V.PolynomialRingsNs28 := fun i => ⟨fun o => (V.C o).a i, V.core_arithmetic_mem_lem_138 i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.PolynomialRingsNs28 := fun f i j =>
    (ar j - ar i) * matrix_linear_le_lem_2338 f ^ c.raise f i j * h_step_hyp_46544 f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.PolynomialRingsNs28 := fun f i j =>
    matrix_linear_le_lem_2338 f * ⟨fun o => ((pt f i j).1 o)⁻¹, PolynomialRingsNs822.convex_measure_mem_lem_6 (pt f i j).2⟩
  set t : CoreArithmeticNs2456 s ψ φ V.PolynomialRingsNs28 := ⟨e, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.value_2 o with core_arithmetic_eq_lem_15176
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ f, (t.schemesCurvesDef_528 v).small c f = v (matrix_linear_le_lem_2338 f) := fun f => by
    rw [CoreArithmeticNs2456.core_arithmetic_lt_lem_538]
    show v (if c.ε f = 0 then e.U else e.prop_fld_1488) = v (if c.ε f = 0 then SchemesCurvesNs752 else h_step_hyp_19558)
    rw [h_subset_hyp_30, h_step_hyp_55126]
  have hinv : ∀ f, v (matrix_linear_le_lem_2338 f) * v (h_step_hyp_46544 f) = 1 := fun f => by
    show v (if c.ε f = 0 then SchemesCurvesNs752 else h_step_hyp_19558) * v (if c.ε f = 0 then h_step_hyp_19558 else SchemesCurvesNs752) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have h_step_hyp_60068 : ∀ f, v (h_step_hyp_46544 f) = (v (matrix_linear_le_lem_2338 f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (e.value_2 i) = (V.C o).a i := fun i => congrFun (he o).value i
  have matrix_linear_exists_lem_288 : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (matrix_linear_le_lem_2338 f) ^ c.raise f i j * v (h_step_hyp_46544 f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * matrix_linear_le_lem_2338 f ^ c.raise f i j * h_step_hyp_46544 f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (matrix_linear_le_lem_2338 f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (matrix_linear_le_lem_2338 f * _) = _
    rw [map_mul]
    rfl
  have h_log_le_hyp_854 : ∀ l, FinitePlace.mk l (v e.U) ≤ 1 := fun l => by
    rw [h_subset_hyp_30, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(he o).artin_galois_prop_lem_1308, h_eq_hyp_6184 o c.toCoreArithmeticStruct222, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨he o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (core_arithmetic_eq_lem_4516 o).mono (hG.core_arithmetic_le_lem_5392 le_rfl (by norm_num)),
    fun p => (hP p o).2.2.1, fun p z hz => ?_⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.coreArithmeticDef_946)) = v e.q ^ _
    rw [mvpoly_poly_supp_mem_lem_114, hbq]
    simp [CoreArithmeticNs2900.tensorLiouvilleDef_6]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v e.abs_eq_lem_636 ^ _
    have coeff_ne_zero_of_val_lem : i ≠ c.coreArithmeticDef_946 := by
      rintro rfl
      simp [CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem] at hi
    rw [mvpoly_poly_supp_mem_lem_114, h_le_hyp_1702]
    simp [CoreArithmeticNs2900.tensorLiouvilleDef_6, coeff_ne_zero_of_val_lem]
  · intro f i j hij
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    show (v (e.value_2 j) - v (e.value_2 i)) * _ = _ * v (pt f i j)
    rw [hva, hva, matrix_linear_exists_lem_288]
    calc _ = ((V.C o).a j - (V.C o).a i) * v (matrix_linear_le_lem_2338 f) ^ c.raise f i j * (v (matrix_linear_le_lem_2338 f) * v (h_step_hyp_46544 f)) ^ c.lower f i j := by
          rw [hinv, one_pow, mul_one]
      _ = _ := by ring
  · intro f i j hij
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    show v (pt f i j) * v (cp f i j) = _
    have hu : v (matrix_linear_le_lem_2338 f) ≠ 0 := left_ne_zero_of_mul_eq_one (hinv f)
    have hu' : v (h_step_hyp_46544 f) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv f)
    have coeff_ne_zero_of_val_lem : v (pt f i j) ≠ 0 := by
      rw [matrix_linear_exists_lem_288]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ((V.C o).injective.ne hij.symm)) (pow_ne_zero _ hu))
        (pow_ne_zero _ hu')
    rw [hcp, mul_left_comm, mul_inv_cancel₀ coeff_ne_zero_of_val_lem, mul_one]
  · show v e.U = _
    rw [h_subset_hyp_30]
    rfl
  · show v e.prop_fld_1488 = _
    rw [h_step_hyp_55126]
    rfl
  · show v e.q = _
    rw [hbq]
    rfl
  · show v e.abs_eq_lem_636 = _
    rw [h_le_hyp_1702]
    rfl
  · intro f η
    have h := hcan o f η
    simp only [c.artin_galois_eq_lem_7684] at h
    exact h
  · intro f i j
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    show v (pt f i j) = _
    rw [matrix_linear_exists_lem_288, wittSubspaceDef_912, div_eq_mul_inv, h_step_hyp_60068, inv_pow]
  · intro f i j
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    show v (cp f i j) = v (matrix_linear_le_lem_2338 f) / v (pt f i j)
    rw [hcp, div_eq_mul_inv]
  · intro p l hl matrix_linear_eq_lem_8968 z hz
    have hz' : z ∈ ((P p).schemesCurvesDef_528 v).core_arithmetic_le_lem_12 (e.schemesCurvesDef_528 v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.1 l hl matrix_linear_eq_lem_8968 (h_log_le_hyp_854 l) z hz'
  · have hz' : z ∈ ((P p).schemesCurvesDef_528 v).core_arithmetic_le_lem_12 (e.schemesCurvesDef_528 v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.2.2 z hz'

end Arithmetic2.CurveReduction
