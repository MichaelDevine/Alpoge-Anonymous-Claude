module
public import Proofs.WittSubspace.CurveReductionWittSubspace912
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEq
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNonempty
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart12

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω ψ φ : Type}

theorem CoreArithmeticNs2900.artin_galois_eq_lem_7684 (c : CoreArithmeticNs2900 s ψ φ) {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (q abs_eq_lem_636 : R) (f : φ) (j : CoreArithmeticStruct444 s.σ.g) : g (c.tensorLiouvilleDef_6 q abs_eq_lem_636 f j) = c.tensorLiouvilleDef_6 (g q) (g abs_eq_lem_636) f j := by
  rcases j with i | (_ | _)
  · simp only [CoreArithmeticNs2900.tensorLiouvilleDef_6]
    split_ifs <;> simp
  · simp [CoreArithmeticNs2900.tensorLiouvilleDef_6]
  · simp [CoreArithmeticNs2900.tensorLiouvilleDef_6]

private theorem ArtinGaloisNs1470.ArtinGaloisNs3190.log_eventually_lem_2 {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
    {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {C : ArtinGaloisNs1470 la X e} {c : CoreArithmeticNs2900 s ψ φ}
    {lam : CoreArithmeticStruct508 s.σ.g → ℝ} {B : ℝ} (F : C.ArtinGaloisNs3190 c lam B) :
    Real.log (F.q : ℝ) ≤ B := by
  have hg : 1 ≤ 8 * (8 * s.σ.g - 8) := by have := s.σ.two_le; omega
  have hq : (2 : ℝ) ≤ F.q := by exact_mod_cast F.prime_zmod_le_lem_6
  have h0 : 0 ≤ Real.log (F.q : ℝ) := Real.log_nonneg (by linarith)
  have h1 := Real.log_le_log (by positivity) F.pow_le
  rw [Real.log_pow, Real.log_exp] at h1
  have h2 : (1 : ℝ) ≤ ((8 * (8 * s.σ.g - 8) : ℕ) : ℝ) := by exact_mod_cast hg
  nlinarith

private theorem ArtinGaloisNs1470.ArtinGaloisNs3190.log_le_lem_702 {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
    {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {C : ArtinGaloisNs1470 la X e} {c : CoreArithmeticNs2900 s ψ φ}
    {lam : CoreArithmeticStruct508 s.σ.g → ℝ} {B : ℝ} (F : C.ArtinGaloisNs3190 c lam B) (hB : 0 ≤ B) :
    Real.log (F.U : ℝ) ≤ B := by
  have hU : (2 : ℝ) ≤ F.U := by exact_mod_cast F.core_arithmetic_le_lem_5134
  have h0 : 0 ≤ Real.log (F.U : ℝ) := Real.log_nonneg (by linarith)
  have h1 := F.wittSubspaceDef_534
  have h2 : 0 ≤ B / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) := by positivity
  linarith [F.log_eventually_lem_2]

theorem ArtinGaloisNs388.artin_galois_prop_lem_2664 (hs : s.MatrixLinearNs220) (V : ArtinGaloisNs388 hT s d Ω) (c : CoreArithmeticNs2900 s ψ φ)
    (hp : c.power = s.artinGaloisDef_754) {δ : ℝ} (hδ : 0 < δ) (F : ∀ o, (V.C o).ArtinGaloisNs3190 c (V.lam o) (δ * V.J o)) :
    ∃ t : CoreArithmeticNs2456 s ψ φ V.PolynomialRingsNs28, ∀ o, (t.schemesCurvesDef_528 (V.value_2 o)).ArtinGaloisNs2492 c ∧
      (V.C o).WittSubspaceNs c (V.f o) (F o).U (F o).q (t.schemesCurvesDef_528 (V.value_2 o)) := by
  classical
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (zero_le_one.trans (V.matrix_linear_le_lem_14 o))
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
  obtain ⟨b, h_subset_hyp_30, h_step_hyp_55126, hbq, h_le_hyp_1702, hb⟩ := V.artin_galois_eq_lem_4118 hs hU hq
  obtain ⟨cls, mvpoly_poly_supp_mem_lem_114, h_eq_hyp_6184, hcan⟩ := V.witt_subspace_eq_lem_1678 hb fun f => c.tensorLiouvilleDef_6 submoduleMatrixMatrixDef_2 h_step_hyp_58568 f
  choose P hP using fun p => V.matrix_linear_nonempty_lem_18 hb (c.first p) (c.second p) fun o => (F o).used p
  let matrix_linear_le_lem_2338 : φ → V.PolynomialRingsNs28 := fun f => if c.ε f = 0 then SchemesCurvesNs752 else h_step_hyp_19558
  let h_step_hyp_46544 : φ → V.PolynomialRingsNs28 := fun f => if c.ε f = 0 then h_step_hyp_19558 else SchemesCurvesNs752
  let ar : Fin s.β.r → V.PolynomialRingsNs28 := fun i => ⟨fun o => (V.C o).a i, V.core_arithmetic_mem_lem_138 i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.PolynomialRingsNs28 := fun f i j =>
    (ar j - ar i) * matrix_linear_le_lem_2338 f ^ c.raise f i j * h_step_hyp_46544 f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.PolynomialRingsNs28 := fun f i j =>
    matrix_linear_le_lem_2338 f * ⟨fun o => ((pt f i j).1 o)⁻¹, PolynomialRingsNs822.convex_measure_mem_lem_6 (pt f i j).2⟩
  set t : CoreArithmeticNs2456 s ψ φ V.PolynomialRingsNs28 := ⟨b, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.value_2 o with core_arithmetic_eq_lem_15176
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ f, (t.schemesCurvesDef_528 v).small c f = v (matrix_linear_le_lem_2338 f) := fun f => by
    rw [CoreArithmeticNs2456.core_arithmetic_lt_lem_538]
    show v (if c.ε f = 0 then b.U else b.prop_fld_1488) = v (if c.ε f = 0 then SchemesCurvesNs752 else h_step_hyp_19558)
    rw [h_subset_hyp_30, h_step_hyp_55126]
  have hinv : ∀ f, v (matrix_linear_le_lem_2338 f) * v (h_step_hyp_46544 f) = 1 := fun f => by
    show v (if c.ε f = 0 then SchemesCurvesNs752 else h_step_hyp_19558) * v (if c.ε f = 0 then h_step_hyp_19558 else SchemesCurvesNs752) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have h_step_hyp_60068 : ∀ f, v (h_step_hyp_46544 f) = (v (matrix_linear_le_lem_2338 f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (b.value_2 i) = (V.C o).a i := fun i => congrFun (hb o).value i
  have matrix_linear_exists_lem_288 : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (matrix_linear_le_lem_2338 f) ^ c.raise f i j * v (h_step_hyp_46544 f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * matrix_linear_le_lem_2338 f ^ c.raise f i j * h_step_hyp_46544 f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (matrix_linear_le_lem_2338 f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (matrix_linear_le_lem_2338 f * _) = _
    rw [map_mul]
    rfl
  have h_log_le_hyp_854 : ∀ l, FinitePlace.mk l (v b.U) ≤ 1 := fun l => by
    rw [h_subset_hyp_30, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(hb o).artin_galois_prop_lem_1308, h_eq_hyp_6184 o c.toCoreArithmeticStruct222, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hb o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.coreArithmeticDef_946)) = v b.q ^ _
    rw [mvpoly_poly_supp_mem_lem_114, hbq]
    simp [CoreArithmeticNs2900.tensorLiouvilleDef_6]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v b.abs_eq_lem_636 ^ _
    have coeff_ne_zero_of_val_lem : i ≠ c.coreArithmeticDef_946 := by
      rintro rfl
      simp [CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem] at hi
    rw [mvpoly_poly_supp_mem_lem_114, h_le_hyp_1702]
    simp [CoreArithmeticNs2900.tensorLiouvilleDef_6, coeff_ne_zero_of_val_lem]
  · intro f i j hij
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    show (v (b.value_2 j) - v (b.value_2 i)) * _ = _ * v (pt f i j)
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
  · show v b.U = _
    rw [h_subset_hyp_30]
    rfl
  · show v b.prop_fld_1488 = _
    rw [h_step_hyp_55126]
    rfl
  · show v b.q = _
    rw [hbq]
    rfl
  · show v b.abs_eq_lem_636 = _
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
    have hz' : z ∈ ((P p).schemesCurvesDef_528 v).core_arithmetic_le_lem_12 (b.schemesCurvesDef_528 v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2 l hl matrix_linear_eq_lem_8968 (h_log_le_hyp_854 l) z hz'

end Arithmetic2.CurveReduction
