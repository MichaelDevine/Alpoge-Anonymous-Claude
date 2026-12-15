import Proofs.PolynomialRings.ArtinGaloisNs78Det12
import Proofs.CombinatoricsGraph.BAbsIff140
import Proofs.MatrixLinear.BMvpolyPolyCoeff
import Proofs.MatrixLinear.ArtinGaloisNs2432MatrixEq776

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78.MatrixLinearNs1188
open Matrix Complex PureShimura MixedShimura MatrixLinearNs642.B OptimalSubvarieties.ArtinGaloisNs2432 OptimalSubvarieties.LT.CoreArithmeticNs2556
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 Lie artinGaloisDef_1040 artinGaloisDef_132 absDef_314)
open OptimalSubvarieties (absDef_574 matrixLinearDef_806 zmodDef_96 matrixMatrixDef_14 toC core_arithmetic_le_lem)
open CoreArithmeticNs1418 (E Le)
open PureShimuraBounds.B (combinatorics_graph_eq_lem_3564 artin_galois_eq_lem_5532 artin_galois_le_lem_3564 SchemesCurvesNs922)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ}

theorem mvpoly_poly_mem_lem_80 (h4 : OptimalSubvarieties.IsDetIffPred6) {T : ArtinGaloisNs1088 (g' + 0)} (h : T ∈ absDef_574 g' 0) : OptimalSubvarieties.matrixLinearDef_1292 T = matrixMatrixDef_14 (artinGaloisDef_132 T) := by
  have e : ∀ p : artinGaloisDef_1040 g', (OptimalSubvarieties.matrix_linear_eq_lem_9940 g' 0).symm p = .inl p := fun p => (OptimalSubvarieties.matrix_linear_eq_lem_9940 g' 0).symm_apply_eq.2 (by rcases p with p | p <;> rfl)
  rw [(h4 _ _ T h).2.2.1]
  ext p q
  change fromBlocks _ _ _ _ ((OptimalSubvarieties.matrix_linear_eq_lem_9940 g' 0).symm p) ((OptimalSubvarieties.matrix_linear_eq_lem_9940 g' 0).symm q) = _
  rw [e, e]
  rfl
theorem mvpoly_poly_card_le_lem_2 {ι : Type} {b : ℕ} {f : ι → ℚ} (h : ∀ i, PureShimuraBounds.AbelianHeightsNs252 b (f i)) :
    ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = b.factorial * f i ∧ |k i| ≤ (b.factorial * b : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)
theorem matrix_linear_le_lem_1934 (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) {b : ℕ} {q : ℚ} (h : PureShimuraBounds.PolynomialRingsNs410 b q) : PureShimuraBounds.AbelianHeightsNs252 b q := by
  obtain ⟨P, a, b', c, e⟩ := h
  obtain ⟨u, v⟩ := (norm_le_lem_130 b q ⟨P, a, b', c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  rw [Int.abs_eq_natAbs] at v
  exact ⟨Nat.cast_le.1 v, u⟩
variable {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲) (c : MatrixLinearNs642.CombinatoricsGraphNs30 B.D.L B.D.y₀ (g' + 0) m)
def mvpolyPolySuppDef_90 : Fin n ⊕ Fin m → AbelianHeightsNs14 ((g + g') + (r + 0)) ℚ :=
  Sum.elim (fun i => matrixLinearDef_806 (e.ρ (Pi.single i 1)) (∑ k, e.α k i • c.ρ k)) fun k => matrixLinearDef_806 0 (c.z k)
def absDef_232 (R : Type) [Field R] (x : IsPolynomialRingsEqPred490 n R) (w : IsPolynomialRingsEqPred490 m R) : AbelianHeightsNs14 ((g + g') + (r + 0)) R :=
  matrixLinearDef_806 (∑ i, x i • (e.ρ (Pi.single i 1)).map (Rat.cast : ℚ → R)) (contDef_18 R c (e.α.map (Rat.cast : ℚ → R) *ᵥ x) + submoduleZmodSubmoduleDef R c w)
theorem zmod_eq_lem_90 (R : Type) [Field R] [CharZero R] (v : Fin n ⊕ Fin m → R) :
    ∑ a, v a • (mvpolyPolySuppDef_90 e c a).map (Rat.cast : ℚ → R) = absDef_232 e c R (v ∘ .inl) (v ∘ .inr) := matrix_eq_lem_776 fun p q => by
  simp only [absDef_232, Matrix.sum_apply, Matrix.smul_apply, map_apply, Fintype.sum_sum_type, mvpolyPolySuppDef_90, Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_lem_15326]
  rcases p with p | p <;> rcases q with q | q <;>
    simp [complex_analytic_eq_lem_734, sum_eq_lem_630, Matrix.sum_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem submodule_iff_lem_116 (x : IsPolynomialRingsEqPred490 n ℚ) (w : IsPolynomialRingsEqPred490 m ℚ) : absDef_232 e c ℚ x w = matrixLinearDef_806 (e.ρ x) (contDef_18 ℚ c (e.α *ᵥ x) + submoduleZmodSubmoduleDef ℚ c w) := by
  refine congrArg (matrixLinearDef_806 · _) ?_
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul e.ρ _ _).symm
theorem submodule_iff_lem_62 {A} : A ∈ Submodule.span ℚ (Set.range (mvpolyPolySuppDef_90 e c)) ↔ ∃ x w, A = matrixLinearDef_806 (e.ρ x) (contDef_18 ℚ c (e.α *ᵥ x) + submoduleZmodSubmoduleDef ℚ c w) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans ((zmod_eq_lem_90 e c ℚ v).trans (submodule_iff_lem_116 e c _ _))⟩,
    fun ⟨x, w, h⟩ => ⟨Sum.elim x w, ((zmod_eq_lem_90 e c ℚ (Sum.elim x w)).trans (submodule_iff_lem_116 e c x w)).trans h.symm⟩⟩
def complexAnalyticDef_2 : Lie ((g + g') + (r + 0)) := { Submodule.span ℚ (Set.range (mvpolyPolySuppDef_90 e c)) with
  lie_mem' := fun {A A'} h h' => by
    obtain ⟨x, w, rfl⟩ := (submodule_iff_lem_62 e c).1 h
    obtain ⟨x', w', rfl⟩ := (submodule_iff_lem_62 e c).1 h'
    refine (submodule_iff_lem_62 e c).2 ⟨ad D.L ℚ x *ᵥ x', 0, ?_⟩
    rw [Ring.lie_def, core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854, matrix_abs_lt_lem_12, matrix_linear_eq_lem_2164, map_zero, add_zero (contDef_18 ℚ c _), (e.matrix_linear_le_of_matrix_lem_2 x).2.2, mulVec_mulVec, mulVec_mulVec,
      (e.matrix_linear_le_of_matrix_lem_2 x).2.1] }
theorem submodule_iff_lem_160 {A} : A ∈ core_arithmetic_le_lem (complexAnalyticDef_2 e c) ↔ ∃ x w, A = absDef_232 e c ℂ x w := by
  have : core_arithmetic_le_lem (complexAnalyticDef_2 e c) = Submodule.span ℂ (Set.range fun a => toC (mvpolyPolySuppDef_90 e c a)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨A, h, rfl⟩
      obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun a => v a, Matrix.ext fun p q => ?_⟩
      simp only [toC, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, Submodule.subset_span (s := Set.range (mvpolyPolySuppDef_90 e c)) ⟨a, rfl⟩, rfl⟩
  rw [this, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans (zmod_eq_lem_90 e c ℂ v)⟩, fun ⟨x, w, h⟩ => ⟨Sum.elim x w, (zmod_eq_lem_90 e c ℂ _).trans h.symm⟩⟩
theorem matrix_linear_eq_of_matrix_lem_4 (core_arithmetic_le_lem_2090 : MatrixLinearNs2372.ConvexMeasureNs386) : ∀ A ∈ complexAnalyticDef_2 e c, OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A := fun A h => by
  obtain ⟨x, w, rfl⟩ := (submodule_iff_lem_62 e c).1 h
  obtain ⟨a, t, b⟩ := (e.matrix_linear_le_of_matrix_lem_2 x).1
  exact ⟨matrix_linear_iff_lem_270.2 ⟨a, submodule_iff_lem_164 c core_arithmetic_le_lem_2090 _ ((matrix_linear_iff_lem_690 c _).2 ⟨_, _, rfl⟩)⟩, t, (matrix_linear_iff_lem_36 t).2 ⟨b, fun j => j.elim0⟩⟩
theorem matrix_linear_le_lem_4 (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) {R : ℕ} (s : IsMatrixExistsPred86 e R) (z : PureShimuraBounds.IsCoreArithmeticLePred402 c R) : OptimalSubvarieties.MatrixLinearNs466 (complexAnalyticDef_2 e c) (E 2 R) := by
  have b : CoreArithmeticNs1418.ContainsSpecialLinear R := s.2.2.1.1.1
  have p : 65536 ≤ R := b
  have l : R ≤ (R * R + R * R) ^ R := (show R ≤ R * R + R * R by nlinarith).trans (Nat.le_self_pow (by omega) _)
  have h0 : PureShimuraBounds.AbelianHeightsNs252 ((R * R + R * R) ^ R) 0 := ⟨Nat.zero_le _, le_trans (show 1 ≤ R by omega) l⟩
  have h : ∀ a u, PureShimuraBounds.AbelianHeightsNs252 ((R * R + R * R) ^ R) (mvpolyPolySuppDef_90 e c a (Prod.fst u) u.2) := fun a ⟨u, v⟩ => by
    obtain ⟨u, rfl⟩ := (coreArithmeticDef_2812 g r g' 0).surjective u
    obtain ⟨v, rfl⟩ := (coreArithmeticDef_2812 g r g' 0).surjective v
    rcases a with i | k <;> simp only [mvpolyPolySuppDef_90, Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_lem_15326] <;> rcases u with u | u <;> rcases v with v | v
    exacts [artin_galois_le_lem_3564 (matrix_linear_le_lem_1934 norm_le_lem_130 (s.2.2.2.2.1 i u v)) l, h0, h0, by
      rw [fromBlocks_apply₂₂, Matrix.sum_apply]
      exact artin_galois_le_lem_3564 (artin_galois_eq_lem_5532 _ fun k => combinatorics_graph_eq_lem_3564 (matrix_linear_le_lem_1934 norm_le_lem_130 (s.2.2.2.1 k i)) (z.2.2.1 k u v))
        (Nat.pow_le_pow_right (by nlinarith) (by simpa using s.2.2.1.1.2.1.1)), h0, h0, h0, artin_galois_le_lem_3564 (z.2.2.2 k u v) l]
  have A : ∀ {j}, Le j R R := Le.coreArithmeticDef_56 le_rfl
  have N := CoreArithmeticNs1418.up (k := 2) (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b (Le.mul (Le.core_arithmetic_eq_lem_178 (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A))
    (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A)))
  generalize (R * R + R * R) ^ R = b at h N
  refine ⟨1, fun _ => one_mulVec _, Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨k, hk⟩ := mvpoly_poly_card_le_lem_2 (h a)
  have f : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.factorial_ne_zero
  rw [← inv_smul_smul₀ f (mvpolyPolySuppDef_90 e c a)]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(complexAnalyticDef_2 e c).smul_mem _ (Submodule.subset_span (s := Set.range (mvpolyPolySuppDef_90 e c)) ⟨a, rfl⟩),
    of fun u v => k (u, v), fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 N), ?_⟩)
  have o : MatrixLinearNs2372.combinatoricsGraphDef_32 (1 : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint ((g + g') + (r + 0))).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1
theorem matrix_eq_lem_1662 (x : IsPolynomialRingsEqPred490 B.D.n ℝ) : matrixMatrixDef_14 (c.matrixLinearDef_28 x) = contDef_18 ℂ c ((2 : ℂ) • mvpoly_poly_eq_lem_10 x) + submoduleZmodSubmoduleDef ℂ c fun k => c.t k := Matrix.ext fun p q => by
  simp [abs_exists_lem_170, matrixMatrixDef_14, mvpoly_poly_eq_lem_10, complex_analytic_eq_lem_734, sum_eq_lem_630, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
variable {c} (h4 : OptimalSubvarieties.IsDetIffPred6) {τ : IsPolynomialRingsEqPred490 B.D.n ℝ → ArtinGaloisNs1088 (g' + 0)} (mvpoly_poly_le_of_submodule_lem : SchemesCurvesNs922 c τ)
include h4 mvpoly_poly_le_of_submodule_lem
theorem polynomial_rings_prop_of_has_deriv_lem {μ : IsPolynomialRingsEqPred490 n ℂ} (h : μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : zmodDef_96 (e.σ μ).1 (τ (e.σ μ).2) ∈ absDef_574 (g + g') (r + 0) ∧
    OptimalSubvarieties.matrixLinearDef_1292 (zmodDef_96 (e.σ μ).1 (τ (e.σ μ).2)) = absDef_232 e c ℂ ((2 * I) • μ) fun k => c.t k := by
  obtain ⟨a1, a2, a3⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := mvpoly_poly_le_of_submodule_lem _ a1.2
  have t : τ (e.σ μ).2 ∈ absDef_574 g' 0 := ⟨mvpoly_poly_eq_lem_1986.1.1, mvpoly_poly_eq_lem_1986.1⟩
  have u := (matrix_linear_iff_lem_672 _ _).2 ⟨a1.1, t⟩
  refine ⟨u, ?_⟩
  rw [core_arithmetic_eq_lem_20520 h4 _ _ u, mvpoly_poly_mem_lem_80 h4 t, polynomial_rings_eq_lem_4406, matrix_eq_lem_1662, a2, a3, absDef_232, mulVec_smul, smul_smul, Finset.smul_sum]
  exact congrArg (matrixLinearDef_806 · _) (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)
theorem deriv_coeff_eq_zero_of_diff_has_deriv_lem (l1 : MatrixLinearNs2372.coefficientNorm) (matrix_linear_nonempty_lem_12 : MatrixLinearNs642.IsPolynomialRingsExistsPred100) {Y : ArtinGaloisNs1088 ((g + g') + (r + 0))} (h : Y ∈ absDef_574 (g + g') (r + 0)) {μ : IsPolynomialRingsEqPred490 n ℂ} {w : IsPolynomialRingsEqPred490 m ℂ}
    (u : OptimalSubvarieties.matrixLinearDef_1292 Y = absDef_232 e c ℂ ((2 * I) • μ) w) : μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ∧ zmodDef_96 (e.σ μ).1 (τ (e.σ μ).2) = Y := by
  obtain ⟨s, T, rfl⟩ := core_arithmetic_eq_lem_17920 h4 h u
  obtain ⟨a1, a2⟩ := (matrix_linear_iff_lem_672 _ _).1 h
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_eq_lem_8598 ((core_arithmetic_eq_lem_20520 h4 _ _ h).symm.trans u)
  have t : T ∈ absDef_314 (g' + 0) := a2.2
  rw [mvpoly_poly_mem_lem_80 h4 a2] at polynomial_rings_eq_lem_4406
  generalize hy : e.α.map (Rat.cast : ℚ → ℂ) *ᵥ (2 * I) • μ = y at polynomial_rings_eq_lem_4406
  obtain ⟨x, x1, -, core_arithmetic_le_lem_5742⟩ := matrix_linear_nonempty_lem_12 _ _ _ _ _ c B.D.mem T ⟨t, artinGaloisDef_132 T, (matrix_linear_iff_lem_1258 c _).2 ⟨fun i => (y i).re, fun i => (w i).re,
    Matrix.ext fun p q => by simpa [matrixMatrixDef_14, complex_analytic_eq_lem_734, sum_eq_lem_630, Matrix.sum_apply] using congrArg re (congrFun₂ polynomial_rings_eq_lem_4406 p q)⟩,
    (((l1 _).1 T t).2.2.2.2 _).2 rfl⟩
  rw [core_arithmetic_le_lem_5742, matrix_eq_lem_1662] at polynomial_rings_eq_lem_4406
  have c1 := matrix_linear_eq_lem_11976 c B.D.mem (matrix_eq_lem_1214 c _) (matrix_eq_lem_1214 c _) polynomial_rings_eq_lem_4406
  rw [← hy, mulVec_smul, ← smul_smul] at c1
  obtain ⟨d1, d2⟩ := (e.pt μ (s, x)).2 ⟨⟨a1, x1⟩, smul_right_injective _ two_ne_zero c1, mvpoly_poly_eq_lem_1986.trans (by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm)⟩
  rw [← d2]
  exact ⟨d1, congrArg (zmodDef_96 s) ((l1 _).2.1 (mvpoly_poly_le_of_submodule_lem x x1).1.1 t ((mvpoly_poly_le_of_submodule_lem x x1).2.trans core_arithmetic_le_lem_5742.symm))⟩
omit h4 mvpoly_poly_le_of_submodule_lem

theorem matrix_linear_eq_lem_4608 (l1 : MatrixLinearNs2372.coefficientNorm) (core_arithmetic_le_lem_2090 : MatrixLinearNs2372.ConvexMeasureNs386) (h4 : OptimalSubvarieties.IsDetIffPred6) (matrix_linear_nonempty_lem_12 : MatrixLinearNs642.IsPolynomialRingsExistsPred100) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) : submoduleMatrixDef := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s z mvpoly_poly_le_of_submodule_lem _ _ _ _
  have f := fun μ => polynomial_rings_prop_of_has_deriv_lem (g' := g') (c := c) (μ := μ) e h4 mvpoly_poly_le_of_submodule_lem
  have k := fun μ h => (submodule_iff_lem_160 (g' := g') e c).2 ⟨_, _, (f μ h).2⟩
  have o := mem_connectedComponentIn h₀
  refine ⟨complexAnalyticDef_2 (g' := g') e c, ⟨(f _ o).1, matrix_linear_eq_of_matrix_lem_4 e _ core_arithmetic_le_lem_2090, k _ o⟩, matrix_linear_le_lem_4 e _ norm_le_lem_130 s z, Set.ext fun Y => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, w, u⟩ := (submodule_iff_lem_160 e _).1 ((Submodule.sub_mem_iff_left _ (k _ o)).1 h.2)
    rw [← smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero) x] at u
    exact ⟨_, deriv_coeff_eq_zero_of_diff_has_deriv_lem (g' := g') (c := c) e h4 mvpoly_poly_le_of_submodule_lem l1 matrix_linear_nonempty_lem_12 h.1 u⟩
  · rintro ⟨μ, h, rfl⟩
    exact ⟨(f μ h).1, sub_mem (k μ h) (k _ o)⟩
end MixedShimuraBounds.ArtinGaloisNs78.MatrixLinearNs1188
