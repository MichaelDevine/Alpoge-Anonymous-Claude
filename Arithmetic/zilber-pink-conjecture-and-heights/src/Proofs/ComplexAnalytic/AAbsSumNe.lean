import Proofs.PolynomialRings.AAnalyticDetDeriv
import Proofs.MatrixLinear.ComplexAnalyticNs6CoreArithmeticLe
import Proofs.ComplexAnalytic.ComplexAnalyticNs80MatrixMem254
import Proofs.MatrixLinear.MatrixLinearNs1428MatrixDerivEq
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix Complex PureShimura Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_106 sym mvpolyPolySuppDef_10 IsAnalyticMatrixMatrixEqPred convexMeasureDef_96 MatrixLinearNs4 ackermannBound IsAbsExistsPred380 ArtinGaloisNs2080)
open OptimalSubvarieties.MatrixLinearNs1428 (card_iff_lem_18 PolynomialRingsNs216)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 AnalyticMatrixStruct)
variable {g : CoreArithmeticNs1034} {p q κ : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype κ]

def abs_sum_ne_zero_lem (R : AnalyticMatrixStruct g p) (R' : AnalyticMatrixStruct g q) : AnalyticMatrixStruct g (p ⊕ q) where
  ρ := ⟨⟨fun γ => fromBlocks (R.ρ γ) 0 0 (R'.ρ γ), by simp⟩, fun γ δ => by simp [fromBlocks_multiply]⟩
  K v := fromBlocks (R.K v) 0 0 (R'.K v)
  H v := fromBlocks (R.H v) 0 0 (R'.H v)
  matrix_linear_eq_lem_6810 := ⟨matrix_abs_eq_lem_26 R.matrix_linear_eq_lem_6810.1 R'.matrix_linear_eq_lem_6810.1, matrix_abs_eq_lem_26 R.matrix_linear_eq_lem_6810.2 R'.matrix_linear_eq_lem_6810.2⟩
  pos v core_arithmetic_eq_lem_15176 := ⟨by
    have h1 := (R.pos v core_arithmetic_eq_lem_15176).1
    have h2 := (R'.pos v core_arithmetic_eq_lem_15176).1
    refine posDef_iff_dotProduct_mulVec.2 ⟨IsHermitian.fromBlocks h1.1 (by simp) h2.1, fun x hx => ?_⟩
    rw [← Sum.elim_comp_inl_inr x] at hx ⊢
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
      sumElim_dotProduct_sumElim]
    by_cases h : x ∘ Sum.inl = 0
    · exact add_pos_of_nonneg_of_pos (h1.posSemidef.dotProduct_mulVec_nonneg _)
        (h2.dotProduct_mulVec_pos fun h' => hx (by rw [h, show x ∘ Sum.inr = 0 from h', Sum.elim_zero_zero]))
    · exact add_pos_of_pos_of_nonneg (h1.dotProduct_mulVec_pos h) (h2.posSemidef.dotProduct_mulVec_nonneg _),
    fun w => by rw [abs_lt_lem_38, abs_lt_lem_38, sum_mem_lem_1478, (R.pos v core_arithmetic_eq_lem_15176).2, (R'.pos v core_arithmetic_eq_lem_15176).2]⟩
  inv γ v core_arithmetic_eq_lem_15176 := by
    rw [← R.inv γ v core_arithmetic_eq_lem_15176, ← R'.inv γ v core_arithmetic_eq_lem_15176]
    simp [card_iff_lem_18, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]
  submodule_mem_lem_284 β h h' := by
    obtain ⟨C, c, h1⟩ := R.submodule_mem_lem_284 β h h'
    obtain ⟨C', c', h2⟩ := R'.submodule_mem_lem_284 β h h'
    refine ⟨|C| + |C'|, c + c', fun u hu => ?_⟩
    have k := ComplexAnalyticNs6.MatrixLinearNs770.core_arithmetic_le_lem_1232 hu
    have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ ackermannBound u := zero_le_one.trans k
    have linear_recurrence_eq_lem_486 : C * ackermannBound u ^ c ≤ (|C| + |C'|) * ackermannBound u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_right _ _)) (by positivity) (by positivity)
    have linear_recurrence_eq_lem_500 : C' * ackermannBound u ^ c' ≤ (|C| + |C'|) * ackermannBound u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_left _ _)) (by positivity) (by positivity)
    have linear_recurrence_eq_lem_320 : |(0 : ℝ)| ≤ (|C| + |C'|) * ackermannBound u ^ (c + c') := abs_zero.trans_le (by positivity)
    rw [inv_eq_left_inv ((sum_mem_lem_1478 (R.H (β u))⁻¹ _ (R'.H (β u))⁻¹ _).trans (by
      rw [nonsing_inv_mul _ (R.pos _ (h' hu)).1.det_pos.ne'.isUnit, nonsing_inv_mul _ (R'.pos _ (h' hu)).1.det_pos.ne'.isUnit,
        fromBlocks_one]))]
    rintro (i | i) (l | l)
    exacts [(h1 u hu i l).imp (·.trans linear_recurrence_eq_lem_486) (·.trans linear_recurrence_eq_lem_486), ⟨linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_320⟩, ⟨linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_320⟩, (h2 u hu i l).imp (·.trans linear_recurrence_eq_lem_500) (·.trans linear_recurrence_eq_lem_500)]

def analyticMatrixDef (ρ : ComplexAnalyticNs6.IsMultiplicativeSpectrumPoint g →* Matrix p p ℤ) (φ : κ → ComplexAnalyticNs6.complexAnalyticDef_106 g) {s : Set (κ → ℂ)} (K H : (κ → ℂ) → Matrix p p ℝ)
    (m : ∀ v ∈ g.X, v ∘ φ ∈ s) (matrix_linear_eq_lem_6810 : IsAnalyticMatrixMatrixEqPred ℝ K s ∧ IsAnalyticMatrixMatrixEqPred ℝ H s) (pos : ∀ v ∈ s, (H v).PosDef ∧ ∀ w, convexMeasureDef_96 ℝ H v w = H v * convexMeasureDef_96 ℝ K v (I • w))
    (inv : ∀ γ, ∀ v ∈ g.X, (card_iff_lem_18 (ρ γ))ᵀ * H (ComplexAnalyticNs6.complexAnalyticDef_36 γ v ∘ φ) * card_iff_lem_18 (ρ γ) = H (v ∘ φ))
    (submodule_mem_lem_284 : ∀ β, AnalyticOnNhd ℂ β MatrixLinearNs4 → Set.MapsTo β MatrixLinearNs4 s → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ MatrixLinearNs4, ∀ i j,
      |H (β u) i j| ≤ C * ackermannBound u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * ackermannBound u ^ c) : AnalyticMatrixStruct g p :=
  have a : ∀ {F : (κ → ℂ) → Matrix p p ℝ}, IsAnalyticMatrixMatrixEqPred ℝ F s → IsAnalyticMatrixMatrixEqPred ℝ (fun v => F (v ∘ φ)) g.X ∧
      ∀ v ∈ g.X, ∀ w, convexMeasureDef_96 ℝ (fun v => F (v ∘ φ)) v w = convexMeasureDef_96 ℝ F (v ∘ φ) (w ∘ φ) := fun h =>
    ⟨fun i j v core_arithmetic_eq_lem_15176 => AnalyticAt.comp (f := fun y : ComplexAnalyticNs6.complexAnalyticDef_90 g => y ∘ φ) (h i j _ (m v core_arithmetic_eq_lem_15176)) (((contDef_18 φ).restrictScalars ℝ).analyticAt v),
      fun v core_arithmetic_eq_lem_15176 w => Matrix.ext fun i j => congrArg (· w)
        ((h i j _ (m v core_arithmetic_eq_lem_15176)).differentiableAt.hasFDerivAt.comp v ((contDef_18 φ).restrictScalars ℝ).hasFDerivAt).fderiv⟩
  ⟨ρ, fun v => K (v ∘ φ), fun v => H (v ∘ φ), ⟨(a matrix_linear_eq_lem_6810.1).1, (a matrix_linear_eq_lem_6810.2).1⟩, fun v core_arithmetic_eq_lem_15176 => ⟨(pos _ (m v core_arithmetic_eq_lem_15176)).1, fun w => by
    rw [(a matrix_linear_eq_lem_6810.1).2 v core_arithmetic_eq_lem_15176, (a matrix_linear_eq_lem_6810.2).2 v core_arithmetic_eq_lem_15176, (pos _ (m v core_arithmetic_eq_lem_15176)).2]; rfl⟩, inv,
    fun β h h' => submodule_mem_lem_284 _ (fun u hu => (polynomial_rings_eq_lem_1000 φ _).comp (h u hu)) fun u hu => m _ (h' hu)⟩

theorem complex_analytic_mem_lem_58 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (j : IsAnalyticDetDerivLePred) {g r L M : ℕ} {B : CoreArithmeticNs3622 g} (G : PolynomialRingsNs1390 B r L M) :
    ∃ R : AnalyticMatrixStruct G.polynomial_rings_eq_lem_2166 ((MatrixLinearNs2372.artinGaloisDef_1040 g ⊕ Fin B.D.n) ⊕ Unit), (∀ γ, R.ρ γ = fromBlocks (fromBlocks (OptimalSubvarieties.artin_galois_mem_lem_1100 γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
      (∀ v, R.K v = fromBlocks (fromBlocks (MatrixLinearNs2372.artinGaloisDef_132 (OptimalSubvarieties.tau_2 (G.IsConvexMeasureExistsPred2 v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.IsConvexMeasureExistsPred2 v).2)) 0 0 0) ∧
      ∀ γ, ∀ v ∈ G.polynomial_rings_eq_lem_2166.X, R.K (ComplexAnalyticNs6.complexAnalyticDef_36 γ v) = card_iff_lem_18 (R.ρ γ) * R.K v * card_iff_lem_18 (R.ρ γ⁻¹) := by
  obtain ⟨π, hπ⟩ := primeZmodPrimeDef a j g r L
  obtain ⟨a₂, ρ₂, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_4404, h₁, h₂⟩ := polynomial_rings_exists_lem_22 G.c M
  obtain ⟨R₂, r1, r2⟩ := ComplexAnalyticNs6.ComplexAnalyticNs80.matrix_linear_eq_lem_1488 MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_eq_lem_8370 x.matrix_linear_eq_lem_7046 B.D G.c M a₂ ρ₂ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404
  obtain ⟨R₁, s1, s2, witt_subspace_eq_lem_2272⟩ := (j.core_arithmetic_eq_lem_15176 g).1
  let φ : complexAnalyticDef_106 g → ComplexAnalyticNs6.complexAnalyticDef_106 G.polynomial_rings_eq_lem_2166 := fun p => .inl (MatrixLinearNs2372.MatrixLinearNs1428.IsArtinGaloisLtPred2 (Fin.castAdd r p.1.1) (Fin.castAdd r p.1.2))
  have e0 : ∀ v : ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166, v ∘ φ = mvpolyPolySuppDef_10 (OptimalSubvarieties.tau_2 (sym (v ∘ .inl))) := fun v => funext fun p => (MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_lt_lem_346 (v ∘ .inl) _ _).symm
  have e1 : ∀ v : ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166, sym (v ∘ φ) = OptimalSubvarieties.tau_2 (sym (v ∘ .inl)) := fun v =>
    (congrArg sym (e0 v)).trans (MatrixLinearNs2372.MatrixLinearNs1428.matrix_eq_lem_2478 (congrArg OptimalSubvarieties.tau_2 (MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_eq_lem_8988 (v ∘ .inl))))
  have m : ∀ v ∈ G.polynomial_rings_eq_lem_2166.X, v ∘ φ ∈ ArtinGaloisNs2080 g := fun v h => (congrArg (· ∈ MatrixLinearNs2372.absDef_314 g) (e1 v)).mpr h.1.2
  have e2 : ∀ γ, ∀ v ∈ G.polynomial_rings_eq_lem_2166.X, ComplexAnalyticNs6.complexAnalyticDef_36 γ v ∘ φ = MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36 (π γ.1) (v ∘ φ) := fun γ v h => by
    rw [e0, matrix_linear_eq_lem_6006 G γ h, MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36, MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36, e1]
    exact congrArg mvpolyPolySuppDef_10 ((hπ γ.1).2 _ h.1).2.2
  have matrix_linear_eq_lem_9940 := fun γ v h => (congrArg (· ∘ Sum.inr) (matrix_linear_eq_lem_6006 G γ (v := v) h)).trans
    ((ComplexAnalyticNs6.complex_analytic_eq_lem_334 (g := ⟨_, _, _, _, a₂, ρ₂, MatrixLinearNs1262, WittSubspaceNs282, _, G.c.op.1, h₁, h₂⟩) γ.2 h.2).trans (polynomial_rings_eq_lem_4404.1 _ _).1).symm
  refine ⟨abs_sum_ne_zero_lem (abs_sum_ne_zero_lem (analyticMatrixDef (R₁.ρ.comp (π.comp (.fst _ _))) φ IsAbsExistsPred380 PolynomialRingsNs216 m ⟨(j.prop_fld_68 g).2.1, fun i l =>
    (((MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_eq_lem_8370 ℝ _ _).1 _ _ _ _ _ (ComplexAnalyticNs6.MatrixLinearNs770.matrix_eq_zero_lem_204 _) (j.prop_fld_68 g).2.1).1 i l).neg⟩
    (fun v h => ⟨witt_subspace_eq_lem_2272 v ▸ R₁.pos v h, fun w => by simpa only [s2, witt_subspace_eq_lem_2272] using R₁.deriv_sum_eq_of_coeff_lem v h w⟩)
    (fun γ v h => by rw [e2 γ v h, ← witt_subspace_eq_lem_2272, ← witt_subspace_eq_lem_2272]; exact R₁.inv _ _ (m v h)) fun β h h' => ?_)
    (analyticMatrixDef (R₂.ρ.comp (.snd _ _)) .inr R₂.K R₂.H (fun _ h => h.2) R₂.matrix_linear_eq_lem_6810 R₂.pos
      (fun γ v h => by rw [matrix_linear_eq_lem_9940 γ v h]; exact R₂.inv _ _ h.2) R₂.submodule_mem_lem_284)) (ComplexAnalyticNs6.MatrixLinearNs770.triv _ _), fun γ => ?_, fun v => ?_, fun γ v h => ?_⟩
  · obtain ⟨C, hC⟩ := j.val_fld_3720 g β h h'
    refine ⟨C, 1, fun u hu => ?_⟩
    have b := (hC u hu).2
    rw [pow_one, inv_eq_right_inv (B := -(IsAbsExistsPred380 (β u) * J (Fin g) ℝ)) (by
      rw [PolynomialRingsNs216, neg_mul_neg, mul_assoc, ← mul_assoc (IsAbsExistsPred380 _), show IsAbsExistsPred380 (β u) * IsAbsExistsPred380 (β u) = -1 from (j.mvpolyPolyDef_950 g _ (h' hu)).2.1.1, neg_one_mul,
        mul_neg, J_squared, neg_neg]), PolynomialRingsNs216, ← fromBlocks_toBlocks (IsAbsExistsPred380 (β u))]
    rintro (i | i) (l | l) <;> simp [J, fromBlocks_multiply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, b]
  · show fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1 = _
    rw [s1, r1, (hπ _).1]
    rfl
  · show fromBlocks (fromBlocks (MatrixLinearNs2372.artinGaloisDef_132 (sym (v ∘ φ))) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 = _
    rw [e1, r2]
    rfl
  · show fromBlocks (fromBlocks (IsAbsExistsPred380 (ComplexAnalyticNs6.complexAnalyticDef_36 γ v ∘ φ)) 0 0 (R₂.K (ComplexAnalyticNs6.complexAnalyticDef_36 γ v ∘ .inr))) 0 0 0 = card_iff_lem_18 (fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1) *
      fromBlocks (fromBlocks (IsAbsExistsPred380 (v ∘ φ)) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 * card_iff_lem_18 (fromBlocks (fromBlocks (R₁.ρ (π γ.1⁻¹)) 0 0 (R₂.ρ γ.2⁻¹)) 0 0 1)
    have artinGaloisDef_260 := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 γ.2.2
    rw [e2 γ v h, ((j.prop_fld_68 g).2.2 _).2 _ (m v h), matrix_linear_eq_lem_6006 G γ h, s1, s1, r1, r1, r2, r2, map_inv, Sum.elim_comp_inr,
      (G.c.bij.2 _ (ComplexAnalyticNs6.WittSubspaceNs1056.polynomial_rings_mem_lem_578 artinGaloisDef_260 (G.c.bij.1 _ h.2).1)).2.1, arithmeticAction, PureShimura.L.matrix_linear_eq_lem_7176 artinGaloisDef_260]
    simp only [card_iff_lem_18, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, sum_mem_lem_1478, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul]
    rfl

theorem complex_analytic_eq_lem_848 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (j : IsAnalyticDetDerivLePred) : IsWittSubspaceExistsPred190 := fun _ => ⟨1, one_pos, fun _ _ _ _ _ _ G _ _ _ =>
  (complex_analytic_mem_lem_58 a x j G).imp fun _ h => ⟨h.1, h.2.1⟩⟩
end MixedShimura.A
