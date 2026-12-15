import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticExists
import Proofs.MatrixLinear.LMatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs812CombinatoricsGraphNs618
import Proofs.PolynomialRings.CoreArithmeticNs170MatrixLinearEq
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura.D
open Matrix Module PureShimura PureShimura.L MixedShimura.L
open PureShimura.MatrixLinearNs806.MatrixLinearNs812 (core_arithmetic_le_lem_14 matrix_linear_exists_lem_520 MatrixLinearNs1644 ArtinGaloisFramesNs CombinatoricsGraphNs618 inj_eq_lem_406 matrix_linear_eq_lem_8846 card_iff_lem_18 matrix_zmod_iff_lem_2)
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 IsMatrixMatrixEqZeroPred2 absDef_314 artinGaloisDef_132 combinatoricsGraphDef_32 toR TensorLiouvilleNs68 CoreArithmeticNs3204 ConvexMeasureNs1494)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_exists_of_lin_indep_matrix_lem (y : CoreArithmeticStruct132) : IsSubmoduleAbsExistsPred50 := fun g D =>
  let ⟨CoreArithmeticNs3580, ρ, π, s⟩ := y.abs_prod_exists_lem_2 g
  let ⟨E, e, p⟩ := y.pd CoreArithmeticNs3580 D
  ⟨⟨D, CoreArithmeticNs3580, E, ρ, π, e, s, p⟩, rfl⟩

theorem convex_measure_eq_lem_2560 (a : CoreArithmeticStruct268) : IsAbsIffPred12 := by
  rintro g D _ π s
  obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
  have i : Function.Injective (core_arithmetic_le_lem_14 ℝ b) := h.lin_indep_inj_eq_lem_2
  have ex : ∀ U, D.Sub U → ∃ 𝔥 : MatrixLinearNs2372.Lie g, IsMatrixMatrixEqZeroPred2 𝔥 ∧ U = 𝔥.toSubmodule.comap (core_arithmetic_le_lem_14 ℚ b) := fun U u =>
    ⟨⟨U.map (core_arithmetic_le_lem_14 ℚ b), by rintro _ _ ⟨x, p, rfl⟩ ⟨x', p', rfl⟩; exact ⟨_, u x p x' p', h.matrix_linear_le_of_matrix_lem_2 x x'⟩⟩,
      by rintro _ ⟨x, -, rfl⟩; exact h.complexAnalyticDef_30 x, (Submodule.comap_map_eq_of_injective h.lin_indep_inj_eq_lem_2 U).symm⟩
  have sub : ∀ 𝔥 : MatrixLinearNs2372.Lie g, D.Sub (𝔥.toSubmodule.comap (core_arithmetic_le_lem_14 ℚ b)) := fun 𝔥 x p x' p' => by
    show core_arithmetic_le_lem_14 ℚ b _ ∈ 𝔥
    rw [h.matrix_linear_le_of_matrix_lem_2]; exact 𝔥.lie_mem p p'
  have mp : ∀ 𝔥 : MatrixLinearNs2372.Lie g, IsMatrixMatrixEqZeroPred2 𝔥 → (matrixLinearDef_666 (𝔥.toSubmodule.comap (core_arithmetic_le_lem_14 ℚ b))).map (core_arithmetic_le_lem_14 ℝ b) = MatrixLinearNs2372.matrixLinearDef_666 𝔥 := fun 𝔥 q => by
    rw [matrixLinearDef_666, Submodule.map_span, Set.image_image]
    refine congrArg _ (Set.ext fun Y => ⟨?_, ?_⟩)
    · rintro ⟨x, p, rfl⟩; exact ⟨_, p, inj_eq_lem_406 x⟩
    · rintro ⟨A, p, rfl⟩
      obtain ⟨x, rfl⟩ := h.matrix_linear_exists_lem_398 (q A p)
      exact ⟨x, p, (inj_eq_lem_406 x).symm⟩
  have m : ∀ 𝔥 : MatrixLinearNs2372.Lie g, IsMatrixMatrixEqZeroPred2 𝔥 → ∀ y, (2 : ℝ) • core_arithmetic_le_lem_14 ℝ b y ∈ MatrixLinearNs2372.matrixLinearDef_666 𝔥 ↔ y ∈ matrixLinearDef_666 (𝔥.toSubmodule.comap (core_arithmetic_le_lem_14 ℚ b)) := fun 𝔥 q y => by
    rw [Submodule.smul_mem_iff _ two_ne_zero, ← mp 𝔥 q]
    exact ⟨fun ⟨z, p, e⟩ => i e ▸ p, fun p => ⟨y, p, rfl⟩⟩
  refine ⟨ex, fun τ t => ⟨?_, fun 𝔥 q => ⟨?_, Set.ext fun y => ⟨?_, fun u => ?_⟩, ?_⟩⟩⟩
  · obtain ⟨l, l'⟩ := (a.G.f.val_fld_4196 g).2.2.2.2 τ t
    refine le_antisymm (sInf_le ⟨sub _, (m _ l.2.1 _).1 (h.artinGaloisDef_132 τ t ▸ l.2.2)⟩) ?_
    obtain ⟨-, u, v⟩ := matrix_linear_eq_lem_13516 (h.bij.1 t)
    obtain ⟨𝔥, q, e⟩ := ex _ u
    rw [e] at v ⊢
    exact Submodule.comap_mono (l' 𝔥 (h.artinGaloisDef_132 τ t ▸ (m _ q _).2 v))
  · have e : ∀ x, artinGaloisDef_132 τ * toR (core_arithmetic_le_lem_14 ℚ b x) - toR (core_arithmetic_le_lem_14 ℚ b x) * artinGaloisDef_132 τ = (2 : ℝ) • core_arithmetic_le_lem_14 ℝ b (ad D.L ℝ (π τ) *ᵥ matrix_linear_prop_of_prime_lem_26 x) := fun x => by
      rw [h.matrix_linear_le_of_matrix_lem_2, inj_eq_lem_406, h.artinGaloisDef_132 τ t, smul_sub, smul_mul_assoc, mul_smul_comm]
    refine ⟨fun n => ⟨h.bij.1 t, sub _, fun x p => (m _ q _).1 (e x ▸ n.2.2 _ p)⟩, fun n => ⟨t, q, fun A p => ?_⟩⟩
    obtain ⟨x, rfl⟩ := h.matrix_linear_exists_lem_398 (q A p)
    exact e x ▸ (m _ q _).2 (n.2.2 x p)
  · rintro ⟨τ', u, rfl⟩
    exact ⟨h.bij.1 u.1, (m _ q _).1 (by rw [map_sub, smul_sub, ← h.artinGaloisDef_132 τ t, ← h.artinGaloisDef_132 τ' u.1]; exact u.2)⟩
  · obtain ⟨τ', t', rfl⟩ := h.bij.2.2 u.1
    exact ⟨τ', ⟨t', by rw [h.artinGaloisDef_132 τ t, h.artinGaloisDef_132 τ' t', ← smul_sub, ← map_sub]; exact (m _ q _).2 u.2⟩, rfl⟩
  · have j := (((a.G.f.val_fld_574 g).1 τ t).1)
    have matrix_linear_eq_lem_6810 : ∀ w, core_arithmetic_le_lem_14 ℝ b w ∈ MatrixLinearNs2372.norm_sum_le_lem τ ↔ w ∈ D.pp (π τ) := fun w => by
      show artinGaloisDef_132 τ * core_arithmetic_le_lem_14 ℝ b w + core_arithmetic_le_lem_14 ℝ b w * artinGaloisDef_132 τ = 0 ↔ _
      rw [h.artinGaloisDef_132 τ t] at j ⊢
      refine ⟨fun k => ⟨-(ad D.L ℝ (π τ) *ᵥ w), i ?_⟩, ?_⟩
      · have linear_recurrence_eq_lem_486 := congrArg (core_arithmetic_le_lem_14 ℝ b (π τ) * ·) k
        have linear_recurrence_eq_lem_500 := congrArg (· * core_arithmetic_le_lem_14 ℝ b (π τ)) k
        have linear_recurrence_eq_lem_320 := congrArg (· * core_arithmetic_le_lem_14 ℝ b w) j
        simp only [mulVecLin_apply, h.matrix_linear_le_of_matrix_lem_2, map_neg, mul_add, add_mul, mul_sub, sub_mul, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, mul_zero, zero_mul, one_mul] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 ⊢
        linear_combination (norm := module) (3 / 2 : ℝ) • linear_recurrence_eq_lem_486 - (1 / 2 : ℝ) • linear_recurrence_eq_lem_500 - linear_recurrence_eq_lem_320
      · rintro ⟨z, rfl⟩
        have linear_recurrence_eq_lem_486 := congrArg (core_arithmetic_le_lem_14 ℝ b z * ·) j
        have linear_recurrence_eq_lem_500 := congrArg (· * core_arithmetic_le_lem_14 ℝ b z) j
        simp only [mulVecLin_apply, h.matrix_linear_le_of_matrix_lem_2, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, one_mul, mul_one] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 ⊢
        linear_combination (norm := module) (1 / 2 : ℝ) • linear_recurrence_eq_lem_500 - (1 / 2 : ℝ) • linear_recurrence_eq_lem_486
    rw [MatrixLinearNs2372.finrankDef_12, PolynomialRingsNs280.finrankDef_12, (Submodule.equivMapOfInjective _ i _).finrank_eq, ← mp 𝔥 q,
      show D.pp (π τ) = (MatrixLinearNs2372.norm_sum_le_lem τ).comap (core_arithmetic_le_lem_14 ℝ b) from Submodule.ext fun w => (matrix_linear_eq_lem_6810 w).symm, Submodule.map_inf_eq_map_inf_comap]

section
variable {g r : ℕ} (a : CoreArithmeticStruct268)
theorem core_arithmetic_eq_lem_9248 {G : ℕ} (γ : IsMultiplicativeSpectrumPoint G) {𝔩 𝔨 h_step_hyp_25170 : MatrixLinearNs2372.Lie G} (c : CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 𝔨) (c' : CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_25170) : 𝔨 = h_step_hyp_25170 :=
  LieSubalgebra.ext _ _ fun A => (OptimalSubvarieties.artin_galois_eq_lem_822 γ c A).trans (OptimalSubvarieties.artin_galois_eq_lem_822 γ c' A).symm
theorem core_arithmetic_eq_lem_21100 {n : ℕ} (η : matrixLinearDef_768 n) : Function.Injective (arithmeticAction η) := fun u v e => by
  have := congrArg (artinGaloisDef_1108 ℝ η⁻¹ *ᵥ ·) (show artinGaloisDef_1108 ℝ η *ᵥ u = artinGaloisDef_1108 ℝ η *ᵥ v from e)
  simpa only [mulVec_mulVec, (matrix_linear_eq_lem_8980 η).2, one_mulVec] using this
theorem matrix_linear_eq_lem_8040 {n : ℕ} (η : matrixLinearDef_768 n) : (submoduleMatrixMatrixDef_2 (submoduleDef_162 η)).mulVec = arithmeticAction η := funext fun y =>
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
include a
theorem matrix_linear_mem_lem_1438 {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : OptimalSubvarieties.MatrixLinearNs1276 γ) {β : IsMultiplicativeSpectrumPoint g} {v c} (e : combinatoricsGraphDef_32 γ.1 = OptimalSubvarieties.combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 β.1) v c) :
    (∀ T ∈ OptimalSubvarieties.absDef_574 g r, OptimalSubvarieties.tau_2 (MatrixLinearNs2372.arithmeticAction γ.1 T) = MatrixLinearNs2372.arithmeticAction β.1 (OptimalSubvarieties.tau_2 T)) ∧
      ∀ A, OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A → OptimalSubvarieties.artin_galois_mem_lem_1100 (combinatoricsGraphDef_32 γ.1 * A * (combinatoricsGraphDef_32 γ.1)⁻¹) = combinatoricsGraphDef_32 β.1 * OptimalSubvarieties.artin_galois_mem_lem_1100 A * (combinatoricsGraphDef_32 β.1)⁻¹ := by
  obtain ⟨g1, -, g2⟩ := (a.l.val_fld_346 g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.val_fld_1226 g r
  have q := ((a.l.val_fld_346 g r).2.2.1 γ h).1
  obtain ⟨β', s, v', c', IsMatrixSumEqPred2, e'⟩ := (g1 _).1 q
  obtain rfl : β' = combinatoricsGraphDef_32 β.1 := by rw [← (g2 _ s v' c').1, ← e', e, (g2 _ ((a.G.f.val_fld_4024 g).2.1 β).1 v c).1]
  refine ⟨fun T u => ?_, fun A u => ?_⟩
  · have k := (c2 (OptimalSubvarieties.tau_2 T) u.2 (OptimalSubvarieties.polynomial_rings_eq_lem_2610 T) _ (c1 T u).2.1).2.2.2.2 _ s v' c' IsMatrixSumEqPred2
    rw [(c1 T u).1, ← e', ← (a.G.f.val_fld_4024 _).1, ← (a.G.f.val_fld_4024 _).1] at k
    rw [k]
    ext i j
    simp [OptimalSubvarieties.tau_2, OptimalSubvarieties.IsConvexMeasureExistsPred2]
  · obtain ⟨t, b, w, S, u', -, rfl⟩ := (polynomial_rings_ne_zero_lem_164 a).1 u
    have d := SymplecticGroup.symplectic_det q.1
    rw [e'] at d ⊢
    rw [(g2 _ s v' c').2.2 t b w S u', mul_nonsing_inv_cancel_right _ _ d, matrix_linear_eq_lem_12902 a, matrix_linear_eq_lem_12902 a]
end
open CoreArithmeticNs3622

theorem poly_exists_lem_24 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (d : IsAbsIffPred12) : IsComplexAnalyticExistsPred34 := by
  rintro g r ⟨D, CoreArithmeticNs3580, E, _, π, e, s, p⟩
  obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
  obtain ⟨l1, sqrtNormIntegralDef, -⟩ := y.lp CoreArithmeticNs3580 D E e p
  have h_eq_hyp_5744 := a.G.f.val_fld_4024
  have fa : ∀ (γ : IsMultiplicativeSpectrumPoint (g + r)) (β : IsMultiplicativeSpectrumPoint g) v c (u : matrixLinearDef_768 CoreArithmeticNs3580.n) δ (η : matrixLinearDef_768 E.n), OptimalSubvarieties.MatrixLinearNs1276 γ → combinatoricsGraphDef_32 γ.1 = OptimalSubvarieties.combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 β.1) v c → CombinatoricsGraphNs618 b β.1 u.1 →
      η.1 = MatrixLinearNs806.matrixLinearDef_486 e u.1 δ.1 → ∀ T ∈ OptimalSubvarieties.absDef_574 g r, ∀ z, MatrixLinearNs806.card_abs_prod_le_lem e (π (OptimalSubvarieties.tau_2 (MatrixLinearNs2372.arithmeticAction γ.1 T))) (arithmeticAction δ z) = arithmeticAction η (MatrixLinearNs806.card_abs_prod_le_lem e (π (OptimalSubvarieties.tau_2 T)) z) :=
    fun γ β v c u δ η i q t k T m z => by rw [(matrix_linear_mem_lem_1438 a i q).1 T m, h.arithmeticAction h_eq_hyp_5744 t (τ := OptimalSubvarieties.tau_2 T) m.2, MatrixLinearNs806.CoreArithmeticNs170.polynomial_rings_eq_lem_1488 k]
  refine ⟨fun γ i δ o => ?_, fun η o => ?_⟩
  swap
  · obtain ⟨u, matrix_linear_le_lem_2040, δ, polynomial_rings_le_lem_1078, k⟩ := (l1 3 η dvd_rfl).1 o
    obtain ⟨β, t⟩ := h.core_arithmetic_exists_lem_338 h_eq_hyp_5744 a.G.f.val_fld_574 (((x.lv CoreArithmeticNs3580 3).1 u).1 matrix_linear_le_lem_2040).1
    obtain ⟨γ, i, c, q, -⟩ := (a.l.val_fld_346 g r).2.2.2 β 0 0 isSymm_zero
    exact ⟨γ, i, δ, polynomial_rings_le_lem_1078, fun z m => fa γ β _ _ u δ η i q t k _ m.1 _⟩
  obtain ⟨-, β, v, c, q', q⟩ := (a.l.val_fld_346 g r).2.2.1 γ i
  obtain ⟨u, artinGaloisDef_260, t⟩ := h.polynomial_rings_exists_lem_458 h_eq_hyp_5744 β
  obtain ⟨η, k⟩ := sqrtNormIntegralDef u δ
  have h_eq_hyp_850 := (((x.lv D 3).1 δ).1 o).1
  have h_step_hyp_5670 : PureShimura.IsMatrixLinearEqPred634 E.L E.y₀ η := ⟨fun z => by
    obtain ⟨z, z', rfl⟩ := abs_exists_lem_418 e z
    rw [k, abs_eq_lem_874, p.1, p.1, MatrixLinearNs806.CoreArithmeticNs170.core_arithmetic_eq_of_matrix_lem_746, MatrixLinearNs806.CoreArithmeticNs170.core_arithmetic_eq_of_matrix_lem_746, artinGaloisDef_260.1, h_eq_hyp_850.1], Set.ext fun z => by
    constructor
    · rintro ⟨w, m, rfl⟩
      obtain ⟨w, w', rfl⟩ := abs_exists_lem_418 e w
      rw [MatrixLinearNs806.CoreArithmeticNs170.polynomial_rings_eq_lem_1488 k]
      exact (p.2.1 _ _).2 ⟨artinGaloisDef_260.2.le ⟨w, ((p.2.1 _ _).1 m).1, rfl⟩, h_eq_hyp_850.2.le ⟨w', ((p.2.1 _ _).1 m).2, rfl⟩⟩
    · intro m
      obtain ⟨z, z', rfl⟩ := abs_exists_lem_418 e z
      obtain ⟨w, m1, rfl⟩ := artinGaloisDef_260.2.ge ((p.2.1 _ _).1 m).1
      obtain ⟨w', log_sum_prod_exists_lem, rfl⟩ := h_eq_hyp_850.2.ge ((p.2.1 _ _).1 m).2
      exact ⟨_, (p.2.1 _ _).2 ⟨m1, log_sum_prod_exists_lem⟩, MatrixLinearNs806.CoreArithmeticNs170.polynomial_rings_eq_lem_1488 k⟩⟩
  have f := fa γ β _ _ u δ η i q t k
  refine ⟨η, h_step_hyp_5670, fun cg => (l1 3 η dvd_rfl).2 ⟨u, ((x.lv CoreArithmeticNs3580 3).1 u).2 ⟨artinGaloisDef_260, matrix_zmod_iff_lem_2.2 ?_⟩, δ, o, k⟩,
    fun z m => ⟨⟨OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l i m.1, h_eq_hyp_850.2.le ⟨_, m.2, rfl⟩⟩, f _ m.1 _⟩, fun l => ?_⟩
  · have t' := t.zmodZmodDef 3
    rw [q'] at t'
    rw [map_one]
    refine CombinatoricsGraphNs618.matrix_linear_eq_of_mvpoly_poly_lem_8 (h.inj_zmod_exists_lem three_pos) (mul_one 1) (fun z => ?_) .mvpoly_poly_eq_lem
    rcases cg with cg | cg <;> simpa [MatrixLinearNs2372.PolynomialRingsNs244.matrix_eq_lem_1104.1 cg] using t' z
  obtain ⟨𝔩, val_lt_lem_128⟩ := OptimalSubvarieties.matrix_linear_exists_lem_996 a.G γ l.1
  obtain ⟨t1, -, t2⟩ := OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l i val_lt_lem_128
  refine ⟨(𝔩, l.2.map (submoduleDef_162 η).mulVecLin), val_lt_lem_128, rfl, fun N ⟨matrix_linear_mem_lem_1776, N', matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ => ⟨t1 N matrix_linear_mem_lem_1776, N', matrix_linear_ne_zero_lem_38, WittSubspaceNs26.matrix_linear_eq_lem_7278 h_step_hyp_5670 matrix_linear_mem_lem_616⟩, fun z n => ?_⟩
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := t2 z.1 n.1.1
  have L := fun U => x.complex_analytic_eq_lem_634 E E _ U (MatrixLinearNs806.card_abs_prod_le_lem e (π (OptimalSubvarieties.tau_2 z.1)) z.2) ((x.lv E 3).2 η h_step_hyp_5670)
  simp only [matrix_linear_eq_lem_8040, ← f _ n.1.1] at L
  obtain ⟨m1, log_sum_prod_exists_lem, -, abelian_heights_eq_lem_2914, -⟩ := L _ n.2
  refine ⟨⟨n1 n.1, m1⟩, fun w => ⟨polynomial_rings_not_lem_24 w.1, m1.1, m1.2.1, (submodule_mem_lem_98 _).ge ⟨_, w.2.2.2, (congrFun (matrix_linear_eq_lem_8040 η) _).trans (f _ n.1.1 _).symm⟩⟩,
    Set.ext fun w => ⟨?_, fun m => ?_⟩, ?_, ?_⟩
  · rintro ⟨w, m, rfl⟩
    exact ⟨convexMeasureDef_106.le ⟨_, m.1, rfl⟩, log_sum_prod_exists_lem.le ⟨_, m.2, (f _ m.1.1 _).symm⟩⟩
  · obtain ⟨T, w⟩ := w
    obtain ⟨T, matrix_linear_le_lem_2040, rfl⟩ := convexMeasureDef_106.ge m.1
    obtain ⟨w, -, rfl⟩ := h_eq_hyp_850.2.ge ((p.2.1 _ _).1 m.2.1).2
    obtain ⟨w', polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := log_sum_prod_exists_lem.ge m.2
    obtain rfl := core_arithmetic_eq_lem_21100 η (core_arithmetic_le_lem_1400.trans (f _ matrix_linear_le_lem_2040.1 _))
    exact ⟨(T, w), ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩, rfl⟩
  · have n' := n1 n.1
    have sβ := ((h_eq_hyp_5744 g).2.1 β).1
    have h_step_hyp_31182 := SymplecticGroup.symplectic_det sβ
    have cp : CoreArithmeticNs3204 (combinatoricsGraphDef_32 β.1) (mvpoly_poly_coeff_ne_zero_lem l.1) (mvpoly_poly_coeff_ne_zero_lem 𝔩) := fun A => by
      rw [matrix_linear_iff_lem_1106 a n.1.2.1, matrix_linear_iff_lem_1106 a n'.2.1]
      refine ⟨?_, fun ⟨A', matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ => ?_⟩
      · rintro ⟨A, matrix_linear_le_lem_2040, rfl⟩
        exact ⟨_, (val_lt_lem_128 A).1 matrix_linear_le_lem_2040, (matrix_linear_mem_lem_1438 a i q).2 A (n.1.2.1 A matrix_linear_le_lem_2040)⟩
      · have core_arithmetic_le_lem_1400 := (OptimalSubvarieties.artin_galois_eq_lem_822 γ val_lt_lem_128 A').1 matrix_linear_le_lem_2040
        have h_step_hyp_51718 := SymplecticGroup.symplectic_det ((h_eq_hyp_5744 _).2.1 γ).1
        have := (matrix_linear_mem_lem_1438 a i q).2 _ (n.1.2.1 _ core_arithmetic_le_lem_1400)
        rw [OptimalSubvarieties.matrix_mem_lem_264, nonsing_inv_nonsing_inv _ h_step_hyp_51718] at core_arithmetic_le_lem_1400 this
        rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ h_step_hyp_51718, mul_nonsing_inv_cancel_right _ _ h_step_hyp_51718, polynomial_rings_le_lem_1078] at this
        refine ⟨_, core_arithmetic_le_lem_1400, ?_⟩
        have := congrArg (fun X => (combinatoricsGraphDef_32 β.1)⁻¹ * (X * combinatoricsGraphDef_32 β.1)) this
        simpa only [nonsing_inv_mul_cancel_right _ _ h_step_hyp_31182, nonsing_inv_mul_cancel_left _ _ h_step_hyp_31182] using this.symm
    have e1 := (((a.G.f.val_fld_6048 g _ sβ).2.2 _ _ cp).2.2 (OptimalSubvarieties.tau_2 z.1) n.1.1.2).2.2.2.2
    rw [← (h_eq_hyp_5744 g).1, ← (matrix_linear_mem_lem_1438 a i q).1 _ n.1.1] at e1
    have e2 := (matrix_linear_le_lem_1010 a n.1).2.1
    have matrix_linear_eq_lem_9940 := (matrix_linear_le_lem_1010 a n').2.1
    have matrix_linear_eq_lem_662 := (L _ (matrix_linear_exists_lem_1524 a d n).1).2.2.1
    rw [submodule_mem_lem_382 a n.1.2.1, submodule_mem_lem_382 a (by exact n'.2.1)]
    refine congrArg₂ _ (show OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ polynomial_rings_eq_lem_2 g r) (MatrixLinearNs2372.arithmeticAction γ.1 z.1) = _ by omega) (Eq.trans (congrArg (E.finrankDef_12 · _) ?_) matrix_linear_eq_lem_662)
    rw [mvpoly_poly_le_of_submodule_lem, mvpoly_poly_le_of_submodule_lem, Submodule.map_inf_eq_map_inf_comap]
    refine congrArg (fun V => Submodule.map _ (_ ⊓ V)) (Submodule.ext fun w => ?_)
    obtain ⟨w, w', rfl⟩ := abs_exists_lem_418 e w
    show core_arithmetic_le_lem_14 ℚ b ((submoduleDef_162 η *ᵥ MatrixLinearNs806.card_abs_prod_le_lem e w w') ∘ (e ∘ .inl)) ∈ mvpoly_poly_coeff_ne_zero_lem 𝔩 ↔ core_arithmetic_le_lem_14 ℚ b (MatrixLinearNs806.card_abs_prod_le_lem e w w' ∘ (e ∘ .inl)) ∈ mvpoly_poly_coeff_ne_zero_lem l.1
    rw [submoduleDef_162, k, MatrixLinearNs806.CoreArithmeticNs170.matrix_eq_lem_2328 _ Int.cast_zero, abs_eq_lem_874, tensorLiouvilleDef_136, tensorLiouvilleDef_136, cp,
      show combinatoricsGraphDef_32 β.1 * _ = _ * combinatoricsGraphDef_32 β.1 from t.map (Int.castRingHom ℚ) w, mul_nonsing_inv_cancel_right _ _ h_step_hyp_31182]
    rfl
  · rintro 𝔲 rfl
    exact Prod.ext (core_arithmetic_eq_lem_9248 γ val_lt_lem_128 (OptimalSubvarieties.tensor_liouville_prop_lem_220 a.G a.l i 𝔲 n.1.1)) abelian_heights_eq_lem_2914.symm

theorem matrix_surj_lt_lem (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → ConvexMeasureNs1494 c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → ConvexMeasureNs1494 c' R χ := by
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  refine ⟨c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1)), by positivity, fun f Q R χ s ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ e => ?_⟩
  have p : ∀ i, 0 < χ i := s.forall.2 complexAnalyticDef_38
  refine ⟨mvpoly_poly_coeff_eq_lem_76 fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, abelianHeightsDef_260, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ complexAnalyticDef_128 a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (complexAnalyticDef_66 (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le linear_recurrence_eq_lem_486) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem matrix_linear_eq_lem_10708 {n : ℕ} (P Q : CoreArithmeticNs1920 n ℝ) (u v : IsPolynomialRingsEqPred490 n ℝ) : u ⬝ᵥ (Pᵀ * Q * P) *ᵥ v = (P *ᵥ u) ⬝ᵥ Q *ᵥ P *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem matrix_linear_mem_lem_2632 (D : PolynomialRingsNs280) (y u v : IsPolynomialRingsEqPred490 D.n ℝ) : u ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ v =
    -(ad D.L ℝ u * ad D.L ℝ v).trace - 2 * (ad D.L ℝ u * ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)).trace := by
  rw [← matrix_linear_eq_lem_12614, ← matrix_linear_eq_lem_12614, PolynomialRingsNs280.exp_norm_exists_lem_6, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul, neg_add']
theorem matrix_linear_lt_lem_160 (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : MatrixLinearNs806.MatrixLinearStruct24 e) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧
    ∀ P P' (η : matrixLinearDef_768 E.n) y y', η.1 = MatrixLinearNs806.matrixLinearDef_486 e P.1 P'.1 → D.PolynomialRingsNs6 P c y → D'.PolynomialRingsNs6 P' c y' → E.PolynomialRingsNs6 η c' (MatrixLinearNs806.card_abs_prod_le_lem e y y') := by
  obtain ⟨c', p, k⟩ := matrix_surj_lt_lem (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine ⟨c', p, fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, MatrixLinearNs806.card_abs_prod_le_lem e χ χ', k e _ _ _ e.surjective
    ((funext matrix_linear_eq_lem_11444 : MatrixLinearNs806.card_abs_prod_le_lem e χ χ' ∘ e = _).symm ▸ ((witt_subspace_eq_lem_2272 _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩⟩
  obtain ⟨u, u', rfl⟩ := abs_exists_lem_418 e u
  obtain ⟨v, v', rfl⟩ := abs_exists_lem_418 e v
  have t : ∀ (A : CoreArithmeticNs1920 D.n ℝ) B, (MatrixLinearNs806.matrixLinearDef_486 e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, matrix_linear_eq_lem_4802]
  rw [(funext matrix_linear_eq_lem_11444 : MatrixLinearNs806.card_abs_prod_le_lem e u u' ∘ e = _), (funext matrix_linear_eq_lem_11444 : MatrixLinearNs806.card_abs_prod_le_lem e v v' ∘ e = _), fromBlocks_mulVec, matrix_linear_eq_lem_10708, q,
    MatrixLinearNs806.CoreArithmeticNs170.matrix_eq_lem_2328 _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, matrix_linear_eq_lem_10708, matrix_linear_mem_lem_2632, h.1, abs_eq_lem_874,
    MatrixLinearNs806.CoreArithmeticNs170.core_arithmetic_eq_of_matrix_lem_746, t]
  ring
section
variable {κ : Type} [Fintype κ] [DecidableEq κ]
theorem card_exists_lem_116 (F : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ) : LinearMap.trace ℝ _ F = ∑ p, ∑ q, F (single p q 1) p q := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (stdBasis ℝ κ κ), trace, Fintype.sum_prod_type]
  simp only [diag, LinearMap.toMatrix_apply, stdBasis_eq_single]
  simp [stdBasis]
theorem sumDef_8 (A B : Matrix κ κ ℝ) (i j p q) : (A * (single i j (1 : ℝ) * B)) p q = A p i * B j q := by
  simp [mul_apply, single, ite_and]
omit [DecidableEq κ] in
theorem tensorKronecker (S S' Q : Matrix κ κ ℝ) :
    (fun p : κ × κ => S p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = (Sᵀ * (Q * S' * Qᵀ)).trace := by
  rw [show kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = fun p => (Q * S' * Qᵀ) p.1 p.2 from funext fun p => by
    simp only [mulVec, dotProduct, mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, kroneckerMap_apply, transpose_apply,
      mul_right_comm], dotProduct, Fintype.sum_prod_type_right]
  rfl
end
section
variable {g n : ℕ} {L : MatrixMatrixSumStruct n} {b : Fin n → AbelianHeightsNs14 g ℤ}
theorem matrix_linear_eq_lem_11198 {R : Type} [CommRing R] {A : AbelianHeightsNs14 g R} (h : PolynomialRingsNs660 A) : Aᵀ = J (Fin g) R * A * J (Fin g) R := by
  have j := J_squared (Fin g) R
  unfold PolynomialRingsNs660 at h
  have := congrArg (· * J (Fin g) R) h
  simp only [add_mul, mul_assoc, j, mul_neg, mul_one, zero_mul] at this
  rw [mul_assoc, neg_add_eq_zero.1 this]
theorem matrix_linear_eq_lem_3458 (h : ArtinGaloisFramesNs L b) (u v : IsPolynomialRingsEqPred490 n ℝ) : (ad L ℝ u * ad L ℝ v).trace = (2 * g + 2) * (core_arithmetic_le_lem_14 ℝ b u * core_arithmetic_le_lem_14 ℝ b v).trace := by
  obtain ⟨l, hl⟩ := (core_arithmetic_le_lem_14 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.lin_indep_inj_eq_lem_2)
  have j := J_squared (Fin g) ℝ
  have j' : ∀ X : AbelianHeightsNs14 g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, j, neg_one_mul]
  let pj : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ := (2 : ℝ)⁻¹ • (LinearMap.id + LinearMap.mulLeft ℝ (J (Fin g) ℝ) ∘ₗ
    LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap)
  have p : ∀ X, pj X = (2 : ℝ)⁻¹ • (X + J (Fin g) ℝ * (Xᵀ * J (Fin g) ℝ)) := fun _ => rfl
  have p1 : ∀ x, l (pj (core_arithmetic_le_lem_14 ℝ b x)) = x := fun x => by
    rw [p, matrix_linear_eq_lem_11198 (h.complexAnalyticDef_30 x), mul_assoc, mul_assoc, j', j, mul_neg, neg_neg, mul_one, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
    exact LinearMap.congr_fun hl x
  have p2 : ∀ X, core_arithmetic_le_lem_14 ℝ b (l (pj X)) = pj X := fun X => by
    obtain ⟨x, e⟩ := h.matrix_linear_exists_lem_398 (A := pj X) (by
      simp only [PolynomialRingsNs660, p, transpose_smul, transpose_add, transpose_mul, J_transpose, transpose_transpose, smul_mul_assoc, mul_smul_comm,
        add_mul, mul_add, mul_assoc, j', j, neg_mul, mul_neg, mul_one, neg_neg]
      module)
    rw [← e]; exact congrArg _ (LinearMap.congr_fun hl x)
  have e : toLin' (ad L ℝ u * ad L ℝ v) = (toLin' (ad L ℝ u * ad L ℝ v) ∘ₗ l ∘ₗ pj) ∘ₗ core_arithmetic_le_lem_14 ℝ b := LinearMap.ext fun x => congrArg _ (p1 x).symm
  have artinGaloisDef_970 := matrix_linear_eq_lem_11198 (h.complexAnalyticDef_30 u)
  have matrix_linear_le_lem_412 := matrix_linear_eq_lem_11198 (h.complexAnalyticDef_30 v)
  have z : (core_arithmetic_le_lem_14 ℝ b u).trace = 0 := by
    have := trace_transpose (core_arithmetic_le_lem_14 ℝ b u)
    rw [artinGaloisDef_970, trace_mul_comm, j', trace_neg] at this
    linarith
  rw [← trace_toLin'_eq, e, LinearMap.trace_comp_comm', card_exists_lem_116]
  simp only [LinearMap.comp_apply, toLin'_apply, ← mulVec_mulVec, h.matrix_linear_le_of_matrix_lem_2, p2]
  generalize core_arithmetic_le_lem_14 ℝ b u = A at *
  generalize core_arithmetic_le_lem_14 ℝ b v = B at *
  have t1 : ∀ A B : AbelianHeightsNs14 g ℝ, ∑ p : artinGaloisDef_1040 g, ∑ q : artinGaloisDef_1040 g, (A * (single p q (1 : ℝ) * B)) p q = A.trace * B.trace := fun A B => by
    simp only [sumDef_8, trace, diag, Finset.sum_mul_sum]
  have t2 : ∀ A B : AbelianHeightsNs14 g ℝ, ∑ p : artinGaloisDef_1040 g, ∑ q : artinGaloisDef_1040 g, (A * (single q p (1 : ℝ) * B)) p q = (A * Bᵀ).trace := fun A B => by
    simp only [sumDef_8]; rfl
  have k : ∀ X, A * (B * pj X - pj X * B) - (B * pj X - pj X * B) * A = (2 : ℝ)⁻¹ • (A * B * (X * 1) - A * (X * B) - B * (X * A) +
      1 * (X * (B * A)) + (A * B * J _ ℝ * (Xᵀ * J _ ℝ) - A * J _ ℝ * (Xᵀ * (J _ ℝ * B)) - B * J _ ℝ * (Xᵀ * (J _ ℝ * A)) +
        J _ ℝ * (Xᵀ * (J _ ℝ * B * A)))) := fun X => by
    simp only [p, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_sub, sub_mul, mul_assoc, mul_one, one_mul]
    module
  simp only [k]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, transpose_single, t1, t2, z]
  simp only [transpose_mul, J_transpose, artinGaloisDef_970, matrix_linear_le_lem_412, mul_assoc, j', j, neg_mul, mul_neg, neg_neg, mul_one, trace_neg, trace_mul_comm B A,
    trace_one, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring
theorem surj_exists_lem_8 (h : ArtinGaloisFramesNs L b) : ∃ (f : artinGaloisDef_1040 g × artinGaloisDef_1040 g → Fin n) (P : matrixLinearDef_768 n), f.Surjective ∧ (∀ χ : artinGaloisDef_1040 g → ℝ, ∃ χ' : Fin n → ℝ,
    χ' ∘ f = fun p => χ p.1 * χ p.2) ∧ ∀ m, core_arithmetic_le_lem_14 ℝ b (P.1.map Int.cast *ᵥ m) * J (Fin g) ℝ = of fun p q => m (f (p, q)) := by
  have j := J_squared (Fin g) ℤ
  have IsMatrixSumEqPred2 : ∀ i, (b i * J (Fin g) ℤ)ᵀ = b i * J (Fin g) ℤ := fun i => by
    rw [transpose_mul, J_transpose, matrix_linear_eq_lem_11198 (h.sp i), ← mul_assoc, ← mul_assoc, neg_mul, j, neg_neg, one_mul]
  let B : Matrix (Sym2 (artinGaloisDef_1040 g)) (Fin n) ℤ := of fun k i => Sym2.lift ⟨b i * J (Fin g) ℤ, fun p q => congrFun₂ (IsMatrixSumEqPred2 i) q p⟩ k
  have hB : ∀ (R : Type) [CommRing R] x p q, (B.map Int.cast *ᵥ x) s(p, q) = (core_arithmetic_le_lem_14 R b x * J (Fin g) R) p q := fun R _ x p q => by
    have e : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by ext (i | i) (j | j) <;> simp [J, one_apply]
    rw [MatrixLinearNs806.MatrixLinearNs812.witt_subspace_eq_lem_3044, Finset.sum_mul, Matrix.sum_apply, ← e, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_comm]
    exact congrArg (x i * ·) (congrFun₂ (Matrix.map_mul (L := b i) (M := J (Fin g) ℤ) (f := Int.castRingHom R)) p q)
  have ex : ∀ k : Sym2 (artinGaloisDef_1040 g), ∃ c, B *ᵥ c = Pi.single k 1 := fun k => by
    obtain ⟨S, s, e⟩ : ∃ S : AbelianHeightsNs14 g ℤ, Sᵀ = S ∧ ∀ p q, S p q = (Pi.single k 1 : _ → ℤ) s(p, q) :=
      ⟨of fun p q => (Pi.single k 1 : _ → ℤ) s(p, q), Matrix.ext fun p q => congrArg (Pi.single k 1 : _ → ℤ) Sym2.eq_swap, fun _ _ => rfl⟩
    obtain ⟨c, hc⟩ := h.artin_galois_eq_of_matrix_lem (-(S * J (Fin g) ℤ)) (by simp [PolynomialRingsNs660, s, J_transpose, mul_assoc])
    refine ⟨c, funext (Sym2.ind fun p q => (hB ℤ c p q).trans ?_)⟩
    rw [hc, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one, e]
  choose c hc using ex
  have complexAnalyticDef_134 : B * (of fun i k => c k i) = 1 := Matrix.ext fun k k' => (congrFun (hc k') k).trans (by rw [Pi.single_apply, one_apply])
  have IsCoreArithmeticLtPred24 : (of fun i k => c k i) * B = 1 := MatrixLinearNs806.MatrixLinearNs812.norm_exists_lem_136 fun x => h.inj (MatrixLinearNs806.MatrixLinearNs812.matrix_linear_eq_of_ideal_lem (w' := -J (Fin g) ℤ) (by rw [mul_neg, j, neg_neg])
    (Matrix.ext fun p q => by
      rw [← hB, ← hB]
      show (B *ᵥ _) _ = (B *ᵥ _) _
      rw [mulVec_mulVec, ← Matrix.mul_assoc, complexAnalyticDef_134, Matrix.one_mul, one_mulVec]))
  generalize (of fun i k => c k i) = C at complexAnalyticDef_134 IsCoreArithmeticLtPred24
  let e := indexEquivOfInv IsCoreArithmeticLtPred24 complexAnalyticDef_134
  refine ⟨fun p => e.symm s(p.1, p.2), ⟨C.submatrix id e, B.submatrix e id, by rw [submatrix_mul_equiv, IsCoreArithmeticLtPred24, submatrix_id_id],
    by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, complexAnalyticDef_134, submatrix_one_equiv]⟩,
    e.symm.surjective.forall.2 (Sym2.ind fun p q => ⟨(p, q), rfl⟩),
    fun χ => ⟨fun i => Sym2.lift ⟨fun p q => χ p * χ q, fun _ _ => mul_comm _ _⟩ (e i), funext fun p => by simp⟩,
    fun m => Matrix.ext fun p q => ?_⟩
  have : B.map (Int.cast : ℤ → ℝ) * C.map (Int.cast : ℤ → ℝ) = 1 :=
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [complexAnalyticDef_134]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
  rw [← hB, Units.val_mk, ← submatrix_map, submatrix_mulVec_equiv, Function.comp_id, mulVec_mulVec, this, one_mulVec]
  rfl
end
theorem matrix_linear_exists_lem_1314 (a : CoreArithmeticStruct268) {g : ℕ} {D : PolynomialRingsNs280} {b : Fin D.n → AbelianHeightsNs14 g ℤ} {π} (h : MatrixLinearNs1644 D b π) {c : ℝ} (hc : 0 < c) :
    ∃ (c' : ℝ) (P : matrixLinearDef_768 D.n), 0 < c' ∧ ∀ τ, MatrixLinearNs2372.CombinatoricsGraphNs10 c τ → D.PolynomialRingsNs6 P c' (π τ) := by
  obtain ⟨c₁, p₁, k₁⟩ := a.G.f.val_fld_4280 g c hc
  obtain ⟨c₂, p₂, k₂⟩ := matrix_surj_lt_lem (Fin D.n) (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := surj_exists_lem_8 h.toArtinGaloisFramesNs
  refine ⟨c₂, P, p₂, fun τ t => ⟨h.bij.1 t.1, ?_⟩⟩
  have w := (k₁ τ t).1
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.val_fld_214 _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.val_fld_574 g).1 τ t.1).1)
  have j' : ∀ X : AbelianHeightsNs14 g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [matrix_linear_eq_lem_10708, matrix_linear_mem_lem_2632, matrix_linear_eq_lem_3458 h.toArtinGaloisFramesNs, matrix_linear_eq_lem_3458 h.toArtinGaloisFramesNs, h.matrix_linear_le_of_matrix_lem_2, h.matrix_linear_le_of_matrix_lem_2, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from tensorKronecker (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, matrix_linear_eq_lem_11198 (h.complexAnalyticDef_30 _), J_transpose, MatrixLinearNs2372.matrixMatrixDef_250, h.artinGaloisDef_132 τ t.1]
  rw [h.artinGaloisDef_132 τ t.1] at j
  generalize core_arithmetic_le_lem_14 ℝ b (π τ) = Y at *
  generalize core_arithmetic_le_lem_14 ℝ b (_ *ᵥ u) = A
  generalize core_arithmetic_le_lem_14 ℝ b (_ *ᵥ v) = B
  have linear_recurrence_eq_lem_486 := congrArg (fun X => (A * (X * B)).trace) j
  have linear_recurrence_eq_lem_500 := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 ⊢
  linear_combination (-(g : ℝ) - 1) * (linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500)

theorem polynomial_rings_prop_lem_1074 (a : CoreArithmeticStruct268) {D : PolynomialRingsNs280} {P c c' z} (u : 0 < c') (v : c' ≤ c) : D.PolynomialRingsNs6 P c z → D.PolynomialRingsNs6 P c' z := fun ⟨m, χ, w⟩ =>
  ⟨m, χ, (a.G.f.val_fld_214 _ Unit _ _ χ (u.trans_le v) w).1 _ u v⟩
theorem matrix_linear_eq_lem_9840 (a : CoreArithmeticStruct268) {g r : ℕ} {c c' : ℝ} {T : ArtinGaloisNs1088 (g + r)} (u : 0 < c') (v : c' ≤ c) (h : OptimalSubvarieties.IsSubmoduleMatrixAbsLePred c T) : OptimalSubvarieties.IsSubmoduleMatrixAbsLePred c' T :=
  ⟨h.1, (a.G.f.val_fld_578 g).2.1 _ _ _ u v h.2.1, h.2.2⟩

theorem matrix_linear_eq_lem_976 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct132) : IsCoreArithmeticExistsPred226 := fun D D' E e h P P' _ hc =>
  let ⟨η, k⟩ := (y.lp D D' E e h).2.1 P P'
  let ⟨c', p, q⟩ := matrix_linear_lt_lem_160 a.G.f.val_fld_214 h hc
  ⟨η, c', p, fun z z' => q P P' η z z' k⟩

theorem matrix_linear_eq_lem_1456 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) : IsCoreArithmeticExistsPred430 := by
  rintro g r ⟨D, CoreArithmeticNs3580, E, _, π, e, s, p⟩ P c hc
  obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
  obtain ⟨c₁, P₁, p₁, k₁⟩ := matrix_linear_exists_lem_1314 a h hc
  obtain ⟨η, c₂, p₂, k₂⟩ := matrix_linear_eq_lem_976 a y CoreArithmeticNs3580 D E e p P₁ P _ (lt_min p₁ hc)
  obtain ⟨𝒞, f, k₃⟩ := x.mvpoly_poly_ne_zero_of_finrank_compact_lem D P c hc
  refine ⟨min c c₂, Prod.mk η '' 𝒞, lt_min hc p₂, f.image _, fun z m q => ?_⟩
  obtain ⟨t, u, v⟩ := k₃ _ q
  exact ⟨(η, t), ⟨t, u, rfl⟩, matrix_linear_eq_lem_9840 a (lt_min hc p₂) (min_le_left _ _) m, v, polynomial_rings_prop_lem_1074 a (lt_min hc p₂) (min_le_right _ _)
    (k₂ _ _ (polynomial_rings_prop_lem_1074 a (lt_min p₁ hc) (min_le_left _ _) (k₁ _ m.2.1)) (polynomial_rings_prop_lem_1074 a (lt_min p₁ hc) (min_le_right _ _) q))⟩

theorem coreArithmeticDef_1350 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) : IsComplexAnalyticExistsPred22 := fun g r B => by
  obtain ⟨c₀, p₀, k₀⟩ := a.G.red g
  obtain ⟨c₂, PP, p₂, k₂⟩ := x.red B.D
  have p := lt_min p₀ p₂
  choose c F p' f k using fun P => matrix_linear_eq_lem_1456 a x y g r B P _ p
  obtain ⟨c', p₃, k₃⟩ : ∃ c' : ℝ, 0 < c' ∧ ∀ P ∈ PP, c' ≤ c P := PP.eq_empty_or_nonempty.elim
    (fun e => ⟨1, one_pos, by simp [e]⟩) fun e => let ⟨P, _, u⟩ := PP.exists_min_image c e; ⟨c P, p' P, u⟩
  refine ⟨c', ⋃ P ∈ PP, F P, p₃, PP.finite_toSet.biUnion fun P _ => f P, fun z m => ?_⟩
  obtain ⟨γ, i, m'⟩ := (a.l.val_fld_1226 g r).2.2.2.2.2.2 c₀ k₀ _ m.1
  obtain ⟨δ, o, P, o', q⟩ := k₂ _ m.2
  obtain ⟨t, u, v1, v2, v3⟩ := k P (matrix_linear_eq_lem_120 γ δ z) (matrix_linear_eq_lem_9840 a p (min_le_left _ _) m') (polynomial_rings_prop_lem_1074 a p (min_le_right _ _) q)
  exact ⟨γ, i, δ, o, t, Set.mem_biUnion o' u, matrix_linear_eq_lem_9840 a p₃ (k₃ P o') v1, v2, polynomial_rings_prop_lem_1074 a p₃ (k₃ P o') v3⟩
end MixedShimura.D
