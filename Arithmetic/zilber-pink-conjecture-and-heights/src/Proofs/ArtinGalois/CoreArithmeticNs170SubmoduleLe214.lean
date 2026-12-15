import Proofs.PolynomialRings.CoreArithmeticNs170MatrixLinearEq
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.CoreArithmeticNs170
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 AlgebraicNumbers)
open PureShimura.MatrixLinearNs806.ArtinGaloisNs1886 (matrix_linear_iff_lem_232 core_arithmetic_eq_lem_20128)
variable {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {y' : IsPolynomialRingsEqPred490 D'.n ℝ}

theorem submodule_le_lem_214 : D.CombinatoricsGraphNs366 y ↔ y ∈ D.X ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, CoreArithmeticNs3214 D y (φ ∘ y) := and_congr_right fun h => by
  refine ⟨fun c φ => (matrix_linear_iff_lem_232 h).1 (matrix_linear_iff_lem_1120.2 fun x a => Submodule.span_eq_bot.1 c _ ⟨x, a, _, matrix_linear_iff_lem_1258.1 (matrix_linear_eq_lem_13516 h).2.2 φ, rfl⟩),
    fun c => Submodule.span_eq_bot.2 ?_⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  have : D.submoduleDef_14 y ≤ D.cen (D.submoduleDef_14 y) := sInf_le ⟨fun z b w c => matrix_linear_iff_lem_1120.2 fun x a => by
    rw [matrix_linear_eq_lem_128, matrix_linear_iff_lem_1120.1 b x a, matrix_linear_iff_lem_1120.1 c x a, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero], matrix_linear_iff_lem_1258.2 fun φ => (matrix_linear_iff_lem_232 h).2 (c φ)⟩
  exact matrix_linear_iff_lem_1120.1 (this b) x a
theorem artin_galois_iff_lem_672 (h : MatrixLinearStruct24 e) : E.CombinatoricsGraphNs366 (card_abs_prod_le_lem e y y') ↔ D.CombinatoricsGraphNs366 y ∧ D'.CombinatoricsGraphNs366 y' := by
  simp only [submodule_le_lem_214, h.2.1, matrix_linear_eq_lem_12088, polynomial_rings_iff_lem_450 h, forall_and]
  exact and_and_and_comm
theorem matrix_linear_exists_lem_312 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (C : D.LinearRecurrenceNs6) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) (h : D.CombinatoricsGraphNs366 y) (i j) :
    C.θ M y i / C.θ M y j ∈ AlgebraicNumbers := by
  have c : Countable AlgebraicNumbers := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ AlgebraicNumbers) => mem_algebraicClosure_iff.1 a).to_subtype
  have a : _ ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 ((artinGaloisDef_260 AlgebraicNumbers c).2.1 (C.θ M y i / C.θ M y j)
    (((abs_subset_lem D).1.image fun z => C.θ M z i / C.θ M z j).mono (by
      rintro _ ⟨σ, s, rfl⟩
      obtain ⟨a, b⟩ := C.ex M σ p d (s _ (mem_algebraicClosure_iff.2 (C.base M p d).2))
      obtain ⟨z, u, m, k⟩ := a y h.1
      exact ⟨z, (matrix_linear_eq_lem_12148 D C σ y z u m h).1, (core_arithmetic_eq_lem_20128 (b _ _ _ m k).2.2 i j).trans (map_div₀ σ _ _).symm⟩)))
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at a
  obtain ⟨z, a⟩ := a
  exact a ▸ z.2
theorem abs_mem_lem_56 (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_5530 : F.ArtinGaloisNs2432) (abs_subset_lem : F.IsAbsMemPred16) {U : MatrixLinearNs1520 D.n} (o : D.ArtinGaloisNs1668 U y) (c : D.CombinatoricsGraphNs366 y) :
    D.submoduleAbsDef U y ⊆ closure {x ∈ D.submoduleAbsDef U y | D.CombinatoricsGraphNs366 x} := by
  obtain ⟨a, b⟩ := (val_fld_5530 D U y).2 o
  rw [((abs_subset_lem D).2.1 y c.1).1 c] at b
  rw [((val_fld_3436 D U y o).2.1 _ (abelian_heights_eq_lem_404 a) fun x s => ⟨s.1, WittSubspaceNs26.submodule_iff_lem_134 le_sup_left s.2⟩).2 (by omega)]
  intro x s
  rw [← WittSubspaceNs26.closed_eq_lem_28 s.2]
  exact (abs_subset_lem D).2.2 _ x (((val_fld_5530 D _ y).1 a).1 x s)

theorem absDef_2 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_5530 : F.ArtinGaloisNs2432) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (base : IsConvexMeasureEqPred2)
    (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (alg : ArtinGaloisStruct436) (polynomial_rings_eq_lem_6206 : IsMatrixLinearIffPred40) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) : IsMatrixLinearExistsPred224 := by
  intro D D' E e h C C' M U α G y y₁ p d r g
  have t := (((complex_analytic_eq_lem_166 D D' E e h).2.2 U α G g).2.2 y y₁).2 r
  have k := polynomial_rings_eq_lem_6206 D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨s, θ, 𝒯, b⟩ := base E M p d
  have z := fun W => (polynomial_rings_eq_lem_776 E M _ θ 𝒯 p d b W).trans (k W)
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := alg E M _ θ 𝒯 p d b G _ t.1
  refine ⟨⟨(z _).1 a1, a2, fun Y Z i j => a3 Y Z ((z _).2 i) ((z _).2 j)⟩, fun c c' => (linear_recurrence_eq_lem_320 _ _ E.X _).2 _ _
    {x ∈ E.submoduleAbsDef G (card_abs_prod_le_lem e y y₁) | E.CombinatoricsGraphNs366 x} (fun x a => WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ a.1) (fun x a => ?_) fun f hf linear_recurrence_eq_lem_96 => ?_⟩
  · obtain ⟨x, x', rfl⟩ := abs_exists_lem_418 e x
    obtain ⟨m, m'⟩ := (artin_galois_iff_lem_672 h).1 a.2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne x m.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ((C'.base M p d).1.model.ne x' m'.1)
    simp only [MatrixLinearNs2372.F.linear_recurrence_le_lem, polynomial_rings_eq_lem_6248, mul_div_mul_comm]
    exact ⟨fun q => mul_ne_zero hi hj (congrFun q (i, j)), fun _ _ =>
      mul_mem (matrix_linear_exists_lem_312 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 C p d m _ _) (matrix_linear_exists_lem_312 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 C' p d m' _ _)⟩
  · obtain ⟨⟨S, s1, s2⟩, o⟩ := (k {x ∈ E.X | f x = 0}).2 ⟨{f}, Set.singleton_subset_iff.2 hf, by simp⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact (o.subset ⟨γ, a, x, s2.symm.subset ⟨b.1, fun q hq => Set.EqOn.of_subset_closure (g := fun _ => 0)
      (fun w m => (s2.subset ⟨m.1.1, linear_recurrence_eq_lem_96 w m⟩).2 q hq) (((ho E).2.1 q (s1 hq).1).1.mono fun _ => And.left) continuousOn_const
      (fun _ => And.left) (abs_mem_lem_56 val_fld_3436 val_fld_5530 abs_subset_lem t.1 ((artin_galois_iff_lem_672 h).2 ⟨c, c'⟩)) b⟩, rfl⟩).2

end PureShimura.MatrixLinearNs806.CoreArithmeticNs170
