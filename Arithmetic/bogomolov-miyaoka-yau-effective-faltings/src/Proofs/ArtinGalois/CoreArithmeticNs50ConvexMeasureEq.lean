import Proofs.SchemesCurves.ArtinGaloisNs1182ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs1182ArtinGalois596

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open IntermediateField SmoothCurve ArtinGaloisNs1868.V

namespace ArtinGaloisNs1182

theorem convex_measure_eq_lem_3862 {E₀ N₀ E N k M : Type} [Field E₀] [PerfectField E₀] [Field N₀] [Field E] [Field N] [Field k]
    [Field M] [Algebra E₀ N₀] [Algebra E N] [Algebra k M] [Algebra E₀ E] [Algebra E k] [Algebra E₀ k]
    [IsScalarTower E₀ E k] [ha : Algebra.IsAlgebraic E₀ E] (hN : IsFunctionField E₀ N₀) {i : N₀ →+* N} {i' : N₀ →+* M}
    (h : ∀ a, i (algebraMap E₀ _ a) = algebraMap E _ (algebraMap E₀ E a)) (ht : adjoin E (Set.range i) = ⊤)
    (h' : ∀ a, i' (algebraMap E₀ _ a) = algebraMap k _ (algebraMap E₀ k a)) :
    ∃ θ : N →+* M, (∀ f, θ (i f) = i' f) ∧ ∀ a, θ (algebraMap E N a) = algebraMap k M (algebraMap E k a) := by
  let _ : Algebra N₀ N := i.toAlgebra
  let _ : Algebra E₀ N := ((algebraMap E N).comp (algebraMap E₀ E)).toAlgebra
  let _ : Algebra E₀ M := ((algebraMap k M).comp (algebraMap E₀ k)).toAlgebra
  have : IsScalarTower E₀ E N := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E₀ N₀ N := .of_algebraMap_eq fun a => (h a).symm
  have : IsScalarTower E₀ k M := .of_algebraMap_eq fun _ => rfl
  have := (core_arithmetic_eq_lem_1570.val_fld_4960 E₀ N₀ E N hN ha ht).1
  let f : N₀ →ₐ[E₀] M := { i' with commutes' := h' }
  let g : E →ₐ[E₀] M := (IsScalarTower.toAlgHom E₀ k M).comp (IsScalarTower.toAlgHom E₀ E k)
  exact ⟨(Algebra.pushoutDesc N f g fun _ _ => mul_comm _ _).toRingHom, Algebra.pushoutDesc_left N f g _,
    Algebra.pushoutDesc_right N f g _⟩

theorem split (h : CoreArithmeticNs50.ArtinGaloisNs8) {F E₀ : Type} (k : Type) [Field F] [Field E₀] [NumberField E₀] [Field k]
    [IsAlgClosed k] [CharZero k] [Algebra F E₀] [Algebra E₀ k] [Algebra.IsAlgebraic E₀ k] {P : Pair F} {m : ℕ}
    (τ : P.MatrixLinearNs30 E₀ m) : ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : CoreArithmeticNs2252 k M) (y : Fin m → CoreArithmeticNs226 k M),
    ArtinGaloisNs1868.V.genus k M = τ.C.genus ∧ Function.Injective y ∧ ∀ σ : SchemesCurvesNs10 m,
      σ.ConvexMeasureNs74 k (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E) (_ : NumberField E)
        (_ : Algebra F E) (τ : P.MatrixLinearNs30 E m),
          σ.ConvexMeasureNs74 E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = localRing (τ.y j).polynomial_rings_prop_lem_22} := by
  obtain ⟨C', p', i', e', hp', hg', hi', ht', matrix_linear_eq_zero_lem_1192, h_eq_hyp_4800⟩ := matrix_linear_eq_lem_478 (E' := k) τ.C
  obtain ⟨hF, -, hG, -⟩ := IsCombinatoricsGraphIffPred16 k C'
  have fn : CoreArithmeticNs2252 k C'.field := ⟨hF.1⟩
  obtain ⟨y, hy, hy'⟩ := polynomial_rings_eq_lem_5426 C'
  refine ⟨C'.field, inferInstance, inferInstance, fn, fun j => y (e' (τ.y j)), (finrank_mem_lem_8 h hG).trans hg', ?_,
    fun σ ⟨Φ⟩ => ?_⟩
  · let _ : Algebra F k := ((algebraMap E₀ k).comp (algebraMap F E₀)).toAlgebra
    have : IsScalarTower F E₀ k := .of_algebraMap_eq fun _ => rfl
    exact hy.comp (schemesCurvesDef_708 τ e' hp' matrix_linear_eq_zero_lem_1192).injective
  obtain ⟨s, hs, hΦ⟩ := abs_eq_lem_744 Φ ht'
  have := hs.to_subtype
  have fin : FiniteDimensional E₀ (adjoin E₀ s) :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have h_le_hyp_566 : s ⊆ adjoin E₀ s := subset_adjoin _ _
  generalize adjoin E₀ s = E at fin h_le_hyp_566
  have sum_exists_of_lin_indep_lem : NumberField E := .of_module_finite E₀ E
  let polynomial_rings_le_lem_80 : Algebra F E := ((algebraMap E₀ E).comp (algebraMap F E₀)).toAlgebra
  have : IsScalarTower F E₀ E := .of_algebraMap_eq fun _ => rfl
  obtain ⟨C, p, i, e, hp, -, hi, ht, he, hO⟩ := matrix_linear_eq_lem_478 (E' := E) τ.C
  obtain ⟨θ, h1, h2⟩ := convex_measure_eq_lem_3862 (IsCombinatoricsGraphIffPred16 E₀ τ.C).1 hi ht hi'
  refine ⟨E, inferInstance, sum_exists_of_lin_indep_lem, polynomial_rings_le_lem_80, schemesCurvesDef_708 τ e hp he, ?_⟩
  let _ : Algebra C.field C'.field := θ.toAlgebra
  have : IsScalarTower E C.field C'.field := .of_algebraMap_eq fun a => (h2 a).symm
  have r : Set.range i' ⊆ Set.range θ := by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, h1 f⟩
  obtain ⟨a, b, c⟩ := hΦ E.toSubfield θ.fieldRange h_le_hyp_566 r fun a ha => ⟨_, h2 ⟨a, ha⟩⟩
  refine artin_galois_prop_lem_596 (N := C.field) (IsCombinatoricsGraphIffPred16 E C).1 (top_unique (ht'.ge.trans (adjoin.mono _ _ _ r))) Φ
    (fun x => ⟨⟨_, a x⟩, rfl⟩) b c fun O O' o o' d => exists_congr fun j => ?_
  refine .trans ?_ (hO (τ.y j) O o).symm
  refine .trans ?_ ((h_eq_hyp_4800 (τ.y j) O' o').trans (forall_congr' fun f => by rw [← d, ← h1]; exact Iff.rfl))
  rw [← hy']
  exact ⟨fun z => z ▸ rfl, fun z => (ValuationSubring.toSubring_injective z).symm⟩

end ArtinGaloisNs1182

theorem artin_galois_eq_lem_3788 (h : CoreArithmeticStruct226) : PolynomialRingsNs920 := by
  rintro F _ _ P _ rfl
  obtain ⟨E₀, _, _, _, -, -, ⟨τ⟩⟩ := (coreArithmeticDef_1770 F P F).2
  have : Module.Finite F E₀ := .of_restrictScalars_finite ℚ F E₀
  let _ : Algebra E₀ (AlgebraicClosure ℚ) := (IsAlgClosed.lift : E₀ →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom.toAlgebra
  have : Algebra.IsAlgebraic E₀ (AlgebraicClosure ℚ) := .tower_top (K := ℚ) E₀
  rw [← ((core_arithmetic_eq_lem_21906 F E₀ P.C).2 τ.C τ.p τ.change).1]
  exact ArtinGaloisNs1182.split h.closure _ τ

end Arithmetic2.CoreArithmeticNs50
