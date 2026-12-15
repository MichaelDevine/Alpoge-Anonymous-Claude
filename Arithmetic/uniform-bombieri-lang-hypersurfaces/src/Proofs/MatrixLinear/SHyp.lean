import Proofs.PolynomialRings.SMvpolyPolyFinrank
import Proofs.MatrixLinear.ArtinGaloisNs2656MvpolyPolySubmodule
import Proofs.PolynomialRings.SOpt
import Proofs.PolynomialRings.SAbelianHeightsLe
import Proofs.MatrixLinear.SIndicator
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.MatrixLinearNs970.S
open MvPolynomial IntermediateField Set Module GT
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem hyp {n : ℕ} {w : Option (Fin n) → L} (tb : IsTranscendenceBasis k (w ∘ some)) :
    ∃ R : MvPolynomial (Fin (n + 1)) k, aeval (w ∘ finSuccEquiv n) R = 0 ∧ ∀ P, aeval (w ∘ finSuccEquiv n) P = 0 → R ∣ P := by
  have primeSpectrumIdealPrimeSpectrumDef_10 : (fun o : Option (Fin n) => o.elim (w none) (w ∘ some)) = w := funext (by rintro (_ | _) <;> rfl)
  have sum_le_lem_288 : ¬ AlgebraicIndependent k w := fun i => (tb.1.option_iff_transcendental (w none)).1 (primeSpectrumIdealPrimeSpectrumDef_10.symm ▸ i) (tb.isAlgebraic.1 _)
  obtain ⟨R, z, p⟩ := (RingHom.ker_isPrime (aeval (R := k) w)).exists_mem_prime_of_ne_bot (mt algebraicIndependent_iff_ker_eq_bot.2 sum_le_lem_288)
  have a := UniformPoints2.PolynomialRingsNs558.S.card_abs_prod_le_lem (a := w none) tb.1 p (primeSpectrumIdealPrimeSpectrumDef_10.symm ▸ z)
  rw [primeSpectrumIdealPrimeSpectrumDef_10] at a
  refine ⟨rename (finSuccEquiv n).symm R, ?_, fun P u => ?_⟩
  · rw [aeval_rename, Function.comp_assoc, Equiv.self_comp_symm]; exact z
  · have := map_dvd (rename (finSuccEquiv n).symm) (a.1 (rename (finSuccEquiv n) P) (by rwa [aeval_rename]))
    rwa [rename_rename, Equiv.symm_comp_self, rename_id_apply] at this
theorem matrixDef_8 {n : ℕ} (D : Fin n → Derivation k L L) (j : ℕ) (g : L) : Regular2 D j g ↔ g ∈ UniformBounds.CombinatoricsGraphNs470 D j := by
  refine ⟨fun h => UniformBounds.submodule_iff_lem_30.2 fun O o => ?_, fun h O o o' => ?_⟩
  · obtain ⟨a, u, e⟩ := h O o.1 o.2
    refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
    rw [one_mul, ← map_pow]
    exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩
  · obtain ⟨u, hu, l⟩ := UniformBounds.submodule_iff_lem_30.1 h O ⟨o, o'⟩
    rw [one_mul, ← map_pow] at l
    obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨a, fun i => ⟨u i, hu i⟩, e.symm⟩
theorem convexMeasureDef_126 (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) : UniformPoints2.S.IsPrimeLePred116 := by
  intro va IsMvpolyPolyCardExistsPred10 k L _ _ _ _ _ n v z D gt tb matrixLinearDef_510 ev
  have polynomial_rings_iff_lem_218 : UniformBounds.ArtinGaloisNs1316 z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun matrixLinearDef_510 a) b).trans Matrix.one_apply⟩
  have sp : ∀ j, Submodule.span k {g | Regular2 D j g} = UniformBounds.CombinatoricsGraphNs470 D j := fun j => by
    rw [show {g | Regular2 D j g} = (UniformBounds.CombinatoricsGraphNs470 D j : Set L) from Set.ext (matrixDef_8 D j), Submodule.span_eq]
  have lv := matrix_linear_eq_lem_10882 k L gt.1 (Fin n) z D polynomial_rings_iff_lem_218
  have : SetLike.GradedMonoid (UniformBounds.CombinatoricsGraphNs470 D) :=
    { one_mem := (matrixDef_8 D 0 1).1 fun O _ _ => ⟨1, fun _ => 1, by rw [pow_zero, mul_one]; rfl⟩
      mul_mem := fun i j _ _ a b => (lv i).2.1 j (Submodule.mul_mem_mul a b) }
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (n + 12) := ⟨_, rfl⟩
  obtain ⟨g, matrixLinearDef_936, a, w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := UniformPoints2.MatrixLinearNs2494.S.linear_recurrence_le_lem gt.1 tb (va n k L z D gt.1 UniformBounds.ArtinGaloisNs2656.polynomial_rings_eq_lem_2166 tb matrixLinearDef_510 gt m hm.ge)
    fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  simp only [sp] at complexAnalyticDef_128
  obtain ⟨R, z, h⟩ := hyp abelianHeightsDef_260
  have d := abelian_heights_le_lem_14 hm (deg_ne_lem (hm ▸ Nat.two_pow_pos _) _ h (UniformBounds.CombinatoricsGraphNs470 D) (fun j => (lv j).1) (ev.mono fun j u => by rwa [sp] at u) matrixLinearDef_936 ((matrixDef_8 D m g).1 a) fun i => complexAnalyticDef_128 _)
  have f := IsMvpolyPolyCardExistsPred10 k L (n + 1) R.totalDegree _ (w ∘ finSuccEquiv n) ⟨{R}, fun A e => (congrArg _ e).le, rfl⟩ (gen z h)
    (by rwa [(finSuccEquiv n).surjective.range_comp])
  have l := (Nat.cast_le (α := ℕ∞)).2 (Nat.pow_le_pow_right two_pos d)
  exact ⟨f.1.trans l, fun W _ _ q => (f.2 W q).trans l⟩
end UniformPoints2.MatrixLinearNs970.S
