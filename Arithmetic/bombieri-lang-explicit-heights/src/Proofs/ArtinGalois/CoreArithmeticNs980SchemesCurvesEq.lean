module
public import Proofs.CoreArithmetic.CoreArithmeticNs980CoreArithmetic200

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
open Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2966

private theorem schemes_curves_eq_of_mvpoly_poly_lem {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (P : MvPolynomial σ ℤ) : MvPolynomial.aeval (f ∘ v) P = f (MvPolynomial.aeval v P) := by
  have h := congrArg (fun ψ => ψ P) (MvPolynomial.comp_aeval (R := ℤ) v f.toIntAlgHom)
  change MvPolynomial.aeval (fun i => f (v i)) P = _
  simpa using h.symm

theorem matrix_linear_iff_of_inj_lem_10 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    (g : ℕ) (y : τ → K) (x : K) : AlgOfSize g (f ∘ y) (f x) ↔ AlgOfSize g y x := by
  have core_arithmetic_eq_lem_15176 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  unfold AlgOfSize Exceptional
  simp only [core_arithmetic_eq_lem_15176, schemes_curves_eq_of_mvpoly_poly_lem, map_eq_zero_iff f hf]

theorem artin_galois_eq_lem_6726 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (u : Fin s → K) : abelianHeightsDef_608 D' (f ∘ u) = f (abelianHeightsDef_608 D u) := by
  unfold abelianHeightsDef_608
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [hD, map_div₀]

theorem artin_galois_eq_lem_1358 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (τ : Fin s → K) (b : Fin s) (u : K) : coreArithmeticDef_200 D' (f ∘ τ) b (f u) = f (coreArithmeticDef_200 D τ b u) := by
  unfold coreArithmeticDef_200
  rw [map_div₀, ← artin_galois_eq_lem_6726 f D D' hD, ← artin_galois_eq_lem_6726 f D D' hD, Function.comp_update]

end ArtinGaloisNs2966

open ArtinGaloisNs2966 in
theorem artin_galois_eq_lem_5924 : IsCoreArithmeticEqPred2932 := by
  intro hlift G hbound E g s γ _ c D τ b hc hτ O hO strict hgen x hx hxs
  let ι := algebraMap E.K (AlgebraicClosure E.K)
  let φ : E.K →ₐ[ℚ] AlgebraicClosure E.K := (Algebra.ofId E.K (AlgebraicClosure E.K)).restrictScalars ℚ
  have hι : Function.Injective ι := ι.injective
  let E' : ArtinGaloisNs758 := ⟨AlgebraicClosure E.K, E.τ, ι ∘ E.y, E.indep.map' (f := φ) hι⟩
  have : IsAlgClosed E'.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure E.K))
  choose D' hD' using fun a => hlift E.K (D a)
  have h_step_hyp_3166 : gen (ι ∘ c) = (gen c).map φ := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hmem : ∀ z : gen c, ι z ∈ gen (ι ∘ c) := fun z => by
    rw [h_step_hyp_3166]
    exact (IntermediateField.mem_map _).2 ⟨z, z.2, rfl⟩
  let ψ : gen c →+* gen (ι ∘ c) := (ι.comp (algebraMap (gen c) E.K)).codRestrict (gen (ι ∘ c)) hmem
  have hψ : Function.Injective ψ := fun z w h => Subtype.ext (hι (congrArg Subtype.val h))
  have halg : IsAlgebraic (gen (ι ∘ c)) (ι x) := hx.ringHom_of_comp_eq ψ ι hψ (by ext z; rfl)
  have sumDef_588 : E'.ConvexMeasureNs1988 g (ι ∘ c) := ⟨hc.1, hc.2.1, fun l => (matrix_linear_iff_of_inj_lem_10 ι hι g E.y (c l)).2 (hc.2.2 l)⟩
  have h_step_hyp_5298 : abelianHeightsDef_608 D' (ι ∘ τ) ≠ 0 := by
    rw [artin_galois_eq_lem_6726 ι D D' hD']
    exact (map_ne_zero ι).2 hτ
  have h_step_hyp_47216 : ∀ f ∈ gen (ι ∘ c), AlgOfSize (G g) E'.y f →
      IsValLePred16 O strict (coreArithmeticDef_200 D' (ι ∘ τ) b f) f := by
    intro f hf matrix_eq_lem_1888
    rw [h_step_hyp_3166] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := (IntermediateField.mem_map _).1 hf
    change AlgOfSize _ (ι ∘ E.y) (ι f₀) at matrix_eq_lem_1888
    change IsValLePred16 O strict (coreArithmeticDef_200 D' (ι ∘ τ) b (ι f₀)) (ι f₀)
    rw [artin_galois_eq_lem_1358 ι D D' hD']
    exact hgen f₀ hf₀ ((matrix_linear_iff_of_inj_lem_10 ι hι _ E.y f₀).1 matrix_eq_lem_1888)
  have key := hbound E' O g s γ (ι ∘ c) D' (ι ∘ τ) b hO sumDef_588 h_step_hyp_5298 strict h_step_hyp_47216 (ι x) halg
    ((matrix_linear_iff_of_inj_lem_10 ι hι g E.y x).2 hxs)
  rwa [artin_galois_eq_lem_1358 ι D D' hD'] at key

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
