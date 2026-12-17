module
public import Proofs.NumberField.NumberFieldDerivationAlgHom

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs6476

private theorem aeval_eq_of_mvpoly_lem_4 {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (P : MvPolynomial σ ℤ) : MvPolynomial.aeval (f ∘ v) P = f (MvPolynomial.aeval v P) := by
  have h := congrArg (fun ψ => ψ P) (MvPolynomial.comp_aeval (R := ℤ) v f.toIntAlgHom)
  change MvPolynomial.aeval (fun i => f (v i)) P = _
  simpa using h.symm

theorem iff_of_ring_hom_lem_31 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    (g : ℕ) (y : τ → K) (x : K) : aux_sym_9536 g (f ∘ y) (f x) ↔ aux_sym_9536 g y x := by
  have aux_sym_6589 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  unfold aux_sym_9536 aux_sym_6190
  simp only [aux_sym_6589, aeval_eq_of_mvpoly_lem_4, map_eq_zero_iff f hf]

theorem eq_of_derivation_ring_hom_lem_23 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (u : Fin s → K) : aux_sym_7846 D' (f ∘ u) = f (aux_sym_7846 D u) := by
  unfold aux_sym_7846
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [hD, map_div₀]

theorem eq_of_derivation_ring_hom_lem_4 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (τ : Fin s → K) (b : Fin s) (u : K) : derivationDef_7 D' (f ∘ τ) b (f u) = f (derivationDef_7 D τ b u) := by
  unfold derivationDef_7
  rw [map_div₀, ← eq_of_derivation_ring_hom_lem_23 f D D' hD, ← eq_of_derivation_ring_hom_lem_23 f D D' hD, Function.comp_update]

end AuxNs6476

open AuxNs6476 in
theorem aux_lem_18961 : auxDef_13612 := by
  intro hlift G hbound E g s γ _ c D τ b hc hτ O hO strict hgen x hx hxs
  let ι := algebraMap E.K (AlgebraicClosure E.K)
  let φ : E.K →ₐ[ℚ] AlgebraicClosure E.K := (Algebra.ofId E.K (AlgebraicClosure E.K)).restrictScalars ℚ
  have hι : Function.Injective ι := ι.injective
  let E' : AuxNs1828 := ⟨AlgebraicClosure E.K, E.τ, ι ∘ E.y, E.indep.map' (f := φ) hι⟩
  have : IsAlgClosed E'.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure E.K))
  choose D' hD' using fun a => hlift E.K (D a)
  have h_step_2740 : gen (ι ∘ c) = (gen c).map φ := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hmem : ∀ z : gen c, ι z ∈ gen (ι ∘ c) := fun z => by
    rw [h_step_2740]
    exact (IntermediateField.mem_map _).2 ⟨z, z.2, rfl⟩
  let ψ : gen c →+* gen (ι ∘ c) := (ι.comp (algebraMap (gen c) E.K)).codRestrict (gen (ι ∘ c)) hmem
  have hψ : Function.Injective ψ := fun z w h => Subtype.ext (hι (congrArg Subtype.val h))
  have halg : IsAlgebraic (gen (ι ∘ c)) (ι x) := hx.ringHom_of_comp_eq ψ ι hψ (by ext z; rfl)
  have aux_sym_9871 : E'.AuxStruct302 g (ι ∘ c) := ⟨hc.1, hc.2.1, fun l => (iff_of_ring_hom_lem_31 ι hι g E.y (c l)).2 (hc.2.2 l)⟩
  have h_step_4656 : aux_sym_7846 D' (ι ∘ τ) ≠ 0 := by
    rw [eq_of_derivation_ring_hom_lem_23 ι D D' hD']
    exact (map_ne_zero ι).2 hτ
  have h_step_41736 : ∀ f ∈ gen (ι ∘ c), aux_sym_9536 (G g) E'.y f →
      auxDef_5839 O strict (derivationDef_7 D' (ι ∘ τ) b f) f := by
    intro f hf aux_sym_6822
    rw [h_step_2740] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := (IntermediateField.mem_map _).1 hf
    change aux_sym_9536 _ (ι ∘ E.y) (ι f₀) at aux_sym_6822
    change auxDef_5839 O strict (derivationDef_7 D' (ι ∘ τ) b (ι f₀)) (ι f₀)
    rw [eq_of_derivation_ring_hom_lem_4 ι D D' hD']
    exact hgen f₀ hf₀ ((iff_of_ring_hom_lem_31 ι hι _ E.y f₀).1 aux_sym_6822)
  have key := hbound E' O g s γ (ι ∘ c) D' (ι ∘ τ) b hO aux_sym_9871 h_step_4656 strict h_step_41736 (ι x) halg
    ((iff_of_ring_hom_lem_31 ι hι g E.y x).2 hxs)
  rwa [eq_of_derivation_ring_hom_lem_4 ι D D' hD'] at key

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
