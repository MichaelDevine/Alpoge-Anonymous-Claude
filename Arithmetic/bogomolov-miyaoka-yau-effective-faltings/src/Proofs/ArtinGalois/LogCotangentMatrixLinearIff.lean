module
public import Proofs.MatrixLinear.LogCotangentSumMem2000
public import Proofs.PolynomialRings.LogCotangentMatrixLinearEq
public import Proofs.PolynomialRings.LogCotangentCombinatoricsGraphLe
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialRingsNs946
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem matrix_linear_iff_lem_602 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize g y a) : AlgOfSize g (y ∘ e) a := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_ne_zero_hyp_280 ?_, h_step_hyp_60686.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end PolynomialRingsNs946

open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs946 in
theorem artin_galois_eq_lem_1392 : PolynomialRingsNs946 := by
  intro h_ne_zero_hyp_1314 G G' hG hT h_eq_hyp_9156 g k _ _ θ r ι _ ρ hρ ω PolynomialRingsNs712 hS hC hD K _ _ _ o ξ hξ
  obtain ⟨Φ₀⟩ := h_ne_zero_hyp_1314 k r ι ρ hρ ω PolynomialRingsNs712 hS hC K o ξ hξ
  obtain ⟨Φ, a, ha⟩ := matrix_linear_exists_lem_516 Φ₀
  obtain ⟨m, T, hgm, h_le_hyp_11988, h_le_hyp_12414, log_height_finrank_log_le_lem_8⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_2 hG h_eq_hyp_9156 hρ hD hξ
  have hmono : ∀ i ≤ 50, G^[i] m ≤ G' g := fun i hi => (combinatorics_graph_le_lem_1586 hG hi m).trans h_le_hyp_11988
  have h_le_hyp_13138 : g ≤ G' g := hgm.trans ((combinatorics_graph_le_lem_1332 hG m).trans (hmono 1 (by omega)))
  haveI : IsEmpty (∅ : Finset Unit) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  let e : ((∅ : Finset Unit) ⊕ T) ≃ T := Equiv.emptySum _ _
  have h_supp_mem_hyp_54 : polynomialRingsDef_1208 (fun _ : Unit => θ) ∅ ξ T = (fun t : T => ξ t) ∘ e := by
    funext x
    rcases x with x | x
    · exact isEmptyElim x
    · rfl
  refine ⟨Φ, T, ?_, ?_, ?_, ⟨a, ha⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩
  · show IntermediateField.adjoin ℚ (Set.range fun _ : Unit => θ) = ⊤
    rw [Set.range_const]
    exact hD.1
  · have h_step_hyp_53530 := hD.2.2.2.1
    have hgg := hD.2.2.2.2.2.1
    have h1 := polynomial_rings_le_lem_640 hG m
    have h2 : G m ≤ G' g := by simpa using hmono 1 (by omega)
    simp only [Fintype.card_unit]
    omega
  · intro a' b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a' b l
    let f : Option (Fin (r + 1)) → Unit ⊕ Fin (r + 1) := fun x => x.elim (Sum.inl ()) Sum.inr
    refine ⟨rename f q, Bounded2.mono h_le_hyp_13138 (Bounded2.rename f hq), ?_⟩
    rw [← hqp, aeval_rename]
    unfold GeneratedCotangent.specialise
    refine congrArg (fun v => aeval v q) ?_
    funext x
    cases x <;> rfl
  · rw [h_supp_mem_hyp_54]
    exact h_le_hyp_12414.1.comp e e.injective
  · intro j
    obtain ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, (h_step_hyp_38966.rename _).mono h_le_hyp_13138, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      exact h_step_hyp_47262
  · rw [h_supp_mem_hyp_54]
    exact matrix_linear_iff_lem_602 e ((log_height_finrank_log_le_lem_8 l).mono (by simpa using hmono 0 (by omega)))
  · rw [h_supp_mem_hyp_54]
    exact matrix_linear_iff_lem_602 e ((polynomial_rings_prop_of_mvpoly_poly_lem_1024 hG hT.1 hD Φ ha h_le_hyp_12414 hgm log_height_finrank_log_le_lem_8 i l).mono (hmono 10 (by omega)))

end Corollaries.LogCotangent
