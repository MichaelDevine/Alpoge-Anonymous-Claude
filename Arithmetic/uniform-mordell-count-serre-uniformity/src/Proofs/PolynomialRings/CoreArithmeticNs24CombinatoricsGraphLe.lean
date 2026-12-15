module
public import Proofs.ArtinGalois.CoreArithmeticNs24MvpolyPolyStruct188

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field
open Fintype (card)

namespace PolynomialRingsNs302

theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have coreArithmeticDef_2274 : id ≤ G := fun b =>
    calc b ≤ b + 2 := Nat.le_add_right b 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G b := hG.2 b
  exact Function.monotone_iterate_of_id_le coreArithmeticDef_2274 hij b

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end PolynomialRingsNs302

open PolynomialRingsNs302 in
theorem polynomial_rings_eq_lem_7282 : IsArtinGaloisEqPred10 := by
  intro G hG witt_subspace_eq_of_mvpoly_poly_lem_350 g σ ν F _ _ _ _ _ S X c' x' c x hS mvpoly_poly_submodule_exists_lem_6 h_lin_indep_not_hyp
  let E : ArtinGaloisNs758 := ⟨X.K, S.U ⊕ S.T, S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl), hS.indep⟩
  have sumDef_588 : E.ConvexMeasureNs1988 (G g) (x' ∘ .inl) := by
    refine ⟨?_, ?_, fun l => hS.size.2.1 (.inl l)⟩
    · have := hS.card_le
      change card (S.U ⊕ S.T) ≤ G g
      omega
    · have h1 : card σ ≤ card (σ ⊕ ν) := by rw [Fintype.card_sum]; omega
      have := hS.card_le
      omega
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.1 E (G g) σ (x' ∘ .inl) sumDef_588 h_lin_indep_not_hyp
  refine ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 (combinatorics_graph_le_lem_1586 hG (by norm_num : 2 ≤ 10) g) h_step_hyp_60686, ?_⟩
  have h' : aeval (Sum.elim c' x') (rename (Sum.inr ∘ Sum.inl : σ → S.γ ⊕ (σ ⊕ ν)) H) = 0 := by
    rw [aeval_rename]
    exact h_step_hyp_45232
  have := mvpoly_poly_submodule_exists_lem_6 _ h'
  rw [aeval_rename] at this
  exact this

end Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
