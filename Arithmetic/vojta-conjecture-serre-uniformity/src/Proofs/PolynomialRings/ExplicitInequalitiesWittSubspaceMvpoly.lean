import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164
import Proofs.PolynomialRings.PolynomialRingsNs52WittSubspaceMvpolyPart3

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField AbcStatement Arithmetic2.V Arithmetic2.V.CombinatoricsGraphNs30 Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.PolynomialRingsNs1570
open Fintype (card)

namespace PolynomialRingsNs1570

theorem witt_subspace_prop_of_mvpoly_poly_lem_30 (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceStruct50) {γ σ ν ζ φ : Type} {𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {e B B' : ℕ} {δ C r ρ : ℝ} (hB : B ≤ B') (h : IsMvpolyPolyPropPred164 𝒜 I e B δ C r ρ) :
    IsMvpolyPolyPropPred164 𝒜 I e B' δ C r ρ :=
  fun F _ _ J c t ϑ a b hs => h F J c t ϑ a b ((((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 B).2.2 B' hB).trans hs)

end PolynomialRingsNs1570

open PolynomialRingsNs1570 in
theorem polynomial_rings_eq_lem_988 : PolynomialRingsNs1570 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C r _ hn measurableDef_2 forms hsum hcs hδ hC hr
  have hG := hL.1
  have hN : 𝒜.W.natDegree ≤ g := hcs.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hcs.2.2.2 f).1, fun i => (hcs.2.2.1 f i).1⟩
  obtain ⟨E, k', h_exp_eq_hyp_8, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  obtain ⟨τ, h_eq_hyp_8288, hτ⟩ := sum 𝒜.W.natDegree E
  have hτ₁ : EffectiveForm.Bounded2 (g + g + G (𝒜.W.natDegree + E + k')) τ :=
    witt_subspace_prop_of_mvpoly_poly_lem_190 h_eq_hyp_8288 ((hG.1 (by omega : 𝒜.W.natDegree + E ≤ 𝒜.W.natDegree + E + k')).trans (by omega))
  obtain ⟨ℬ, hℬs, hℬ⟩ := base γ σ ν ζ φ 𝒜 g (g + g + G (𝒜.W.natDegree + E + k')) τ (by omega)
    (witt_subspace_prop_lem_346 hcs (by omega)) hτ₁
  set g₁ := g + g + G (𝒜.W.natDegree + E + k') with hg₁
  have et' : ℬ.ArtinGaloisNs90 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, mvpolyPolyDef_1352]
  have h_exists_hyp_254 : ℬ.SchemesCurvesNs68 I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, matrix_linear_eq_of_mvpoly_poly_lem_444, h₀, he, hg, hR⟩ := forms p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM measurableDef_2 hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', matrix_linear_eq_of_mvpoly_poly_lem_444, h₀, he, hg, fun i =>
      ⟨supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  have hk₁ : k' ≤ G (𝒜.W.natDegree + E + k') := (hG.core_arithmetic_le_lem_36 _).le.trans' (by omega)
  have hsq := polynomial_rings_le_lem_850 hG g₁
  have hζ : (card ζ + 1) * (g + 1) ≤ (g + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
  have hcard : n + k' + e + card γ + card σ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤
      G g₁ := by
    simp only [Base, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    refine le_trans ?_ hsq
    nlinarith [hg₁]
  have hgg : g ≤ G g₁ := le_trans (by omega) (hG.core_arithmetic_le_lem_36 g₁).le
  obtain ⟨ρ, hρ, h_eq_hyp_8450⟩ := h γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e (G g₁) δ C r
    (by simp [hℬ.trivial]) hn et' h_exists_hyp_254 hcard hℬs (polynomial_rings_le_lem_1746 hgg hδ)
    (hC.trans (Nat.cast_le.2 hgg)) (polynomial_rings_le_lem_1746 hgg hr)
  have h₄ : 𝒜.W.natDegree + E + k' ≤ G^[4] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    have h₂ : 𝒜.W.natDegree + g + n + k ≤ G^[2] g :=
      (hG.log_le_lem_14 (hG.log_le_lem_14 h₀ h₀) (hG.log_le_lem_14 h₀ h₀)).trans' (by omega)
    have h₃ : E + k' ≤ G^[3] g := h_exp_eq_hyp_8.trans (hG.abelian_heights_le_lem_2 h₂)
    exact (hG.log_le_lem_14 (hG.up h₀ (by omega : 0 ≤ 3)) h₃).trans' (by omega)
  have h₆ : g₁ ≤ G^[6] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    exact hG.log_le_lem_14 (hG.up (hG.log_le_lem_14 h₀ h₀) (by omega)) (hG.abelian_heights_le_lem_2 h₄)
  have h₈ : G (G g₁) ≤ G' g := hL.le (hG.abelian_heights_le_lem_2 (hG.abelian_heights_le_lem_2 h₆)) (by omega)
  exact ⟨ρ, polynomial_rings_le_lem_1746 h₈ hρ,
    lift γ σ ν ζ φ 𝒜 I g E τ ℬ e (G' g) δ C r ρ hE measurableDef_2 hτ hℬ (witt_subspace_prop_of_mvpoly_poly_lem_30 witt_subspace_eq_of_mvpoly_poly_lem_350 h₈ h_eq_hyp_8450)⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
