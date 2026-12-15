module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField AbcStatement Arithmetic2.V.CombinatoricsGraphNs30
open Fintype (card)

namespace PolynomialRingsNs1570

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : PolynomialRingsNs1488 g q)
    (hg : g ≤ g') : PolynomialRingsNs1488 g' q :=
  ⟨h.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 k) hg⟩

theorem witt_subspace_prop_lem_346 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : CombinatoricsGraphNs30 γ ι ζ φ} (h : PolynomialRingsNs1084 g 𝒜) (hg : g ≤ g') :
    PolynomialRingsNs1084 g' 𝒜 :=
  ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h.1 hg, witt_subspace_prop_of_mvpoly_poly_lem_18 h.2.1 hg, fun f i => witt_subspace_prop_of_mvpoly_poly_lem_18 (h.2.2.1 f i) hg,
    fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 (h.2.2.2 f) hg⟩

theorem polynomial_rings_le_lem_1746 {a b : ℕ} {x : ℝ} (hab : a ≤ b) (h : 1 ≤ (a : ℝ) * x) : 1 ≤ (b : ℝ) * x := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  have hx : 0 ≤ x := by
    by_contra hx
    nlinarith
  nlinarith

theorem polynomial_rings_le_lem_850 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

end PolynomialRingsNs1570

open PolynomialRingsNs1570 in
theorem polynomial_rings_eq_lem_988 : PolynomialRingsNs1570 := by
  intro lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C r _ hn measurableDef_2 forms hsum hcs hδ hC hr
  have hG := hL.1
  have hN : 𝒜.W.natDegree ≤ g := hcs.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hcs.2.2.2 f).1, fun i => (hcs.2.2.1 f i).1⟩
  obtain ⟨E, k', h_exp_eq_hyp_8, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  obtain ⟨τ, h_eq_hyp_8288, hτ⟩ := sum 𝒜.W.natDegree E
  have hτ₁ : Bounded2 (g + g + G (𝒜.W.natDegree + E + k')) τ :=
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
  have hcard : n + k' + e + d + card γ + card σ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤
      G g₁ := by
    simp only [Base, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    refine le_trans ?_ hsq
    nlinarith [hg₁]
  have hgg : g ≤ G g₁ := le_trans (by omega) (hG.core_arithmetic_le_lem_36 g₁).le
  obtain ⟨ρ, hρ, h_eq_hyp_8450⟩ := h γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e d (G g₁) δ C r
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
  exact ⟨ρ, polynomial_rings_le_lem_1746 h₈ hρ, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE measurableDef_2 hτ hℬ h_eq_hyp_8450⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
