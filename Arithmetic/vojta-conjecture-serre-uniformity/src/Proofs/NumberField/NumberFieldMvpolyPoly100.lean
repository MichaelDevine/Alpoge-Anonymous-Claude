module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField aux_sym_4157 aux_sym_5167.V.aux_sym_280
open Fintype (card)

namespace AuxNs4566

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem of_mvpoly_poly_lem_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs4315 g q)
    (hg : g ≤ g') : AuxNs4315 g' q :=
  ⟨h.1.trans hg, fun k => aux_sym_6714 (h.2 k) hg⟩

theorem aux_lem_11972 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : aux_sym_280 γ ι ζ φ} (h : AuxNs3237 g 𝒜) (hg : g ≤ g') :
    AuxNs3237 g' 𝒜 :=
  ⟨aux_sym_6714 h.1 hg, of_mvpoly_poly_lem_7 h.2.1 hg, fun f i => of_mvpoly_poly_lem_7 (h.2.2.1 f i) hg,
    fun f => of_mvpoly_poly_lem_7 (h.2.2.2 f) hg⟩

theorem aux_le_lem_9544 {a b : ℕ} {x : ℝ} (hab : a ≤ b) (h : 1 ≤ (a : ℝ) * x) : 1 ≤ (b : ℝ) * x := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  have hx : 0 ≤ x := by
    by_contra hx
    nlinarith
  nlinarith

theorem aux_le_lem_4539 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

end AuxNs4566

open AuxNs4566 in
theorem aux_lem_4744 : AuxNs4566 := by
  intro lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C r _ hn aux_sym_4369 aux_sym_4531 hsum hcs hδ hC hr
  have hG := hL.1
  have hN : 𝒜.W.natDegree ≤ g := hcs.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hcs.2.2.2 f).1, fun i => (hcs.2.2.1 f i).1⟩
  obtain ⟨E, k', h_step_19626, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  obtain ⟨τ, h_step_47604, hτ⟩ := sum 𝒜.W.natDegree E
  have hτ₁ : aux_sym_388 (g + g + G (𝒜.W.natDegree + E + k')) τ :=
    aux_sym_6714 h_step_47604 ((hG.1 (by omega : 𝒜.W.natDegree + E ≤ 𝒜.W.natDegree + E + k')).trans (by omega))
  obtain ⟨ℬ, hℬs, hℬ⟩ := base γ σ ν ζ φ 𝒜 g (g + g + G (𝒜.W.natDegree + E + k')) τ (by omega)
    (aux_lem_11972 hcs (by omega)) hτ₁
  set g₁ := g + g + G (𝒜.W.natDegree + E + k') with hg₁
  have et' : ℬ.AuxNs454 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, mvpolyPolyEvalDef_14]
  have h_step_28288 : ℬ.AuxNs664 I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, aux_sym_8159, h₀, he, hg, hR⟩ := aux_sym_4531 p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM aux_sym_4369 hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', aux_sym_8159, h₀, he, hg, fun i =>
      ⟨aux_sym_6919.2 fun a ha => (aux_sym_6919.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  have hk₁ : k' ≤ G (𝒜.W.natDegree + E + k') := (hG.aux_sym_117 _).le.trans' (by omega)
  have hsq := aux_le_lem_4539 hG g₁
  have hζ : (card ζ + 1) * (g + 1) ≤ (g + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
  have hcard : n + k' + e + d + card γ + card σ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤
      G g₁ := by
    simp only [Base, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    refine le_trans ?_ hsq
    nlinarith [hg₁]
  have hgg : g ≤ G g₁ := le_trans (by omega) (hG.aux_sym_117 g₁).le
  obtain ⟨ρ, hρ, h_step_48339⟩ := h γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e d (G g₁) δ C r
    (by simp [hℬ.trivial]) hn et' h_step_28288 hcard hℬs (aux_le_lem_9544 hgg hδ)
    (hC.trans (Nat.cast_le.2 hgg)) (aux_le_lem_9544 hgg hr)
  have h₄ : 𝒜.W.natDegree + E + k' ≤ G^[4] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    have h₂ : 𝒜.W.natDegree + g + n + k ≤ G^[2] g :=
      (hG.aux_sym_266 (hG.aux_sym_266 h₀ h₀) (hG.aux_sym_266 h₀ h₀)).trans' (by omega)
    have h₃ : E + k' ≤ G^[3] g := h_step_19626.trans (hG.aux_le_lem_6 h₂)
    exact (hG.aux_sym_266 (hG.up h₀ (by omega : 0 ≤ 3)) h₃).trans' (by omega)
  have h₆ : g₁ ≤ G^[6] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    exact hG.aux_sym_266 (hG.up (hG.aux_sym_266 h₀ h₀) (by omega)) (hG.aux_le_lem_6 h₄)
  have h₈ : G (G g₁) ≤ G' g := hL.le (hG.aux_le_lem_6 (hG.aux_le_lem_6 h₆)) (by omega)
  exact ⟨ρ, aux_le_lem_9544 h₈ hρ, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE aux_sym_4369 hτ hℬ h_step_48339⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs207
