module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly63

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6735
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def AuxNs5045 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, aux_sym_636 c x dl * v f = mvpolyPolyEvalDef_14 c x Θ (el f)) →
      aux_sym_636 c x dl ^ N * aeval (optionDef_25 c x Θ v) g = mvpolyPolyEvalDef_14 c x Θ a

theorem aux_lem_15119 (n : ℤ) : AuxNs5045 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_C]; simp [aux_sym_636]⟩

theorem of_option_lem_47 (n : (γ ⊕ ι) ⊕ Option Φ) : AuxNs5045 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [optionDef_25, mvpolyPolyEvalDef_14, aux_sym_636]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [optionDef_25, mvpolyPolyEvalDef_14]⟩
  · exact ⟨1, el f, fun S _ c x Θ v aux_sym_6589 => by simpa [optionDef_25] using aux_sym_6589 f⟩

theorem of_mvpoly_option_lem_24 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : AuxNs5045 dl el g) (hh : AuxNs5045 dl el h) :
    AuxNs5045 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v aux_sym_6589 => ?_⟩
  have h1 := ha S c x Θ v aux_sym_6589
  have h2 := hb S c x Θ v aux_sym_6589
  simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem of_mvpoly_option_lem_6 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : AuxNs5045 dl el g) (hh : AuxNs5045 dl el h) :
    AuxNs5045 dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v aux_sym_6589 => ?_⟩
  have h1 := ha S c x Θ v aux_sym_6589
  have h2 := hb S c x Θ v aux_sym_6589
  simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem of_mvpoly_option_lem (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : AuxNs5045 dl el g :=
  MvPolynomial.induction_on g (aux_lem_15119 dl el) (fun _ _ => of_mvpoly_option_lem_24 dl el)
    (fun _ n hp => of_mvpoly_option_lem_6 dl el hp (of_option_lem_47 dl el n))

theorem eq_of_mvpoly_poly_lem_7 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : mvpolyPolyEvalDef_14 c x Θ W = 0) :
    mvpolyPolyEvalDef_14 c x Θ (a %ₘ W) = mvpolyPolyEvalDef_14 c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

theorem eq_zero_of_mvpoly_poly_lem_5 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, aux_sym_636 c x (r.coeff k) = 0) : mvpolyPolyEvalDef_14 c x Θ r = 0 := by
  have aux_sym_5060 : r.map (aux_sym_636 c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [mvpolyPolyEvalDef_14, ← Polynomial.eval_map, aux_sym_5060, Polynomial.eval_zero]

theorem aux_lem_24506 : mvpolyPolyDef_6 := by
  unfold mvpolyPolyDef_6 AuxNs1139
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW aux_sym_2099 aux_sym_4395 aux_sym_6589 hrel hunit hΘ hv' g hg
  rw [aux_decl_31, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := of_mvpoly_option_lem dl el g
  have hK := ha K c x ϑ v aux_sym_6589
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : mvpolyPolyEvalDef_14 c x ϑ (a %ₘ W) = 0 := (eq_of_mvpoly_poly_lem_7 c x ϑ a W aux_sym_4395).trans hK.symm
  have h_step_36023 := aux_sym_2099 (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : mvpolyPolyEvalDef_14 c' x' Θ (a %ₘ W) = 0 := eq_zero_of_mvpoly_poly_lem_5 c' x' Θ _ fun k => hrel _ (h_step_36023 k)
  rw [eq_of_mvpoly_poly_lem_7 c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'

end aux_sym_5167.V.AuxNs6735
