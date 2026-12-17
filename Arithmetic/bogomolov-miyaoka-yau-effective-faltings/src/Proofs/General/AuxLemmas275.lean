module
public import Proofs.MvPolynomial.MvpolyPolyRingHom36
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq20
public import Proofs.NumberField.NumberFieldMvpolyPolyLe7
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq4
public import Proofs.NumberField.NumberFieldMvpolyPolyEq14

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.AuxNs4013 aux_sym_5167.V.AuxNs391.NumberFieldMvpolyNs15

theorem aux_lem_7246 (hn : auxDef_831) (hs : auxDef_4094) : mvpolyAlgHomCardDef := by
  intro a G G' aux_sym_5024 hq hinv γ σ K _ _ _ _ iA s r g 𝒮 ρ c T h_step_43419 t ϑ H ha aux_sym_2965 hH hc hT hW aux_sym_2099 hreg E _ _ z t₀ h_step_41793 h hz
    hr0 hs0
  have : CharZero K := algebraRat.charZero K
  have e : iA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst e
  have hsq := aux_le_lem_4667 aux_sym_5024.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have h1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hsq g)
  have h_step_48525 : (1:ℝ) ≤ G g := by exact_mod_cast h1
  rcases hs a G aux_sym_5024.1 (hn a G aux_sym_5024.1 hinv hq) γ σ s r (G g) 𝒮 ρ c t ϑ (G g * H) K T h_step_43419 ha aux_sym_2965 (by nlinarith) hc
    hreg hT hW aux_sym_2099 E z t₀ h_step_41793 h hz hr0 hs0 with ⟨P, h0, hd, hh, aux_sym_6589⟩ | h
  · left
    have a1 : G g ≤ G^[6] (G g) := Function.id_le_iterate_of_id_le (f := G) hle 6 (G g)
    have a2 : G^[6] (G g) * G g ≤ G (G^[6] (G g)) := le_trans (by nlinarith) (hsq _)
    have a3 : G (G^[6] (G g)) ≤ G' g := by
      refine le_trans (hle _) (le_trans (le_of_eq ?_) (aux_sym_5024.2 g))
      simp [Function.iterate_succ_apply']
    have aux_sym_6438 : ((G^[6] (G g) : ℕ) : ℝ) * G g ≤ G' g := by exact_mod_cast a2.trans a3
    refine ⟨P, h0, hd.trans (by nlinarith), fun α => (hh α).trans ?_, aux_sym_6589⟩
    have := abs_nonneg h
    have n : (0:ℝ) ≤ (G^[6] (G g) : ℕ) := Nat.cast_nonneg _
    have aux_sym_8407 : G g * H + |h| ≤ G g * (H + |h|) := by nlinarith
    calc _ ≤ ((G^[6] (G g) : ℕ) : ℝ) * (G g * (H + |h|)) := by gcongr
      _ = ((G^[6] (G g) : ℕ) : ℝ) * G g * (H + |h|) := by ring
      _ ≤ _ := by gcongr
  · exact Or.inr h

theorem aux_lem_12698 : AuxNs6676 :=
  aux_lem_11795 NumberFieldMvpolyNs18.aux_lem_8584 aux_lem_26807
    (aux_lem_7246 aux_lem_1418 aux_lem_2376)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
