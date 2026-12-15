module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleExtPart2
import Foundations.TensorSpectrum.CoreArithmeticLePart2

@[expose] public section


open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.WalshCayleyExpander

theorem convex_measure_le_lem_1256 {O : TensorLiouvilleNs156} (h : ¬ HasStrictFourCycleDiagonalCost O) {V : Type} {F : LogPlacedTensorCost V} (hF : F.TensorLiouvilleNs16 O)
    (a b c e : V) :
    F.d a c + F.d b e ≤ max (F.d a b + F.d c e) (F.d a e + F.d b c) := by
  by_contra hc
  exact h ⟨F.tensorLiouvilleDef_10 ![a, b, c, e], hF.tensorLiouvilleDef_10 _, by simpa using not_le.1 hc⟩

def coreArithmeticDef_2224 {V E E' : Type} [Fintype E] [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V)
    (a : E → ℝ) (a' : E' → ℝ) : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
  map_add' D D' := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c D := by simp [mul_sub, mul_sum, mul_left_comm c]

private theorem sum_iff_lem_70 {V E : Type} [Fintype E] (en : E → Bool → V) (a : E → ℝ) (S : V → Prop)
    [DecidablePred S] :
    ∑ e, a e * (if S (en e false) ↔ S (en e true) then 0 else 1) =
      ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := by
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp_all

theorem sum_le_lem_540 {O : TensorLiouvilleNs156} (h : ¬ HasStrictFourCycleDiagonalCost O) {V E E' : Type} [Fintype V] [Fintype E]
    [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : LogPlacedTensorCost V) (hF : F.TensorLiouvilleNs16 O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.false (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.false (en' e false)⟩
    simp
  have : Inhabited V := ⟨o⟩
  set G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2 with hG
  have key := TensorSpectrum.abs_ne_zero_lem_284 (coreArithmeticDef_2224 en en' a a') (fun S => by
      simp only [coreArithmeticDef_2224, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_iff_lem_70, sum_iff_lem_70]
      exact sub_nonneg.2 (hc S)) _ G rfl
    (fun u v => by have := F.tensor_liouville_le_lem_212 u o v; rw [F.log_card_ne_zero_lem o v] at this; simp only [hG]; linarith)
    (fun u v => by simp only [hG, F.log_card_ne_zero_lem u v]; ring)
    (fun u v w => by
      rcases le_max_iff.1 (convex_measure_le_lem_1256 h hF u v w o) with h1 | h1
      · exact (min_le_left _ _).trans (by simp only [hG]; linarith)
      · exact (min_le_right _ _).trans (by simp only [hG]; linarith))
  have hd : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    funext u v
    simp only [hG, LogPlacedTensorCost.tensor_liouville_eq_zero_lem_36]
    ring
  rw [hd] at key
  simpa [coreArithmeticDef_2224, sub_nonneg] using key

end PlacedTensorLiouville.ExpanderPlaquetteDuality.WalshCayleyExpander
