module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleExt
import Foundations.TensorSpectrum.CoreArithmeticLe

@[expose] public section

open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.WalshCayleyExpander

theorem convex_measure_le_lem_1256 {O : TensorLiouvilleNs156} (h : ¬ HasStrictFourCycleDiagonalCost O) {V : Type} {F : LogPlacedTensorCost V} (hF : F.TensorLiouvilleNs16 O) (a b c e : V) :
    F.d a c + F.d b e ≤ max (F.d a b + F.d c e) (F.d a e + F.d b c) := by
  by_contra hlt
  refine h ⟨F.tensorLiouvilleDef_10 ![a, b, c, e], LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 hF _, ?_⟩
  simpa using hlt

def coreArithmeticDef_2224 {V E E' : Type} [Fintype E] [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ)
    (a' : E' → ℝ) : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
  map_add' D D' := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c D := by simp [mul_sub, mul_sum, mul_left_comm c]

private theorem sum_iff_lem_70 {V E : Type} [Fintype E] (en : E → Bool → V) (a : E → ℝ) (S : V → Prop) [DecidablePred S] :
    ∑ e, a e * (if S (en e false) ↔ S (en e true) then 0 else 1) =
      ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := by
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp_all

theorem sum_le_lem_540 {O : TensorLiouvilleNs156} (h : ¬ HasStrictFourCycleDiagonalCost O) {V E E' : Type} [Fintype V] [Fintype E] [Fintype E']
    (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : LogPlacedTensorCost V) (hF : F.TensorLiouvilleNs16 O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.elim (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.elim (en' e false)⟩
    simp
  let _ : Inhabited V := ⟨o⟩
  let G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2
  have hG : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    funext u v
    simp only [G, F.tensor_liouville_eq_zero_lem_36]
    ring
  have key := TensorSpectrum.abs_ne_zero_lem_284 (coreArithmeticDef_2224 en en' a a') (fun S => ?_) _ G rfl (fun u v => ?_) (fun u v => ?_)
    fun u v w => ?_
  · rw [hG] at key
    exact sub_nonneg.1 key
  · have := hc S
    rw [← sum_iff_lem_70, ← sum_iff_lem_70] at this
    convert sub_nonneg.2 this using 1
    simp only [coreArithmeticDef_2224, LinearMap.coe_mk, AddHom.coe_mk]
  · have := F.tensor_liouville_le_lem_212 u o v
    rw [F.log_card_ne_zero_lem o v] at this
    simp only [G]
    linarith
  · simp only [G, F.log_card_ne_zero_lem u v]
    ring
  · rcases le_max_iff.1 (convex_measure_le_lem_1256 h hF u v w o) with q | q
    · exact (min_le_left ..).trans (by simp only [G]; linarith)
    · exact (min_le_right ..).trans (by simp only [G]; linarith)

end PlacedTensorLiouville.ExpanderPlaquetteDuality.WalshCayleyExpander
