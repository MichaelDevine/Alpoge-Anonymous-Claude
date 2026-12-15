module
public import Proofs.CoreArithmetic.FieldZmod370

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

namespace CoreArithmeticDigitsNs2

theorem convex_measure_prop_of_bij_lem_12 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) {f : Γ → Δ}
    (hf : Function.Bijective f) : MatrixLinearNs1134 (f ∘ E) := by
  refine ⟨h.1.comp f, fun c => ?_⟩
  obtain ⟨a, rfl⟩ := hf.2 c
  have h_eq_hyp_9734 : (fun ω => (f ∘ E) ω = f a) = (fun ω => E ω = a) :=
    funext fun ω => propext hf.1.eq_iff
  rw [h_eq_hyp_9734, h.2 a, Fintype.card_of_bijective hf]

theorem zmod_eq_lem_138 {a b k : ℕ} (h1 : a % k = b % k) (h2 : a / k = b / k) : a = b := by
  rw [← Nat.div_add_mod a k, ← Nat.div_add_mod b k, h1, h2]

theorem core_arithmetic_eq_of_zmod_lem_238 {a b n : ℕ} (h : (a : ZMod n) = (b : ZMod n)) : a % n = b % n := by
  have := congrArg ZMod.val h
  simpa [ZMod.val_natCast] using this

theorem core_arithmetic_lt_lem_2 {a k n : ℕ} (hk : 0 < k) (h : a < k * n) : a / k < n :=
  (Nat.div_lt_iff_lt_mul hk).2 (by rw [mul_comm]; exact h)

theorem core_arithmetic_eq_lem_2498 (m0 M a : ℕ) :
    a = m0 * (a % (m0 * M) / m0) + (a / (m0 * M) * (m0 * M) + a % m0) := by
  have h1 := Nat.div_add_mod a (m0 * M)
  have h2 := Nat.div_add_mod (a % (m0 * M)) m0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)] at h2
  generalize a % m0 = t at h2 ⊢
  generalize a / (m0 * M) = q at h1 ⊢
  generalize a % (m0 * M) = r at h1 h2 ⊢
  generalize r / m0 = s at h2 ⊢
  subst h1
  subst h2
  ring

theorem core_arithmetic_eq_lem_1900 (m0 M v₁ a : ℕ) :
    a % (m0 * M * v₁) = m0 * (a % (m0 * M) / m0) + (a / (m0 * M) % v₁ * (m0 * M) + a % m0) := by
  have h0 := Nat.mod_mul (x := a) (a := m0 * M) (b := v₁)
  have h2 := Nat.div_add_mod (a % (m0 * M)) m0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)] at h2
  rw [h0]
  generalize a % m0 = t at h2 ⊢
  generalize a / (m0 * M) % v₁ = q
  generalize a % (m0 * M) = r at h2 ⊢
  generalize r / m0 = s at h2 ⊢
  subst h2
  ring

end CoreArithmeticDigitsNs2

end AnalyticZeroFree.Field
