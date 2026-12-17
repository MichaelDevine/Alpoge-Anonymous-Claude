import Proofs.NumberField.NumberFieldLogLe3
import Proofs.General.AuxLeLemmas76

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159 AuxNs690

namespace AuxNs4687
variable {S C N E E' : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

theorem aux_le_lem_9816 {T S C l A E d : ℕ} {L ℓ : ℝ} (hT : 1 ≤ T) (hA : S ≤ A) (hE : S * (C + l + 3) * T ≤ E)
    (hd : 1 ≤ d) (hL : 0 ≤ L) (hℓ : ℓ ≤ l + 1) : (S : ℝ) * ((L + T) / d + ℓ + 1) ≤ A * (L / d) + E := by
  have h₁ : S * (T + l + 2) ≤ E := by
    have : T + l + 2 ≤ (C + l + 3) * T := by nlinarith
    exact ((Nat.mul_le_mul_left S this).trans_eq (mul_assoc _ _ _).symm).trans hE
  have h₂ : (S : ℝ) * (T + l + 2) ≤ E := by exact_mod_cast h₁
  have h₃ : (T : ℝ) / d ≤ T := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have h₄ : (S : ℝ) * (L / d) ≤ A * (L / d) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (by positivity)
  have h₅ : (S : ℝ) * (T / d + ℓ + 1) ≤ S * (T + l + 2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [add_div]
  linarith

theorem aux_lem_338 (hT : ∀ g d, 1 ≤ T g d) (hS : ∀ g, 4 * g + 2 ≤ S g)
    (hE : ∀ g d, S g * (C g + Nat.log 2 (N g) + 3) * T g d ≤ E (g + d))
    (h : numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, aevalDef_11 P m 0 (f i)) S (fun g d => T g d + C g) fun g d L =>
      S g * ((L + T g d) / d + Real.log (N g) + 1)) : aux_sym_6159.auxDef_9059 E := by
  intro g P T' m f hF hQ hI F _ _ y hy
  have hA : S g ≤ E g := aux_le_lem_6899 (hT g 0) (hE g 0)
  refine (h g P T' m f hF hQ hI F y hy).imp (aux_sym_5167.AuxNs890.aux_sym_7242.aux_lem_7501
    (aux_le_lem_2849 (hT g _) (by have := hS g; omega) (hE g _))) fun hH => hH.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (AuxNs552.le_of_number_field_lem_43 P y)
  · exact aux_le_lem_9816 (hT g _) hA (hE g _) Module.finrank_pos (AuxNs552.log_le_lem_509 F)
      (log_le_lem_818 _)

theorem aux_sym_4965 (mono : Monotone E) (hE : ∀ g, E ((g + 2) ^ 2) ≤ E' g)
    (h : intermediateFieldNumberFieldFinrankDef_44 (fun g => auxDef_4561 E ((g + 2) ^ 2)) fun g d L =>
      E ((g + 2) ^ 2) * (L / d) + E ((g + 2) ^ 2 + d)) :
    intermediateFieldNumberFieldFinrankDef_44 (auxDef_4561 E') fun g d L => E' g * (L / d) + E' (g + d) := by
  have le : ∀ g d, E ((g + 2) ^ 2 + d) ≤ E' (g + d) := fun g d =>
    (mono (by nlinarith [Nat.zero_le (g * d), Nat.zero_le (d * d)])).trans (hE (g + d))
  intro g k _ _ θ V b hb n m T f w t h1 h2 h3 h4 h5 aux_sym_10106 F _ _ _ x hx hxb
  exact (h g k θ V b hb n m T f h1 h2 h3 h4 h5 aux_sym_10106 F x hx hxb).imp (aux_sym_5167.AuxNs890.aux_sym_7242.aux_lem_7501 (le g _))
    fun hH => hH.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hE g))
      (div_nonneg (AuxNs552.log_le_lem_509 F) (Nat.cast_nonneg _))) (Nat.cast_le.2 (le g _)))

end AuxNs4687

theorem aux_lem_9122 : AuxNs5494.AuxNs4687 := by
  intro hT
  have hB : ∀ a β, 1 ≤ auxDef_2572 a β := fun a β => by unfold auxDef_2572; exact aux_le_lem_5702 _ (by norm_num)
  have mono : Monotone auxDef_7394 := fun a b hab => by
    unfold auxDef_7394
    exact AuxNs535.aux_le_lem_1455 _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hab) 2))
  unfold auxDef_10963 auxDef_8436 auxDef_1390
  dsimp only
  exact ⟨aux_sym_8652 (S := fun g => size (depth g)) (C := fun g => size (aux_decl_297 g + 1)) (N := fun g => auxDef_5695 g)
      (T := fun g d => auxDef_2572 (g + 1 + d) (aux_sym_6365 g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    AuxNs4687.aux_lem_338 (S := fun g => size (depth g)) (C := fun g => size (aux_decl_297 g + 1)) (N := fun g => auxDef_5695 g)
      (T := fun g d => auxDef_2572 (g + 1 + d) (aux_sym_6365 g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    AuxNs4687.aux_sym_4965 mono fun g => (hT g 0).2.2.2⟩

end aux_sym_5167.AuxNs5494
