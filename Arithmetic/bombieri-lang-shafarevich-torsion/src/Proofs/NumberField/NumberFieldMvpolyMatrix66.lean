import Proofs.NumberField.NumberFieldFinrankLog
import Proofs.NumberField.NumberFieldMvpolyMatrixNeZero3
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module
namespace aux_sym_4033.aux_sym_7037
open AuxNs6395

theorem aux_lem_32339 : computableDef_20 → mvpolyEventuallyFilterDef_2 → AuxNs1919 → numberFieldFinrankLogDef_117 → aux_sym_5167.AuxNs395.auxDef_12403 → numberFieldFinrankLogDef_19 := by
  intro cp wd aux_sym_2058 fl aux_sym_8806
  have ad : ∀ f g : ℕ → ℕ, Primrec f → Primrec g → Primrec fun σ => f σ ^ g σ := fun f g a b => ((cp f g).1 a b).2.2.1
  have aux_sym_8248 : ∀ k : ℕ, (Primrec fun g : ℕ => aux_sym_4157.aux_sym_8097 3 (k * (g + 1) ^ 5)) ∧ Monotone fun g : ℕ => aux_sym_4157.aux_sym_8097 3 (k * (g + 1) ^ 5) := aux_sym_1171 ad
  obtain ⟨T, ⟨aux_sym_5665, aux_sym_4469⟩, aux_sym_7538⟩ : ∃ T, (Primrec T ∧ Monotone T) ∧ aux_sym_5167.AuxNs395.numberFieldSumDef_15 T := ⟨_, aux_sym_8248 _, aux_sym_8806⟩
  obtain ⟨pE, C, aux_sym_6769, hC⟩ := aux_sym_2745 ad aux_sym_5665 aux_sym_4469
  refine ⟨_, pE, C, aux_sym_6769, fun σ b p N ι K _ _ _ y τ h_step_15659 pb aux_sym_3759 ⟨c, aux_sym_3044, m, aux_sym_9404, u, v, ξ, f, fr, aux_sym_1305, _, h_step_23458, hj, c1, c2⟩ int i => (AuxNs6395.aux_sym_62 τ i).trans ?_⟩
  choose R hR using fun k : Fin c × Fin p => ((hj k.1).2.2.2 k.2).2
  obtain ⟨t1, t2, aux_sym_9222⟩ := aux_decl_380 (u := fun k : Fin c × Fin p => u k.1 k.2) (v := fun a k => v k.1 a k.2) (fun k => (hR k).2) fun _ => rfl
  obtain ⟨a, a', h⟩ := fl b c m p N ι K y τ u (fun j => aux_sym_211 (u j) (v j)) ξ f aux_sym_3044 aux_sym_9404 aux_sym_3759 aux_sym_1305 (fun a => (h_step_23458 a).1) (fun j => ⟨(hj j).1, (hj j).2.1, fun l e => (hj j).2.1
    (Matrix.det_eq_zero_of_column_eq_zero l fun s => (congrArg (v j s l / ·) e).trans (div_zero _))⟩) c1 c2 int
  rcases aux_sym_7538 (2 * (b + 1) ^ 5) (Fin p) (Fin c × Fin p) _ (le_trans (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul aux_sym_3044 pb]) (small b))
    (fun k => aux_sym_4440 (inj k) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (small b) ((wd _ _ b).2.2 (hR k).1).2.1 ((wd _ _ b).2.2 (hR k).1).2.2) K _
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun k : Fin c × Fin p => v k.1 s k.2) ⟨t1, t2, fun _ _ => rfl, aux_sym_9222⟩ with ⟨H, H0, aux_sym_5258, e⟩ | k
  · exact absurd (fr H ((wd _ H _).1 (aux_sym_5258.1.trans Nat.lt_two_pow_self.le) (aux_sym_56 aux_sym_5258.2)) e) H0
  have h0 := (Height.zero_le_logHeight₁ _).trans (AuxNs6395.aux_sym_62 τ i)
  exact aux_sym_373 aux_sym_9404 (Nat.one_le_cast.2 finrank_pos) h0 (Real.log_natCast_nonneg N) (aux_decl_142 K) (hC σ b h_step_15659) h
    ((k (fun w t => .inr (a w, t)) (fun w t => .inr (a' w, t)) (fun w => (hj _).2.1) fun w => (hj _).2.1).trans (add_le_add le_rfl (aux_sym_7575 _ K)))
    (AuxNs6395.aux_sym_39 aux_sym_3044 pb h0 (Nat.cast_nonneg _) (AuxNs6395.aux_sym_62 τ) fun l => aux_sym_2058 b _ K τ _ _ ((hj l.1).2.2.2 l.2).2)

end aux_sym_4033.aux_sym_7037
