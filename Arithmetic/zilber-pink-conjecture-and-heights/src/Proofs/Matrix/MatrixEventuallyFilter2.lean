import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.General.AuxLeLemmas198
import Proofs.Matrix.MatrixDetComplex85
import Proofs.Norm.NormLe3
import Proofs.Matrix.MatrixDetLinearMapLe11

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.AuxNs4685.AuxNs4093
open aux_sym_6671 Matrix Filter aux_sym_4729.K aux_sym_6671.aux_sym_2902.aux_sym_8566
def aux_sym_7106 (D : AuxStruct54) (u : ℝ) : Prop := (∀ i, |D.y₀ i| ≤ u) ∧ ∀ x ∈ D.X, ∀ e : aux_sym_3583 D.n ℝ, (∀ i, |e i| ≤ 1) →
  0 ≤ -((u • D.y₀ + e) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x) ∧ ∀ i, |x i| ≤ -((u • D.y₀ + e) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x)
theorem aux_sym_3399 (D : AuxStruct54) : ∀ᶠ u in atTop, aux_sym_7106 D u := by
  obtain ⟨C, C0, h⟩ := norm_le_lem_287 D.mem
  obtain ⟨K, K0, k⟩ := norm_le_lem_243 (aux_sym_9261 D.L ℝ)
  filter_upwards [eventually_ge_atTop ‖D.y₀‖, eventually_ge_atTop ((D.n * K + 1) * C)] with u a b
  refine ⟨fun i => (norm_le_pi_norm D.y₀ i).trans a, fun x m e l => ?_⟩
  have c : e ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x ≤ D.n * (K * ‖x‖) :=
    (Finset.sum_le_card_nsmul Finset.univ (fun i => e i * (aux_sym_9261 D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (l i)).trans ((norm_le_pi_norm (aux_sym_9261 D.L ℝ *ᵥ x) i).trans (k x)))).trans_eq
      (by rw [Finset.card_fin, nsmul_eq_mul])
  have h1 := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right b (nonneg_of_mul_nonneg_right ((norm_nonneg x).trans (h x m)) C0)
  have : ‖x‖ ≤ -((u • D.y₀ + e) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith
  exact ⟨(norm_nonneg x).trans this, fun i => (norm_le_pi_norm x i).trans this⟩
theorem aux_lem_17905 {D : AuxStruct54} {R : ℕ} (h : aux_sym_2788 D R) : aux_sym_6662 (A 150 R) (aux_sym_7106 D) := by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 h.1
  have : aux_sym_4596 (aux_sym_10768 h.1) D 0 := ⟨h⟩
  unfold aux_sym_7106
  exact aux_lem_13881 (aux_sym_10768 h.1) 150
theorem aux_lem_10356 {D : AuxStruct54} {R b : ℕ} (h : aux_sym_2788 D R) (l : A 153 R ≤ b) : AuxNs5415.auxDef_5478 D b := by
  obtain ⟨a, c⟩ := (AuxNs366.aux_sym_7026 _ (AuxNs4961.aux_sym_7269 h.1)).1 _ (aux_lem_17905 h) (aux_sym_3399 D).frequently _ le_rfl
  have u : A 1 (A 150 R) * A 1 (A 150 R) + 1 ≤ b :=
    (AuxNs4961.ad h.1 (AuxNs4961.aux_sym_255 h.1 AuxNs4961.aux_eq_lem_6854.le AuxNs4961.aux_eq_lem_6854.le) (AuxNs4961.aux_sym_2745 h.1 (by decide))).trans l
  generalize A 1 (A 150 R) = N at a c u
  have e : ∀ i, |(round (N * D.y₀ i) : ℝ) - N * D.y₀ i| ≤ 1 := fun i => (abs_sub_comm _ _).trans_le ((abs_sub_round _).trans (by norm_num))
  refine ⟨fun i => round (N * D.y₀ i), fun i => ?_, fun x m => ?_⟩
  · have v := abs_add_le (N * D.y₀ i) ((round (N * D.y₀ i) : ℝ) - N * D.y₀ i)
    rw [add_sub_cancel, abs_mul, Nat.abs_cast] at v
    have w : |(round (N * D.y₀ i) : ℝ)| ≤ b :=
      (v.trans (add_le_add (mul_le_mul_of_nonneg_left (a i) N.cast_nonneg) (e i))).trans (by exact_mod_cast u)
    exact_mod_cast w
  · have v := c x m _ e
    rw [show ((N : ℝ) • D.y₀ + fun i => (round (N * D.y₀ i) : ℝ) - N * D.y₀ i) = aux_sym_8218 (aux_sym_7755 fun i => round (N * D.y₀ i)) from
      funext fun i => by simp [aux_sym_8218, aux_sym_7755]] at v
    exact (pi_norm_le_iff_of_nonneg v.1).2 v.2
theorem aux_lem_30849 : auxDef_10015 := fun _ g _ _ R _ h l => aux_lem_10356 h ((aux_sym_4136 g (n := 99) (by omega) R).trans l)
end aux_sym_4729.AuxNs4685.AuxNs4093
