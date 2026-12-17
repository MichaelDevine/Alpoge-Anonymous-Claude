import Proofs.MvPolynomial.MvpolyMatrixSubmodule73
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyMatrixDet191
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.AuxNs3009.H
open MvPolynomial Matrix W W.AuxNs3346 aux_sym_7188.A Filter Topology
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
theorem aux_lem_10778 : aux_sym_6671.aux_sym_7303.AuxNs4702 := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (aux_sym_10920 (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_le_lem_83 _ d).trans (d2 _ (by simp))
  have aux_sym_5663 := d2 1 (by omega)
  have aux_sym_6133 := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have aux_sym_7310 : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have aux_sym_1531 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have aux_sym_3055 : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have aux_sym_2416 : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have aux_sym_10939 : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at aux_sym_5663
  have hW := aux_sym_373 N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) aux_sym_2416)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) aux_sym_2416) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, aux_sym_1830 (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := hs y y.2
    have : IsDomain (aux_sym_7723 Y 1 z) := aux_lem_17630 h.aux_sym_4779 ⟨y, y.2⟩
    rw [← mvpoly_complex_eq_zero_lem_5, ← p2] at aux_sym_7726
    obtain ⟨M, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, v, aux_sym_8362, aux_sym_4723⟩ := aux_sym_216 h.deg p1 aux_sym_2364 aux_sym_7726 (p2 ▸ aux_sym_838) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, aux_sym_9222⟩ := aux_sym_8430 h hB (by omega) M _ m1 hN v aux_sym_8362 _ aux_sym_4723
    exact ⟨_, by rw [aeval_eval_eq_of_mvpoly_lem_8, ← p2, ← aux_eq_lem_9860]; exact t2, aeval_of_mvpoly_complex_lem_5 _ (of_complex_lem_204 w).pderiv, fun μ => aux_sym_7303.P.mono (aux_sym_9222 μ) (by push_cast; exact hW),
      mvpoly_complex_ne_zero_of_option_lem_4 aux_sym_1112 aux_sym_9946 aux_sym_3185 (of_complex_lem_204 w) t1⟩
  obtain ⟨m, m1, I, ⟨J, aux_sym_7167⟩, aux_sym_4350⟩ := complex_sum_ne_zero_of_lin_indep_lem (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J aux_sym_5952 =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) aux_sym_5952
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) aux_sym_6133))) aux_sym_10939, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := aux_sym_4350 J aux_sym_7167 ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩
end aux_sym_6671.aux_sym_10278.AuxNs3009.H
