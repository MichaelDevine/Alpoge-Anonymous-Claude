import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem17
import Proofs.Matrix.MatrixDetZmod22
import Proofs.MvPolynomial.MvpolyPolyLinearMap11
import Proofs.Matrix.MatrixDetFinrank20
import Proofs.Matrix.MatrixDetLinearMapLe6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9728.aux_sym_5432
open Matrix Complex Asymptotics aux_sym_6671.Z.AuxNs34 aux_sym_6671.aux_sym_6966 aux_sym_6671.aux_sym_6966.Q
open aux_sym_7836 (AuxNs5604 aux_sym_3395 AuxNs57)
open W (aux_sym_816 AuxNs173 AuxNs188 AuxNs79 AuxStruct121)
open E (AuxStruct297)
variable {D : AuxStruct54} {κ : Type} [Fintype κ] {B B' : ℝ} {p E N : ℕ}
theorem aux_lem_11839 {A κ : Type} [Fintype κ] {X : Set A} {B B' k a a'} {b : A → κ → ℂ} (h : AuxNs188 X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : AuxNs188 X B' k a' b := h.imp fun _ q => ⟨q.1, q.2.1, fun y m => e y m ▸ q.2.2.1 y m, fun σ x t z =>
  (q.2.2.2 σ x t z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (by positivity))⟩
theorem of_complex_lem_275 {z : κ → ℂ} (h : AuxNs173 B z) (l : B ≤ B') : AuxNs173 B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.aux_sym_3091.mono (a.2 i) l⟩)
theorem aux_lem_28492 {r M w Δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (h : AuxNs79 D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.aux_sym_722 x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem of_complex_lem_932 {z : aux_sym_3583 D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : AuxStruct121 D z Ξ B s 𝔇) (l : B ≤ B') : AuxStruct121 D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.aux_sym_3091.mono a.2.1 l,
    fun i => aux_lem_11839 (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.aux_sym_3091.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem aux_sym_1023 {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem aux_eq_lem_8987 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : aux_sym_3583 c ℝ) :
    aux_sym_816 (α * β) y = aux_sym_816 α (aux_sym_816 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem aux_eq_lem_5900 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_816 (aux_sym_3395 γ.1) y = aux_sym_47 γ y := aux_eq_lem_7574 γ y
theorem aux_eq_lem_7136 {n : ℕ} (γ δ : aux_sym_5527 n) : aux_sym_3395 (γ * δ).1 = aux_sym_3395 γ.1 * aux_sym_3395 δ.1 := map_mul (aux_sym_7081 n) _ _
theorem aux_eq_lem_12538 {n : ℕ} (γ : aux_sym_5527 n) : aux_sym_3395 γ⁻¹.1 * aux_sym_3395 γ.1 = 1 := mul_eq_one_comm.1 (aux_eq_lem_11171 γ)
theorem aux_lt_lem_1317 {C : D.AuxNs171} {v : AuxNs5604 p} {x y} (h : AuxNs57 C v E N x y) : 0 < E :=
  let ⟨_, j, _, l, _⟩ := h 0 0 0 ⟨(aux_sym_10665.P.aux_sym_10006 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  (pow_pos v.hp.1.pos j).trans_le l
theorem aux_lem_29198 {C : D.AuxNs171} {k : AuxStruct297} {y η} (m : y ∈ D.X) (h : C.AuxNs211 k y η) : AuxNs173 η (C.θ 3 y) :=
  ⟨(aux_sym_5404 C).model.ne y m, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩
open MvPolynomial in
theorem mem_of_complex_lem_187 {r : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {Ξ B s 𝔇} (h : AuxStruct121 D z Ξ B s 𝔇) : (∀ i, AuxNs188 D.X (B + 2 * r) 1 (s · i) z) ∧
    ∀ y ∈ D.X, ∀ η, AuxNs173 η (z y) → AuxNs173 (B + 2 * r + η) (s y) := by
  obtain ⟨⟨A, a, e⟩, ⟨d, d0, -, b⟩, -⟩ := h
  have k : ∀ i, AuxNs188 D.X (B + 2 * r) 1 (s · i) z := fun i => W.AuxNs6544.aux_lem_1528 _ _ (r * Real.exp B) 1 1 _ _ {()} (fun _ => 0)
    (fun _ => -∑ j, C (A i j : ℂ) * X j) (fun _ _ => one_pos) (fun _ _ => ⟨(IsHomogeneous.sum _ _ _ fun _ _ =>
      isHomogeneous_C_mul_X _ _).neg, neg_mem (sum_mem fun j _ => mul_mem (W.AuxNs6544.mem_of_complex_lem_129 (isIntegral_intCast _)) (W.AuxNs6544.aux_lem_24385 j))⟩)
    (fun y _ => by simp [e y, mulVec, dotProduct]) (by positivity) (fun σ x _ _ => by
      simp only [map_neg, norm_neg, map_sum, map_mul, map_intCast, eval₂Hom_X', Nat.sub_zero, pow_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp B * ‖x‖) fun j _ => ?_).trans_eq (by
        rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]))
      rw [norm_mul, norm_intCast]
      exact mul_le_mul (a i j) (norm_le_pi_norm x j) (norm_nonneg _) (Real.exp_pos _).le) (by
      rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, ← mul_assoc, Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  refine ⟨k, fun y m η ⟨n, t, t0, q⟩ => ⟨fun o => n (_root_.funext fun i => ?_), t, t0, fun i => by
    simpa only [pow_one, Nat.cast_one, one_mul] using aux_lem_2106 (of_complex_lem_918 (k i) m) q⟩⟩
  have := (of_complex_lem_918 (b i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : Fin (aux_sym_3558 D.L D.y₀ + 1) → ℂ) = 0 from rfl, norm_zero, pow_one, mul_zero] at this
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 this)).resolve_left d0

end aux_sym_6671.aux_sym_9728.aux_sym_5432
