import Proofs.Matrix.MatrixDetZmod22
import Proofs.MvPolynomial.MvpolyPolyMatrix186
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex aux_sym_6671.Z.AuxNs34
open aux_sym_7836 (aux_sym_10647)
open W (aux_sym_816 aux_sym_8415 auxDef_194 AuxNs188 aux_sym_1830 AuxNs173 Le AuxNs21 AuxNs79 aux_sym_4529 AuxStruct121 aux_decl_190)
open aux_sym_10278 (AuxNs363)
open W.MvpolyPolyNs67 (aux_lem_9000)
open aux_sym_2639 (aux_sym_3340 logDef_29)
variable {D₀ D : AuxStruct54} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

theorem of_complex_lem_32 {A : Type} {X : Set A} {w w₀ k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {c : A → κ' → ℂ} {d ρ : ℂ} (h : AuxNs188 X B w a b)
    (h' : ∀ i, AuxNs188 X B' w₀ (fun x => d * (ρ • b x) i ^ k) c) (aux_sym_5270 : 0 < k) (aux_sym_6643 : 0 < w₀) :
    AuxNs188 X (k * B + w * B') (w * w₀) (fun x => d ^ w * (ρ ^ w * a x) ^ k) c :=
  (aux_lem_9000 _ _ _ _ _ B' _ _ _ _ c aux_sym_6643 ((aux_lem_9000 _ _ κ _ _ 0 _ _ _ _ 0 aux_sym_5270 (aux_lem_9000 _ _ κ _ _ 0 _ _ _ _ 0 aux_sym_5270
    ((aux_lem_9000 _ _ κ _ _ 0 _ _ _ _ 0 aux_sym_5270 h).2.2.2.2 fun _ => ρ)).2.1).2.2.2.2 fun _ => d)).1 h'
theorem of_complex_lem_275 {z : κ → ℂ} (h : AuxNs173 B z) (l : B ≤ B') : AuxNs173 B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.aux_sym_3091.mono (a.2 i) l⟩)
theorem aux_lem_28492 {r M w Δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (h : AuxNs79 D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.aux_sym_722 x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem aux_lem_16158 {r M w Δ Δ' : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (h : AuxNs79 D M w z Δ) (l : Δ ≤ Δ') : AuxNs79 D M w z Δ' :=
  ⟨⟨h.pos.1, h.pos.2.1, h.pos.2.2.1, h.pos.2.2.2.1, h.pos.2.2.2.2.trans l⟩, h.aux_sym_4243, h.sep, h.aux_sym_8220, h.int, fun M' k n f a b c =>
    (h.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), h.aux_sym_8427, h.aux_sym_722, h.aux_sym_10814⟩
theorem of_complex_lem_932 {z : aux_sym_3583 D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : AuxStruct121 D z Ξ B s 𝔇) (l : B ≤ B') : AuxStruct121 D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.aux_sym_3091.mono a.2.1 l,
    fun i => aux_lem_11839 (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.aux_sym_3091.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem aux_lem_22153 {α : aux_sym_3340 D₀ D} {N N' X X' : ℕ} (h : aux_sym_8415 D₀ D α N X) (l : N ≤ N') (l' : X ≤ X') : aux_sym_8415 D₀ D α N' X' :=
  ⟨h.1.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 l'), h.2.2.2.2.2⟩
theorem det_lem_10 {α : aux_sym_5046 D.n ℚ} {N : ℕ} (h : D.AuxNs199 D α) (p : 0 < N) (d : ∀ i j, (α i j).den ∣ N) :
    aux_sym_8415 D D α N ((aux_sym_9261 D.L ℤ).det.natAbs + 3) := ⟨⟨N, p, le_rfl, d⟩, h.1, h.2.2.1, h.2.2.2, by push_cast; omega, fun v _ =>
  Submodule.subset_span ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by
    rw [one_mulVec, mulVec_mulVec, mul_nonsing_inv _ (det_lem_54 h), one_mulVec]⟩⟩
theorem aux_lem_20818 : aux_sym_8415 D D 1 ((aux_sym_9261 D.L ℤ).det.natAbs + 3) ((aux_sym_9261 D.L ℤ).det.natAbs + 3) :=
  det_lem_10 aux_lem_20394 (by omega) (aux_lem_13046 (by omega) (nsmul_mem (one_mem _) _))
theorem aux_sym_1023 {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem aux_sym_6826 {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : (b + 1) * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  rw [pow_add, pow_mul]
  refine mul_le_mul (aux_sym_1023 h b) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right (aux_sym_1023 h a) (show 0 ≤ t by linarith), le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t by linarith)]

end aux_sym_6671.aux_sym_6966.Q
