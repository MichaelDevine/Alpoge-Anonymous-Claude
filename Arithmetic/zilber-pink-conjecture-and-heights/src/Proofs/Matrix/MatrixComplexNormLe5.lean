import Proofs.Norm.ComplexNorm2
import Proofs.Matrix.MatrixDetTrace49

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.H
open aux_sym_6671 aux_sym_6671.H AuxNs4961 Matrix
open aux_sym_9078.aux_sym_6091 (aux_sym_5701)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_9406 aux_lem_4824 aux_lem_14407 of_matrix_lem_127)
variable {R R' j k a : ℕ} {P : ℕ → Prop}
theorem aux_le_lem_5141 (k x : ℕ) : aux_sym_3620.aux_sym_8248 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, aux_sym_3620.aux_eq_lem_13993, pow_add]
    have h1 : 2 ^ aux_sym_3620.aux_sym_8248 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem aux_le_lem_9369 (k R : ℕ) : aux_sym_3620.E k R ≤ A k R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [aux_sym_3620.aux_eq_lem_13095, aux_eq_lem_3028]
    refine (aux_le_lem_5141 _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans
      (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem aux_decl_580 (h : ∃ c, c ≤ aux_sym_3620.E j R ∧ P c) : ∃ c ≤ A j R, P c := h.imp fun _ h => ⟨h.1.trans (aux_le_lem_9369 j R), h.2⟩
theorem aux_decl_269 (h : ∃ c ≤ R, P c) (e : R ≤ R') : ∃ c ≤ R', P c := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem aux_decl_80 {K : ℝ} (h : K ≤ a) (k : ℕ) (B : ℝ) (b : 2 ≤ B) : K * B ^ k ≤ B ^ (a + k) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two b a)))
    (by positivity)
theorem aux_sym_1382.up {D : AuxStruct54} (h : aux_sym_1382 D R) (e : R ≤ R') : aux_sym_1382 D R' :=
  have c : (R : ℝ) ≤ R' := Nat.cast_le.2 e
  ⟨h.aux_sym_7269.trans e, ⟨h.sz.1.trans e, fun i j k => (h.sz.2 i j k).trans e⟩, h.aux_sym_3129.trans c, fun y m => (h.co y m).trans c, aux_decl_269 h.us e⟩
theorem aux_lem_25990 {D : AuxStruct54} {C : D.AuxNs171} (h : AuxNs2420.mvpolyComplexEvalDef_33 C R) (e : R ≤ R') : AuxNs2420.mvpolyComplexEvalDef_33 C R' := fun c₀ =>
  (h c₀).imp fun _ h => ⟨fun p m => ⟨(h.1 p m).1.trans e, fun ν => aux_sym_7446 ((h.1 p m).2 ν) e⟩, h.2⟩
theorem aux_sym_3535.up {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} (h : aux_sym_3535 R C ζ) (e : R ≤ R') : aux_sym_3535 R' C ζ :=
  ⟨h.aux_sym_9322.up e, h.aux_sym_9820, ⟨h.aux_sym_7755.1.trans e, h.aux_sym_7755.2.1.trans e, aux_sym_7446 h.aux_sym_7755.2.2.1 e, aux_lem_25990 h.aux_sym_7755.2.2.2 e⟩, aux_decl_269 h.aux_sym_2765 e, aux_decl_269 h.aux_sym_6827 e, fun c₀ =>
    (h.eqn c₀).imp fun _ h => ⟨fun f m t ρ r s => (h.1 f m t ρ r s).trans (by gcongr; exact one_le_two), h.2⟩⟩

section
variable {n c c' : ℕ} {X K : Type} [NormedField K] (w : X → ℝ → Prop) (m : X → ℝ)
def aux_sym_7279 (c : ℕ) (M : X → aux_sym_5046 n K) : Prop := ∀ x B, 2 ≤ B → w x B → aux_sym_5701 (B ^ c * |m x|) (M x)
variable {w m} {M M' : X → aux_sym_5046 n K}
theorem aux_sym_7279.aux_decl_157 (a c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → aux_sym_5701 (a * B ^ c * |m x|) (M x)) : aux_sym_7279 w m (a + c) M :=
  fun x B b p => aux_lem_804 (h x B b p) (mul_le_mul_of_nonneg_right (aux_decl_80 le_rfl c B b) (abs_nonneg _))
theorem aux_sym_7279.up (h : aux_sym_7279 w m c M) (l : c ≤ c') : aux_sym_7279 w m c' M := fun x B b p => aux_lem_804 (h x B b p)
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem aux_sym_7279.aux_sym_73 (h : aux_sym_7279 w 1 c M) (h' : aux_sym_7279 w m c' M') : aux_sym_7279 w m (n + (c + c')) fun x => M x * M' x :=
  .aux_decl_157 n _ fun x B b p => aux_lem_804 (aux_lem_9406 (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem aux_sym_7279.r (h : aux_sym_7279 w m c M) (h' : aux_sym_7279 w 1 c' M') : aux_sym_7279 w m (n + (c + c')) fun x => M x * M' x :=
  .aux_decl_157 n _ fun x B b p => aux_lem_804 (aux_lem_9406 (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem aux_sym_7279.add (h : aux_sym_7279 w m c M) (k : aux_sym_7279 w m c' M') : aux_sym_7279 w m (2 + (c + c')) fun x => M x + M' x :=
  .aux_decl_157 2 _ fun x B b p => aux_lem_804 (aux_lem_4824 (h.up (Nat.le_add_right c c') x B b p) (k.up (Nat.le_add_left c' c) x B b p))
    (le_of_eq (by push_cast; ring))
theorem aux_sym_7279.aux_sym_191 (h : aux_sym_7279 w m c M) : aux_sym_7279 w m c fun x => -M x := fun x B b p => aux_lem_14407 (h x B b p)
theorem aux_sym_7279.aux_sym_79 (h : aux_sym_7279 w m c M) : aux_sym_7279 w m c fun x => (M x)ᵀ := fun x B b p => of_matrix_lem_127 (h x B b p)
theorem aux_sym_7279.aux_sym_60 (h : aux_sym_7279 w m c M) (k : aux_sym_7279 w m c' M') : aux_sym_7279 w m (2 + (c + c')) fun x => M x - M' x := by
  simpa only [sub_eq_add_neg] using h.add k.aux_sym_191
theorem aux_sym_7279.smul (r : K) (s : ‖r‖ ≤ a) (h : aux_sym_7279 w m c M) : aux_sym_7279 w m (a + c) fun x => r • M x := .aux_decl_157 a c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul s (h x B b p i j) (norm_nonneg _) a.cast_nonneg).trans_eq (mul_assoc _ _ _).symm)
theorem aux_sym_7279.const {C : aux_sym_5046 n K} (h : aux_sym_5701 a C) : aux_sym_7279 w 1 (a + 0) fun _ => C := .aux_decl_157 a 0 fun _ _ _ _ i j => (h i j).trans_eq (by simp)
theorem aux_sym_7279.aux_sym_62 : aux_sym_7279 w 1 0 fun _ => (1 : aux_sym_5046 n K) := fun _ _ _ _ i j => by
  change ‖(1 : aux_sym_5046 n K) i j‖ ≤ _
  rw [one_apply]; split_ifs <;> simp
theorem aux_sym_7279.aux_sym_353 (h : ∀ x B, w x B → aux_sym_5701 B (M x)) : aux_sym_7279 w 1 1 M := fun x B _ p => aux_lem_804 (h x B p) (by simp)
theorem aux_sym_7279.wt (h : ∀ x B, w x B → aux_sym_5701 (m x) (M x)) : aux_sym_7279 w m 0 M :=
  fun x B _ p => aux_lem_804 (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)
theorem aux_sym_7279.aux_decl_76 {D : AuxStruct54} (s : AuxNs4961.aux_sym_1601 D R) {v : X → aux_sym_3583 D.n K} (a : ℕ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ a * B) :
    aux_sym_7279 w 1 (D.n * (a * R) + 1) fun x => ad D.L K (v x) := by
  have hC : ∀ i j k, ‖(D.L.c i j k : K)‖ ≤ R := fun i j k => by
    have : ‖(D.L.c i j k : K)‖ ≤ (D.L.c i j k).natAbs := by
      rw [← mul_one (D.L.c i j k : K), ← zsmul_eq_mul]
      refine (norm_zsmul_le _ _).trans (le_of_eq ?_)
      rw [norm_one, mul_one, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    exact this.trans (Nat.cast_le.2 (s.2 i j k))
  refine .aux_decl_157 _ 1 fun x B b p i j => ?_
  rw [aux_sym_6671.ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * B * R) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC l i j) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  push_cast
  ring
end
end aux_sym_4729.H
