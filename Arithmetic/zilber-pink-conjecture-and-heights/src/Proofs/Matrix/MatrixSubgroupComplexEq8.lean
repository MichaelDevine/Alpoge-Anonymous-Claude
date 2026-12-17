import Proofs.MvPolynomial.MvpolyMatrixRingHom40
import Proofs.General.AuxLeLemmas209
import Proofs.Convex.ConvexMvpolyMatrix10

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_6445
open aux_sym_6671 aux_sym_6671.AuxStruct54
open aux_sym_10278 (AuxNs5727)
variable {F G : ℕ → ℕ} {D : AuxStruct54} {R R' B B' j k r M : ℕ} {κ : Type}
theorem aux_eq_lem_9196 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem aux_lem_23026 (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem aux_le_lem_6523 (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem aux_le_lem_2368 (j R : ℕ) : R ≤ A j R := aux_le_lem_6523 j.zero_le R
theorem aux_sym_4865 (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.aux_sym_302 b).trans (N.aux_sym_7269 b)
theorem aux_lem_13758 (h : 9 ≤ j) : AuxStruct114 (A j) := ⟨aux_lem_23026 j, aux_le_lem_6523 h⟩
theorem aux_sym_10656 (g : AuxStruct114 F) (R : ℕ) : R ≤ F R := (aux_le_lem_2368 9 R).trans (g.le R)
theorem aux_lem_14776 (g : AuxStruct114 F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (aux_sym_10656 g) h R
theorem aux_mono_lem_10 (g : AuxStruct114 F) (j : ℕ) : Monotone F^[j] := g.mono.iterate j
theorem aux_lem_27188 (g : AuxStruct114 F) (h : 0 < j) : AuxStruct114 F^[j] := ⟨aux_mono_lem_10 g j, fun R => (g.le R).trans (aux_lem_14776 g (j := 1) h R)⟩
theorem aux_le_lem_302 (g : AuxStruct114 F) (j R : ℕ) : A (9 * j) R ≤ F^[j] R := by
  induction j with
  | zero => rfl
  | succ j h => rw [Nat.mul_succ, add_comm, ← aux_eq_lem_9196, Function.iterate_succ_apply']; exact (g.le _).trans (g.mono h)
theorem aux_lem_14892 (F : ℕ → ℕ) (j : ℕ) : aux_sym_8270^[j] F = F^[99 ^ j] := by
  induction j with
  | zero => rfl
  | succ j h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem aux_lem_7231 {K : Type} [CommRing K] {z : K} (h : aux_sym_1701 R z) (l : R ≤ R') : aux_sym_1701 R' z :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, fun i => (u.2.2.1 i).trans (Nat.cast_le.2 l), u.2.2.2⟩
theorem aux_lem_30636 {K α : Type} [Field K] [AuxNs165 K α] {z : α} (h : auxDef_6426 K R z) (l : R ≤ R') : auxDef_6426 K R' z := fun i => aux_lem_7231 (h i) l
theorem aux_lem_31347 {α : Type} [AuxNs165 ℂ α] {S : α → Prop} (h : aux_sym_7604 R S) (l : R ≤ R') : aux_sym_7604 R' S := fun w a w' a' e =>
  h w a w' a' fun P Q p q => e P Q ⟨p.1.trans l, fun m => aux_lem_7231 (p.2 m) l⟩ ⟨q.1.trans l, fun m => aux_lem_7231 (q.2 m) l⟩
theorem aux_sym_9924 (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, aux_lem_30636 h.2.2 l⟩
theorem aux_sym_4876 {σ τ : Type} {α : Matrix σ τ ℚ} (h : AuxNs4330 R α) (l : R ≤ R') : AuxNs4330 R' α := fun i j => aux_lem_7231 (h i j) l
theorem aux_lem_32283 (h : AuxNs34 M R) (l : R ≤ R') : AuxNs34 M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem aux_lem_5725 {Γ} (h : AuxNs5727 D Γ R) (l : R ≤ R') : AuxNs5727 D Γ R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem aux_lem_1353 {n} {γ : aux_sym_5527 n} (h : aux_sym_4990 R γ) (l : R ≤ R') : aux_sym_4990 R' γ :=
  fun i j => ⟨(h i j).1.trans (Nat.cast_le.2 l), (h i j).2.trans (Nat.cast_le.2 l)⟩
theorem aux_lem_29947 (h : subgroupDef_26 D M R) (l : R ≤ R') : subgroupDef_26 D M R' :=
  ⟨h.1.trans (Subgroup.closure_mono fun _ u => ⟨u.1, aux_lem_1353 u.2 l⟩), fun γ m => (h.2 γ m).imp fun _ u => ⟨aux_lem_1353 u.1 l, u.2⟩⟩
theorem aux_sym_1633.mono {x : κ → ℂ} (h : aux_sym_1633 R x) (l : R ≤ R') : aux_sym_1633 R' x := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => aux_lem_7231 (u.2 i) l⟩⟩
theorem aux_sym_1951.mono {y} (h : aux_sym_1951 D R y) (l : R ≤ R') : aux_sym_1951 D R' y := ⟨h.1, aux_lem_30636 h.2 l⟩
theorem aux_sym_3715.mono {K K' : ℂ → Prop} {η : _ → Fin r → ℂ} {f : _ → κ → ℂ} (h : aux_sym_3715 D K j η f) (l : ∀ z, K z → K' z) : aux_sym_3715 D K' j η f :=
  h.imp fun _ => .imp fun _ u => ⟨u.1, fun i => ⟨(u.2 i).1, fun m => l _ ((u.2 i).2.1 m), (u.2 i).2.2⟩⟩
theorem aux_sym_10954 {η : _ → Fin r → ℂ} (h : aux_sym_2962.AuxStruct50 M k η) : aux_decl_960 D M k η := ⟨h.2.2.2.1, h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, a, b⟩ =>
  aux_sym_7188.K.aux_lem_7548 (aux_sym_7188.K.eval_of_mvpoly_complex_lem (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) a) b⟩⟩
variable (f : F ≤ G) (l : R ≤ R')
include f
theorem AuxNs4464.mono {Γ} {u : _ → Fin r → ℂ} (h : AuxNs4464 F D B Γ k u) : AuxNs4464 G D B Γ k u :=
  ⟨⟨aux_lem_5725 h.sz.1 (f _), h.sz.2.1.trans (f _), fun B b y c => (h.sz.2.2 B b y c).mono (f _)⟩, h.aux_sym_4243, h.sep⟩
theorem AuxNs1962.mono (h : AuxNs1962 F) : AuxNs1962 G := fun D R y s p => ⟨(h D R y s p).1.imp fun _ u => ⟨u.1, u.2.mono (f _)⟩, fun α a b c =>
  let ⟨u, v, N, w, w'⟩ := (h D R y s p).2 α a b c
  ⟨⟨u.1, fun a z => (u.2 a z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (f _))
    (pos_of_mul_pos_left (one_pos.trans_le ((u.2 a z).trans_eq (mul_comm _ _))) (Nat.cast_nonneg _)).le)⟩, v, N, w.trans (f _), w'⟩⟩
theorem AuxNs6432.mono (h : AuxNs6432 F) : AuxNs6432 G := fun D R s => let ⟨m, E, π, ι, a, b⟩ := h D R s
  ⟨m, E, π, ι, fun j => ⟨aux_sym_9924 (a j).1 (f _), (a j).2.1, aux_sym_4876 (a j).2.2.1 (f _), aux_sym_4876 (a j).2.2.2.1 (f _), (a j).2.2.2.2⟩, b⟩
theorem AuxNs845.mono (h : AuxNs845 F) : AuxNs845 G := fun H D φ z M R a b c d e i j k m =>
  (h H D φ z M R a b c d e i j k m).imp fun _ u => ⟨aux_lem_5725 u.1 (f _), u.2⟩
theorem AuxNs3181.mono (h : AuxNs3181 F) : AuxNs3181 G := fun D R c a b => (h D R c a b).imp fun _ u => ⟨aux_sym_4876 u.1 (f _), aux_sym_4876 u.2.1 (f _), u.2.2⟩
omit f in
theorem aux_lem_16582 (g : AuxStruct114 F) (h : auxDef_12687 F) (j : ℕ) : auxDef_12687 F^[j + 1] := fun D R s =>
  have e : F^[j + 1] R = F (F^[j] R) := Function.iterate_succ_apply' _ _ _
  have l := aux_lem_14776 g (Nat.le_add_left 1 j) R
  ⟨e ▸ (h D _ (aux_sym_9924 s (aux_lem_14776 g j.zero_le R))).1, fun U y N v a b c i k => ((h D R s).2.1 U y N v a b c i k).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (sq_nonneg _)), fun M a b => aux_lem_29947 ((h D R s).2.2 M a b) l⟩
include l
theorem Val.mono {u : _ → κ → ℂ} (h : Val F D R u) : Val G D R' u := fun B b y c => (h B (l.trans b) y c).mono (f _)
theorem aux_sym_2117.mono (h : aux_sym_2117 F D R) : aux_sym_2117 G D R' := ⟨aux_sym_9924 h.sd l, fun B b Γ k n u x y z => (h.dim B (l.trans b) Γ k n u x y z).trans
  (Nat.mul_le_mul_right _ (f _)), fun B b Γ k k' u x y z => h.aux_sym_4091 B (l.trans b) Γ k k' u x y fun y c => z y (c.mono (f _)),
    fun B b M m => aux_lem_29947 (h.gen B (l.trans b) M m) (f _)⟩
theorem AuxNs1643.mono (h : AuxNs1643 F D R) : AuxNs1643 G D R' := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h B (l.trans b) M m; ⟨Γ, a, k, r, u, c.mono f⟩
theorem AuxNs346.mono {P Q : ∀ (_ _ : ℕ) {r : ℕ}, (aux_sym_3583 D.n ℝ → Fin r → ℂ) → Prop} (h : AuxNs346 F D P R) (q : ∀ M w r η, @P M w r η → Q M w η) :
    AuxNs346 G D Q R' := fun B b M m x y z => let ⟨w, r, η, a, c, d, e⟩ := h B (l.trans b) M m x y z
  ⟨w, r, η, a, c.trans (f _), q _ _ _ _ d, e.mono f le_rfl⟩
end aux_sym_4729.aux_sym_6445
