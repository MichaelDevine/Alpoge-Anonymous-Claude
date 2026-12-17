import Proofs.MvPolynomial.MvpolyPolyMatrixLe14
import Proofs.Matrix.MatrixDetSubmoduleIff7
import Proofs.Convex.ConvexMvpolyMatrix10
import Proofs.MvPolynomial.MvpolyPolyMatrixEq86
import Proofs.Matrix.MatrixDetSubmoduleEqZero4
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_7188.T
open Matrix aux_sym_6671.aux_sym_6966.Q aux_sym_6671.aux_sym_7188.K
open W (aux_sym_816 aux_sym_1372 aux_sym_8415 auxDef_194 AuxNs188 aux_sym_1830 AuxNs173 AuxNs21 AuxNs79 AuxNs2084 aux_sym_5458 aux_sym_2678 matrixDef_334 auxDef_2239 aux_sym_2064)
open aux_sym_10278 (aux_sym_10258 Span AuxNs2478)
open aux_sym_6529.aux_sym_7990 (aux_lem_9774 aux_lem_296 aux_lem_29261)
open W.MvpolyPolyNs67 (aux_lem_9000)

def AuxNs4330 (C : ℕ) (s : ℕ → ℕ) : Prop := ∀ i j, i < j → (6 * s i + 2) ^ (C + 6) ≤ s j
def aux_decl_248 (C Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | k + 1 => (6 * aux_decl_248 C Y k + 2) ^ (C + 6)
section
variable {C C' Y a c : ℕ} {s s' : ℕ → ℕ}
theorem AuxNs4330.p (q : AuxNs4330 C s) (i j : ℕ) (ha : a ≤ 6 * s i + 2) (hc : c ≤ C + 6 := by omega) (h : i < j := by omega) : a ^ c ≤ s j :=
  ((Nat.pow_le_pow_left ha c).trans (Nat.pow_le_pow_right (by omega) hc)).trans (q i j h)
theorem AuxNs4330.aux_sym_73 (q : AuxNs4330 C s) (i j : ℕ) (h : i < j := by omega) : 6 * s i + 2 ≤ s j := (pow_one _).symm.trans_le (q.p i j le_rfl)
theorem AuxNs4330.m (q : AuxNs4330 C s) (i j : ℕ) {b : ℕ} (ha : a ≤ 6 * s i + 2) (hb : b ≤ 6 * s i + 2) (h : i < j := by omega) : a * b ≤ s j :=
  ((Nat.mul_le_mul ha hb).trans_eq (sq _).symm).trans (q.p i j le_rfl)
theorem AuxNs4330.aux_sym_9054 (q : AuxNs4330 C s) (h : C' ≤ C := by omega) : AuxNs4330 C' s := fun i j _ => q.p i j le_rfl
theorem AuxNs4330.aux_sym_76 (q : AuxNs4330 C s) (a : ℕ) : AuxNs4330 C fun k => s (a + k) := fun _ _ h => q _ _ (by omega)
theorem AuxNs4330.aux_sym_4646 (q : AuxNs4330 C s) (q' : AuxNs4330 C s') (l : ∀ k, s k ≤ s' k) (a b : ℕ) (h : a ≤ b := by omega) :
    AuxNs4330 C fun k => if k < 6 then s (a + k) else s' (b + k) := fun i j m => by
  beta_reduce
  split_ifs
  exacts [q _ _ (by omega), (q _ _ (by omega)).trans (l _), by omega, q' _ _ (by omega)]
theorem aux_lem_4881 : AuxNs4330 C (aux_decl_248 C Y) := fun _ _ h => monotone_nat_of_le_succ (f := aux_decl_248 C Y) (fun k =>
  le_trans (by omega) (Nat.le_self_pow (n := C + 6) (by omega) (6 * aux_decl_248 C Y k + 2))) (Nat.succ_le_of_lt h)
theorem AuxNs4330.aux_decl_218 (q : AuxNs4330 C s) (h : Y ≤ s 0) : ∀ k, aux_decl_248 C Y k ≤ s k
  | 0 => h
  | k + 1 => q.p k (k + 1) (by have := q.aux_decl_218 h k; omega) le_rfl
theorem aux_lem_32218 (C a k : ℕ) : ∃ c : ℕ, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (aux_decl_248 C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, fun X L l => le_trans (by
      rw [aux_decl_248]; push_cast; linarith [Nat.ceil_lt_add_one l]) (aux_sym_6826 (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (aux_sym_1023 t 7) (zero_le_one.trans u)
    rw [aux_decl_248, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end

section
variable {A κ κ' h_step_54886 : Type} [Fintype κ] [Fintype κ'] [Fintype h_step_54886] {X : Set A} {B B' : ℝ} {d d' : ℂ} {w w' v v' : ℕ}
  {a : A → κ → ℂ} {b : A → κ' → ℂ} {c : A → h_step_54886 → ℂ}
theorem aux_lem_10225 {f : A → ℂ} (h : AuxNs188 X B w f b) (z : aux_sym_1830 B' d) : AuxNs188 X (B + B') w (fun x => d * f x) b :=
  (aux_lem_9000 _ _ κ' _ _ B' _ 1 _ _ 0 one_pos h).2.2.2.1 d z
theorem aux_lem_7428 (h : AuxNs21 X B d w w' a b) (z : aux_sym_1830 B' d') {B'' : ℝ} (l : B + B' ≤ B'') : AuxNs21 X B'' (d' * d) w w' a b :=
  ⟨fun i => aux_lem_11839 (aux_lem_10225 (h.1 i) z) l fun _ _ => mul_assoc _ _ _, fun i => aux_lem_11839 (aux_lem_10225 (h.2 i) z) l fun _ _ => mul_assoc _ _ _⟩
theorem aux_lem_26406 (h : AuxNs21 X B d w w' a b) (l : B ≤ B') : AuxNs21 X B' d w w' a b :=
  ⟨fun i => aux_lem_11839 (h.1 i) l fun _ _ => rfl, fun i => aux_lem_11839 (h.2 i) l fun _ _ => rfl⟩
theorem aux_lem_16339 (h : AuxNs21 X B d w w' a b) (v0 : 0 < v) : AuxNs21 X (v * B) (d ^ v) (w * v) (w' * v) a b :=
  ⟨fun i => aux_lem_11839 (aux_lem_9000 _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.1 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul],
    fun i => aux_lem_11839 (aux_lem_9000 _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.2 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul]⟩
theorem of_complex_lem_393 (h : AuxNs21 X B d w w' a b) {σ τ : A → ℂ} (e : ∀ x, σ x ^ w = τ x ^ w') :
    AuxNs21 X B d w w' (fun x => σ x • a x) fun x => τ x • b x :=
  ⟨fun i => aux_lem_11839 ((aux_lem_9000 _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.1 i)).2.2.2.2 τ) le_rfl fun x _ => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm], fun i => aux_lem_11839
    ((aux_lem_9000 _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.2 i)).2.2.2.2 σ) le_rfl fun x _ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm]⟩
theorem aux_sym_8482 {f : A → ℂ} (h : AuxNs188 X B w' (fun x => d * f x ^ w) b) (h' : ∀ i, AuxNs188 X B v' (fun x => d' * b x i ^ v) c) (z : aux_sym_1830 B d)
    (z' : aux_sym_1830 B d') (v0 : 0 < v) (v1 : 0 < v') : AuxNs188 X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (w' * v')
      (fun x => d ^ (v + v') * d' ^ (w + w') * f x ^ (w * v)) c :=
  aux_lem_11839 (aux_lem_10225 (of_complex_lem_32 (ρ := 1) (d := d') h (fun i => aux_lem_11839 (h' i) le_rfl fun _ _ => by simp only [one_smul]) v0 v1)
    (W.aux_sym_3091.mul (W.aux_sym_3091.pow z v') (W.aux_sym_3091.pow z' w))) (le_of_eq (by push_cast; ring)) fun _ _ => by ring
theorem aux_lem_2711 (h : AuxNs21 X B d w w' a b) (h' : AuxNs21 X B d' v v' b c) (z : aux_sym_1830 B d) (z' : aux_sym_1830 B d') (aux_sym_6643 : 0 < w) (aux_sym_3055 : 0 < w')
    (v0 : 0 < v) (v1 : 0 < v') :
    AuxNs21 X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (d ^ (v + v') * d' ^ (w + w')) (w * v) (w' * v') a c :=
  ⟨fun i => aux_sym_8482 (h.1 i) h'.1 z z' v0 v1, fun i => mul_comm v w ▸ aux_lem_11839 (aux_sym_8482 (h'.2 i) h.2 z' z aux_sym_3055 aux_sym_6643)
    (le_of_eq (by push_cast; ring)) fun _ _ => by ring⟩
theorem aux_lem_25240 (h : AuxNs21 X B d w w' a b) (d0 : d ≠ 0) (aux_sym_6643 : 0 < w) (aux_sym_9577 : 0 ≤ B + w' * B') {x : A} (m : x ∈ X) (p : AuxNs173 B' (b x)) :
    AuxNs173 (B + w' * B') (a x) := by
  obtain ⟨n, s, s0, p⟩ := p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w' * d) aux_sym_6643
  refine ⟨fun o => ?_, t, ne_zero_pow aux_sym_6643.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ s0) d0)), fun i => aux_lem_31490 aux_sym_6643 aux_sym_9577 (by
    rw [mul_pow, e, mul_assoc]; exact aux_lem_2106 (of_complex_lem_918 (h.1 i) m) p)⟩
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have := (of_complex_lem_918 (h.2 i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : κ → ℂ) = 0 from rfl, norm_zero, zero_pow aux_sym_6643.ne', mul_zero] at this
  exact mul_ne_zero d0 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
omit [Fintype κ]
theorem of_complex_lem_603 {z : κ → ℂ} (h : AuxNs173 B (d • z)) : AuxNs173 B z := let ⟨n, s, s0, p⟩ := h
  ⟨right_ne_zero_of_smul n, s * d, mul_ne_zero s0 (left_ne_zero_of_smul n), fun i => by rw [mul_assoc]; exact p i⟩
theorem of_complex_lem_22 {z : κ → ℂ} (h : AuxNs173 B z) (d0 : d ≠ 0) : AuxNs173 B (d • z) := of_complex_lem_603 (d := d⁻¹) (by rwa [inv_smul_smul₀ d0])
end

variable {D₀ D E : AuxStruct54} {t : Fin 2 → aux_sym_5046 D.n ℚ} {M M' B B' K K' N N' X X' w r : ℕ} {P P' : aux_sym_3583 D.n ℝ → Prop} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ}
theorem of_matrix_lem_130 {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {p : Matrix (Fin E.n) (Fin D.n) ℚ} (s : auxDef_194 D) (a : aux_sym_8415 D₀ D ι N X)
    (b : aux_sym_8415 D E p N' X') : aux_sym_8415 D₀ E (p * ι) (N' * N) X' := by
  refine ⟨aux_lem_296 b.1 a.1, ((rank_mul_le_right _ _).trans_eq a.2.1).antisymm ?_, fun x => by
    rw [Matrix.mul_assoc, a.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => aux_eq_lem_8987 p ι y ▸ b.2.2.2.1 _ (a.2.2.2.1 y m), b.2.2.2.2.1, fun v _ => aux_sym_6529.aux_sym_7990.gen b (fun ω o x =>
      (Submodule.mem_comap (f := ω.mulVecLin ∘ₗ p.mulVecLin)).1 (aux_sym_6529.aux_sym_7990.gen a (fun ω' o' x => Submodule.mem_comap.2 ?_) x)) v⟩
  · have := p.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range p.mulVecLin) = D.n from b.2.1, Module.finrank_fin_fun, add_eq_left,
      Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at this
    refine a.2.1.symm.trans_le ?_
    rw [rank, rank, mulVecLin_mul, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ this _).finrank_eq.le
  · obtain ⟨ω₁, o₁, e⟩ := aux_sym_6529.aux_sym_7990.aux_eq_lem_13612 s b o'
    refine Submodule.subset_span ⟨ω * ω₁, x, fun u => by rw [mul_assoc, o₁ u, ← mul_assoc, o u, mul_assoc], ?_⟩
    show ω *ᵥ p *ᵥ ω' *ᵥ ι *ᵥ x = _
    rw [mulVec_mulVec _ p, e]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
theorem of_det_lem_12 {α : aux_sym_5046 D.n ℚ} (h : D.AuxNs199 D α) (d : matrixDef_334 N α) (k : |(aux_sym_9261 D.L ℤ).det| ≤ X) : aux_sym_8415 D D α N X :=
  let ⟨_, p, _, e⟩ := d; ⟨d, h.1, h.2.2.1, h.2.2.2, k, (det_lem_10 h p e).2.2.2.2.2⟩
theorem aux_lem_10948 {a b c : ℕ} {α : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ} (p : 0 < N) (p' : 0 < N')
    (h : ∀ i j, (α i j).den ∣ N) (h' : ∀ i j, (β i j).den ∣ N') (i j) : ((α * β) i j).den ∣ N * N' := (aux_iff_lem_1642 (mul_pos p p')).2 (by
  rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
  exact sum_mem fun l _ => mul_mul_mul_comm (N : ℚ) _ _ _ ▸ mul_mem ((aux_iff_lem_1642 p).1 (h i l)) ((aux_iff_lem_1642 p').1 (h' l j)))
theorem aux_lem_27267 {η : Matrix (Fin D.n) (Fin E.n) ℚ} {a : aux_sym_5046 E.n ℚ} (h : E.AuxNs199 D η) (i : E.AuxNs199 E a) : E.AuxNs199 D (η * a) :=
  ⟨(rank_mul_eq_left_of_isUnit_det a η (Z.AuxNs34.det_lem_54 i)).trans h.1, h.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, h.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => (congrArg (· ∈ D.X) (aux_eq_lem_8987 η a y)).mpr (h.2.2.2 _ (i.2.2.2 y m))⟩

def aux_sym_7508 (D : AuxStruct54) (t : Fin 2 → aux_sym_5046 D.n ℚ) (B : ℕ) (y : aux_sym_3583 D.n ℝ) : Prop := ∃ l, aux_sym_10258 D B (t 0) l ∧ aux_sym_816 l y = y ∧ aux_sym_5458 D B y
theorem aux_sym_7508.mono {y} (h : aux_sym_7508 D t B y) (l : B ≤ B') : aux_sym_7508 D t B' y :=
  h.imp fun _ a => ⟨a.1.imp fun _ b => ⟨⟨b.1.1, b.1.2.1, aux_lem_9774 b.1.2.2 l⟩, b.2⟩, a.2.1, aux_lem_29261 a.2.2 l⟩
theorem aux_sym_7508.aux_sym_192 {y a} (h : aux_sym_7508 D t B y) (i : AuxNs2478 D N a) (k : |(aux_sym_9261 D.L ℤ).det| ≤ X) (l : N * B ≤ B') (l' : B * (X * N) ^ 2 * N ≤ B') :
    aux_sym_7508 D t B' (aux_sym_816 a y) := by
  obtain ⟨f, ⟨α, b, e⟩, e', s⟩ := h
  have u := Z.AuxNs34.det_lem_54 i.1
  exact ⟨a * f * a⁻¹, ⟨a * α, ⟨aux_sym_6529.aux_sym_7990.aux_lem_28435 i.1 b.1, (congrArg (· ∈ W.aux_sym_11009 D) (show aux_sym_1372 (a * α) = aux_sym_1372 a * aux_sym_1372 α from
    Matrix.map_mul (f := Rat.castHom ℝ))).mpr (((aux_sym_10278.A.aux_decl_187 D).2.2.1 _ i.2.1).2.2 _ b.2.1), aux_lem_9774 (aux_lem_296 i.2.2 b.2.2) l⟩, by
      rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, e, mul_assoc]⟩, by
    rw [← aux_eq_lem_8987, nonsing_inv_mul_cancel_right _ _ u, aux_eq_lem_8987, e'],
    aux_lem_29261 (aux_sym_6529.aux_sym_7990.aux_lem_21359 i.1 i.2.2 (aux_sym_6529.aux_sym_7990.of_det_lem_2 i.1 k i.2.2) s) l'⟩
def aux_sym_1601 (D : AuxStruct54) (t : Fin 2 → aux_sym_5046 D.n ℚ) (M B K : ℕ) (P : aux_sym_3583 D.n ℝ → Prop) : Prop :=
  ∃ k ≤ K, ∃ v, D.AuxStruct153 M k v ∧ (∃ y ∈ D.X, v y ≠ 0) ∧ ∀ y, aux_sym_7508 D t B y → v y ≠ 0 → P y
theorem aux_sym_1601.aux_lem_508 (h : aux_sym_1601 D t M B K P) (d : M ∣ M') (l : B' ≤ B) (l' : K ≤ K') (i : ∀ y ∈ D.X, P y → P' y) : aux_sym_1601 D t M' B' K' P' :=
  let ⟨k, a, v, b⟩ := h
  ⟨k, a.trans l', v, aux_lem_14267 b.1 d, b.2.1, fun y o n => i y o.choose_spec.2.2.1.1 (b.2.2 y (o.mono l) n)⟩
theorem aux_sym_10829 (aux_sym_1028 : complexDef_243) {f g : aux_sym_3583 D.n ℝ → ℂ} (h : D.aux_sym_8435 f) (h' : D.aux_sym_8435 g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, f y * g y = 0) :
    ∀ y ∈ D.X, f y = 0 := let ⟨_, b⟩ := (aux_sym_1028 D).1; let ⟨_, c⟩ := ex aux_sym_1028 b; let ⟨y, m, n⟩ := n
  (c.aux_sym_10829 h h' e).resolve_right fun o => n (o y m)
theorem aux_sym_1601.aux_decl_400 (aux_sym_1028 : complexDef_243) (h : aux_sym_1601 D t M B K P) (h' : aux_sym_1601 D t M B K' P') : aux_sym_1601 D t M B (K + K') fun y => P y ∧ P' y := by
  obtain ⟨k, l, v, f, ⟨y, m, n⟩, p⟩ := h
  obtain ⟨k', l', v', f', n', p'⟩ := h'
  refine ⟨_, add_le_add l l', _, aux_lem_6664 f f', ?_, fun y o n => ⟨p y o (left_ne_zero_of_mul n), p' y o (right_ne_zero_of_mul n)⟩⟩
  by_contra! o
  exact n (aux_sym_10829 aux_sym_1028 f.1.1 f'.1.1 n' o y m)
def AuxNs2654 (D : AuxStruct54) (M w : ℕ) {r : ℕ} (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) : Prop :=
  LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.AuxStruct153 M w) z
theorem AuxNs2654.iff (h : AuxNs2654 D M w z) (f) : D.AuxStruct153 M w f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y :=
  ⟨h.2.2 f, fun ⟨a, e⟩ => aux_lem_7548 (sum_of_finset_lem_4 Finset.univ fun i _ => of_complex_lem_757 (a i) (h.2.1 i)) e⟩
theorem aux_lem_25805 {S} (h : AuxNs2084 D M K S) (l : K' ≤ K) : AuxNs2084 D M K' S := ⟨h.1, fun k q => h.2 k (q.trans l)⟩
theorem aux_lem_3357 {β lam} {H H' : ℝ} (h : aux_sym_2064 D M w z β lam K H) (l : K' ≤ K) (l' : H ≤ H') : aux_sym_2064 D M w z β lam K' H' :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ a => ⟨aux_lem_25805 a.1 l, fun y m => (a.2 y m).imp fun _ b =>
    ⟨b.1, fun i => W.aux_sym_3091.mono (b.2.1 i) l', fun J => W.aux_sym_3091.mono (b.2.2 J) l'⟩⟩⟩
open MvPolynomial W in
theorem of_complex_lem_14 {β cd} (c : AuxStruct245 D β cd) {s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ} (h : ∀ j, D.aux_sym_8435 (s · j)) : D.aux_sym_8435 (aux_decl_357 D β s) := by
  have : aux_decl_357 D β s = ∑ τ : Equiv.Perm (Fin (aux_decl_190 D + 1)), ((Equiv.Perm.sign τ : ℤ) : _ → ℂ) *
      ∏ i, (Fin.cons (s · (τ i)) fun a => aux_decl_266 D (β a) (s · (τ i)) : Fin (aux_decl_190 D + 1) → _ → ℂ) i := funext fun y => by
    rw [aux_decl_357, det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    cases i using Fin.cases <;> rfl
  rw [this]
  refine (aux_decl_241 D).sum_mem fun τ _ => (aux_decl_241 D).mul_mem (intCast_mem _ _) ((aux_decl_241 D).prod_mem fun i _ => ?_)
  cases i using Fin.cases
  exacts [h _, c.aux_lem_8414 (h _) _]
open MvPolynomial W in
theorem of_complex_lem_901 {β cd y} (c : AuxStruct245 D β cd) {s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ} (h : ∀ j, D.aux_sym_8435 (s · j)) (hy : y ∈ D.X) (h0 : aux_decl_357 D β s y ≠ 0) : AuxNs292 D.X s := by
  intro n
  induction n with
  | zero =>
    intro P hP e
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)] at e ⊢
    rw [← eval_C (f := s y) (P.coeff 0), e y hy, map_zero]
  | succ n ih =>
    intro P hP e
    have h1 : ∀ j, pderiv j P = 0 := fun j => ih _ hP.pderiv ((c.aux_sym_10829 (of_complex_lem_14 c h) (eval_of_mvpoly_complex_lem_15 (RingHom.id ℂ) h _) fun x hx => by
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hw => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hw
        (v := fun j => eval (s x) (pderiv j P)) (funext fun a => ?_)) j)
      cases a using Fin.cases with
      | zero => simpa [vecMul, dotProduct, e x hx, mul_comm] using congrArg (eval (s x)) hP.sum_X_mul_pderiv
      | succ a => exact (c.mvpoly_eval_eq_of_complex_lem_17 h P hx a).symm.trans ((c.aux_eq_lem_3894 e hx a).trans (deriv_const _ _))).resolve_left
        fun e => h0 (e y hy))
    have h2 := hP.sum_X_mul_pderiv
    simp only [h1, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left n.succ_ne_zero
theorem aux_exists_lem_460 (aux_sym_1028 : complexDef_243) {Δ} (h : AuxNs79 D M w z Δ) : ∃ I : Fin (W.aux_decl_190 D + 1) → _, W.AuxNs292 D.X fun y => z y ∘ I :=
  let ⟨β, b⟩ := (aux_sym_1028 D).1; let ⟨_, c⟩ := ex aux_sym_1028 b
  (h.aux_sym_8220 β b _ aux_sym_10665.P.aux_sym_4150).imp fun I n => of_complex_lem_901 c (fun j => (h.aux_sym_4243 (I j)).1.1) aux_sym_10665.P.aux_sym_4150 n

end aux_sym_6671.aux_sym_7188.T
