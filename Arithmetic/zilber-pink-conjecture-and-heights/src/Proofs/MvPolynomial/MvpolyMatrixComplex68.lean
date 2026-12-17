import Proofs.MvPolynomial.MvpolyMatrixSubmodule9
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)

def aux_sym_207 {ι E : Type} [Norm E] (B : ι → ℝ) (f : ι → E) : Prop := ∃ c : ℕ, ∀ i, ‖f i‖ ≤ B i ^ c
def aux_sym_5904 {ι m n E : Type} [Norm E] (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, aux_sym_207 B fun i => F i p q
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E}
theorem aux_sym_207.aux_sym_224 {f' : ι → E'} (h : aux_sym_207 B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : aux_sym_207 B f' :=
  let ⟨c, h⟩ := h; ⟨c, fun i => (e i).trans (h i)⟩
theorem aux_sym_207.self (h : ∀ i, ‖f i‖ ≤ B i) : aux_sym_207 B f := ⟨1, fun i => by simpa using h i⟩
theorem aux_sym_207.mul (h : aux_sym_207 B f) (h' : aux_sym_207 B f') : aux_sym_207 B fun i => f i * f' i :=
  let ⟨c, h⟩ := h; let ⟨c', h'⟩ := h'
  ⟨c + c', fun i => (norm_mul_le _ _).trans (by
    rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))⟩
theorem aux_sym_5904.congr {F F' : ι → Matrix m n E} (h : aux_sym_5904 B F) (e : ∀ i, F' i = F i) : aux_sym_5904 B F' := by rwa [funext e]
theorem aux_sym_5904.aux_sym_191 {F : ι → Matrix m n E} (h : aux_sym_5904 B F) : aux_sym_5904 B fun i => -F i := fun p q =>
  (h p q).aux_sym_224 fun _ => (norm_neg _).le
theorem aux_sym_5904.aux_sym_79 {F : ι → Matrix m n E} (h : aux_sym_5904 B F) : aux_sym_5904 B fun i => (F i)ᵀ := fun p q => h q p
theorem aux_sym_5904.sub' {F : ι → Matrix m n E} (h : aux_sym_5904 B F) (a : l → m) (b : k → n) : aux_sym_5904 B fun i => (F i).submatrix a b :=
  fun _ _ => h _ _
theorem aux_sym_5904.map {F : ι → Matrix m n E} (h : aux_sym_5904 B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : aux_sym_5904 B fun i => (F i).map φ :=
  fun p q => (h p q).aux_sym_224 fun _ => e _
theorem aux_sym_5904.aux_sym_97 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : aux_sym_5904 B F₁) (h₂ : aux_sym_5904 B F₂) (h₃ : aux_sym_5904 B F₃) (h₄ : aux_sym_5904 B F₄) : aux_sym_5904 B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [h₁ p q, h₂ p q, h₃ p q, h₄ p q]
theorem aux_sym_5904.aux_sym_3327 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : aux_sym_5904 B F₁) (h₂ : aux_sym_5904 B F₂) :
    aux_sym_5904 B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [h₁ p q, h₂ p q]
variable (hB : ∀ i, 2 ≤ B i)
include hB
theorem aux_sym_207.const (x : E) : aux_sym_207 B fun _ => x :=
  let ⟨c, h⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_two (α := ℝ))
  ⟨c, fun i => h.le.trans (pow_le_pow_left₀ zero_le_two (hB i) c)⟩
theorem aux_sym_207.add (h : aux_sym_207 B f) (h' : aux_sym_207 B f') : aux_sym_207 B fun i => f i + f' i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun i => (norm_add_le _ _).trans ?_⟩
  have aux_sym_8407 : 1 ≤ B i := one_le_two.trans (hB i)
  have a1 := (h i).trans (pow_le_pow_right₀ aux_sym_8407 (Nat.le_add_right c c'))
  have a2 := (h' i).trans (pow_le_pow_right₀ aux_sym_8407 (Nat.le_add_left c' c))
  rw [pow_succ]
  nlinarith [hB i, (norm_nonneg _).trans a1]
theorem aux_sym_207.pow (h : aux_sym_207 B f) (c : ℕ) : aux_sym_207 B fun i => f i ^ c := by
  induction c with
  | zero => simpa using aux_sym_207.const hB (1 : E)
  | succ c ih => simpa only [pow_succ] using ih.mul h
theorem aux_sym_207.aux_sym_39 (s : Finset m) {F : m → ι → E} (h : ∀ a, aux_sym_207 B (F a)) : aux_sym_207 B fun i => ∑ a ∈ s, F a i := by
  induction s using Finset.cons_induction with
  | empty => simpa using aux_sym_207.const hB (0 : E)
  | cons a s ha ih => simpa only [Finset.sum_cons] using aux_sym_207.add hB (h a) ih
theorem aux_sym_5904.const (A : Matrix m n E) : aux_sym_5904 B fun _ => A := fun _ _ => aux_sym_207.const hB _
theorem aux_sym_5904.add {F F' : ι → Matrix m n E} (h : aux_sym_5904 B F) (h' : aux_sym_5904 B F') : aux_sym_5904 B fun i => F i + F' i := fun p q =>
  aux_sym_207.add hB (h p q) (h' p q)
theorem aux_sym_5904.aux_sym_60 {F F' : ι → Matrix m n E} (h : aux_sym_5904 B F) (h' : aux_sym_5904 B F') : aux_sym_5904 B fun i => F i - F' i :=
  (aux_sym_5904.add hB h h'.aux_sym_191).congr fun _ => sub_eq_add_neg _ _
theorem aux_sym_5904.smul (x : E) {F : ι → Matrix m n E} (h : aux_sym_5904 B F) : aux_sym_5904 B fun i => x • F i := fun p q =>
  (aux_sym_207.const hB x).mul (h p q)
theorem aux_sym_5904.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : aux_sym_5904 B F) (h' : aux_sym_5904 B F') :
    aux_sym_5904 B fun i => F i * F' i := fun p q =>
  aux_sym_207.aux_sym_39 hB Finset.univ (F := fun a i => F i p a * F' i a q) fun a => (h p a).mul (h' a q)
theorem aux_sym_5904.aux_sym_2926 [Fintype m] [Fintype n] {F : ι → Matrix m n E} (h : aux_sym_5904 B F) : ∃ c : ℕ, ∀ i, aux_sym_5701 (B i ^ c) (F i) := by
  choose c hc using h
  exact ⟨∑ x : m × n, c x.1 x.2, fun i p q => (hc p q i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i))
    (Finset.single_le_sum (f := fun x : m × n => c x.1 x.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p, q))))⟩
end

theorem of_matrix_lem_149 {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x a, x a ^ 2 ≤ K * (x ⬝ᵥ Q *ᵥ x)) : aux_sym_5701 K Q⁻¹ := by
  intro a j
  have e : (fun a => Q⁻¹ a j) ⬝ᵥ Q *ᵥ (fun a => Q⁻¹ a j) = Q⁻¹ j j := by
    have : (Q *ᵥ fun a => Q⁻¹ a j) = Pi.single j 1 := by
      funext b
      have := congrFun (congrFun (mul_nonsing_inv Q ((isUnit_iff_isUnit_det _).1 hQ.isUnit)) b) j
      rw [Pi.single_apply, ← one_apply, ← this]; rfl
    rw [this, dotProduct_single, mul_one]
  have h1 := h (fun a => Q⁻¹ a j) a
  have h2 := h (fun a => Q⁻¹ a j) j
  rw [e] at h1 h2
  have h3 : Q⁻¹ j j ≤ K := by
    by_contra hc
    push Not at hc
    nlinarith
  exact abs_le_of_sq_le_sq (by nlinarith) hK

theorem aux_lem_621 {n : Type} [Fintype n] {Q : Matrix n n ℝ} {M t : ℝ} (hQ : aux_sym_5701 M Q) {x : n → ℝ} (h : ∀ a, x a ^ 2 ≤ t) :
    x ⬝ᵥ Q *ᵥ x ≤ Fintype.card n * (Fintype.card n * (M * t)) := by
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
  have h1 : |x a * x b| ≤ t := abs_le.2 ⟨by nlinarith [h a, h b, sq_nonneg (x a + x b)],
    by nlinarith [h a, h b, sq_nonneg (x a - x b)]⟩
  calc x a * (Q a b * x b) = Q a b * (x a * x b) := by ring
    _ ≤ |Q a b| * |x a * x b| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ M * t := mul_le_mul (hQ a b) h1 (abs_nonneg _) ((norm_nonneg _).trans (hQ a b))
end aux_sym_2832.aux_sym_7288
