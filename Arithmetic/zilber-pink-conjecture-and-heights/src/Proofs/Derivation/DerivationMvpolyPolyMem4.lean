import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix81
import Proofs.MvPolynomial.MvpolyPolyMatrix234
import Proofs.MvPolynomial.MvpolyMatrixDetEq76

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9728
open MvPolynomial Classical
open aux_sym_2639 (complexDef_150 AuxNs5727)
open W (AuxStruct121 AuxStruct50 aux_decl_357 aux_decl_266 aux_decl_190 AuxNs188 AuxNs79 aux_sym_1830 aux_sym_4529 AuxNs173)

section h_step_32694
variable {D : AuxStruct54}

theorem sum_mem_of_subgroup_complex_lem {ι : Type} (Γ : Subgroup (aux_sym_5527 D.n)) {k : ℕ} (s : Finset ι) (c : ι → ℂ)
    (g : ι → aux_sym_3583 D.n ℝ → ℂ) (hg : ∀ i, complexDef_150 D Γ k (g i)) : complexDef_150 D Γ k (fun y => ∑ i ∈ s, c i * g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aux_lem_17410 Γ k
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, c i * g i y) = c a • g a + fun y => ∑ i ∈ s, c i * g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact of_complex_lem_109 Γ (of_complex_lem_741 Γ _ (hg a)) ih

theorem eval_eq_of_mvpoly_complex_lem_19 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (t : ℂ)
    (v : ι → ℂ) : eval (fun i => t * v i) P = t ^ n * eval v P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have aux_sym_8921 : ∑ i, e i = n := by
    have := hP (mem_support_iff.1 he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

def matrixComplexDef_164 (s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (y : aux_sym_3583 D.n ℝ) : Matrix (aux_sym_8644 D) (aux_sym_8644 D) ℂ :=
  Matrix.of fun j => (Fin.cons (s y j) fun a => aux_decl_266 D (β a) (s · j) y : aux_sym_8644 D → ℂ)

theorem det_eq_of_complex_lem_6 (s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (i : aux_sym_8644 D) (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ)
    (y : aux_sym_3583 D.n ℝ) : aux_sym_1028 β s i k f y = ((matrixComplexDef_164 s β y).updateRow i (Fin.cons (k * f y) fun a => aux_decl_266 D (β a) f y)).det :=
  rfl

theorem eq_of_complex_lem_895 (s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (i : aux_sym_8644 D) (y : aux_sym_3583 D.n ℝ) :
    aux_sym_1028 β s i 1 (s · i) y = aux_decl_357 D β s y := by
  rw [det_eq_of_complex_lem_6]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y i) fun a => aux_decl_266 D (β a) (s · i) y : aux_sym_8644 D → ℂ) = matrixComplexDef_164 s β y i := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this, Matrix.updateRow_eq_self]; rfl

theorem eq_zero_of_complex_lem_169 (s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) {i l : aux_sym_8644 D} (hl : l ≠ i)
    (y : aux_sym_3583 D.n ℝ) : aux_sym_1028 β s i 1 (s · l) y = 0 := by
  rw [det_eq_of_complex_lem_6]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y l) fun a => aux_decl_266 D (β a) (s · l) y : aux_sym_8644 D → ℂ) = matrixComplexDef_164 s β y l := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this]; exact Matrix.det_updateRow_eq_zero hl

def complexDerivDef_24 (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (F : D.X × ℂ → ℂ) (p : D.X × ℂ) : aux_sym_8644 D → ℂ :=
  Fin.cons (p.2 * deriv (fun u => F (p.1, u)) p.2) fun a => aux_decl_266 D (β a) (aux_sym_2914 F p.2) p.1

def detComplexDef_6 (s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (h : aux_sym_3583 D.n ℝ → ℂ) (d : ℕ) (i : aux_sym_8644 D)
    (F : D.X × ℂ → ℂ) : D.X × ℂ → ℂ :=
  fun p => p.2 ^ d * h p.1 * ((matrixComplexDef_164 s β p.1).updateRow i (complexDerivDef_24 β F p)).det

def complexDef_354 (D : AuxStruct54) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) : Prop := ∀ a f g (c : ℂ), D.aux_sym_8435 f → D.aux_sym_8435 g → ∀ y ∈ D.X,
  aux_decl_266 D (β a) (f * g) y = f y * aux_decl_266 D (β a) g y + g y * aux_decl_266 D (β a) f y ∧
    ∀ u, Set.EqOn u (c • f + g) D.X → aux_decl_266 D (β a) u y = c * aux_decl_266 D (β a) f y + aux_decl_266 D (β a) g y

theorem eq_of_complex_lem_996 {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} (hc : complexDef_354 D β) {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f)
    (hg : D.aux_sym_8435 g) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (a : Fin (aux_decl_190 D)) (c : ℂ) (u : aux_sym_3583 D.n ℝ → ℂ)
    (hu : Set.EqOn u (c • f + g) D.X) : aux_decl_266 D (β a) u y = c * aux_decl_266 D (β a) f y + aux_decl_266 D (β a) g y :=
  (hc a f g c hf hg y hy).2 u hu

theorem eq_zero_of_complex_lem_165 (v : aux_sym_3583 D.n ℂ) (c : ℂ) (y : aux_sym_3583 D.n ℝ) : aux_decl_266 D v (fun _ => c) y = 0 := by simp [aux_decl_266]

theorem aux_sym_5303 (F G : D.X × ℂ → ℂ) (t : ℂ) : aux_sym_2914 (F + G) t = aux_sym_2914 F t + aux_sym_2914 G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [aux_sym_2914, hy]

theorem eq_of_complex_lem_1060 (F G : D.X × ℂ → ℂ) (t : ℂ) : aux_sym_2914 (F * G) t = aux_sym_2914 F t * aux_sym_2914 G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [aux_sym_2914, hy]

theorem aux_sym_8756 (c : ℂ) (F : D.X × ℂ → ℂ) (t : ℂ) : aux_sym_2914 (c • F) t = c • aux_sym_2914 F t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [aux_sym_2914, hy]

theorem eq_of_complex_lem_1048 (F : D.X × ℂ → ℂ) (y : D.X) (t : ℂ) : aux_sym_2914 F t y = F (y, t) := by
  simp [aux_sym_2914, y.2]

theorem complex_deriv_lem_69 {F : D.X × ℂ → ℂ} (hF : complexSumDef_18 D F) (y : D.X) : Differentiable ℂ (fun u => F (y, u)) := by
  obtain ⟨ι, _, e, g, -, hF⟩ := hF
  have : (fun u => F (y, u)) = fun u => ∑ i, u ^ e i * g i y := funext fun u => hF (y, u)
  rw [this]
  have h' := Differentiable.sum (u := Finset.univ) (A := fun i (u : ℂ) => u ^ e i * g i y)
    fun i _ => ((differentiable_pow (e i) : Differentiable ℂ fun u : ℂ => u ^ e i)).mul_const (g i y)
  convert h' using 1
  funext u; simp [Finset.sum_apply]

theorem of_complex_lem_929 {F : D.X × ℂ → ℂ} (hF : complexSumDef_18 D F) (t : ℂ) : D.aux_sym_8435 (aux_sym_2914 F t) := (mem_of_complex_lem_30 hF t).1

variable (s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ) {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} (h : aux_sym_3583 D.n ℝ → ℂ) (d : ℕ)

theorem eq_of_complex_lem_540 (hc : complexDef_354 D β) {F G : D.X × ℂ → ℂ} (hF : complexSumDef_18 D F) (hG : complexSumDef_18 D G) (i : aux_sym_8644 D) :
    detComplexDef_6 s β h d i (F + G) = detComplexDef_6 s β h d i F + detComplexDef_6 s β h d i G := by
  funext ⟨y, t⟩
  have aux_sym_6589 : complexDerivDef_24 β (F + G) (y, t) = complexDerivDef_24 β F (y, t) + complexDerivDef_24 β G (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [complexDerivDef_24, Fin.cons_zero, Pi.add_apply]
      first
        | rw [deriv_fun_add ((complex_deriv_lem_69 hF y) _) ((complex_deriv_lem_69 hG y) _)]
        | rw [show (fun u => (F + G) (y, u)) = fun u => F (y, u) + G (y, u) from rfl,
            deriv_fun_add ((complex_deriv_lem_69 hF y) _) ((complex_deriv_lem_69 hG y) _)]
      ring
    · simp only [complexDerivDef_24, Fin.cons_succ, Pi.add_apply]
      have := eq_of_complex_lem_996 hc (of_complex_lem_929 hF t) (of_complex_lem_929 hG t) y.2 a 1 (aux_sym_2914 (F + G) t)
        (by intro z _; simp [aux_sym_5303])
      rw [this, one_mul]
  simp only [detComplexDef_6, Pi.add_apply, aux_sym_6589, Matrix.det_updateRow_add]
  ring

end h_step_32694

section h_step_39494
variable {D : AuxStruct54} {M w : ℕ} (s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ) {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} (h : aux_sym_3583 D.n ℝ → ℂ) (d : ℕ)

theorem eq_of_complex_lem_157 (hc : complexDef_354 D β) {F : D.X × ℂ → ℂ} (hF : complexSumDef_18 D F) (c : ℂ) (i : aux_sym_8644 D) :
    detComplexDef_6 s β h d i (c • F) = c • detComplexDef_6 s β h d i F := by
  funext ⟨y, t⟩
  have aux_sym_6589 : complexDerivDef_24 β (c • F) (y, t) = c • complexDerivDef_24 β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [complexDerivDef_24, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_const_mul c ((complex_deriv_lem_69 hF y) _)]
        | rw [show (fun u => (c • F) (y, u)) = fun u => c * F (y, u) from rfl,
            deriv_const_mul c ((complex_deriv_lem_69 hF y) _)]
      ring
    · simp only [complexDerivDef_24, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := eq_of_complex_lem_996 hc (of_complex_lem_929 hF t) (of_complex_lem_517 (D := D) 0) y.2 a c (aux_sym_2914 (c • F) t)
        (by intro z _; simp [aux_sym_8756])
      rw [this]; simp [eq_zero_of_complex_lem_165]
  simp only [detComplexDef_6, Pi.smul_apply, aux_sym_6589, Matrix.det_updateRow_smul, smul_eq_mul]
  ring

theorem eq_of_complex_lem_684 (hc : complexDef_354 D β) {F G : D.X × ℂ → ℂ} (hF : complexSumDef_18 D F) (hG : complexSumDef_18 D G) (i : aux_sym_8644 D) :
    detComplexDef_6 s β h d i (F * G) = F * detComplexDef_6 s β h d i G + G * detComplexDef_6 s β h d i F := by
  funext ⟨y, t⟩
  have aux_sym_6589 : complexDerivDef_24 β (F * G) (y, t) = F (y, t) • complexDerivDef_24 β G (y, t) + G (y, t) • complexDerivDef_24 β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [complexDerivDef_24, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_fun_mul ((complex_deriv_lem_69 hF y) _) ((complex_deriv_lem_69 hG y) _)]
        | rw [show (fun u => (F * G) (y, u)) = fun u => F (y, u) * G (y, u) from rfl,
            deriv_fun_mul ((complex_deriv_lem_69 hF y) _) ((complex_deriv_lem_69 hG y) _)]
      ring
    · simp only [complexDerivDef_24, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [eq_of_complex_lem_1060, (hc a _ _ 0 (of_complex_lem_929 hF t) (of_complex_lem_929 hG t) y y.2).1, eq_of_complex_lem_1048, eq_of_complex_lem_1048]
  simp only [detComplexDef_6, Pi.add_apply, Pi.mul_apply, aux_sym_6589, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

theorem eq_zero_of_complex_lem_99 (hc : complexDef_354 D β) (c : ℂ) (i : aux_sym_8644 D) : detComplexDef_6 s β h d i (fun _ => c) = 0 := by
  funext ⟨y, t⟩
  have aux_sym_6589 : complexDerivDef_24 β (fun _ => c) (y, t) = 0 := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [complexDerivDef_24]
    · simp only [complexDerivDef_24, Fin.cons_succ, Pi.zero_apply]
      have := eq_of_complex_lem_996 hc (of_complex_lem_517 (D := D) 0) (of_complex_lem_517 (D := D) c) y.2 a 0
        (aux_sym_2914 (fun _ => c) t) (by intro z hz; simp [aux_sym_2914, hz])
      rw [this]; simp [eq_zero_of_complex_lem_165]
  simp only [detComplexDef_6, aux_sym_6589, Pi.zero_apply]
  rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp), mul_zero]

theorem eq_of_complex_lem_362 (hc : complexDef_354 D β) {k : ℕ} {g : aux_sym_3583 D.n ℝ → ℂ} (hg : D.aux_sym_8435 g) (i : aux_sym_8644 D) :
    detComplexDef_6 s β h d i (hat D k g) = hat D (k + d) (fun y => h y * aux_sym_1028 β s i k g y) := by
  funext ⟨y, t⟩
  have aux_sym_6589 : complexDerivDef_24 β (hat D k g) (y, t) = t ^ k • (Fin.cons (k * g y) fun a => aux_decl_266 D (β a) g y : aux_sym_8644 D → ℂ) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [complexDerivDef_24, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, hat]
      rw [deriv_mul_const ((differentiable_pow k : Differentiable ℂ fun u : ℂ => u ^ k) t), deriv_pow_field]
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
    · simp only [complexDerivDef_24, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := eq_of_complex_lem_996 hc hg (of_complex_lem_517 (D := D) 0) y.2 a (t ^ k) (aux_sym_2914 (hat D k g) t)
        (by intro z hz; simp [aux_sym_2914, hz, hat])
      rw [this]; simp [eq_zero_of_complex_lem_165]
  simp only [detComplexDef_6, aux_sym_6589, Matrix.det_updateRow_smul, hat, det_eq_of_complex_lem_6]
  ring

theorem mem_of_complex_lem_25 (hc : complexDef_354 D β) (i : aux_sym_8644 D)
    (aux_sym_4336 : ∀ k f, D.AuxStruct153 M (w * k) f → D.AuxStruct153 M (w * (k + d)) (fun y => h y * aux_sym_1028 β s i k f y))
    {F : D.X × ℂ → ℂ} (hF : F ∈ aux_sym_7723 D M w) : detComplexDef_6 s β h d i F ∈ aux_sym_7723 D M w := by
  unfold aux_sym_7723 at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    rw [eq_of_complex_lem_362 s h d hc hf.1.1]
    exact mem_of_complex_lem_91 (aux_sym_4336 k f hf)
  | algebraMap c =>
    have e : algebraMap ℂ (D.X × ℂ → ℂ) c = fun _ => c := by funext _; simp
    rw [e, eq_zero_of_complex_lem_99 s h d hc]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [eq_of_complex_lem_540 s h d hc (of_complex_lem_442 hx) (of_complex_lem_442 hy)]; exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [eq_of_complex_lem_684 s h d hc (of_complex_lem_442 hx) (of_complex_lem_442 hy)]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

def derivationComplexDef (hc : complexDef_354 D β) (i : aux_sym_8644 D)
    (aux_sym_4336 : ∀ k f, D.AuxStruct153 M (w * k) f → D.AuxStruct153 M (w * (k + d)) (fun y => h y * aux_sym_1028 β s i k f y)) :
    Derivation ℂ (aux_sym_7723 D M w) (aux_sym_7723 D M w) :=
  Derivation.mk'
    { toFun := fun r => ⟨detComplexDef_6 s β h d i r.1, mem_of_complex_lem_25 s h d hc i aux_sym_4336 r.2⟩
      map_add' := fun a b => Subtype.ext (eq_of_complex_lem_540 s h d hc (of_complex_lem_442 a.2) (of_complex_lem_442 b.2) i)
      map_smul' := fun c a => Subtype.ext (eq_of_complex_lem_157 s h d hc (of_complex_lem_442 a.2) c i) }
    fun a b => Subtype.ext (eq_of_complex_lem_684 s h d hc (of_complex_lem_442 a.2) (of_complex_lem_442 b.2) i)

theorem aux_eq_lem_14096 (hc : complexDef_354 D β) (i : aux_sym_8644 D)
    (aux_sym_4336 : ∀ k f, D.AuxStruct153 M (w * k) f → D.AuxStruct153 M (w * (k + d)) (fun y => h y * aux_sym_1028 β s i k f y)) (r : aux_sym_7723 D M w) :
    (derivationComplexDef s h d hc i aux_sym_4336 r).1 = detComplexDef_6 s β h d i r.1 := rfl

theorem aeval_eval_eq_of_mvpoly_lem_58 {σ : Type} (x : σ → aux_sym_7723 D M w) (P : MvPolynomial σ ℂ) (p : D.X × ℂ) :
    (aeval x P : aux_sym_7723 D M w).1 p = eval (fun j => (x j).1 p) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

end h_step_39494

variable (S : aux_sym_10109)

theorem aux_lem_11138 (h5 : F.aux_sym_3740) (hB : auxDef_9132)
    (hint : ∀ (D : AuxStruct54) Γ M w Ξ Y s 𝔇 β h, AuxStruct76 S D Γ M w Ξ Y s 𝔇 β h → ∀ x : aux_sym_8644 D → aux_sym_7723 D M w,
      (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, aux_sym_8743 x ⊤ r) : auxDef_4428 S := by
  intro D Γ M w Ξ Y s 𝔇 β h hch
  have h_step_21128 := hch
  obtain ⟨⟨r, Δ, z, -, h_step_13798, -, h_step_206⟩, ⟨hbs, ⟨m, h_step_20972, hm⟩, hWr⟩, ⟨⟨-, -, h_step_18724, h_step_43397⟩, -, -, h_step_53136, b, hb, -⟩⟩ := hch
  obtain ⟨⟨A, -, hsA⟩, -, -, hhom, h_step_21811, aux_sym_8036, -⟩ := h_step_206
  have hM3 : D.aux_sym_5807 M ≤ D.aux_sym_5807 3 := h_step_18724.trans h_step_43397
  set T := 𝔇.totalDegree with hT
  set d := T - 1 with hd
  have T1 : T = d + 1 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · rw [h0, mul_zero] at hm; simp at hm
    · omega
  have h_step_49251 : ∀ j, complexDef_150 D (D.aux_sym_5807 3) w (s · j) := by
    intro j
    have e : (s · j) = fun y => ∑ i, ((A j i : ℤ) : ℂ) * z y i := by
      funext y; rw [hsA y]; simp [Matrix.mulVec, dotProduct]
    rw [e]; exact sum_mem_of_subgroup_complex_lem (D.aux_sym_5807 3) Finset.univ (fun i => ((A j i : ℤ) : ℂ)) (fun i y => z y i) h_step_13798.aux_sym_4243
  have h_step_18574 : complexDef_150 D (D.aux_sym_5807 3) m h := h_step_20972
  have hw : ∀ k, m + (w * (k + aux_decl_190 D) + 1) = w * (k + d) := by
    intro k; rw [T1] at hm; simp only [mul_add, mul_one] at hm ⊢; first | omega | linarith
  have aux_sym_4336 : ∀ (Γ' : Subgroup (aux_sym_5527 D.n)), Γ' ≤ D.aux_sym_5807 3 → ∀ i k f, complexDef_150 D Γ' (w * k) f →
      complexDef_150 D Γ' (w * (k + d)) (fun y => h y * aux_sym_1028 β s i k f y) := by
    intro Γ' h_step_55945 i k f hf
    rw [← hw k]
    exact of_complex_lem_136 Γ' (of_subgroup_complex_lem_7 _ h_step_55945 h_step_18574)
      ((hB D β hbs).2 Γ' h_step_55945 w k s f i (fun j => of_subgroup_complex_lem_7 _ h_step_55945 (h_step_49251 j)) hf)
  have hc : complexDef_354 D β := fun a f g c hf hg => ((hB D β hbs).1 a f g c hf hg).2
  let x : aux_sym_8644 D → aux_sym_7723 D M w := fun i => ⟨hat D 1 (s · i), mem_of_complex_lem_91 (by rw [mul_one]; exact of_subgroup_complex_lem_7 _ hM3 (h_step_49251 i))⟩
  let δ : aux_sym_8644 D → Derivation ℂ (aux_sym_7723 D M w) (aux_sym_7723 D M w) := fun i => derivationComplexDef s h d hc i (aux_sym_4336 _ hM3 i)
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by simp [x, hat]
  refine ⟨x, δ, fun i => ⟨rfl, fun k r hr y hy => ?_⟩, ⟨⟨aux_lem_9065 (aux_lem_13052 h5 D), hint D Γ M w Ξ Y s 𝔇 β h h_step_21128 x
      fun i => rfl⟩, ⟨mem_of_subgroup_lem_2 Γ, fun i => aux_sym_1364.2 ⟨(s · i), by rw [mul_one]; exact of_subgroup_complex_lem_7 _ h_step_43397 (h_step_49251 i), rfl⟩,
      fun j k a ha b hb => mem_of_subgroup_lem_13 ha hb⟩, fun s' v aux_sym_6589 h0 => eq_zero_of_subgroup_finset_lem s' v aux_sym_6589 h0, fun i => ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨hfm, h_step_12771⟩ := (iff_of_subgroup_lem_13 hM3 k r).1 hr
    show aux_sym_2914 (detComplexDef_6 s β h d i r.1) 1 y = _
    rw [h_step_12771, eq_of_complex_lem_362 s h d hc hfm.1.1]
    simp [aux_sym_2914, hy, hat]
  · intro k r hr
    obtain ⟨f, hf, e⟩ := aux_sym_1364.1 hr
    refine aux_sym_1364.2 ⟨_, aux_sym_4336 Γ h_step_43397 i k f hf, ?_⟩
    show detComplexDef_6 s β h d i r.1 = _
    rw [e, eq_of_complex_lem_362 s h d hc hf.1.1]
  · apply Subtype.ext
    show detComplexDef_6 s β h d i (hat D 1 (s · i)) = _
    rw [eq_of_complex_lem_362 s h d hc (h_step_49251 i).1.1]
    funext ⟨y, t⟩
    rw [aeval_eval_eq_of_mvpoly_lem_58]
    have e1 : (fun j => (x j).1 (y, t)) = fun j => t * s y j := funext fun j => hx j (y, t)
    rw [e1, eval_eq_of_mvpoly_complex_lem_19 hhom, hWr y y.2]
    simp only [hat, eq_of_complex_lem_895]
    rw [T1]; ring
  · intro l hl
    apply Subtype.ext
    show detComplexDef_6 s β h d i (hat D 1 (s · l)) = _
    rw [eq_of_complex_lem_362 s h d hc (h_step_49251 l).1.1]
    funext ⟨y, t⟩
    simp [hat, eq_zero_of_complex_lem_169 s β hl]
  · refine ⟨by rw [← T1]; exact hhom, fun h0 => ?_, fun μ => ?_⟩
    · have hb' : b ∈ D.X := h_step_53136 (Finset.mem_coe.2 hb)
      have := congrArg (fun q : aux_sym_7723 D M w => q.1 (⟨b, hb'⟩, 1)) h0
      simp only [aeval_eval_eq_of_mvpoly_lem_58, hx, one_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at this
      exact aux_sym_8036 b hb this
    · exact Subalgebra.mem_toSubring.2 ((mem_integralClosure_iff ℤ ℂ).2 (h_step_21811 μ).1)

theorem mvpoly_alg_hom_eq_zero_of_poly_lem {D : AuxStruct54} {M w : ℕ} {κ : Type} [Fintype κ] {k : ℕ} (P : Polynomial (MvPolynomial κ ℂ))
    (hP : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) (a : aux_sym_3583 D.n ℝ → ℂ) (aux_sym_1749 : aux_sym_3583 D.n ℝ → κ → ℂ)
    (hrel : ∀ y ∈ D.X, P.eval₂ (eval (aux_sym_1749 y)) (a y) = 0) (B : κ → aux_sym_7723 D M w)
    (hB : ∀ j (p : D.X × ℂ), (B j).1 p = p.2 * aux_sym_1749 p.1 j) (a' : aux_sym_7723 D M w) (ha : ∀ p, a'.1 p = p.2 ^ k * a p.1) :
    P.eval₂ (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] aux_sym_7723 D M w).toRingHom a' = 0 := by
  apply Subtype.ext
  funext ⟨y, t⟩
  let ψ : aux_sym_7723 D M w →+* ℂ := (aux_sym_1812 (M := M) (w := w) y t).toRingHom
  have aux_sym_398 : ∀ r : aux_sym_7723 D M w, r.1 (y, t) = ψ r := fun r => rfl
  rw [aux_sym_398, aux_sym_398 0, map_zero, Polynomial.hom_eval₂]
  have hc : ψ.comp (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] aux_sym_7723 D M w).toRingHom =
      eval (fun j => t * aux_sym_1749 y j) := by
    refine RingHom.ext fun q => ?_
    show (aeval B q : aux_sym_7723 D M w).1 (y, t) = _
    rw [aeval_eval_eq_of_mvpoly_lem_58]
    have hBf : (fun j => (B j).1 (y, t)) = fun j => t * aux_sym_1749 y j := funext fun j => hB j (y, t)
    rw [hBf]
  rw [hc, ← aux_sym_398 a', ha, Polynomial.eval₂_eq_sum_range]
  have e := hrel y y.2
  rw [Polynomial.eval₂_eq_sum_range] at e
  calc ∑ m ∈ Finset.range (P.natDegree + 1), eval (fun j => t * aux_sym_1749 y j) (P.coeff m) * (t ^ k * a y) ^ m
      = t ^ (P.natDegree * k) * ∑ m ∈ Finset.range (P.natDegree + 1), eval (aux_sym_1749 y) (P.coeff m) * a y ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        rw [eval_eq_of_mvpoly_complex_lem_19 (hP m), mul_pow, ← pow_mul]
        have : P.natDegree * k = (P.natDegree - m) * k + k * m := by
          rw [mul_comm k m, ← add_mul, Nat.sub_add_cancel hm']
        rw [this, pow_add]; ring
    _ = 0 := by rw [e, mul_zero]

theorem aux_eq_lem_12002 : ∀ (D : AuxStruct54) Γ M w Ξ Y s 𝔇 β h, AuxStruct76 S D Γ M w Ξ Y s 𝔇 β h → ∀ x : aux_sym_8644 D → aux_sym_7723 D M w,
    (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, aux_sym_8743 x ⊤ r := by
  intro D Γ M w Ξ Y s 𝔇 β h hch x hx0
  obtain ⟨⟨aux_sym_6612, Δ, z, -, h_step_13798, -, h_step_206⟩, -, ⟨⟨M0, -, h_step_18724, h_step_43397⟩, -⟩⟩ := hch
  obtain ⟨-, ⟨aux_sym_4684, h_step_42217, -, hdom⟩, -⟩ := h_step_206
  have hM3 : D.aux_sym_5807 M ≤ D.aux_sym_5807 3 := h_step_18724.trans h_step_43397
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by rw [hx0]; simp [hat]
  letI : Algebra (MvPolynomial (aux_sym_8644 D) (⊤ : Subring ℂ)) (aux_sym_7723 D M w) := (aux_sym_4731 x ⊤).toAlgebra
  have hC : ∀ c : ℂ, algebraMap ℂ (aux_sym_7723 D M w) c =
      algebraMap (MvPolynomial (aux_sym_8644 D) (⊤ : Subring ℂ)) (aux_sym_7723 D M w) (C ⟨c, Subring.mem_top c⟩) := by
    intro c; show _ = aux_sym_4731 x ⊤ _; simp [aux_sym_4731]
  have h_step_38903 : ∀ c : ℂ, IsIntegral (MvPolynomial (aux_sym_8644 D) (⊤ : Subring ℂ)) (algebraMap ℂ (aux_sym_7723 D M w) c) := fun c => by
    rw [hC]; exact isIntegral_algebraMap
  let e : ℂ →+* (⊤ : Subring ℂ) := (RingHom.id ℂ).codRestrict ⊤ fun c => Subring.mem_top c
  have he : ∀ c, ((e c : (⊤ : Subring ℂ)) : ℂ) = c := fun c => rfl
  have h_step_14654 : (aux_sym_4731 x ⊤).comp (MvPolynomial.map e) =
      (aeval x : MvPolynomial (aux_sym_8644 D) ℂ →ₐ[ℂ] aux_sym_7723 D M w).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [aux_sym_4731, he]
    · intro i; simp [aux_sym_4731]
  let Z : Fin aux_sym_6612 → aux_sym_7723 D M w := fun i =>
    ⟨hat D 1 (z · i), mem_of_complex_lem_91 (by rw [mul_one]; exact of_subgroup_complex_lem_7 _ hM3 (h_step_13798.aux_sym_4243 i))⟩
  have aux_sym_5944 : ∀ j (p : D.X × ℂ), (Z j).1 p = p.2 * z p.1 j := fun j p => by simp [Z, hat]
  have h_step_12450 : ∀ i, IsIntegral (MvPolynomial (aux_sym_8644 D) (⊤ : Subring ℂ)) (Z i) := by
    intro i
    obtain ⟨Q, h_step_30683, h_step_14648, h_step_37700, -⟩ := hdom i
    have e0 := mvpoly_alg_hom_eq_zero_of_poly_lem Q (fun m => (h_step_14648 m).1) (fun y => aux_sym_4684 * z y i) s h_step_37700 x hx (aux_sym_4684 • Z i)
      (fun p => by simp [aux_sym_5944]; try ring)
    have hI : IsIntegral (MvPolynomial (aux_sym_8644 D) (⊤ : Subring ℂ)) (aux_sym_4684 • Z i) := by
      refine ⟨Q.map (MvPolynomial.map e), h_step_30683.map _, ?_⟩
      rw [Polynomial.eval₂_map,
        show algebraMap (MvPolynomial (aux_sym_8644 D) (⊤ : Subring ℂ)) (aux_sym_7723 D M w) = aux_sym_4731 x ⊤ from rfl, h_step_14654]
      exact e0
    have e : Z i = algebraMap ℂ (aux_sym_7723 D M w) aux_sym_4684⁻¹ * (aux_sym_4684 • Z i) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ h_step_42217, one_smul]
    rw [e]; exact (h_step_38903 _).mul hI
  let aux_sym_7072 := Algebra.adjoin (MvPolynomial (aux_sym_8644 D) (⊤ : Subring ℂ)) (Set.range Z)
  haveI : Algebra.IsIntegral (MvPolynomial (aux_sym_8644 D) (⊤ : Subring ℂ)) aux_sym_7072 :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact h_step_12450 i)
  have h_step_34360 : ∀ q : MvPolynomial (Fin aux_sym_6612) ℂ, aeval Z q ∈ aux_sym_7072 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, hC]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hgen : ∀ k f (hf : D.AuxStruct153 M (w * k) f),
      IsIntegral (MvPolynomial (aux_sym_8644 D) (⊤ : Subring ℂ)) (⟨hat D k f, mem_of_complex_lem_91 hf⟩ : aux_sym_7723 D M w) := by
    intro k f hf
    obtain ⟨P, h_step_1237, h_step_35345, h_step_50477⟩ := h_step_13798.int M k f M0 hf
    have e0 := mvpoly_alg_hom_eq_zero_of_poly_lem P (fun m => (h_step_35345 m).1) f z h_step_50477 Z aux_sym_5944 ⟨hat D k f, mem_of_complex_lem_91 hf⟩ (fun p => rfl)
    let φ : MvPolynomial (Fin aux_sym_6612) ℂ →+* aux_sym_7072 :=
      (aeval Z : MvPolynomial (Fin aux_sym_6612) ℂ →ₐ[ℂ] aux_sym_7723 D M w).toRingHom.codRestrict aux_sym_7072 h_step_34360
    have hI : IsIntegral aux_sym_7072 (⟨hat D k f, mem_of_complex_lem_91 hf⟩ : aux_sym_7723 D M w) := by
      refine ⟨P.map φ, h_step_1237.map _, ?_⟩
      rw [Polynomial.eval₂_map, show (algebraMap aux_sym_7072 (aux_sym_7723 D M w)).comp φ =
        (aeval Z : MvPolynomial (Fin aux_sym_6612) ℂ →ₐ[ℂ] aux_sym_7723 D M w).toRingHom from RingHom.ext fun q => rfl]
      exact e0
    exact isIntegral_trans _ hI
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ aux_sym_7723 D M w),
      IsIntegral (MvPolynomial (aux_sym_8644 D) (⊤ : Subring ℂ)) (⟨F, hF⟩ : aux_sym_7723 D M w) := by
    intro F hF
    unfold aux_sym_7723 at hF
    induction hF using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨k, f, hf, rfl⟩ := hu
      exact hgen k f hf
    | algebraMap c => exact h_step_38903 c
    | add u v _ _ hu aux_sym_6589 => exact hu.add aux_sym_6589
    | mul u v _ _ hu aux_sym_6589 => exact hu.mul aux_sym_6589
  intro r
  exact key r.1 r.2

theorem aux_lem_23248 (h5 : F.aux_sym_3740) (hB : auxDef_9132) : auxDef_4428 S := aux_lem_11138 S h5 hB (aux_eq_lem_12002 S)

theorem aux_lem_33148 (h5 : F.aux_sym_3740) : auxDef_4428 S := aux_lem_23248 S h5 aux_lem_25642

end aux_sym_6671.aux_sym_9728
