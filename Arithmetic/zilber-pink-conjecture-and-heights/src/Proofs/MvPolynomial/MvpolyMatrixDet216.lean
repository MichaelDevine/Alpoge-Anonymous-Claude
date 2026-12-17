import Proofs.Matrix.MatrixDetLinearMapMem3
import Proofs.Topology.SubgroupComplexTendstoNeZero
import Proofs.Matrix.MatrixDetFinrankLt
import Proofs.MvPolynomial.MvpolySubgroupComplexIff

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.AuxStruct23
open Matrix Complex Set Filter Topology aux_sym_2281.B aux_sym_2281.AuxNs2912
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_5701)
open AuxNs383.aux_sym_4958
open AuxNs383.aux_sym_5238 (aux_sym_9434)
open aux_sym_6671.aux_sym_10665 (aux_decl_156)
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {f f' : aux_sym_3583 D.n ℝ → ℂ} {Γ : Subgroup (aux_sym_5527 D.n)} {k : ℕ}

def aux_sym_6909 {n : ℕ} (S : Set (aux_sym_3583 n ℝ)) (K : Type) [NormedField K] : Subring (aux_sym_3583 n ℝ → K) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
  one_mem' := ⟨1, 0, fun _ _ => by simp⟩
  zero_mem' := ⟨0, 0, fun _ _ => by simp⟩
  neg_mem' := fun ⟨C, k, h⟩ => ⟨C, k, fun y u => (norm_neg _).trans_le (h y u)⟩
  mul_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨C * C', k + k', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨|C| + |C'|, k + k', fun y u => by
    have q : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (k.le_add_right k')) (by positivity) (abs_nonneg _)))
      ((h' y u).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (k'.le_add_left k)) (by positivity)
        (abs_nonneg _))))⟩
section
variable {n : ℕ} {S : Set (aux_sym_3583 n ℝ)} {K a b a' : Type} [NormedField K]
theorem aux_mem_lem_1514 (z : K) : (fun _ => z) ∈ aux_sym_6909 S K := ⟨‖z‖, 0, fun _ _ => by simp⟩
theorem aux_sym_5526 {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∑ i ∈ s, g i y) ∈ R := Finset.sum_fn s g ▸ R.sum_mem h
theorem prod_lem_85 {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∏ i ∈ s, g i y) ∈ R := Finset.prod_fn s g ▸ R.prod_mem h
def AuxNs2769 (S : Set (aux_sym_3583 n ℝ)) (A : aux_sym_3583 n ℝ → Matrix a b K) : Prop := ∀ i j, (fun y => A y i j) ∈ aux_sym_6909 S K
theorem AuxNs2769.c (A : Matrix a b K) : AuxNs2769 S fun _ => A := fun _ _ => aux_mem_lem_1514 _
theorem AuxNs2769.mul [Fintype b] {A : aux_sym_3583 n ℝ → Matrix a b K} {B : aux_sym_3583 n ℝ → Matrix b a' K} (h : AuxNs2769 S A) (h' : AuxNs2769 S B) :
    AuxNs2769 S fun y => A y * B y := fun i j => aux_sym_5526 fun l _ => mul_mem (h i l) (h' l j)
theorem AuxNs2769.aux_sym_378 {A B : aux_sym_3583 n ℝ → Matrix a b K} (h : AuxNs2769 S A) (z : K) (h' : AuxNs2769 S B) : AuxNs2769 S fun y => A y + z • B y :=
  fun i j => add_mem (h i j) (mul_mem (aux_mem_lem_1514 z) (h' i j))
theorem AuxNs2769.ad (L : MatrixSumStruct n) {v : aux_sym_3583 n ℝ → aux_sym_3583 n K} (h : ∀ y i, ‖v y i‖ ≤ ‖y i‖) : AuxNs2769 S fun y => ad L K (v y) := fun i j => by
  simp only [aux_sym_6671.ad, Matrix.sum_apply]
  exact aux_sym_5526 fun l _ => mul_mem ⟨1, 1, fun y _ => (h y l).trans ((norm_le_pi_norm y l).trans (by simp))⟩ (aux_mem_lem_1514 _)
end
theorem aux_lem_14905 (h : D.aux_sym_8435 f) (h0 : ∀ y ∈ D.X, f y ≠ 0) : D.aux_sym_8435 f⁻¹ :=
  let ⟨φ, a, b⟩ := h
  ⟨φ⁻¹, a.inv (forall_mem_image.2 fun y u => b y u ▸ h0 y u), fun y u => congrArg Inv.inv (b y u)⟩
def aux_sym_5811 (D : AuxStruct54) : Subring (aux_sym_3583 D.n ℝ → ℂ) where
  carrier := {f | D.aux_sym_8435 f}
  one_mem' := ⟨1, differentiableOn_const _, fun _ _ => rfl⟩
  zero_mem' := ⟨0, differentiableOn_const _, fun _ _ => rfl⟩
  neg_mem' := fun ⟨φ, a, b⟩ => ⟨-φ, a.neg, fun y u => congrArg Neg.neg (b y u)⟩
  mul_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ * ψ, a.mul a', fun y u => congrArg₂ (· * ·) (b y u) (b' y u)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ + ψ, a.add a', fun y u => congrArg₂ (· + ·) (b y u) (b' y u)⟩
def aux_sym_5355 (D : AuxStruct54) : Subring (aux_sym_3583 D.n ℝ → ℂ) := aux_sym_5811 D ⊓ aux_sym_6909 D.X ℂ
theorem mem_of_complex_lem_118 (z : ℂ) : (fun _ => z) ∈ aux_sym_5355 D := ⟨⟨fun _ => z, differentiableOn_const _, fun _ _ => rfl⟩, aux_mem_lem_1514 z⟩
theorem mvpoly_eval_mem_of_complex_lem_3 {κ : Type} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (h : ∀ i, (fun y => θ y i) ∈ aux_sym_5355 D) (P : MvPolynomial κ ℂ) :
    (fun y => MvPolynomial.eval (θ y) P) ∈ aux_sym_5355 D := by
  simp only [MvPolynomial.eval_eq]
  exact aux_sym_5526 fun _ _ => mul_mem (mem_of_complex_lem_118 _) (prod_lem_85 fun i _ => pow_mem (h i) _)
theorem aux_sym_10662 {n : ℕ} (γ δ : aux_sym_5527 n) (y) : aux_sym_47 (γ * δ) y = aux_sym_47 γ (aux_sym_47 δ y) :=
  (congrArg (· *ᵥ y) (aux_eq_lem_4990 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem aux_sym_324 {n : ℕ} (y) : aux_sym_47 (1 : aux_sym_5527 n) y = y := (congrArg (· *ᵥ y) aux_eq_lem_9070).trans (one_mulVec y)
theorem aux_sym_3653 {n : ℕ} (γ : aux_sym_5527 n) (y) : aux_sym_47 γ⁻¹ (aux_sym_47 γ y) = y := by rw [← aux_sym_10662, inv_mul_cancel, aux_sym_324]
theorem aux_decl_416 (lv : F.aux_sym_3085) {M : ℕ} {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : auxDef_4889 D.L D.y₀ γ := (((lv D M).1 γ).1 h).1
theorem aux_sym_9938 (lv : F.aux_sym_3085) {M : ℕ} {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) (u : y ∈ D.X) : aux_sym_47 γ y ∈ D.X :=
  (aux_decl_416 lv h).2.le ⟨y, u, rfl⟩
theorem aux_mem_lem_1826 (lv : F.aux_sym_3085) {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) : γ ∈ D.aux_sym_5807 1 :=
  ((lv D 1).1 γ).2 ⟨h, fun _ _ => one_dvd _⟩
theorem of_subgroup_lem_10 {n : ℕ} {Γ : Subgroup (aux_sym_5527 n)} {W : Set (aux_sym_3583 n ℝ)} : aux_sym_1032 Γ W = W ↔ ∀ γ ∈ Γ, ∀ x ∈ W, aux_sym_47 γ x ∈ W :=
  ⟨fun e γ u x v => e.le ⟨γ, u, x, v, rfl⟩, fun h => Subset.antisymm (fun _ ⟨γ, u, x, v, e⟩ => e ▸ h γ u x v)
    fun x v => ⟨1, one_mem _, x, v, (aux_sym_324 x).symm⟩⟩
theorem aux_mem_lem_359 (ho : complexContinuousNormDef_2) {γ : aux_sym_5527 D.n} (a : auxDef_4889 D.L D.y₀ γ) (h : f ∈ aux_sym_5355 D) : (fun y => f (aux_sym_47 γ y)) ∈ aux_sym_5355 D := by
  obtain ⟨C, k, b⟩ := h.2
  obtain ⟨B, aux_sym_9577, hB⟩ := (aux_sym_7426 ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨((ho D).2.1 f h.1).2.2 γ a, |C| * (1 + B) ^ k, k, fun y u => (b _ (a.2.le ⟨y, u, rfl⟩)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  have : ‖aux_sym_47 γ y‖ ≤ B * ‖y‖ := hB y
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg _)

theorem aux_sym_7843 (fr : auxDef_9268) {γ : aux_sym_5527 D.n} (a : auxDef_4889 D.L D.y₀ γ) (u : y ∈ D.X) :
    ‖D.aux_sym_9256 (aux_sym_364 D γ) y‖ ^ 2 * aux_decl_156 D (aux_sym_47 γ y) = aux_decl_156 D y ∧ ∀ g, D.aux_sym_9256 (g * aux_sym_364 D γ) y = D.aux_sym_9256 g (aux_sym_47 γ y) * D.aux_sym_9256 (aux_sym_364 D γ) y := by
  obtain ⟨B, _, d, c, c0, -, ⟨E, e⟩, h⟩ := fr D
  obtain ⟨f, -, -, g1, aux_sym_7167, -⟩ := h y u
  obtain ⟨-, -, -, g2, aux_sym_4350, k⟩ := h _ (a.2.le ⟨y, u, rfl⟩)
  obtain ⟨w, -, aux_sym_3055, aux_sym_2416⟩ := (k _ (complex_lem_254 a f)).2
  replace aux_sym_3055 : aux_sym_7426 ℂ γ * aux_sym_304 D B y = aux_sym_304 D B (aux_sym_47 γ y) * w := aux_sym_3055
  replace e : ∀ F : Matrix (Fin D.n) (Fin (aux_sym_3558 D.L D.y₀)) ℂ, d F = (E * F).det := e
  clear h k
  rw [(aux_sym_7167 (aux_sym_364 D γ)).symm.trans aux_sym_2416]
  refine ⟨mul_left_cancel₀ c0.ne' (by rw [← g1, ← aux_eq_lem_14987 a, aux_sym_3055, aux_sym_2281.AuxNs2912.aux_decl_156, g2, mul_left_comm]), fun g => ?_⟩
  rw [← aux_sym_7167, ← aux_sym_4350, e, e, ← det_mul]
  exact congrArg det (show E * (g * aux_sym_7426 ℂ γ * aux_sym_304 D B y) = E * (g * aux_sym_304 D B (aux_sym_47 γ y)) * w by
    simp only [Matrix.mul_assoc, aux_sym_3055])
theorem aux_sym_373 : auxDef_4056 := fun lv cone fr D => by
  obtain ⟨-, -, -, -, C, c, c1, -⟩ := cone D
  refine ⟨⟨C, c, fun y u => (c1 y u).2.2.2.1.trans_eq (mul_right_comm _ _ _)⟩, fun Γ le =>
    ⟨fun γ _ u => aux_sym_9938 lv (le γ.2) u, fun y _ => aux_sym_324 y, fun γ δ y u => ⟨aux_sym_10662 _ _ y,
    (congrArg (D.aux_sym_9256 · y) (aux_eq_lem_4990 γ.1 δ.1)).trans ((aux_sym_7843 fr (aux_decl_416 lv (le δ.2)) u).2 _)⟩, fun γ y u => ?_,
    fun y u => ⟨Real.sqrt_pos.2 (c1 y u).1, le_add_of_nonneg_right (norm_nonneg y)⟩, ⟨1 + C, 2, two_pos, fun y u => ?_⟩, ?_⟩⟩
  · rw [← (aux_sym_7843 fr (aux_decl_416 lv (le γ.2)) u).1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sq_sqrt (c1 y u).1.le, mul_add, mul_one, mul_comm]
    exact add_le_add (c1 y u).2.1 (c1 y u).2.2.1
  clear c1
  have a : AuxNs2769 D.X (ad D.L ℝ) := AuxNs2769.ad D.L fun _ _ => le_rfl
  have t := (AuxNs2769.c 1).aux_sym_378 2 (a.mul a)
  obtain ⟨B, k, hB⟩ := aux_sym_5526 (s := Finset.univ) fun i _ => add_mem ((AuxNs2769.c (-aux_sym_9261 D.L ℝ)).mul t i i)
    (t.mul (AuxNs2769.c (-(aux_sym_9261 D.L ℝ)⁻¹)) i i)
  have b : ∀ y ∈ D.X, ∀ i, D.aux_sym_6532 y i i ≤ |B| * (1 + ‖y‖) ^ k ∧ (D.aux_sym_6532 y)⁻¹ i i ≤ |B| * (1 + ‖y‖) ^ k := fun y u i => by
    have p : (D.aux_sym_6532 y).PosDef := (aux_sym_283 u).2
    have e : (D.aux_sym_6532 y)⁻¹ = (1 + (2 : ℝ) • (ad D.L ℝ y * ad D.L ℝ y)) * -(aux_sym_9261 D.L ℝ)⁻¹ := inv_eq_left_inv (by
      have := (aux_sym_283 u).1
      rw [AuxStruct54.aux_sym_6532, mul_assoc, neg_mul_neg, nonsing_inv_mul_cancel_left _ _ (det_ne_zero_lem_7 D.mem).isUnit, two_smul, two_smul]
      linear_combination (norm := noncomm_ring) 4 * ad D.L ℝ y * this)
    have q := (le_abs_self _).trans ((hB y u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))
    simp only [Pi.add_apply, ← e, neg_mul] at q
    rw [← sq] at q
    have r := (Finset.single_le_sum (fun l _ => (add_pos p.diag_pos p.inv.diag_pos).le) (Finset.mem_univ i)).trans q
    exact ⟨by linarith [p.inv.diag_pos (i := i)], by linarith [p.diag_pos (i := i)]⟩
  have r : ∀ γ : Γ, 0 ≤ ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := aux_exists_lem_451 (fun (γ : Γ) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ 1 1
    (fun γ => le_add_of_nonneg_right (r γ)) fun γ p => by
      linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ p)]
  refine ⟨k * m, _, hm.mul_left ((1 + Fintype.card (Fin D.n × Fin D.n) * (2 * |B|)) ^ m), fun γ y u => ?_⟩
  have aux_sym_1524 := aux_decl_416 lv (le γ.2)
  have u' := aux_sym_9938 lv (le γ.2) u
  have e : (aux_sym_7426 ℝ γ.1)ᵀ * (D.aux_sym_6532 (aux_sym_47 γ.1 y) * aux_sym_7426 ℝ γ.1) = D.aux_sym_6532 y := by
    have := aux_eq_lem_13218 (R := ℝ) aux_sym_1524 y
    conv_rhs => rw [AuxStruct54.aux_sym_6532, ← aux_eq_lem_15457 aux_sym_1524]
    simp only [AuxStruct54.aux_sym_6532, sq, neg_mul, mul_neg, mul_assoc, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm]
    rw [← mul_assoc (aux_sym_7426 ℝ γ.1), this, mul_assoc, this]
    rfl
  have p1 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg y))
  have p2 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg (aux_sym_47 γ.1 y)))
  have aux_sym_838 := r γ
  have aux_sym_2364 := Finset.sum_le_card_nsmul Finset.univ (fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|)
    (2 * |B| * ((1 + ‖y‖) ^ k * (1 + ‖aux_sym_47 γ.1 y‖) ^ k)) fun p _ => by
      have c := aux_sym_9849 (Q := D.aux_sym_6532 (aux_sym_47 γ.1 y)) (aux_sym_283 u').2 (aux_sym_7426 ℝ γ.1 *ᵥ Pi.single p.2 1) p.1
      rw [mulVec_mulVec, ← vecMul_transpose (aux_sym_7426 ℝ γ.1), ← dotProduct_mulVec, mulVec_mulVec, e, single_dotProduct,
        one_mul, mulVec_single_one, col_apply, vecMul_transpose, mulVec_single_one] at c
      refine c.trans ((add_le_add (b _ u' _).2 (b _ u _).1).trans ?_)
      nlinarith [mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p1) (zero_le_one.trans p2)),
        mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p2) (zero_le_one.trans p1))]
  rw [Finset.card_univ, nsmul_eq_mul] at aux_sym_2364
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [inv_pow, mul_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]

theorem aux_mem_lem_2278 (nu : AuxNs1720) (h : D.aux_sym_8435 f) (b : aux_sym_5701 D k f) : f ∈ aux_sym_5355 D := by
  obtain ⟨C, n, hν⟩ := (nu D).1
  obtain ⟨B, b⟩ := b
  refine ⟨h, 1 + B * C ^ k, n * k, fun x v => ?_⟩
  have aux_sym_5404 := one_le_pow₀ (n := n * k) (le_add_of_nonneg_right (norm_nonneg x))
  have aux_sym_9087 : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le (hν x v)) (by positivity)) (norm_nonneg _)
  have aux_sym_7089 := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) (hν x v))).trans (le_of_eq_of_le
    (by rw [mul_pow, mul_pow, ← pow_mul]; ring) (mul_le_mul_of_nonneg_right (b x v)
      (show 0 ≤ C ^ k * (1 + ‖x‖) ^ (n * k) by positivity)))
  nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
theorem aux_iff_lem_1129 : aux_sym_5701 D k f ↔ ∃ B : ℝ, ∀ y ∈ D.X, ‖f y‖ * √(aux_decl_156 D y) ^ k ≤ B := by
  have e : ∀ y, ‖f y‖ ^ 2 * aux_decl_156 D y ^ k = (‖f y‖ * √(aux_decl_156 D y) ^ k) ^ 2 := fun y => by
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (show 0 ≤ aux_decl_156 D y from norm_nonneg _)]
  simp only [aux_sym_5701, e]
  exact ⟨fun ⟨B, h⟩ => ⟨√B, fun y u => Real.le_sqrt_of_sq_le (h y u)⟩,
    fun ⟨B, h⟩ => ⟨B ^ 2, fun y u => pow_le_pow_left₀ (by positivity) (h y u) 2⟩⟩
theorem mem_of_complex_lem_167 (z : ℂ) : (fun _ => z) ∈ aux_sym_3597 D Γ := ⟨0, (mem_of_complex_lem_118 z).1, fun _ _ _ _ => by simp, ‖z‖ ^ 2, fun _ _ => by simp⟩
theorem aux_mem_lem_1650 (h : f ∈ aux_sym_3597 D Γ) (h' : f' ∈ aux_sym_3597 D Γ) : f * f' ∈ aux_sym_3597 D Γ := by
  obtain ⟨k, a, b, C, c⟩ := h
  obtain ⟨k', a', b', C', c'⟩ := h'
  refine ⟨k + k', (aux_sym_5811 D).mul_mem a a', fun γ u y v => by rw [Pi.mul_apply, b γ u y v, b' γ u y v, Pi.mul_apply]; ring,
    C * C', fun y v => ?_⟩
  have : 0 ≤ aux_decl_156 D y := norm_nonneg _
  rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem aux_decl_178 (ch : auxDef_11976) (hx : x ∈ D.X) {T : Set (aux_sym_3583 D.n ℝ)} (hT : T.Finite) :
    T ⊆ D.X → ∃ f ∈ aux_sym_5355 D, f x ≠ 0 ∧ ∀ y ∈ T, y ≠ x → f y = 0 := fun s => by
  classical
  obtain ⟨-, b, -, -, ψ, -, c⟩ := ch D
  obtain ⟨B, hB⟩ := b.exists_norm_le
  have : ∀ y ∈ T, ∃ f ∈ aux_sym_5355 D, f x ≠ 0 ∧ (y ≠ x → f y = 0) := fun y u => by
    by_cases e : y = x
    · exact ⟨1, one_mem _, one_ne_zero, fun n => absurd e n⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun z : D.co D.y₀ x = D.co D.y₀ y => e (by rw [← c y (s u), ← z, c x hx])
    exact ⟨_, (aux_sym_5355 D).sub_mem (x := fun z => D.co D.y₀ z i) ⟨⟨_, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩, B, 0,
      fun z v => by simpa using (norm_le_pi_norm _ i).trans (hB _ ⟨z, v, rfl⟩)⟩ (mem_of_complex_lem_118 (D.co D.y₀ y i)),
      sub_ne_zero.2 hi, fun _ => sub_self _⟩
  choose! g g1 g2 aux_sym_8244 using this
  exact ⟨_, prod_lem_85 (s := hT.toFinset) fun y u => g1 y (hT.mem_toFinset.1 u),
    Finset.prod_ne_zero_iff.2 fun y u => g2 y (hT.mem_toFinset.1 u),
    fun y u n => Finset.prod_eq_zero (hT.mem_toFinset.2 u) (aux_sym_8244 y u n)⟩
theorem aux_decl_173 (lv : F.aux_sym_3085) (ho : complexContinuousNormDef_2) (nu : AuxNs1720) (le : Γ ≤ D.aux_sym_5807 1) (h : f ∈ aux_sym_5355 D) : ∀ᶠ k in atTop, aux_sym_5695 D Γ k f ∈ D.aux_sym_4913 ∧
    aux_sym_4778 D Γ k (aux_sym_5695 D Γ k f) ∧ aux_sym_5701 D k (aux_sym_5695 D Γ k f) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => f (aux_sym_47 γ.1 y) / D.aux_sym_9256 (aux_sym_364 D γ.1) y ^ k := by
  have K := (nu D).2 Γ le
  obtain ⟨C, n, hν⟩ := (nu D).1
  filter_upwards [K.aux_decl_379 h.2, K.aux_sym_6532 h.2] with k aux_sym_5555 aux_sym_3657
  have m : ∀ R : ℝ, ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R →
      ‖f (aux_sym_47 γ.1 y) / D.aux_sym_9256 (aux_sym_364 D γ.1) y ^ k‖ ≤ u γ := fun R => by
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_3657 R
    refine ⟨_, aux_sym_3055.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    have aux_sym_10046 : 1 ≤ √(aux_decl_156 D y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul (show 0 ≤ aux_decl_156 D y from norm_nonneg _), Real.one_le_sqrt, ← mul_assoc, mul_comm (aux_decl_156 D y)]
      exact (hν y t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r n)
        (pos_of_mul_pos_left (one_pos.trans_le (hν y t)) (by positivity)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) aux_sym_10046)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (aux_sym_2416 γ y t r) (by positivity)
  exact ⟨aux_mem_lem_2278 nu ((ho D).2.2 Γ _ (fun γ => (aux_sym_5811 D).mul_mem (aux_mem_lem_359 ho (aux_decl_416 lv (le γ.2)) h).1
    (aux_lem_14905 ((aux_sym_5811 D).pow_mem ((ho D).1 (aux_sym_364 D γ.1)) k) fun y t => pow_ne_zero _ (K.aux_sym_9316 γ t))) m) (aux_iff_lem_1129.2 aux_sym_5555),
    fun γ v y t => K.aux_decl_3 k ⟨γ, v⟩ t, aux_iff_lem_1129.2 aux_sym_5555, fun y t => (m _).elim fun u a =>
      a.1.of_norm_bounded fun γ => a.2 γ y t le_rfl⟩
theorem aux_lem_29501 : auxDef_13693 := fun lv ch ho nu D Γ le => ⟨fun _ h => aux_decl_173 lv ho nu le h, fun p hp => by
  have K := (nu D).2 Γ le
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_decl_178 ch hp ((K.fin hp).image fun γ : Γ => aux_sym_47 γ.1 p) (forall_mem_image.2 fun γ _ => K.mem γ p hp)
  obtain ⟨e, c, e0, c0, l⟩ := K.aux_decl_25 hp
  exact ⟨Q, aux_sym_1323, e, e0, fun h u => ⟨(aux_sym_5355 D).mul_mem u aux_sym_1323, fun h0 => (l _ ((aux_sym_5355 D).mul_mem u aux_sym_1323).2 fun γ a b =>
    mul_eq_zero_of_right _ (aux_sym_4257 _ ⟨γ, a, rfl⟩ b)).eventually_ne (mul_ne_zero c0 (mul_ne_zero h0 aux_sym_1492))⟩⟩⟩
theorem aux_sym_4706 : auxDef_3304 := fun lv ch ho nu D Γ le => by
  have K := (nu D).2 Γ le
  have s : aux_sym_3597 D Γ ⊆ D.aux_sym_4913 := fun f ⟨_, a, _, b⟩ => aux_mem_lem_2278 nu a b
  refine ⟨s, fun W => ⟨fun ⟨T, t, e⟩ => ⟨⟨T, t.trans s, e⟩, of_subgroup_lem_10.2 fun γ u x v => e.ge ⟨K.mem ⟨γ, u⟩ x (e.le v).1,
    fun f b => (t b).elim fun k c => by rw [c.2.1 γ u x (e.le v).1, (e.le v).2 f b, mul_zero]⟩⟩, fun ⟨h, e⟩ =>
      aux_sym_9434.2 ⟨(aux_sym_9434.1 h).1, fun x u z => ?_⟩⟩, fun y hy T t1 t2 n => ?_⟩
  · obtain ⟨f, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (aux_sym_9434.1 h).2 x u z
    obtain ⟨Q, -, d, d0, q⟩ := (aux_lem_29501 lv ch ho nu D Γ le).2 x u
    obtain ⟨m, m1, aux_sym_1112⟩ := (((q f aux_sym_8407).2 aux_sym_6691).and ((tendsto_id.const_mul_atTop' d0).eventually
      (aux_decl_173 lv ho nu le (q f aux_sym_8407).1))).exists
    exact ⟨_, ⟨_, aux_sym_1112.1.1, aux_sym_1112.2.1, aux_sym_1112.2.2.1⟩, m1, fun y t => (tsum_congr fun γ : Γ => div_eq_zero_iff.2
      (.inl (mul_eq_zero_of_left (aux_sym_5404 _ (of_subgroup_lem_10.1 e γ.1 γ.2 y t)) _))).trans tsum_zero⟩
  have : ∀ t ∈ T, ∃ f ∈ aux_sym_3597 D Γ, f y ≠ 0 ∧ f t = 0 := fun t u => by
    have ht := t1 u
    have F := ((K.fin hy).image fun γ : Γ => aux_sym_47 γ.1 y).union ((K.fin ht).image fun γ : Γ => aux_sym_47 γ.1 t)
    have F' := union_subset (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(aux_decl_156 D y) ≤ √(aux_decl_156 D (aux_sym_47 γ.1 y))}) => K.mem γ y hy)
      (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(aux_decl_156 D t) ≤ √(aux_decl_156 D (aux_sym_47 γ.1 t))}) => K.mem γ t ht)
    obtain ⟨P, p1, p2, aux_sym_838⟩ := aux_decl_178 ch hy F F'
    obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_decl_178 ch ht F F'
    obtain ⟨d, c, d0, c0, l⟩ := K.aux_decl_25 hy
    obtain ⟨e, c', e0, h_step_5013, l'⟩ := K.aux_decl_25 ht
    have n1 : ∀ γ : Γ, aux_sym_47 γ.1 t ≠ y := fun γ z => n ⟨γ.1, γ.2, t, u, z.symm⟩
    have i := tendsto_id.const_mul_atTop' d0
    have i' := tendsto_id.const_mul_atTop' e0
    have a := (((l' Q aux_sym_1323.2 fun γ a => aux_sym_4257 _ (.inr ⟨γ, a, rfl⟩)).comp i).mul
      ((l P p1.2 fun γ a => aux_sym_838 _ (.inl ⟨γ, a, rfl⟩)).comp i')).sub
      (((l' P p1.2 fun γ a _ => aux_sym_838 _ (.inr ⟨γ, a, rfl⟩) (n1 γ)).comp i).mul
      ((l Q aux_sym_1323.2 fun γ a _ => aux_sym_4257 _ (.inl ⟨γ, a, rfl⟩) fun z => n1 γ⁻¹ (z ▸ aux_sym_3653 γ.1 y)).comp i'))
    rw [aux_sym_838 t (.inr ⟨1, (congrArg (fun z => √(aux_decl_156 D z)) (aux_sym_324 t)).ge, aux_sym_324 t⟩) (aux_sym_324 t ▸ n1 1 :), mul_zero,
      zero_mul, sub_zero] at a
    obtain ⟨m, m1, ⟨a1, a2, a3, -⟩, aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := ((a.eventually_ne (mul_ne_zero (mul_ne_zero h_step_5013 aux_sym_1492)
      (mul_ne_zero c0 p2))).and ((i.comp i').eventually ((aux_decl_173 lv ho nu le p1).and (aux_decl_173 lv ho nu le aux_sym_1323)))).exists
    simp only [Function.comp, id, mul_left_comm e] at m1 a1 a2 a3 aux_sym_8407 aux_sym_6691 aux_sym_5404
    obtain ⟨A, a3⟩ := aux_iff_lem_1129.1 a3
    obtain ⟨B, aux_sym_5404⟩ := aux_iff_lem_1129.1 aux_sym_5404
    generalize d * (e * m) = k at *
    refine ⟨fun z => aux_sym_5695 D Γ k Q t * aux_sym_5695 D Γ k P z - aux_sym_5695 D Γ k P t * aux_sym_5695 D Γ k Q z, ⟨k, (aux_sym_5811 D).sub_mem
      ((aux_sym_5811 D).mul_mem (mem_of_complex_lem_118 _).1 a1.1) ((aux_sym_5811 D).mul_mem (mem_of_complex_lem_118 _).1 aux_sym_8407.1), fun γ v z w => by
        simp only [a2 γ v z w, aux_sym_6691 γ v z w]; ring, aux_iff_lem_1129.2 ⟨‖aux_sym_5695 D Γ k Q t‖ * A + ‖aux_sym_5695 D Γ k P t‖ * B, fun z w => ?_⟩⟩, m1,
      sub_eq_zero.2 (mul_comm _ _)⟩
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (a3 z w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (aux_sym_5404 z w) (norm_nonneg _))
  clear t1 n
  induction T, t2 using Set.Finite.induction_on with
  | empty => exact ⟨_, mem_of_complex_lem_167 1, one_ne_zero, nofun⟩
  | insert _ _ ih =>
    obtain ⟨⟨f, a, b, c⟩, h⟩ := forall_mem_insert.1 this
    obtain ⟨f', a', b', c'⟩ := ih h
    exact ⟨_, aux_mem_lem_1650 a a', mul_ne_zero b b', forall_mem_insert.2 ⟨mul_eq_zero_of_left c _,
      fun t u => mul_eq_zero_of_right _ (c' t u)⟩⟩
theorem aux_lem_18473 (h : aux_sym_4778 D Γ k f) (n : ℕ) : aux_sym_4778 D Γ (n * k) (f ^ n) := fun γ u y v => by
  rw [Pi.pow_apply, h γ u y v, Pi.pow_apply]
  ring
theorem aux_sym_1389 : auxDef_3459 := fun lv aux_sym_6886 D M κ _ θ 𝒯 _ _ b W => by
  obtain ⟨s, c, -⟩ := aux_sym_6886 D (D.aux_sym_5807 M) fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv u)
  obtain ⟨k, aux_sym_5270, aux_sym_4002⟩ := b.full
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, of_subgroup_lem_10.2 fun γ u x v => e.ge ⟨aux_sym_9938 lv u (e.le v).1, fun f z => ?_⟩⟩,
    fun h => aux_sym_9434.2 ⟨(aux_sym_9434.1 h.1).1, fun x u z => ?_⟩⟩
  · obtain ⟨j, P, p, -, rfl⟩ := t u
    exact ((aux_sym_4002 j _).2 ⟨P, p, fun _ _ => rfl⟩).1
  · obtain ⟨j, P, p, -, rfl⟩ := t z
    exact (((aux_sym_4002 j _).2 ⟨P, p, fun _ _ => rfl⟩).2 γ u x (e.le v).1).trans (mul_eq_zero_of_right _ ((e.le v).2 _ z))
  · obtain ⟨f, f1, f2, aux_sym_2616⟩ := (aux_sym_9434.1 ((c W).2 h)).2 x u z
    obtain ⟨j, -, l, -⟩ := id f1
    obtain ⟨P, p, e⟩ := (aux_sym_4002 j (f ^ k)).1 ⟨(aux_sym_5355 D).pow_mem (s f1) k, aux_lem_18473 l k⟩
    exact ⟨_, ⟨j, P, p, fun _ => trivial, rfl⟩, (e x u).symm.trans_ne (pow_ne_zero k f2), fun y v =>
      (e y ((aux_sym_9434.1 h.1).1 v)).symm.trans ((pow_eq_zero_iff aux_sym_5270.ne').2 (aux_sym_2616 y v))⟩

theorem aux_sym_7649 : auxDef_5960 := fun lv fr ho D Γ le W => by
  obtain ⟨B, T, d, c, c0, aux_sym_5420, ⟨E, e⟩, h⟩ := fr D
  have aux_sym_3558 : ∀ (F : Matrix (Fin D.n) (Fin (aux_sym_6671.aux_sym_3558 D.L D.y₀)) ℂ) (u : aux_sym_5046 (aux_sym_6671.aux_sym_3558 D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  have up : ∀ f k, AuxNs2025 D.L D.y₀ Γ k f → (fun y => f (aux_sym_304 D B y)) ∈ aux_sym_3597 D Γ ∧ ∀ y ∈ D.X, f (aux_sym_304 D B y) = 0 ↔
      ∀ F, AuxNs564 D.L D.y₀ y F → f F = 0 := fun f k a => by
    obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨k, ⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((of_complex_lem_518 ξ).mul (aux_sym_2281.AuxNs3645.aux_sym_10665.const _)).aux_decl_151.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y u => ⟨fun z F b => ?_, fun z => z _ (h y u).1⟩⟩
    · have u' := aux_sym_9938 lv (le v) u
      obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := ((h _ u').2.2.2.2.2 _ (complex_lem_254 (aux_decl_416 lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w aux_sym_6643).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (aux_sym_2416.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f aux_sym_3055.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, aux_sym_6643, aux_sym_3055, -⟩ := ((h y u).2.2.2.2.2 F b).2
      exact (congrArg f aux_sym_3055).trans ((mul_eq_zero_iff_right (pow_ne_zero k aux_sym_6643)).1 ((a.wt _ _ (h y u).1 w aux_sym_6643).trans z))
  have aux_sym_9054 : ∀ f ∈ aux_sym_3597 D Γ, ∃ f' k, AuxNs2025 D.L D.y₀ Γ k f' ∧ ∀ y ∈ D.X, f y = 0 ↔ f' (aux_sym_304 D B y) = 0 := by
    rintro f ⟨k, a, l, C, hC⟩
    obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, AuxNs564 D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((aux_sym_5420 F).2 (v y F b).2)).div ((aux_sym_5420 F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (of_matrix_det_lem_8 b u0)).1, (v y F b).1, aux_sym_3558, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, aux_sym_3055, aux_sym_2416⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (complex_lem_254 (aux_decl_416 lv (le t)) b)
      have a3 : d (aux_sym_7426 ℂ γ * of F :) = D.aux_sym_9256 (aux_sym_364 D γ) y * d F :=
        (congrArg d ((congrArg (aux_sym_7426 ℂ γ * ·) aux_sym_3055).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((aux_sym_3558 _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) aux_sym_2416.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 aux_sym_6643
      have g : ‖((of F)ᴴ * aux_sym_9261 D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * aux_sym_10665.aux_decl_156 D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (aux_sym_6671.aux_sym_3558 D.L D.y₀)) ℂ => ‖(Gᴴ * aux_sym_9261 D.L ℂ * G).det‖) aux_sym_3055).trans
          ((aux_sym_2281.AuxNs2912.aux_decl_156 (aux_sym_304 D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * aux_sym_9261 D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, aux_sym_2416, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · simp only [(v y _ (h y u).1).1, div_eq_zero_iff, pow_ne_zero k (v y _ (h y u).1).2, or_false]
  refine ⟨fun ⟨S, s, e⟩ => ⟨(fun f y => f (aux_sym_304 D B y)) '' S, forall_mem_image.2 fun f u => (s f u).elim fun k a =>
    (up f k a).1, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩, fun ⟨S, s, e⟩ => ?_⟩
  · rw [forall_mem_image]
    exact forall₂_congr fun f v => (s f v).elim fun k a => ((up f k a).2 y u).symm
  · choose! g k g1 g2 using aux_sym_9054
    refine ⟨g '' S, forall_mem_image.2 fun f u => ⟨_, g1 f (s u)⟩, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩
    rw [forall_mem_image]
    exact forall₂_congr fun f v => (g2 f (s v) y u).trans ((up _ _ (g1 f (s v))).2 y u)

end aux_sym_6671.AuxStruct23
