import Proofs.Matrix.MatrixDetTraceEq37
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly151
import Proofs.Matrix.MatrixDetTraceLe5
import Proofs.Matrix.MatrixDetEuclideanLe2
import Proofs.Matrix.MatrixFinsetSumEq2
import Proofs.Matrix.MatrixComplexFinsetEq9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_eq_lem_446 aux_eq_lem_6066 up)
open aux_sym_6671.aux_sym_10278.T (aux_decl_80 clear)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y v : aux_sym_3583 D.n ℝ} {T : ℝ}

theorem aux_sym_4795 {P : ℕ → ℕ → Prop} (h : ∀ m, ∃ c, P m c) (n : ℕ) : ∃ c₀, ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c hc using h
  exact ⟨(Finset.range (n + 1)).sup c, fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩⟩
theorem aux_le_lem_395 (t : 2 ≤ T) {a b : ℝ} {i j : ℕ} (h : a ≤ T ^ i) (h' : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) :=
  (mul_le_mul h h' z (by positivity)).trans_eq (pow_add _ _ _).symm
theorem aux_le_lem_9298 (t : 2 ≤ T) (C : ℕ) : (C : ℝ) ≤ T ^ C := by simpa using aux_decl_80 C 0 t
theorem aux_le_lem_7554 {a : ℝ} {i : ℕ} (t : 2 ≤ T) (h : a ^ 2 ≤ T ^ (i + i)) : |a| ≤ T ^ i :=
  abs_le_of_sq_le_sq (by rwa [sq (T ^ i), ← pow_add]) (by positivity)
def aux_sym_225 (J A : AuxNs196 g ℝ) : ℝ := (J * A * J * A).trace
theorem aux_eq_lem_7106 {σ : aux_sym_3628 g} (h : σ ∈ aux_sym_5808 g) {A : AuxNs196 g ℤ} (s : aux_sym_2941 (matrixDef_73 A)) (c : aux_sym_822 σ * matrixDef_73 A = matrixDef_73 A * aux_sym_822 σ) :
    aux_sym_225 (aux_sym_822 σ) (matrixDef_73 A) = (aux_decl_777 A : ℤ) := by
  have j := ((aux_lem_18853 g).1 σ h).1
  replace s : _ = _ := s
  rw [aux_decl_777, Int.cast_neg, ← Rat.cast_intCast, ← aux_sym_9078.aux_sym_7320.T.trace_eq_lem_29, ← aux_sym_9078.aux_sym_7320.T.trace_eq_lem_32, aux_eq_lem_6066, aux_eq_lem_13430, aux_eq_lem_13430, aux_eq_lem_13430, aux_sym_225,
    ← trace_neg, show matrixDef_73 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show matrixDef_73 Aᵀ = (matrixDef_73 A)ᵀ from rfl]
  exact congrArg trace (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (c * aux_sym_822 σ + matrixDef_73 A * j + J (Fin g) ℝ * s - J_squared (Fin g) ℝ * matrixDef_73 A) * matrixDef_73 A)
theorem aux_iff_lem_1934 {A : AuxNs196 g ℤ} : aux_sym_2941 (matrixDef_73 A) ↔ aux_sym_2941 A := by
  rw [aux_sym_2941, aux_sym_2941, ← show matrixDef_73 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show (matrixDef_73 A)ᵀ = matrixDef_73 Aᵀ from rfl,
    ← aux_eq_lem_13430, ← aux_eq_lem_13430, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [matrixDef_73, Matrix.add_apply, map_apply, Matrix.zero_apply, ← Int.cast_add, Int.cast_eq_zero]
theorem aux_decl_403 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (g : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ σ ∈ aux_sym_5808 g, ∀ (𝒜 : Set (AuxNs196 g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, aux_sym_2941 (matrixDef_73 A) ∧ aux_sym_225 (aux_sym_822 σ) (matrixDef_73 A) ≤ ν) → aux_sym_822 σ ∈ Submodule.span ℝ (matrixDef_73 '' 𝒜) → ∃ δ : aux_sym_9078.aux_sym_5458 g,
      (∀ i j, |aux_sym_822 (aux_sym_9078.aux_sym_47 δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, aux_sym_2941 A → ∀ i j, (matrixDef_73 δ.1 * A * matrixDef_73 δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * aux_sym_225 (aux_sym_822 σ) A := by
  obtain ⟨c, hc, aux_sym_3555⟩ := aux_sym_3555 g
  obtain ⟨a, ha, H⟩ := aux_sym_9078.aux_lem_11003 g c hc
  obtain ⟨b, hb, H'⟩ := aux_sym_9078.aux_lem_15465 (aux_sym_6975 g) a ha
  have m0 := lt_min ha hb
  obtain ⟨R, aux_sym_6736, aux_sym_7689, aux_sym_4211, aux_sym_9861⟩ : ∃ R : ℕ, 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    obtain ⟨R, hR⟩ := exists_nat_ge (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨R, by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
  refine ⟨2 * R ^ 3, Nat.cast_pos (α := ℝ).1 (by push_cast; positivity), fun σ hσ 𝒜 ν aux_sym_5277 h hs => ?_⟩
  obtain ⟨δ, r⟩ := aux_sym_3555 σ hσ
  have e := aux_sym_9078.aux_sym_7320.T.aux_eq_lem_16387 aux_lem_15994 δ hσ
  obtain ⟨χ, x1, aux_sym_9368⟩ : ∃ χ : aux_sym_6975 g → ℝ, (∀ i, χ (.inl i) = ((aux_sym_9078.aux_sym_47 δ.1 σ i i).im)⁻¹ ∧ χ (.inr i) = (aux_sym_9078.aux_sym_47 δ.1 σ i i).im) ∧
    aux_sym_9078.aux_sym_7418 a (aux_sym_9078.aux_sym_9137 (aux_sym_9078.aux_sym_47 δ.1 σ)) χ := ⟨_, fun _ => ⟨rfl, rfl⟩, (H _ r).1⟩
  have w := ((aux_sym_9078.aux_lem_22147 _ _ _ _ _ m0 ((aux_sym_9078.aux_lem_22147 _ Unit _ _ _ ha aux_sym_9368).1 _ m0 (min_le_left _ _))).2 _ _
    ((aux_sym_9078.aux_lem_22147 _ Unit _ _ _ hb (H' _ _ aux_sym_9368).2).1 _ m0 (min_le_right _ _))).1
  have k : ∀ A, aux_sym_2941 A → ∀ i j, χ i * (χ j)⁻¹ * (matrixDef_73 δ.1 * A * matrixDef_73 δ⁻¹.1) i j ^ 2 ≤ R * aux_sym_225 (aux_sym_822 σ) A := fun A s i j => by
    have n : aux_sym_225 (aux_sym_822 σ) A = aux_sym_225 (aux_sym_822 (aux_sym_9078.aux_sym_47 δ.1 σ)) (matrixDef_73 δ.1 * A * matrixDef_73 δ⁻¹.1) := by
      rw [aux_sym_225, aux_sym_225, e, ← mul_assoc, trace_mul_comm _ (matrixDef_73 δ⁻¹.1)]
      simp only [mul_assoc, ← mul_assoc (matrixDef_73 δ⁻¹.1) (matrixDef_73 δ.1), aux_eq_lem_446, one_mul]
    have s' := aux_sym_9078.aux_sym_7320.T.aux_lem_25237 δ s
    generalize matrixDef_73 δ.1 * A * matrixDef_73 δ⁻¹.1 = A' at n s'
    have := w.2.2.2 fun p => A' p.1 p.2
    rw [show _ ⬝ᵥ _ = aux_sym_225 (aux_sym_822 σ) A by
      rw [n, aux_sym_225, ← aux_sym_9078.aux_sym_7320.T.aux_decl_76 aux_lem_18853 r.1 s', ← aux_sym_9078.aux_sym_7320.T.aux_eq_lem_597, dotProduct, Fintype.sum_prod_type_right]; rfl] at this
    have z := fun p => mul_nonneg (w.2.1 p).le (sq_nonneg (A' p.1 p.2))
    exact (Finset.single_le_sum (fun p _ => z p) (Finset.mem_univ (i, j))).trans ((le_mul_of_one_le_left
      (Finset.sum_nonneg fun p _ => z p) aux_sym_9861).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this R.cast_nonneg))
  have h_step_27174 : 1 ≤ R * ν := one_le_mul_of_one_le_of_one_le aux_sym_6736 aux_sym_5277
  have aux_sym_2778 : ∀ i, (aux_sym_9078.aux_sym_47 δ.1 σ i i).im ≤ R * ν := fun i => not_lt.1 fun lt => by
    refine (r.1.2.inv.diag_pos (i := i)).ne' ((congrFun (congrFun e (.inr i)) (.inl i)).trans (LinearMap.mem_ker (f := entryLinearMap ℝ ℝ
      (Sum.inr i) (Sum.inl i) ∘ₗ LinearMap.mulRight ℝ (matrixDef_73 δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixDef_73 δ.1)).1 (Submodule.span_le.2 ?_ hs)))
    rintro _ ⟨A, m, rfl⟩
    have := (k _ (h A m).1 (.inr i) (.inl i)).trans (mul_le_mul_of_nonneg_left (h A m).2 R.cast_nonneg)
    change (matrixDef_73 δ.1 * matrixDef_73 A * matrixDef_73 δ⁻¹.1) _ _ = 0
    rw [← aux_eq_lem_13430, ← aux_eq_lem_13430, matrixDef_73, map_apply] at this ⊢
    rw [(x1 i).1, (x1 i).2, inv_inv] at this
    by_contra z
    have aux_sym_7014 : (1 : ℝ) ≤ ((δ.1 * A * δ⁻¹.1) (.inr i) (.inl i) : ℤ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by exact_mod_cast z))
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_7014 (mul_self_nonneg (aux_sym_9078.aux_sym_47 δ.1 σ i i).im)]
  have y2 : ∀ i, ((aux_sym_9078.aux_sym_47 δ.1 σ i i).im)⁻¹ ≤ R * ν := fun i => (inv_anti₀ hc (r.2.1 i)).trans
    (((inv_le_iff_one_le_mul₀ hc).2 aux_sym_7689).trans (le_mul_of_one_le_right R.cast_nonneg aux_sym_5277))
  have h_step_28263 : ∀ i, χ i ≤ R * ν ∧ (χ i)⁻¹ ≤ R * ν := by
    rintro (i | i)
    exacts [by rw [(x1 i).1, inv_inv]; exact ⟨y2 i, aux_sym_2778 i⟩, by rw [(x1 i).2]; exact ⟨aux_sym_2778 i, y2 i⟩]
  refine ⟨δ, fun i j => ?_, fun A s i j => ?_⟩
  · have n1 : |aux_sym_9078.aux_sym_209 ((aux_sym_9078.aux_sym_47 δ.1 σ).map im) i j| ≤ R * (R * ν) := by
      rcases i with i | i <;> rcases j with j | j
      swap
      · exact (le_mul_of_one_le_left (abs_nonneg _) aux_sym_7689).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((r.2.2.1 i j).trans (aux_sym_2778 i)) R.cast_nonneg)
      all_goals exact abs_zero.trans_le (by positivity)
    have aux_sym_6544 := (le_mul_of_one_le_left (abs_nonneg _) aux_sym_4211).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ((H _ r).2 i j) R.cast_nonneg))
    have := abs_sub ((aux_sym_822 (aux_sym_9078.aux_sym_47 δ.1 σ) + aux_sym_9078.aux_sym_209 ((aux_sym_9078.aux_sym_47 δ.1 σ).map im)) i j) (aux_sym_9078.aux_sym_209 ((aux_sym_9078.aux_sym_47 δ.1 σ).map im) i j)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h_step_27174 R.cast_nonneg, mul_le_mul_of_nonneg_right aux_sym_6736 (show (0 : ℝ) ≤ R * (R * ν) by positivity)]
  · have p1 := aux_sym_9368.2.1 i
    have p2 := aux_sym_9368.2.1 j
    have aux_sym_5336 := k A s i j
    have := mul_le_mul (mul_le_mul (h_step_28263 i).2 (h_step_28263 j).1 p2.le (by positivity)) aux_sym_5336 (by positivity) (by positivity)
    rw [← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_mul, one_mul] at this
    push_cast
    nlinarith [sq_nonneg ((matrixDef_73 δ.1 * A * matrixDef_73 δ⁻¹.1) i j)]

theorem aux_eq_lem_7753 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (v : aux_sym_3583 b ℤ) : aux_sym_3459 (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ aux_sym_3459 v :=
  funext fun i => by simp [aux_sym_3459, aux_sym_8218, aux_sym_7755, mulVec, dotProduct]
theorem aux_eq_lem_11333 (a b : aux_sym_3583 D.n ℤ) : aux_sym_3459 a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_3459 b = (a ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ b : ℤ) := by
  simp [aux_sym_3459, aux_sym_8218, aux_sym_7755, mulVec, dotProduct, aux_sym_9261]
theorem aux_eq_lem_3001 (a : aux_sym_3583 D.n ℤ) : ad D.L ℝ (aux_sym_3459 a) = matrixDef_73 (ad D.L ℤ a) := by
  ext i j; simp [ad, aux_sym_3459, aux_sym_8218, aux_sym_7755, matrixDef_73, Matrix.sum_apply, -zsmul_eq_mul]
theorem aux_le_lem_5219 (h : y ∈ D.X) (v : aux_sym_3583 D.n ℝ) : 0 ≤ aux_sym_8639 D y v := (aux_lem_13689 (aux_sym_10142 h)).posSemidef.dotProduct_mulVec_nonneg v
theorem aux_eq_zero_lem_1808 (h : y ∈ D.X) (e : aux_sym_8639 D y v = 0) : v = 0 := by_contra fun z => ((aux_lem_13689 (aux_sym_10142 h)).dotProduct_mulVec_pos z).ne' e
theorem aux_eq_lem_6038 (e : ad D.L ℝ y *ᵥ v = 0) : D.aux_sym_6532 y *ᵥ v = -(aux_sym_9261 D.L ℝ *ᵥ v) := by
  rw [AuxStruct54.aux_sym_6532, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero]
theorem aux_eq_lem_9650 (e : ad D.L ℝ y *ᵥ v = 0) : aux_sym_8639 D y v = -(v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) := by rw [aux_sym_8639, aux_eq_lem_6038 e, dotProduct_neg]
theorem aux_eq_lem_2967 (c : ℝ) : aux_sym_8639 D y (c • v) = c ^ 2 * aux_sym_8639 D y v := by
  simp only [aux_sym_8639, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
theorem aux_le_lem_3567 (h : y ∈ D.X) (u v : aux_sym_3583 D.n ℝ) : aux_sym_8639 D y (u + v) ≤ 2 * aux_sym_8639 D y u + 2 * aux_sym_8639 D y v := by
  have := aux_le_lem_5219 h (u - v)
  simp only [aux_sym_8639, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at this ⊢
  linarith
theorem sum_eq_lem_505 (P : aux_sym_5527 D.n) (v : aux_sym_3583 D.n ℝ) : ∃ c : aux_sym_3583 D.n ℝ, v = ∑ i, c i • aux_sym_3459 (P.1ᵀ i) := ⟨aux_sym_7426 ℝ P⁻¹ *ᵥ v, by
  conv_lhs => rw [← one_mulVec v, ← (aux_eq_lem_10532 P).1, ← mulVec_mulVec]
  exact funext fun j => by simp [mulVec, dotProduct, aux_sym_3459, aux_sym_8218, aux_sym_7755, mul_comm]⟩
def aux_sym_8374 (R : Fin D.n → AuxNs196 g ℤ) (v : aux_sym_3583 D.n ℤ) : AuxNs196 g ℤ := ∑ k, v k • R k
variable (l r) in
structure aux_sym_9732 (m : ℕ) (V : aux_sym_5046 D.n ℤ) (R : Fin D.n → AuxNs196 g ℤ) : Prop where
  m0 : 0 < m
  hV : matrixDef_73 V = (m : ℝ) • (1 + aux_sym_1372 l)
  hR : ∀ v, matrixDef_73 (aux_sym_8374 R v) = (m : ℝ) • aux_sym_3178 r (aux_sym_3459 v)
variable (D τ) in
structure aux_sym_5356 (y : aux_sym_3583 D.n ℝ) (T : ℝ) (P : aux_sym_5527 D.n) (δ : aux_sym_9078.aux_sym_5458 g) : Prop where
  hP : ∀ i, aux_sym_8639 D y (aux_sym_3459 (P.1ᵀ i)) ≤ T
  aux_sym_5952 : ∀ i j, |aux_sym_822 (aux_sym_9078.aux_sym_47 δ.1 (τ y)) i j| ≤ T
  hA : ∀ A, aux_sym_2941 A → ∀ i j, (matrixDef_73 δ.1 * A * matrixDef_73 δ⁻¹.1) i j ^ 2 ≤ T * aux_sym_225 (aux_sym_822 (τ y)) A

variable (h : aux_sym_8690 D l r τ B q) {m : ℕ} {V : aux_sym_5046 D.n ℤ} {R : Fin D.n → AuxNs196 g ℤ}
include h
theorem aux_sym_1289 : ∃ m V R, aux_sym_9732 l r m V R ∧ m ≤ B ^ (D.n + 1) := by
  obtain ⟨-, -, ⟨a, a0, a1, a2⟩, k, -⟩ := h.inv
  choose b aux_sym_3389 aux_sym_8407 aux_sym_6691 using k
  obtain ⟨L, hL⟩ := clear fun i j => (a2 i j).trans (dvd_mul_left a (∏ k, b k))
  choose R hR using fun k => clear fun i j => (aux_sym_6691 k i j).trans ((Finset.dvd_prod_of_mem b (Finset.mem_univ k)).mul_right a)
  refine ⟨_, (((∏ k, b k) * a : ℕ) : ℤ) • 1 + L, R, ⟨Nat.mul_pos (Finset.prod_pos fun k _ => aux_sym_3389 k) a0, ?_, fun v => ?_⟩,
    Nat.mul_le_mul ((Finset.prod_le_pow_card _ _ B fun k _ => aux_sym_8407 k).trans_eq (congrArg _ (Finset.card_fin _))) a1⟩ <;> generalize (∏ k, b k) * a = m at *
  · ext i j
    have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hL i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    rw [matrixDef_73, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, one_apply,
      Int.cast_add, this]
    split_ifs <;> simp [aux_sym_1372, mul_add]
  · ext i j
    have := fun k => congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (hR k) i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    simp [matrixDef_73, aux_sym_8374, aux_sym_3178, Fintype.linearCombination_apply, Matrix.sum_apply, this, aux_sym_3459, aux_sym_8218, aux_sym_7755, toR, Finset.mul_sum, mul_left_comm,
      -zsmul_eq_mul]
theorem aux_eq_lem_1310 (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (v : aux_sym_3583 D.n ℝ) : aux_sym_8639 D y (aux_sym_1372 l *ᵥ v) = aux_sym_8639 D y v := by
  have := (aux_lem_153 h).aux_sym_8639 (m := D.mem) (m' := D.mem) y v
  rwa [hy.2] at this
theorem aux_sym_10253 (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (b : aux_sym_1372 l *ᵥ v = v) (e : ad D.L ℝ y *ᵥ v = 0) : aux_sym_822 (τ y) * aux_sym_3178 r v = aux_sym_3178 r v * aux_sym_822 (τ y) :=
  sub_eq_zero.1 (by rw [aux_eq_lem_3631 h hy b, e, map_zero, smul_zero])
theorem aux_le_lem_564 (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (b : aux_sym_1372 l *ᵥ v = v) : aux_sym_225 (aux_sym_822 (τ y)) (aux_sym_3178 r v) ≤ (B + q) * aux_sym_8639 D y v := by
  obtain ⟨p, k, p1, p2, aux_sym_5336, aux_sym_5555, rfl⟩ : ∃ p k, aux_sym_1372 l *ᵥ p = p ∧ p ∈ D.pp y ∧ aux_sym_1372 l *ᵥ k = k ∧ ad D.L ℝ y *ᵥ k = 0 ∧ v = k + p := by
    have := aux_eq_lem_14110 h hy.2 (aux_eq_lem_14110 h hy.2 b)
    exact ⟨-(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v), v + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v, by rw [mulVec_neg, this], neg_mem ⟨_, rfl⟩,
      by rw [mulVec_add, this, b], by rw [mulVec_add, aux_eq_lem_12914 (x := ad D.L ℝ y *ᵥ v) hy.1 ⟨v, rfl⟩]; exact add_neg_cancel _, by simp⟩
  have e : aux_sym_8639 D y (k + p) = aux_sym_8639 D y k + aux_sym_8639 D y p := by
    rw [aux_eq_lem_9650 aux_sym_5555, aux_eq_lem_15162 hy.1 p2, aux_sym_8639, mulVec_add, aux_eq_lem_6038 aux_sym_5555, show D.aux_sym_6532 y = -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) from rfl, neg_mulVec,
      ← mulVec_mulVec, (aux_iff_lem_1958 (aux_sym_10142 hy.1)).1 p2, mulVec_neg, neg_neg]
    simp only [add_dotProduct, dotProduct_add, dotProduct_neg, aux_eq_lem_3627 p k]
    ring
  have t1 := (h.aux_sym_752 y hy p p1).1 p2
  have t2 := (h.aux_sym_752 y hy k aux_sym_5336).2 aux_sym_5555
  have a1 := (aux_sym_19 h hy p1 p2).1
  have a2 := aux_sym_10253 h hy aux_sym_5336 aux_sym_5555
  have j := ((aux_lem_18853 g).1 _ (aux_sym_178 h hy)).1
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  rw [aux_eq_lem_11820] at t1 t2
  rw [e, map_add, aux_sym_225, show aux_sym_822 (τ y) * (aux_sym_3178 r k + aux_sym_3178 r p) * aux_sym_822 (τ y) = aux_sym_3178 r p - aux_sym_3178 r k by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) a2 * aux_sym_822 (τ y) + aux_sym_3178 r k * j + aux_sym_822 (τ y) * a1 - j * aux_sym_3178 r p]
  simp only [sub_mul, mul_add, trace_sub, trace_add, trace_mul_comm (aux_sym_3178 r p) (aux_sym_3178 r k), ← sq]
  nlinarith [mul_nonneg q0.le (aux_le_lem_5219 hy.1 k), mul_nonneg (B.cast_nonneg (α := ℝ)) (aux_le_lem_5219 hy.1 p)]
theorem aux_sym_9732.aux_sym_35 (z : aux_sym_9732 l r m V R) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (u : aux_sym_3583 D.n ℤ) :
    aux_sym_1372 l *ᵥ aux_sym_3459 (V *ᵥ u) = aux_sym_3459 (V *ᵥ u) ∧ aux_sym_8639 D y (aux_sym_3459 (V *ᵥ u)) ≤ m ^ 2 * (4 * aux_sym_8639 D y (aux_sym_3459 u)) := by
  rw [aux_eq_lem_7753, show V.map _ = _ from z.hV, smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, (aux_lem_153 h).aux_sym_73, aux_eq_lem_2967, add_comm]
  exact ⟨rfl, mul_le_mul_of_nonneg_left ((aux_le_lem_3567 hy.1 _ _).trans_eq (by rw [aux_eq_lem_1310 h hy]; ring)) (sq_nonneg _)⟩
theorem aux_sym_9732.aux_sym_225 (z : aux_sym_9732 l r m V R) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) {u : aux_sym_3583 D.n ℤ} (b : aux_sym_1372 l *ᵥ aux_sym_3459 u = aux_sym_3459 u) :
    aux_sym_2941 (matrixDef_73 (aux_sym_8374 R u)) ∧ aux_sym_225 (aux_sym_822 (τ y)) (matrixDef_73 (aux_sym_8374 R u)) ≤ (B + q) * (m ^ 2 * aux_sym_8639 D y (aux_sym_3459 u)) := by
  have b' : aux_sym_1372 l *ᵥ (m : ℝ) • aux_sym_3459 u = (m : ℝ) • aux_sym_3459 u := by rw [mulVec_smul, b]
  rw [z.hR, ← map_smul, ← aux_eq_lem_2967]
  exact ⟨(h.lie _ _ b' b').1, aux_le_lem_564 h hy b'⟩
theorem aux_sym_5619 : ∃ Z : Set (AuxNs196 g ℤ), (∀ A ∈ Z, (∀ A' ∈ Z, A * A' = A' * A) ∧ aux_sym_2941 (matrixDef_73 A) ∧ aux_decl_777 A ≤ B ∧
    ∀ v, aux_sym_1372 l *ᵥ v = v → matrixDef_73 A * aux_sym_3178 r v = aux_sym_3178 r v * matrixDef_73 A) ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), (∀ A ∈ Z, aux_sym_822 (τ y) * matrixDef_73 A = matrixDef_73 A * aux_sym_822 (τ y)) ∧
      ∀ m V R, aux_sym_9732 l r m V R → ∀ U : Set (aux_sym_3583 D.n ℤ), y ∈ Submodule.span ℝ (aux_sym_3459 '' U) →
        aux_sym_822 (τ y) ∈ Submodule.span ℝ (matrixDef_73 '' (aux_sym_8374 R '' U ∪ Z)) := by
  obtain ⟨ζ, Z, aux_sym_7014, aux_sym_619, k⟩ := h.aux_sym_5619
  refine ⟨Z, fun A a => ⟨(aux_sym_619 A a).2.2.1, aux_iff_lem_1934.2 (aux_sym_619 A a).2.1, (aux_sym_619 A a).1, (aux_sym_619 A a).2.2.2⟩, fun y hy => ⟨fun A a => ?_,
    fun m V R z U hU => (k y hy).2 ▸ add_mem (Submodule.smul_mem _ _ (Submodule.mem_comap (f := aux_sym_3178 r).1 (Submodule.span_le.2 ?_ hU)))
      (Submodule.span_mono (Set.image_mono Set.subset_union_right) aux_sym_7014)⟩⟩
  · rw [(k y hy).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (aux_sym_619 A a).2.2.2 y hy.2, (Commute.span_left (by
      rintro _ ⟨A', a', rfl⟩
      exact (aux_eq_lem_13430 _ _).symm.trans ((congrArg matrixDef_73 ((aux_sym_619 A' a').2.2.1 A a)).trans (aux_eq_lem_13430 _ _))) ζ aux_sym_7014).eq]
  · rintro _ ⟨u, m, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')).1 (Submodule.subset_span ⟨_, .inl ⟨u, m, rfl⟩, (z.hR u).trans (map_smul _ _ _).symm⟩)
omit h
theorem aux_sym_4982 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_4711 : auxDef_4082) : auxDef_8334 fun c q D _ l r τ B => ∃ m V R, aux_sym_9732 l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), AuxNs5263 D Z y → ∃ P δ, aux_sym_5356 D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, aux_sym_5344⟩ := aux_decl_403 aux_sym_3555 g
  obtain ⟨c, aux_sym_4711⟩ := aux_sym_4711 n
  obtain ⟨e, e1, e2, aux_sym_7858⟩ : ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e := ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
  refine ⟨C + 8 * e * 2, fun D l r τ B n1 s1 aux_sym_5336 h => ?_⟩
  obtain ⟨m, V, R, z, m1⟩ := aux_sym_1289 h
  refine ⟨m, V, R, z, fun Z => ?_⟩
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  have aux_sym_8455 : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + Z + 2 := ⟨_, rfl⟩
  have t : 2 ≤ x := by linarith
  have x1 : ∀ k, 0 < k → x ≤ x ^ k := fun k aux_sym_5270 => le_self_pow₀ (by linarith) aux_sym_5270.ne'
  have aux_sym_1112 : (m : ℝ) ≤ x ^ e := (Nat.cast_le.2 m1).trans (by
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ aux_sym_9577 (by linarith) _).trans (aux_sym_5684 t (by omega)))
  have aux_sym_1323 : (B : ℝ) + q ≤ x ^ e := (add_le_add (le_trans (by linarith) (x1 _ (Nat.succ_pos ⌈q⌉₊))) (le_trans
    (by exact_mod_cast Nat.le_ceil q) ((aux_le_lem_9298 t _).trans (aux_sym_5684 t (Nat.le_succ _))))).trans ((aux_decl_287 t _).trans (aux_sym_5684 t aux_sym_7858))
  have l1 : x ^ e ≤ x ^ (C + 8 * e * 2) := aux_sym_5684 t (by omega)
  rw [← hx]
  refine ⟨⟨t.trans (x1 _ (by omega)), (aux_le_lem_9298 t _).trans (aux_sym_5684 t (by omega)), aux_sym_1112.trans l1, le_trans (by linarith) (x1 _ (by omega)),
    aux_sym_1323.trans l1⟩, fun y hy aux_sym_5944 => ?_⟩
  obtain ⟨P, hP⟩ := (aux_sym_4711 D B n1 s1 aux_sym_5336 3 Z y aux_sym_5944).1
  replace hP : ∀ i, aux_sym_8639 D y (aux_sym_3459 (P.1ᵀ i)) ≤ x ^ e := fun i => (hP i).trans (hx ▸ aux_sym_5684 (hx ▸ t) e2)
  obtain ⟨Z', aux_sym_7014, aux_sym_619⟩ := aux_sym_5619 h
  have aux_sym_5471 : 2 ≤ x ^ e := t.trans (x1 _ (by omega))
  obtain ⟨δ, d1, d2⟩ := aux_sym_5344 _ (aux_sym_178 h hy) _ (x ^ (8 * e)) (one_le_pow₀ (by linarith)) (by
      rintro A (⟨_, ⟨i, rfl⟩, rfl⟩ | a)
      · obtain ⟨f1, f2⟩ := z.aux_sym_35 h hy (P.1ᵀ i)
        refine ⟨(z.aux_sym_225 h hy f1).1, (z.aux_sym_225 h hy f1).2.trans ?_⟩
        have := aux_le_lem_5219 hy.1 (aux_sym_3459 (P.1ᵀ i))
        have := aux_le_lem_5219 hy.1 (aux_sym_3459 (V *ᵥ P.1ᵀ i))
        calc _ ≤ x ^ e * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * x ^ e))) := by
              gcongr
              refine f2.trans ?_
              gcongr
              exacts [by nlinarith, hP i]
          _ = _ := by ring
      · exact ⟨(aux_sym_7014 A a).2.1, (aux_eq_lem_7106 (aux_sym_178 h hy) (aux_sym_7014 A a).2.1 ((aux_sym_619 y hy).1 A a)).trans_le (le_trans (by exact_mod_cast (aux_sym_7014 A a).2.2.1)
          (le_trans (b := x) (a := (B : ℝ)) (by linarith) (x1 _ (by omega))))⟩)
    ((aux_sym_619 y hy).2 m V R z (Set.range fun i => V *ᵥ P.1ᵀ i) (by
      obtain ⟨c, hc⟩ := sum_eq_lem_505 P y
      refine (Submodule.smul_mem_iff _ (mul_ne_zero (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') two_ne_zero)).1 ?_
      rw [show ((m : ℝ) * 2) • y = matrixDef_73 V *ᵥ y by rw [z.hV, smul_mulVec, add_mulVec, one_mulVec, hy.2, mul_smul, two_smul], hc,
        mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, aux_eq_lem_7753 _ _⟩)))
  refine ⟨P, δ, fun i => (hP i).trans l1, fun i j => (d1 i j).trans ((aux_decl_80 _ _ t).trans (aux_sym_5684 t (by omega))), fun A s i j => ?_⟩
  have := d2 A s i j
  rw [← pow_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (aux_decl_80 _ _ t) (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans this) (by positivity)))

end aux_sym_6671.aux_sym_10278.R
