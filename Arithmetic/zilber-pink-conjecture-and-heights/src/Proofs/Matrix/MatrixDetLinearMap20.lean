import Proofs.Matrix.MatrixComplexNorm33
import Proofs.Matrix.MatrixDetLinIndep4

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.B
open Matrix Complex aux_sym_9078

variable {g r : ℕ}

def aux_sym_10153 (y : aux_sym_6975 (g + r) → ℚ) (n : Fin g → ℤ) : Fin (g + r) → ℝ :=
  fun j => Fin.addCases (fun i => (n i : ℝ)) (fun _ => 0) j - y (.inr j)
def aux_decl_24 {κ : Type} (u : κ → ℝ) : κ → ℂ := fun j => (u j : ℂ)
def aux_sym_9275 {κ : Type} (u : κ → ℚ) : κ → ℝ := fun j => (u j : ℝ)
def complexDef_418 (T : aux_sym_3628 (g + r)) (y : aux_sym_6975 (g + r) → ℚ) (n : Fin g → ℤ) : ℂ :=
  ex (aux_decl_24 (aux_sym_10153 y n) ⬝ᵥ T *ᵥ aux_decl_24 (aux_sym_10153 y n) / 2 + ((aux_sym_10153 y n ⬝ᵥ aux_sym_9275 (y ∘ .inl) + aux_sym_9275 (y ∘ .inr) ⬝ᵥ aux_sym_9275 (y ∘ .inl) / 2 : ℝ) : ℂ))
def aux_sym_4166 (y : aux_sym_6975 (g + r) → ℚ) : aux_sym_6975 g → ℚ := fun i => y (aux_sym_7858 g r (.inl i))
def aux_sym_1749 (y : aux_sym_6975 (g + r) → ℚ) : Fin r → ℚ := fun j => y (.inl (Fin.natAdd g j))
def aux_decl_370 (y : aux_sym_6975 (g + r) → ℚ) : Fin r → ℚ := fun j => -y (.inr (Fin.natAdd g j))

theorem aux_eq_lem_6689 {κ : Type} [Fintype κ] (u v : κ → ℝ) : ((u ⬝ᵥ v : ℝ) : ℂ) = aux_decl_24 u ⬝ᵥ aux_decl_24 v := by simp [dotProduct, aux_decl_24]

theorem eq_of_matrix_lem_905 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℝ) (v : κ → ℝ) : aux_decl_24 (A *ᵥ v) = aux_sym_267 A *ᵥ aux_decl_24 v := by
  ext i; simp [mulVec, dotProduct, aux_decl_24, aux_sym_267]

theorem eq_of_matrix_lem_677 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℚ) (v : κ → ℚ) : aux_sym_9275 (A *ᵥ v) = aux_sym_4062 A *ᵥ aux_sym_9275 v := by
  ext i; simp [mulVec, dotProduct, aux_sym_9275, aux_sym_4062]

theorem sum_eq_lem_161 (T : aux_sym_3628 (g + r)) (y : aux_sym_6975 (g + r) → ℚ) : aux_sym_376 T y = ∑' n, complexDef_418 T y n := by
  refine tsum_congr fun n => ?_
  have hu : (fun j => Fin.addCases (motive := fun _ => ℂ) (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      aux_decl_24 (aux_sym_10153 y n) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [aux_decl_24, aux_sym_10153, sub_eq_add_neg]
  have ha : (fun j => -(y (.inr j) : ℂ)) = -aux_decl_24 (aux_sym_9275 (y ∘ .inr)) := by funext j; simp [aux_decl_24, aux_sym_9275]
  have hb : (fun j => (y (.inl j) : ℂ)) = aux_decl_24 (aux_sym_9275 (y ∘ .inl)) := by funext j; simp [aux_decl_24, aux_sym_9275]
  simp only []
  rw [hu, ha, hb, complexDef_418, ofReal_add, ofReal_div, aux_eq_lem_6689, aux_eq_lem_6689, neg_dotProduct]
  congr 1
  push_cast; ring

theorem aux_eq_lem_2908 {R : Type} [CommRing R] (u v : Fin (g + r) → R) :
    u ⬝ᵥ v = (u ∘ Fin.castAdd r) ⬝ᵥ (v ∘ Fin.castAdd r) + (u ∘ Fin.natAdd g) ⬝ᵥ (v ∘ Fin.natAdd g) :=
  Fin.sum_univ_add _

theorem aux_eq_lem_8424 {T : aux_sym_3628 (g + r)} (hT : T.IsSymm) (y : aux_sym_6975 (g + r) → ℚ) (n : Fin g → ℤ) :
    complexDef_418 T y n = complexDef_484 (aux_sym_358 T) (aux_sym_9275 (aux_sym_4166 y)) (aux_sym_5578 T *ᵥ aux_decl_24 (aux_sym_9275 (aux_decl_370 y))) n *
      ex (aux_decl_24 (aux_sym_9275 (aux_decl_370 y)) ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ aux_decl_24 (aux_sym_9275 (aux_decl_370 y)) + aux_decl_24 (aux_sym_9275 (aux_sym_1749 y))) / 2) := by
  have e1 : aux_decl_24 (aux_sym_10153 y n) ∘ Fin.castAdd r = aux_decl_329 n - aux_decl_363 (aux_sym_9275 (aux_sym_4166 y)) := by
    funext i; simp only [aux_decl_24, aux_sym_10153, Function.comp, Fin.addCases_left, ofReal_sub, ofReal_intCast]; rfl
  have e2 : aux_decl_24 (aux_sym_10153 y n) ∘ Fin.natAdd g = aux_decl_24 (aux_sym_9275 (aux_decl_370 y)) := by funext i; simp [aux_decl_24, aux_sym_10153, aux_sym_9275, aux_decl_370]
  have aux_sym_7858 : aux_decl_24 (aux_sym_9275 (y ∘ .inr)) ∘ Fin.natAdd g = -aux_decl_24 (aux_sym_9275 (aux_decl_370 y)) := by funext i; simp [aux_decl_24, aux_sym_9275, aux_decl_370]
  have aux_sym_755 : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.castAdd r =
      aux_sym_358 T *ᵥ (u ∘ Fin.castAdd r) + aux_sym_5578 T *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => aux_eq_lem_2908 _ _
  have aux_sym_6595 : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.natAdd g = (aux_sym_5578 T)ᵀ *ᵥ (u ∘ Fin.castAdd r) +
      T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => by
    refine (aux_eq_lem_2908 _ _).trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_))
    exact congrArg (· * _) (hT.apply _ _)
  rw [complexDef_418, complexDef_484, ← aux_lem_32162, ofReal_add, ofReal_div, aux_eq_lem_6689, aux_eq_lem_6689, aux_eq_lem_2908, aux_eq_lem_2908 (aux_decl_24 (aux_sym_10153 y n)),
    aux_eq_lem_2908 (aux_decl_24 (aux_sym_9275 (y ∘ .inr))), aux_sym_755, aux_sym_6595, e1, e2, aux_sym_7858,
    show aux_decl_24 (aux_sym_9275 (y ∘ .inl)) ∘ Fin.castAdd r = aux_sym_173 (aux_sym_9275 (aux_sym_4166 y)) from rfl,
    show aux_decl_24 (aux_sym_9275 (y ∘ .inr)) ∘ Fin.castAdd r = aux_decl_363 (aux_sym_9275 (aux_sym_4166 y)) from rfl,
    show aux_decl_24 (aux_sym_9275 (y ∘ .inl)) ∘ Fin.natAdd g = aux_decl_24 (aux_sym_9275 (aux_sym_1749 y)) from rfl]
  generalize aux_decl_329 n - aux_decl_363 (aux_sym_9275 (aux_sym_4166 y)) = u
  generalize aux_decl_24 (aux_sym_9275 (aux_decl_370 y)) = m
  congr 1
  have h : m ⬝ᵥ (aux_sym_5578 T)ᵀ *ᵥ u = u ⬝ᵥ aux_sym_5578 T *ᵥ m := by rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  simp only [dotProduct_add, neg_dotProduct, h]
  push_cast; ring

theorem norm_lem_15 {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (y : aux_sym_6975 (g + r) → ℚ) :
    Summable fun n => ‖complexDef_418 T y n‖ := by
  have e : ∀ (x : aux_sym_6975 g → ℝ) z n, complexDef_484 (aux_sym_358 T) x z n =
      AuxNs6879.term (aux_sym_358 T) (Sum.elim (aux_sym_173 x + z) (aux_decl_363 x)) n * ex (-(aux_decl_363 x ⬝ᵥ z) / 2) := fun x z n => by
    show _ = ex ((aux_decl_329 n - aux_decl_363 x) ⬝ᵥ aux_sym_358 T *ᵥ (aux_decl_329 n - aux_decl_363 x) / 2 + (aux_decl_329 n - aux_decl_363 x) ⬝ᵥ (aux_sym_173 x + z) +
      aux_decl_363 x ⬝ᵥ (aux_sym_173 x + z) / 2) * _
    rw [complexDef_484, ← aux_lem_32162, dotProduct_add (aux_decl_363 x)]
    congr 1; ring
  simp only [aux_eq_lem_8424 hT.1, e, norm_mul]
  exact ((AuxNs6879.norm_of_complex_lem_19 hT.2 _).mul_right _).mul_right _

theorem aux_eq_lem_14927 {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (m : Fin r → ℝ) : aux_sym_4636 (aux_sym_358 T) (aux_sym_4028 T *ᵥ m) = aux_sym_5578 T *ᵥ aux_decl_24 m := by
  have hu : IsUnit ((aux_sym_358 T).map im).det := hT.2.2.det_pos.ne'.isUnit
  refine funext fun j => Complex.ext ((congrFun (aux_eq_lem_8398 _ _) j).trans ?_) ((congrFun (aux_eq_lem_2258 _ _) j).trans ?_)
  · show ((((aux_sym_5578 T).map re - (aux_sym_358 T).map re * (((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im)) *ᵥ m) -
      (aux_sym_358 T).map re *ᵥ ((-(((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im)) *ᵥ m)) j = _
    rw [mulVec_mulVec, ← sub_mulVec, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
    simp [mulVec, dotProduct, re_sum, aux_decl_24]
  · show (-((aux_sym_358 T).map im *ᵥ ((-(((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im)) *ᵥ m))) j = _
    rw [mulVec_mulVec, Matrix.mul_neg, neg_mulVec, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
    simp [mulVec, dotProduct, im_sum, aux_decl_24]

theorem aux_eq_lem_15451 {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (y : aux_sym_6975 (g + r) → ℚ) :
    aux_sym_376 T y = aux_sym_117 (aux_sym_358 T) (aux_sym_9275 (aux_sym_4166 y)) (aux_sym_4028 T *ᵥ aux_sym_9275 (aux_decl_370 y)) *
      ex (aux_decl_24 (aux_sym_9275 (aux_decl_370 y)) ⬝ᵥ (aux_sym_9323 T *ᵥ aux_decl_24 (aux_sym_9275 (aux_decl_370 y)) + aux_decl_24 (aux_sym_9275 (aux_sym_1749 y))) / 2) := by
  rw [sum_eq_lem_161, tsum_congr (aux_eq_lem_8424 hT.1 y), tsum_mul_right, aux_eq_lem_67 (τ := aux_sym_358 T) hT.2.1, aux_eq_lem_14927 hT, mul_comm (ex _), mul_assoc,
    ← aux_lem_32162, show aux_decl_363 (aux_sym_4028 T *ᵥ aux_sym_9275 (aux_decl_370 y)) = aux_decl_24 ((aux_sym_4028 T).toRows₂ *ᵥ aux_sym_9275 (aux_decl_370 y)) from rfl, eq_of_matrix_lem_905, aux_sym_9323]
  generalize aux_decl_24 (aux_sym_9275 (aux_decl_370 y)) = m
  generalize aux_sym_267 (aux_sym_4028 T).toRows₂ = V
  have h1 : m ⬝ᵥ (Vᵀ * aux_sym_5578 T) *ᵥ m = V *ᵥ m ⬝ᵥ aux_sym_5578 T *ᵥ m := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : m ⬝ᵥ ((aux_sym_5578 T)ᵀ * V) *ᵥ m = V *ᵥ m ⬝ᵥ aux_sym_5578 T *ᵥ m := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  refine congrArg (aux_sym_3879 _ _ _ * ex ·) ?_
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, h1, h2, smul_eq_mul]
  ring

theorem matrix_complex_lem_7 (hA : aux_sym_5475.complexAnalyticDerivDef_4) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (y : aux_sym_6975 (g + r) → ℚ) :
    AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => aux_sym_376 (Matrix.of T') y) T := by
  obtain ⟨lam, hl, hY⟩ := AuxNs6879.sum_le_of_matrix_lem_34 hT.2.2
  let ℓ : (Fin g → ℤ) → (Fin (g + r) → Fin (g + r) → ℂ) →L[ℂ] ℂ := fun n => LinearMap.toContinuousLinearMap
    { toFun := fun T' => Real.pi * I * (aux_decl_24 (aux_sym_10153 y n) ⬝ᵥ Matrix.of T' *ᵥ aux_decl_24 (aux_sym_10153 y n))
      map_add' := fun A B => by rw [← Matrix.of_add_of, add_mulVec, dotProduct_add, mul_add]
      map_smul' := fun s A => by rw [← Matrix.smul_of, smul_mulVec, dotProduct_smul]; simp; ring }
  have hℓ : ∀ n T', ℓ n T' = Real.pi * I * (aux_decl_24 (aux_sym_10153 y n) ⬝ᵥ Matrix.of T' *ᵥ aux_decl_24 (aux_sym_10153 y n)) := fun _ _ => rfl
  let c : (Fin g → ℤ) → ℂ := fun n => ex ((aux_sym_10153 y n ⬝ᵥ aux_sym_9275 (y ∘ .inl) + aux_sym_9275 (y ∘ .inr) ⬝ᵥ aux_sym_9275 (y ∘ .inl) / 2 : ℝ) : ℂ)
  have e : ∀ T' n, complexDef_418 (Matrix.of T') y n = c n * exp (ℓ n T') := fun T' n => by
    rw [complexDef_418, aux_lem_32162, mul_comm, hℓ]
    congr 1
    rw [ex]; congr 1; ring
  have hn : ∀ n, ‖ℓ n‖ ≤ Real.pi * ((g + r + 1 : ℕ) * (aux_sym_10153 y n ⬝ᵥ aux_sym_10153 y n)) := fun n => by
    have h0 : 0 ≤ aux_sym_10153 y n ⬝ᵥ aux_sym_10153 y n := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
    rw [hℓ, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have h1 : ‖aux_decl_24 (aux_sym_10153 y n) ⬝ᵥ Matrix.of A *ᵥ aux_decl_24 (aux_sym_10153 y n)‖ ≤ (∑ a, |aux_sym_10153 y n a|) ^ 2 * ‖A‖ := by
      rw [sq, mul_assoc, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, aux_decl_24, Complex.norm_real, Real.norm_eq_abs, Finset.sum_mul, mulVec, dotProduct]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (abs_nonneg _)
      rw [norm_mul, aux_decl_24, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (A a) b).trans (norm_le_pi_norm A a)) (abs_nonneg _)
    refine h1.trans (mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq.trans ?_) (norm_nonneg _))
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (by exact_mod_cast Nat.le_succ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => sq _))
      (by positivity) (by positivity)
  have hT₁ : T - (I * (lam / 2 : ℝ)) • (1 : aux_sym_3628 (g + r)) ∈ aux_sym_10858 g r := by
    have hs : (T - (I * (lam / 2 : ℝ)) • (1 : aux_sym_3628 (g + r))).IsSymm := hT.1.sub (isSymm_one.smul _)
    have e1 : ((T - (I * (lam / 2 : ℝ)) • (1 : aux_sym_3628 (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r)).map im =
        (T.submatrix (Fin.castAdd r) (Fin.castAdd r)).map im - (lam / 2) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    refine ⟨hs, hs.submatrix _, ?_⟩
    rw [e1]
    refine PosDef.of_dotProduct_mulVec_pos (hT.2.2.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all _)))
      fun x hx => ?_
    have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      fun h => hx (dotProduct_self_eq_zero.1 h.symm)
    have h2 := hY x
    rw [show ∑ i, x i ^ 2 = x ⬝ᵥ x from Finset.sum_congr rfl fun _ _ => sq _] at h2
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith
  simp only [sum_eq_lem_161, e]
  refine (hA _ _ c ℓ T (lam / 2 / (g + r + 1 : ℕ)) (by positivity)
    (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (norm_lem_15 hT₁ y))).1
  rw [show complexDef_418 (T - (I * (lam / 2 : ℝ)) • (1 : aux_sym_3628 (g + r))) y n = _ from e _ n, norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have e2 : ℓ n (T - (I * (lam / 2 : ℝ)) • (1 : aux_sym_3628 (g + r))) =
      ℓ n T + ((Real.pi * (lam / 2 * (aux_sym_10153 y n ⬝ᵥ aux_sym_10153 y n)) : ℝ) : ℂ) := by
    show Real.pi * I * (aux_decl_24 (aux_sym_10153 y n) ⬝ᵥ (T - (I * (lam / 2 : ℝ)) • (1 : aux_sym_3628 (g + r))) *ᵥ aux_decl_24 (aux_sym_10153 y n)) =
      Real.pi * I * (aux_decl_24 (aux_sym_10153 y n) ⬝ᵥ T *ᵥ aux_decl_24 (aux_sym_10153 y n)) + _
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, ← aux_eq_lem_6689, smul_eq_mul]
    generalize aux_sym_10153 y n ⬝ᵥ aux_sym_10153 y n = w
    push_cast
    linear_combination (-(Real.pi : ℂ) * (lam / 2) * w) * I_mul_I
  refine le_trans ?_ (congrArg re e2).ge
  rw [add_re, ofReal_re]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hn n) (by positivity)).trans (le_of_eq ?_))
  field_simp

end aux_sym_2832.B
