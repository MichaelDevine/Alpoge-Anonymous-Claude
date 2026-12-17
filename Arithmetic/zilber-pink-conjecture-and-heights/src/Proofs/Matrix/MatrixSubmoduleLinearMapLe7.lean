import Proofs.Matrix.MatrixTraceSubmoduleLe10
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.General.AuxLeLemmas210
import Proofs.MvPolynomial.MvpolyMatrixDet206
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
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
theorem submodule_le_lem (aux_sym_3555 : aux_sym_4729.aux_sym_10314.auxDef_12687) (g : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 g) (aux_sym_4729.aux_sym_10314.aux_sym_326 3) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (C : ℕ) => 0 < C ∧ ∀ σ ∈ aux_sym_5808 g, ∀ (𝒜 : Set (AuxNs196 g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, aux_sym_2941 (matrixDef_73 A) ∧ aux_sym_225 (aux_sym_822 σ) (matrixDef_73 A) ≤ ν) → aux_sym_822 σ ∈ Submodule.span ℝ (matrixDef_73 '' 𝒜) → ∃ δ : aux_sym_9078.aux_sym_5458 g,
      (∀ i j, |aux_sym_822 (aux_sym_9078.aux_sym_47 δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, aux_sym_2941 A → ∀ i j, (matrixDef_73 δ.1 * A * matrixDef_73 δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * aux_sym_225 (aux_sym_822 σ) A := by
  obtain ⟨c, hc, aux_sym_3555⟩ := aux_sym_3555 g
  obtain ⟨a, ha, H⟩ := aux_sym_4729.aux_sym_10314.AuxNs5923.aux_sym_9858 aux_sym_9078.aux_lem_11003 g hc
  obtain ⟨b, hb, H'⟩ := aux_sym_4729.aux_sym_10314.AuxNs5923.aux_decl_399 aux_sym_9078.aux_lem_15465 g ha
  have m0 := lt_min ha hb
  obtain ⟨R, hR⟩ := aux_sym_4729.aux_sym_10314.aux_le_lem_4274 (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
  obtain ⟨aux_sym_6736, aux_sym_7689, aux_sym_4211, aux_sym_9861⟩ : 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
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
variable (h : aux_sym_8690 D l r τ B q) {m : ℕ} {V : aux_sym_5046 D.n ℤ} {R : Fin D.n → AuxNs196 g ℤ}
include h
omit h
theorem aux_sym_3588 (aux_sym_3555 : aux_sym_4729.aux_sym_10314.auxDef_12687) (aux_sym_4711 : AuxNs2779) : detDef_19 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 9)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c q D _ l r τ B => ∃ m V R, aux_sym_9732 l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), AuxNs5263 D Z y → ∃ P δ, aux_sym_5356 D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, aux_sym_5344⟩ := submodule_le_lem aux_sym_3555 g
  obtain ⟨c, aux_sym_4711⟩ := aux_sym_4711 n
  obtain ⟨e, e1, e2, aux_sym_7858⟩ := aux_sym_4729.aux_sym_10314.aux_lem_7949 <| show ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e from ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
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
