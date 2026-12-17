import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxStruct27
open Matrix Polynomial
open Fintype (card)

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def box (X : ℕ) : Finset (Matrix κ ι ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(X : ℤ)) X

theorem aux_lem_582 {X : ℕ} {a : Matrix κ ι ℤ} : a ∈ box X ↔ ∀ i j, |a i j| ≤ X := by
  have h : ∀ b : κ → ι → ℤ, b ∈ (Fintype.piFinset fun _ : κ => Fintype.piFinset fun _ : ι =>
      Finset.Icc (-(X : ℤ)) X) ↔ ∀ i j, |b i j| ≤ X := by
    intro b
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  exact h a

theorem card_lem (X : ℕ) : (box X : Finset (Matrix κ ι ℤ)).card = (2 * X + 1) ^ (card ι * card κ) := by
  have e : (box X : Finset (Matrix κ ι ℤ)).card =
      (Fintype.piFinset fun _ : κ => Fintype.piFinset fun _ : ι => Finset.Icc (-(X : ℤ)) X).card := rfl
  rw [e, Fintype.card_piFinset]
  simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
  rw [← pow_mul]
  congr 1
  omega

omit [DecidableEq ι] [DecidableEq κ] in
theorem rep (F : Finset (Matrix κ ι ℤ)) {v : Matrix κ ι ℤ}
    (aux_sym_6589 : v ∈ AddSubgroup.closure (F : Set (Matrix κ ι ℤ))) : ∃ c : Matrix κ ι ℤ → ℤ, v = ∑ s ∈ F, c s • s := by
  induction aux_sym_6589 using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨fun s => if s = x then 1 else 0, by simp [ite_smul, Finset.mem_coe.1 hx]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩
  | neg x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨-c, by simp [neg_smul, Finset.sum_neg_distrib]⟩

omit [DecidableEq κ] in
theorem det_card_ne_zero_of_matrix_lem (f : Matrix ι κ ℤ) (F : Finset (Matrix κ ι ℤ)) (t : Matrix κ ι ℤ → ℤ) (s₀ : Matrix κ ι ℤ)
    (ht : (f * ∑ s ∈ F, t s • s).det ≠ 0) :
    ∃ x : ℤ, 0 ≤ x ∧ x ≤ card ι ∧ (f * ∑ s ∈ F, Function.update t s₀ x s • s).det ≠ 0 := by
  obtain ⟨A, B, hg⟩ : ∃ A B : Matrix κ ι ℤ, ∀ x : ℤ, ∑ s ∈ F, Function.update t s₀ x s • s = x • A + B := by
    refine ⟨∑ s ∈ F, (if s = s₀ then (1 : ℤ) else 0) • s, ∑ s ∈ F, (if s = s₀ then (0 : ℤ) else t s) • s, fun x => ?_⟩
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s = s₀ <;> simp [h]
  have aux_sym_398 : ∀ x : ℤ, (det ((X : ℤ[X]) • (f * A).map C + (f * B).map C)).eval x =
      (f * ∑ s ∈ F, Function.update t s₀ x s • s).det := by
    intro x
    rw [hg, Matrix.mul_add, Matrix.mul_smul, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have hP : det ((X : ℤ[X]) • (f * A).map C + (f * B).map C) ≠ 0 := by
    intro h0
    apply ht
    have := aux_sym_398 (t s₀)
    rw [h0, Polynomial.eval_zero, Function.update_eq_self] at this
    exact this.symm
  by_contra hno
  apply hP
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (card ι + 1) => ((i : ℕ) : ℤ))
    (fun i j hij => Fin.ext (by simpa using hij)) (fun i => ?_) ?_
  · rw [aux_sym_398]
    by_contra aux_sym_8036
    exact hno ⟨_, by positivity, by have := i.isLt; omega, aux_sym_8036⟩
  · exact (Polynomial.natDegree_det_X_add_C_le _ _).trans_lt (by simp)

omit [DecidableEq κ] in
theorem aux_sym_7090 (f : Matrix ι κ ℤ) (F : Finset (Matrix κ ι ℤ)) (c : Matrix κ ι ℤ → ℤ)
    (hc : (f * ∑ s ∈ F, c s • s).det ≠ 0) (G : Finset (Matrix κ ι ℤ)) :
    ∃ t : Matrix κ ι ℤ → ℤ, (f * ∑ s ∈ F, t s • s).det ≠ 0 ∧ ∀ s ∈ G, 0 ≤ t s ∧ t s ≤ card ι := by
  refine Finset.induction_on G ⟨c, hc, by simp⟩ ?_
  intro s G _ ih
  obtain ⟨t, ht, h_step_25335⟩ := ih
  obtain ⟨x, hx0, hx1, hx⟩ := det_card_ne_zero_of_matrix_lem f F t s ht
  refine ⟨Function.update t s x, hx, fun s' hs' => ?_⟩
  by_cases e : s' = s
  · subst e
    simp [hx0, hx1]
  · rw [Function.update_of_ne e]
    exact h_step_25335 s' ((Finset.mem_insert.1 hs').resolve_left e)

theorem aux_lem_194 {Y : ℤ} (hY : 2 ≤ Y) (k : ℕ) : (k : ℤ) ≤ Y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℤ) ≤ Y ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

theorem aux_le_lem_7415 {Y : ℤ} (hY : 2 ≤ Y) {k R : ℕ} (h : k ≤ R) : (k : ℤ) ≤ Y ^ R :=
  (aux_lem_194 hY k).trans (pow_le_pow_right₀ (by linarith) h)

theorem aux_le_lem_10267 {α β γ : Type} [Fintype β] (A : Matrix α β ℤ) (B : Matrix β γ ℤ) {x y : ℤ}
    (hA : ∀ i j, |A i j| ≤ x) (hB : ∀ i j, |B i j| ≤ y) (i : α) (k : γ) :
    |(A * B) i k| ≤ card β * (x * y) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (x * y) fun j _ => ?_).trans
    (by simp))
  rw [abs_mul]
  exact mul_le_mul (hA i j) (hB j k) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))

theorem det_le_lem_13 (M : Matrix ι ι ℤ) {x : ℤ} (hx : ∀ i j, |M i j| ≤ x) :
    |M.det| ≤ (card ι).factorial * x ^ card ι := by
  have := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) (x := x) (fun i j => by simp only [AbsoluteValue.abs_apply]; exact hx i j)
  simpa [nsmul_eq_mul] using this

theorem matrix_card_le_lem_16 (M : Matrix ι ι ℤ) {x : ℤ} (h1 : 1 ≤ x) (hx : ∀ i j, |M i j| ≤ x) (i j : ι) :
    |M.adjugate i j| ≤ (card ι).factorial * x ^ card ι := by
  rw [Matrix.adjugate_apply]
  refine det_le_lem_13 _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · have : |(Pi.single i (1 : ℤ) : ι → ℤ) l| ≤ 1 := by
      rw [Pi.single_apply]
      split_ifs <;> simp
    exact this.trans h1
  · exact hx k l
end

theorem aux_decl_961 (R : ℕ) : R + (R * R + (R + ((2 * R * R + R + 1) + (2 * R * R + R + 1))) * R) + (2 * R * R + R + 1)
    ≤ 6 * (R + 1) ^ 3 := by
  nlinarith [Nat.zero_le (R * R * R), Nat.zero_le (R * R), Nat.zero_le R]

theorem aux_le_lem_3965 {R : ℕ} (hR : aux_sym_3620.aux_sym_6058 R) : 6 * (R + 1) ^ 3 ≤ aux_sym_3620.E 1 R :=
  aux_sym_3620.aux_sym_10407 hR ((aux_sym_3620.Le.mul (aux_sym_3620.Le.aux_sym_373 : aux_sym_3620.Le 3 R 6)
    (aux_sym_3620.Le.pow (aux_sym_3620.Le.add (aux_sym_3620.Le.aux_decl_256 le_rfl : aux_sym_3620.Le 0 R R) (aux_sym_3620.Le.aux_sym_373 : aux_sym_3620.Le 0 R 1))
      (aux_sym_3620.Le.aux_sym_373 : aux_sym_3620.Le 1 R 3))).mono)

theorem aux_decl_21 : aux_sym_9716.aux_sym_8992 := by
  classical
  intro ι κ _ _ _ _ R X U hR hcard hS hex
  obtain ⟨a0, h_step_20264, δ0, h_step_4274⟩ := hex
  have h_step_35322 : 0 < δ0 ∧ ∃ a' : Matrix ι κ ℤ, a' * a0 = δ0 • 1 := h_step_4274
  obtain ⟨aux_sym_6035, f, hf⟩ := h_step_35322
  have hn : card ι ≤ R := by omega
  have hm : card κ ≤ R := by omega
  have h_step_54353 : (0 : ℤ) ≤ X := Nat.cast_nonneg X
  have h_step_40752 : (1 : ℤ) ≤ X + 2 := by linarith
  have h_step_33477 : (2 : ℤ) ≤ X + 2 := by linarith
  obtain ⟨T, hTU, h_step_1003, aux_sym_446, h_step_13241⟩ : ∃ T : Finset (Matrix κ ι ℤ), (∀ s ∈ T, s ∈ U) ∧ (∀ s ∈ T, ∀ i j, |s i j| ≤ X) ∧
      a0 ∈ AddSubgroup.closure (T : Set (Matrix κ ι ℤ)) ∧ T.card ≤ (2 * X + 1) ^ (card ι * card κ) := by
    refine ⟨(box X).filter (· ∈ U), fun s hs => (Finset.mem_filter.1 hs).2,
      fun s hs => aux_lem_582.1 (Finset.mem_filter.1 hs).1, ?_, (Finset.card_filter_le _ _).trans (card_lem X).le⟩
    have hS' : a0 ∈ AddSubgroup.closure {a ∈ (U : Set (Matrix κ ι ℤ)) | ∀ i j, |a i j| ≤ X} := hS h_step_20264
    refine AddSubgroup.closure_mono (fun s hs => ?_) hS'
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨aux_lem_582.2 hs.2, hs.1⟩)
  obtain ⟨c, hc⟩ := rep T aux_sym_446
  have hc0 : (f * ∑ s ∈ T, c s • s).det ≠ 0 := by
    rw [← hc, hf, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (by exact_mod_cast aux_sym_6035.ne')
  obtain ⟨a, haU, aux_sym_8343, h_step_51493⟩ : ∃ a ∈ U, (f * a).det ≠ 0 ∧ ∀ i j, |a i j| ≤ (T.card : ℤ) * (card ι * X) := by
    obtain ⟨t, ht, htT⟩ := aux_sym_7090 f T c hc0 T
    refine ⟨∑ s ∈ T, t s • s, U.sum_mem fun s hs => U.zsmul_mem (hTU s hs) _, ht, fun i j => ?_⟩
    rw [Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((card ι : ℤ) * X)
      fun s hs => ?_).trans (by simp))
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    have h1 := htT s hs
    exact mul_le_mul (by rw [abs_of_nonneg h1.1]; exact h1.2) (h_step_1003 s hs i j) (abs_nonneg _) (by positivity)
  have hinj : ∀ v : ι → ℤ, a *ᵥ v = 0 → v = 0 := by
    intro v aux_sym_6589
    by_contra aux_sym_8036
    exact aux_sym_8343 (exists_mulVec_eq_zero_iff.1 ⟨v, aux_sym_8036, by rw [← mulVec_mulVec, aux_sym_6589, mulVec_zero]⟩)
  have hD : (aᵀ * a).det ≠ 0 := by
    intro h0
    obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := exists_mulVec_eq_zero_iff.2 h0
    apply aux_sym_10642
    apply hinj
    have e : v ⬝ᵥ ((aᵀ * a) *ᵥ v) = 0 := by rw [aux_sym_6589, dotProduct_zero]
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at e
    exact dotProduct_self_eq_zero.1 e
  obtain ⟨σ, hσ, h_step_22761⟩ : ∃ σ : ℤ, |σ| = 1 ∧ σ * (aᵀ * a).det = ((aᵀ * a).det.natAbs : ℤ) := by
    rcases lt_or_gt_of_ne hD with h | h
    · exact ⟨-1, by simp, by rw [Int.natCast_natAbs, abs_of_neg h]; ring⟩
    · exact ⟨1, by simp, by rw [Int.natCast_natAbs, abs_of_pos h]; ring⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 2 * R * R + R + 1 := ⟨_, rfl⟩
  have h_step_55190 : (card ι : ℤ) ≤ (X + 2 : ℤ) ^ R := aux_le_lem_7415 h_step_33477 hn
  have h_step_50965 : (card κ : ℤ) ≤ (X + 2 : ℤ) ^ R := aux_le_lem_7415 h_step_33477 hm
  have hXY : (X : ℤ) ≤ (X + 2 : ℤ) ^ 1 := by rw [pow_one]; linarith
  have hT' : (T.card : ℤ) ≤ (X + 2 : ℤ) ^ (2 * R * R) := by
    have h1 : (T.card : ℤ) ≤ ((2 * X + 1 : ℕ) : ℤ) ^ (card ι * card κ) := by exact_mod_cast h_step_13241
    refine h1.trans ?_
    calc ((2 * X + 1 : ℕ) : ℤ) ^ (card ι * card κ) ≤ ((X + 2 : ℤ) ^ 2) ^ (card ι * card κ) := by
          gcongr
          push_cast
          nlinarith
      _ = (X + 2 : ℤ) ^ (2 * (card ι * card κ)) := by rw [← pow_mul]
      _ ≤ (X + 2 : ℤ) ^ (2 * R * R) := pow_le_pow_right₀ h_step_40752
          (by rw [mul_assoc 2 R R]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn hm))
  have hA : ∀ i j, |a i j| ≤ (X + 2 : ℤ) ^ b := fun i j => by
    refine (h_step_51493 i j).trans ?_
    calc (T.card : ℤ) * (card ι * X) ≤ (X + 2 : ℤ) ^ (2 * R * R) * ((X + 2 : ℤ) ^ R * (X + 2 : ℤ) ^ 1) := by
          gcongr
      _ = (X + 2 : ℤ) ^ b := by rw [hb]; ring
  have hG : ∀ i j, |(aᵀ * a) i j| ≤ (X + 2 : ℤ) ^ (R + (b + b)) := fun i j => by
    refine (aux_le_lem_10267 aᵀ a (fun i j => hA j i) hA i j).trans ?_
    calc (card κ : ℤ) * ((X + 2 : ℤ) ^ b * (X + 2 : ℤ) ^ b)
        ≤ (X + 2 : ℤ) ^ R * ((X + 2 : ℤ) ^ b * (X + 2 : ℤ) ^ b) := by gcongr
      _ = (X + 2 : ℤ) ^ (R + (b + b)) := by ring
  have hfac : ((card ι).factorial : ℤ) ≤ (X + 2 : ℤ) ^ (R * R) := by
    calc ((card ι).factorial : ℤ) ≤ (card ι : ℤ) ^ card ι := by exact_mod_cast (card ι).factorial_le_pow
      _ ≤ ((X + 2 : ℤ) ^ R) ^ card ι := by gcongr
      _ ≤ ((X + 2 : ℤ) ^ R) ^ R := pow_le_pow_right₀ (one_le_pow₀ h_step_40752) hn
      _ = (X + 2 : ℤ) ^ (R * R) := by rw [← pow_mul]
  have h_step_34892 : ((card ι).factorial : ℤ) * ((X + 2 : ℤ) ^ (R + (b + b))) ^ card ι
      ≤ (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) := by
    calc ((card ι).factorial : ℤ) * ((X + 2 : ℤ) ^ (R + (b + b))) ^ card ι
        ≤ (X + 2 : ℤ) ^ (R * R) * ((X + 2 : ℤ) ^ (R + (b + b))) ^ R :=
          mul_le_mul hfac (pow_le_pow_right₀ (one_le_pow₀ h_step_40752) hn) (by positivity) (by positivity)
      _ = (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) := by ring
  have h_step_46571 : |(aᵀ * a).det| ≤ (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) := (det_le_lem_13 _ hG).trans h_step_34892
  have hadj : ∀ i j, |(aᵀ * a).adjugate i j| ≤ (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) :=
    fun i j => (matrix_card_le_lem_16 _ (one_le_pow₀ h_step_40752) hG i j).trans h_step_34892
  have hE : R + (R * R + (R + (b + b)) * R) + b ≤ aux_sym_3620.E 1 R := by
    rw [hb]
    exact (aux_decl_961 R).trans (aux_le_lem_3965 hR)
  have h_step_38512 : ∀ k, k ≤ R + (R * R + (R + (b + b)) * R) + b → (X + 2 : ℤ) ^ k ≤ ((aux_sym_9569 1 R X : ℕ) : ℤ) :=
    fun k hk => by
      rw [aux_sym_9569]
      push_cast
      exact pow_le_pow_right₀ h_step_40752 (hk.trans hE)
  refine ⟨a, haU, (aᵀ * a).det.natAbs, ?_, σ • ((aᵀ * a).adjugate * aᵀ), Int.natAbs_pos.2 hD, ?_,
    fun i j => ⟨?_, ?_⟩⟩
  · apply (Nat.cast_le (α := ℤ)).1
    rw [Int.natCast_natAbs]
    exact h_step_46571.trans (h_step_38512 _ (by omega))
  · rw [Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul, smul_smul, h_step_22761, Nat.cast_smul_eq_nsmul]
  · exact (hA i j).trans (h_step_38512 _ (by omega))
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, hσ, one_mul]
    refine (aux_le_lem_10267 _ aᵀ hadj (fun i j => hA j i) j i).trans ?_
    calc (card ι : ℤ) * ((X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) * (X + 2 : ℤ) ^ b)
        ≤ (X + 2 : ℤ) ^ R * ((X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) * (X + 2 : ℤ) ^ b) := by gcongr
      _ = (X + 2 : ℤ) ^ (R + (R * R + (R + (b + b)) * R) + b) := by ring
      _ ≤ _ := h_step_38512 _ le_rfl

end aux_sym_9716.P.AuxStruct27

theorem aux_sym_9716.P.gen : aux_sym_9716.aux_sym_8992 := aux_sym_9716.P.AuxStruct27.aux_decl_21
