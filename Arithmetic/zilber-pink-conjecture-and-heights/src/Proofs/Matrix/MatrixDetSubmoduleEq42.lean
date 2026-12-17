import Mathlib
import Proofs.Convex.ConvexIntegralMatrix
set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix

lemma aux_eq_lem_12310 {n : ℕ} (v : aux_sym_3583 n ℤ) (i : Fin n) : aux_sym_7755 v i = (v i : ℚ) := rfl
lemma aux_eq_lem_14804 {n : ℕ} (v : aux_sym_3583 n ℤ) (i : Fin n) : aux_sym_3459 v i = (v i : ℝ) := rfl

lemma aux_eq_lem_15384 {n : ℕ} (u w : aux_sym_3583 n ℤ) : aux_sym_7755 u ⬝ᵥ aux_sym_7755 w = ((u ⬝ᵥ w : ℤ) : ℚ) := by
  simp [dotProduct, aux_eq_lem_12310]

lemma eq_zero_of_submodule_lem_4 {n : ℕ} {κ : Type} (s : κ → aux_sym_3583 n ℤ) (w z : aux_sym_3583 n ℤ)
    (hw : aux_sym_7755 w ∈ Submodule.span ℚ (Set.range (fun k => aux_sym_7755 (s k))))
    (hz : ∀ k, z ⬝ᵥ s k = 0) : z ⬝ᵥ w = 0 := by
  have key : ∀ u ∈ Submodule.span ℚ (Set.range (fun k => aux_sym_7755 (s k))), aux_sym_7755 z ⬝ᵥ u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [aux_eq_lem_15384, hz k, Int.cast_zero]
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have := key _ hw
  rw [aux_eq_lem_15384] at this
  exact_mod_cast this

lemma eq_zero_of_lin_indep_sum_lem_5 {n : ℕ} {κ : Type} [Fintype κ] (s : κ → aux_sym_3583 n ℤ)
    (hli : LinearIndependent ℚ (fun k => aux_sym_7755 (s k))) (y : κ → ℤ)
    (hy : ∀ i, ∑ k, s k i * y k = 0) : y = 0 := by
  have h3 : ∑ k, (y k : ℚ) • aux_sym_7755 (s k) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_eq_lem_12310, Pi.zero_apply]
    have := hy i
    have e : (∑ k, (y k : ℚ) * (s k i : ℚ)) = ((∑ k, s k i * y k : ℤ) : ℚ) := by
      push_cast
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [e, this, Int.cast_zero]
  have h4 := Fintype.linearIndependent_iff.mp hli (fun k => (y k : ℚ)) h3
  ext k
  exact_mod_cast h4 k

lemma det_card_le_of_matrix_lem_10 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx : ∀ i j, |M i j| ≤ x) : |M.det| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) hx
  simpa [nsmul_eq_mul] using this

lemma matrix_card_le_lem_2 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx1 : 1 ≤ x) (hx : ∀ i j, |M i j| ≤ x) (i j : κ) :
    |M.adjugate i j| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  rw [Matrix.adjugate_apply]
  apply det_card_le_of_matrix_lem_10
  intro p q
  by_cases hp : p = j
  · subst hp
    rw [Matrix.updateRow_self]
    by_cases hq : q = i
    · subst hq; simp [hx1]
    · simp [Pi.single_apply, hq]; linarith
  · rw [Matrix.updateRow_ne hp]; exact hx p q

lemma card_le_of_matrix_lem_6 {ι κ μ : Type} [Fintype κ] (P : Matrix ι κ ℤ) (Q : Matrix κ μ ℤ) (x y : ℤ)
    (hP : ∀ i j, |P i j| ≤ x) (hQ : ∀ i j, |Q i j| ≤ y) (i : ι) (j : μ) :
    |(P * Q) i j| ≤ (Fintype.card κ : ℤ) * (x * y) := by
  rw [Matrix.mul_apply]
  calc |∑ k, P i k * Q k j| ≤ ∑ k, |P i k * Q k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, x * y := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (hP i k) (hQ k j) (abs_nonneg _) ((abs_nonneg _).trans (hP i k))
    _ = (Fintype.card κ : ℤ) * (x * y) := by simp

lemma aux_le_lem_8263 {k n : ℕ} {X : ℤ} (hk : k ≤ n) (h_step_42654 : (n : ℤ) ≤ X) (hX : 1 ≤ X) :
    ((k.factorial : ℕ) : ℤ) ≤ X ^ n := by
  have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  have h2 : (k : ℤ) ^ k ≤ X ^ k := pow_le_pow_left₀ (by positivity) ((by exact_mod_cast hk : (k : ℤ) ≤ n).trans h_step_42654) k
  have h3 : X ^ k ≤ X ^ n := pow_le_pow_right₀ hX hk
  calc ((k.factorial : ℕ) : ℤ) ≤ ((k ^ k : ℕ) : ℤ) := by exact_mod_cast h1
    _ = (k : ℤ) ^ k := by push_cast; rfl
    _ ≤ X ^ n := h2.trans h3

lemma eq_of_matrix_lem_105 {κ m : Type} [Fintype κ] [Fintype m] (A : Matrix κ m ℤ) (y : κ → ℤ) :
    y ⬝ᵥ ((A * Aᵀ) *ᵥ y) = (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y A (Aᵀ *ᵥ y), Matrix.mulVec_transpose]

lemma matrix_det_eq_zero_lem_9 {κ m : Type} [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m]
    (A : Matrix κ m ℤ) :
    A * (Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A) = 0 := by
  rw [Matrix.mul_sub]
  have e1 : A * (Aᵀ * (A * Aᵀ).adjugate * A) = ((A * Aᵀ) * (A * Aᵀ).adjugate) * A := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  ext k i
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    mul_comm, sub_self]

lemma matrix_det_eq_lem_104 {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (A : Matrix κ (Fin n) ℤ)
    (x : aux_sym_3583 n ℝ) (hAx : (A.map (Int.castRingHom ℝ)) *ᵥ x = 0) :
    ((Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A).map
      (Int.castRingHom ℝ)) *ᵥ x = (((A * Aᵀ).det : ℤ) : ℝ) • x := by
  rw [Matrix.map_sub _ (map_sub (Int.castRingHom ℝ)), Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, Matrix.diagonal_map (map_zero _), Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero, Matrix.mulVec_zero,
    sub_zero]
  ext i
  simp [Matrix.mulVec_diagonal]

lemma aux_eq_zero_lem_1876 {n : ℕ} (R : Set (aux_sym_3583 n ℤ)) (v : Fin n → aux_sym_3583 n ℤ)
    (h_step_37551 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0) (K : aux_sym_5046 n ℤ) (hK : Kᵀ = K)
    (hnd : ∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0)
    (Y Z : ℤ) (h_step_33655 : 0 ≤ Y) (h_step_1054 : 0 ≤ Z) (aux_sym_6589 : ∀ j i, |v j i| ≤ Y) (h_step_33515 : ∀ i j, |K i j| ≤ Z) :
    ∃ N : ℕ, 0 < N ∧ (N : ℤ) ≤ (n.factorial : ℤ) * ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n ∧
      ∀ a : aux_sym_3583 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0 := by
  classical
  obtain ⟨μ, aux_sym_4775, h_step_34372, h_step_16947, h_step_11995⟩ := exists_linearIndependent' ℚ (fun j : Fin n => aux_sym_7755 (v j))
  haveI : Finite μ := Finite.of_injective aux_sym_4775 h_step_34372
  letI : Fintype μ := Fintype.ofFinite μ
  have h_step_31650 : LinearIndependent ℚ (fun u => aux_sym_7755 (v (aux_sym_4775 u))) := h_step_11995
  have h_step_11888 : Fintype.card μ ≤ n := by simpa using h_step_31650.fintype_card_le_finrank
  set Q : Matrix (Fin n) μ ℤ := Matrix.of fun i u => v (aux_sym_4775 u) i with hQ
  set AuxNs4484 : Matrix μ μ ℤ := Qᵀ * K * Q with h_step_48072
  have aux_sym_9549 : ∀ z : aux_sym_3583 n ℤ, (∀ u, z ⬝ᵥ v (aux_sym_4775 u) = 0) → ∀ j, z ⬝ᵥ v j = 0 := by
    intro z hz j
    have hmem : aux_sym_7755 (v j) ∈ Submodule.span ℚ (Set.range (fun u => aux_sym_7755 (v (aux_sym_4775 u)))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun j : Fin n => aux_sym_7755 (v j))) ⟨j, rfl⟩
      rw [← h_step_16947] at h
      exact h
    exact eq_zero_of_submodule_lem_4 (fun u => v (aux_sym_4775 u)) (v j) z hmem hz
  have hsym : ∀ x w : aux_sym_3583 n ℤ, x ⬝ᵥ K *ᵥ w = (K *ᵥ x) ⬝ᵥ w := by
    intro x w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK]
  have hQR : ∀ y : μ → ℤ, ∀ r ∈ R, r ⬝ᵥ (Q *ᵥ y) = 0 := by
    intro y r hr
    rw [Matrix.dotProduct_mulVec]
    have : r ᵥ* Q = 0 := by
      ext u
      simpa [Matrix.vecMul, dotProduct, hQ] using h_step_37551 r hr (aux_sym_4775 u)
    rw [this, zero_dotProduct]
  have h_step_49029 : ∀ z : aux_sym_3583 n ℤ, ∀ u, (Qᵀ *ᵥ z) u = z ⬝ᵥ v (aux_sym_4775 u) := by
    intro z u
    simp [Matrix.mulVec, dotProduct, hQ, mul_comm]
  have h_step_2030 : ∀ z : aux_sym_3583 n ℤ, Qᵀ *ᵥ (K *ᵥ z) = 0 → ∀ j, z ⬝ᵥ K *ᵥ v j = 0 := by
    intro z hz j
    rw [hsym]
    apply aux_sym_9549
    intro u
    rw [← h_step_49029, hz, Pi.zero_apply]
  have aux_sym_6395 : AuxNs4484.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hx0 : Q *ᵥ y = 0 := by
      apply hnd
      · exact hQR y
      · apply h_step_2030
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        exact hy
    apply hy0
    apply eq_zero_of_lin_indep_sum_lem_5 (fun u => v (aux_sym_4775 u)) h_step_31650 y
    intro i
    have := congrFun hx0 i
    simpa [Matrix.mulVec, dotProduct, hQ] using this
  set N : ℕ := AuxNs4484.det.natAbs with hN
  have h_step_55697 : (N : ℤ) = |AuxNs4484.det| := by rw [hN]; exact Int.natCast_natAbs _
  refine ⟨N, Int.natAbs_pos.mpr aux_sym_6395, ?_, ?_⟩
  · have h1 : ∀ i q, |(Qᵀ * K) i q| ≤ (n : ℤ) * (Y * Z) := by
      intro i q
      have := card_le_of_matrix_lem_6 Qᵀ K Y Z (fun i p => by simpa [hQ] using aux_sym_6589 (aux_sym_4775 i) p) h_step_33515 i q
      simpa using this
    have h2 : ∀ i w, |AuxNs4484 i w| ≤ (n : ℤ) * ((n : ℤ) * (Y * Z) * Y) := by
      intro i w
      have := card_le_of_matrix_lem_6 (Qᵀ * K) Q _ Y h1 (fun p u => by simpa [hQ] using aux_sym_6589 (aux_sym_4775 u) p) i w
      simpa [h_step_48072] using this
    have he0 : 0 ≤ (n : ℤ) * ((n : ℤ) * (Y * Z) * Y) := by positivity
    have hdb := det_card_le_of_matrix_lem_10 AuxNs4484 ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1)
      (fun i w => (h2 i w).trans (by linarith))
    rw [h_step_55697]
    have hf : (((Fintype.card μ).factorial : ℕ) : ℤ) ≤ (n.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le h_step_11888
    have hp : ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ Fintype.card μ ≤
        ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n := pow_le_pow_right₀ (by linarith) h_step_11888
    calc |AuxNs4484.det| ≤ (((Fintype.card μ).factorial : ℕ) : ℤ) *
          ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ Fintype.card μ := hdb
      _ ≤ (n.factorial : ℤ) * ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n :=
          mul_le_mul hf hp (by positivity) (by positivity)
  · intro a
    set w : μ → ℤ := Qᵀ *ᵥ (K *ᵥ a) with hw
    set ε : ℤ := if 0 < AuxNs4484.det then 1 else -1 with hε
    have h_step_56105 : ε * AuxNs4484.det = (N : ℤ) := by
      rw [h_step_55697, hε]
      split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) aux_sym_6395)]; ring
    set y : μ → ℤ := ε • (AuxNs4484.adjugate *ᵥ w) with hy
    have h_step_17485 : AuxNs4484 *ᵥ y = (N : ℤ) • w := by
      rw [hy, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, h_step_56105]
    have h_step_44246 : Qᵀ *ᵥ (K *ᵥ (Q *ᵥ y)) = (N : ℤ) • w := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact h_step_17485
    refine ⟨Q *ᵥ y, hQR y, ?_⟩
    apply h_step_2030
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h_step_44246, ← hw]
    ext u
    simp

lemma aux_le_lem_352 (n : ℕ) (X : ℤ) (hX : 2 ≤ X) (h_step_42654 : (n : ℤ) ≤ X) :
    ((n.factorial : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) + 1) ^ n
      ≤ X ^ (8 * n ^ 2 + 15 * n) := by
  have hX1 : 1 ≤ X := by linarith
  have h_step_54353 : 0 ≤ X := by linarith
  have hf : ((n.factorial : ℕ) : ℤ) ≤ X ^ n := aux_le_lem_8263 le_rfl h_step_42654 hX1
  have aux_sym_7472 : (n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) + 1 ≤ X ^ (8 * n + 14) := by
    have a1 : (n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) ≤
        X * (X * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) := by gcongr
    have a2 : X * (X * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) = X ^ (8 * n + 13) := by ring
    have a3 : 1 ≤ X ^ (8 * n + 13) := one_le_pow₀ hX1
    have aux_sym_6438 : X ^ (8 * n + 14) = X * X ^ (8 * n + 13) := by ring
    rw [a2] at a1
    rw [aux_sym_6438]
    nlinarith
  calc _ ≤ X ^ n * (X ^ (8 * n + 14)) ^ n :=
        mul_le_mul hf (pow_le_pow_left₀ (by positivity) aux_sym_7472 n) (by positivity) (by positivity)
    _ = X ^ (8 * n ^ 2 + 15 * n) := by rw [← pow_mul, ← pow_add]; ring_nf

theorem aux_lem_14949 : auxDef_961 := by
  intro n
  refine ⟨(8 * n ^ 2 + 15 * n + 5) * (n + 2), fun B R hR => ?_⟩
  classical
  set L : ℤ := (B : ℤ) + 2 with hL
  set X : ℤ := ((n : ℤ) + 1) * L with h_step_47152
  have hL2 : 2 ≤ L := by rw [hL]; have : (0 : ℤ) ≤ B := by positivity
                         linarith
  have hX2 : 2 ≤ X := by rw [h_step_47152]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have h_step_54353 : 0 ≤ X := by linarith
  have h_step_42654 : (n : ℤ) ≤ X := by rw [h_step_47152]; nlinarith
  have hBX : (B : ℤ) ≤ X := by rw [h_step_47152]; nlinarith
  have h_step_24291 : X ≤ L ^ (n + 2) := by
    have h1 : (n : ℤ) + 1 ≤ L ^ (n + 1) := by
      have a : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have b : ((2 : ℤ)) ^ (n + 1) ≤ L ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hL2 _
      have a' : ((n : ℤ) + 1) < 2 ^ (n + 1) := by exact_mod_cast a
      linarith
    rw [h_step_47152, pow_succ]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have h_step_18364 : ∀ e, e ≤ 8 * n ^ 2 + 15 * n + 5 → X ^ e ≤ ((B + 2 : ℕ) : ℤ) ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by
    intro e he
    have : ((B + 2 : ℕ) : ℤ) = L := by rw [hL]; push_cast; ring
    rw [this]
    calc X ^ e ≤ X ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_right₀ hX1 he
      _ ≤ (L ^ (n + 2)) ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_left₀ h_step_54353 h_step_24291 _
      _ = L ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by rw [← pow_mul, mul_comm]
  clear_value X L
  have h_step_20973 : R.Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-(B : ℤ)) B)
      (fun _ => Set.finite_Icc _ _))
    intro r hr
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp (hR r hr i)
  haveI : Finite R := h_step_20973.to_subtype
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' ℚ (fun r : R => aux_sym_7755 (r : aux_sym_3583 n ℤ))
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → aux_sym_3583 n ℤ := fun k => ((a k : R) : aux_sym_3583 n ℤ) with h_step_12771
  have h_step_18900 : ∀ k, rr k ∈ R := fun k => (a k).2
  have h_step_21558 : LinearIndependent ℚ (fun k => aux_sym_7755 (rr k)) := hli
  have h_step_46564 : Fintype.card κ ≤ n := by
    have := h_step_21558.fintype_card_le_finrank
    simpa using this
  have h_step_44393 : ((Fintype.card κ : ℕ) : ℤ) ≤ X := (by exact_mod_cast h_step_46564 : ((Fintype.card κ : ℕ) : ℤ) ≤ n).trans h_step_42654
  set A : Matrix κ (Fin n) ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have aux_sym_6653 : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← eq_of_matrix_lem_105 A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply eq_zero_of_lin_indep_sum_lem_5 rr h_step_21558 y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  set Pm : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with h_step_1237
  set v : Fin n → aux_sym_3583 n ℤ := fun j i => Pm i j with aux_sym_6589
  have h_step_14678 : A * Pm = 0 := matrix_det_eq_zero_lem_9 A
  have aux_sym_10077 : ∀ k j, rr k ⬝ᵥ v j = 0 := by
    intro k j
    have := congrFun (congrFun h_step_14678 k) j
    simpa [Matrix.mul_apply, dotProduct, hA, aux_sym_6589] using this
  have h_step_37551 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0 := by
    intro r hr j
    have hmem : aux_sym_7755 r ∈ Submodule.span ℚ (Set.range (fun k => aux_sym_7755 (rr k))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun r : R => aux_sym_7755 (r : aux_sym_3583 n ℤ))) ⟨⟨r, hr⟩, rfl⟩
      rw [← h_step_26873] at h
      exact h
    rw [dotProduct_comm]
    exact eq_zero_of_submodule_lem_4 rr r (v j) hmem (fun k => by rw [dotProduct_comm]; exact aux_sym_10077 k j)
  have h_step_51502 : ∀ k i, |A k i| ≤ X := fun k i => (hR _ (h_step_18900 k) i).trans (by exact_mod_cast hBX)
  have h_step_2568 : ∀ i k, |Aᵀ i k| ≤ X := fun i k => h_step_51502 k i
  have h_step_53716 : ∀ k l, |H k l| ≤ X ^ 3 := by
    intro k l
    calc |H k l| ≤ (n : ℤ) * (X * X) := by
          have := card_le_of_matrix_lem_6 A Aᵀ X X h_step_51502 h_step_2568 k l
          simpa using this
      _ ≤ X * (X * X) := by gcongr
      _ = X ^ 3 := by ring
  have h_step_31342 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have aux_sym_5406 : ∀ e, X ^ e * (X ^ 3) ^ Fintype.card κ ≤ X ^ (e + 3 * n) := by
    intro e
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hadj : ∀ k l, |H.adjugate k l| ≤ X ^ (4 * n) := by
    intro k l
    calc |H.adjugate k l| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ :=
          matrix_card_le_lem_2 H _ h_step_31342 h_step_53716 k l
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact aux_le_lem_8263 h_step_46564 h_step_42654 hX1
      _ ≤ X ^ (n + 3 * n) := aux_sym_5406 n
      _ = X ^ (4 * n) := by ring_nf
  have hdb : |d| ≤ X ^ (4 * n) := by
    calc |d| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ := det_card_le_of_matrix_lem_10 H _ h_step_53716
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact aux_le_lem_8263 h_step_46564 h_step_42654 hX1
      _ ≤ X ^ (n + 3 * n) := aux_sym_5406 n
      _ = X ^ (4 * n) := by ring_nf
  have hM1 : ∀ i l, |(Aᵀ * H.adjugate) i l| ≤ X ^ (4 * n + 2) := by
    intro i l
    calc |(Aᵀ * H.adjugate) i l| ≤ (Fintype.card κ : ℤ) * (X * X ^ (4 * n)) :=
          card_le_of_matrix_lem_6 _ _ _ _ h_step_2568 hadj i l
      _ ≤ X * (X * X ^ (4 * n)) := by gcongr
      _ = X ^ (4 * n + 2) := by ring
  have hM2 : ∀ i j, |(Aᵀ * H.adjugate * A) i j| ≤ X ^ (4 * n + 4) := by
    intro i j
    calc |(Aᵀ * H.adjugate * A) i j| ≤ (Fintype.card κ : ℤ) * (X ^ (4 * n + 2) * X) :=
          card_le_of_matrix_lem_6 _ _ _ _ hM1 h_step_51502 i j
      _ ≤ X * (X ^ (4 * n + 2) * X) := by gcongr
      _ = X ^ (4 * n + 4) := by ring
  have hPb : ∀ i j, |Pm i j| ≤ X ^ (4 * n + 5) := by
    intro i j
    have hdiag : |Matrix.diagonal (fun _ : Fin n => d) i j| ≤ X ^ (4 * n + 4) := by
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact hdb.trans (pow_le_pow_right₀ hX1 (by omega))
      · simp only [Matrix.diagonal_apply_ne _ hij, abs_zero]; positivity
    calc |Pm i j| ≤ |Matrix.diagonal (fun _ : Fin n => d) i j| + |(Aᵀ * H.adjugate * A) i j| := by
          rw [h_step_1237, Matrix.sub_apply]; exact abs_sub _ _
      _ ≤ X ^ (4 * n + 4) + X ^ (4 * n + 4) := add_le_add hdiag (hM2 i j)
      _ ≤ X * X ^ (4 * n + 4) := by nlinarith [pow_nonneg h_step_54353 (4 * n + 4)]
      _ = X ^ (4 * n + 5) := by ring
  have hvb : ∀ j i, |v j i| ≤ X ^ (4 * n + 5) := fun j i => hPb i j
  refine ⟨v, fun j => ⟨fun i => ?_, fun r hr => h_step_37551 r hr j⟩, ?_, ?_⟩
  ·
    have := (hvb j i).trans (h_step_18364 (4 * n + 5) (by nlinarith))
    rw [hL]
    exact_mod_cast this
  ·
    intro x hx
    set f := Int.castRingHom ℝ
    have hAx : (A.map f) *ᵥ x = 0 := by
      ext k
      have := hx (rr k) (h_step_18900 k)
      simpa [Matrix.mulVec, dotProduct, hA, aux_eq_lem_14804, f] using this
    have hPx : (Pm.map f) *ᵥ x = (d : ℝ) • x := matrix_det_eq_lem_104 A x hAx
    have hsum : ∑ j, x j • aux_sym_3459 (v j) = (Pm.map f) *ᵥ x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, aux_eq_lem_14804, aux_sym_6589, f, mul_comm]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast aux_sym_6653
    have : x = (d : ℝ)⁻¹ • ∑ j, x j • aux_sym_3459 (v j) := by
      rw [hsum, hPx, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · intro K h_step_33515 hK hnd
    obtain ⟨N, aux_sym_6804, h_step_16038, h_step_55367⟩ := aux_eq_zero_lem_1876 R v h_step_37551 K hK hnd (X ^ (4 * n + 5)) X (by positivity) h_step_54353
      hvb (fun i j => (h_step_33515 i j).trans hBX)
    refine ⟨N, aux_sym_6804, ?_, h_step_55367⟩
    have hfin := aux_le_lem_352 n X hX2 h_step_42654
    have := (h_step_16038.trans hfin).trans (h_step_18364 (8 * n ^ 2 + 15 * n) (by omega))
    exact_mod_cast this

end aux_sym_6671.aux_sym_10278
