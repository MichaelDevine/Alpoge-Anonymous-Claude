import Mathlib
import Proofs.MatrixLinear.MCardStruct150

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.CoreArithmeticNs16
open Matrix

section h_step_hyp_53924
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_abs_sum_le_lem_24 {κ : Type} [Fintype κ] (a b : κ → ℤ) (B : ℕ) (ha : ∀ k, |a k| ≤ B)
    (hb : ∀ k, |b k| ≤ B) : |∑ k, a k * b k| ≤ ((Fintype.card κ * B * B : ℕ) : ℤ) := by
  calc |∑ k, a k * b k| ≤ ∑ k, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, ((B : ℤ) * B) := by
        apply Finset.sum_le_sum; intro k _; rw [abs_mul]
        exact mul_le_mul (ha k) (hb k) (abs_nonneg _) (by positivity)
    _ = ((Fintype.card κ * B * B : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring

def matrixMatrixDef_56 (v : ι → Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n × Fin n) ι ℤ := fun polynomialRingsDef_1072 i => v i polynomialRingsDef_1072.1 polynomialRingsDef_1072.2

def matrixMatrixDef_166 (T : Matrix (Fin n) (Fin n) ℤ) : Fin n × Fin n → ℤ := fun polynomialRingsDef_1072 => T polynomialRingsDef_1072.1 polynomialRingsDef_1072.2

theorem matrix_linear_eq_of_matrix_lem_892 {α β : Type} [Fintype β] (M : Matrix α β ℤ) (w : β → ℤ) :
    M.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (w i : ℚ)) = fun i => ((M *ᵥ w) i : ℚ) := by
  funext i
  simp [mulVec, dotProduct]

theorem card_abs_exists_of_lin_indep_submodule_lem (v : ι → Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (core_arithmetic_eq_lem_15176 : ∀ i p q, |v i p q| ≤ B) (hT : ∀ p q, |T p q| ≤ B)
    (hli : LinearIndependent ℚ fun i => (v i).map (Int.cast : ℤ → ℚ))
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun i => (v i).map (Int.cast : ℤ → ℚ))) :
    ∃ (d : ℤ) (N : ι → ℤ), d ≠ 0 ∧
      |d| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) ∧
      (∀ i, |N i| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ)) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ i, ((N i : ℚ) / d) • (v i).map (Int.cast : ℤ → ℚ) := by
  classical
  set A : Matrix (Fin n × Fin n) ι ℤ := matrixMatrixDef_56 v with hA
  set G : Matrix ι ι ℤ := Aᵀ * A with hG
  set y : ι → ℤ := Aᵀ *ᵥ matrixMatrixDef_166 T with hy
  set CoreArithmeticNs742 : Matrix (Fin n × Fin n) ι ℚ := A.map (Int.cast : ℤ → ℚ) with h_le_hyp_10526
  set IsSubmoduleCardProdLePred : Matrix ι ι ℚ := G.map (Int.cast : ℤ → ℚ) with h_card_hyp_48
  have h_mem_hyp_440 : IsSubmoduleCardProdLePred = CoreArithmeticNs742ᵀ * CoreArithmeticNs742 := by
    rw [h_card_hyp_48, hG, h_le_hyp_10526]
    ext i j
    simp [Matrix.mul_apply]
  obtain ⟨x₀, hx₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  have h_step_hyp_22138 : CoreArithmeticNs742 *ᵥ x₀ = fun polynomialRingsDef_1072 => (matrixMatrixDef_166 T polynomialRingsDef_1072 : ℚ) := by
    funext polynomialRingsDef_1072
    have := congrFun (congrFun hx₀ polynomialRingsDef_1072.1) polynomialRingsDef_1072.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
    rw [show ((matrixMatrixDef_166 T polynomialRingsDef_1072 : ℤ) : ℚ) = ((T polynomialRingsDef_1072.1 polynomialRingsDef_1072.2 : ℤ) : ℚ) from rfl, ← this]
    simp [h_le_hyp_10526, hA, matrixMatrixDef_56, mulVec, dotProduct, mul_comm]
  have h_inj_hyp_94 : ∀ x : ι → ℚ, CoreArithmeticNs742 *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h0 : ∑ i, x i • (v i).map (Int.cast : ℤ → ℚ) = 0 := by
      ext p q
      have := congrFun hx (p, q)
      simpa [h_le_hyp_10526, hA, matrixMatrixDef_56, mulVec, dotProduct, Matrix.sum_apply, mul_comm] using this
    funext i
    exact (Fintype.linearIndependent_iff.1 hli) x h0 i
  have h_inj_hyp : ∀ x : ι → ℚ, IsSubmoduleCardProdLePred *ᵥ x = 0 → x = 0 := by
    intro x hx
    apply h_inj_hyp_94
    have h1 : x ⬝ᵥ (IsSubmoduleCardProdLePred *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [h_mem_hyp_440, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h1
    exact dotProduct_self_eq_zero.1 h1
  have h_diff_hyp_96 : IsSubmoduleCardProdLePred.det = ((G.det : ℤ) : ℚ) := by
    rw [h_card_hyp_48]
    exact (RingHom.map_det (Int.castRingHom ℚ) G).symm
  have hd : G.det ≠ 0 := by
    intro h0
    have : IsSubmoduleCardProdLePred.det = 0 := by rw [h_diff_hyp_96, h0, Int.cast_zero]
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 this
    exact hx0 (h_inj_hyp x hx)
  have h_eq_hyp_696 : ∀ i j, |G i j| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i j
    have h := card_abs_sum_le_lem_24 (fun polynomialRingsDef_1072 : Fin n × Fin n => A polynomialRingsDef_1072 i) (fun polynomialRingsDef_1072 => A polynomialRingsDef_1072 j) B
      (fun polynomialRingsDef_1072 => core_arithmetic_eq_lem_15176 i polynomialRingsDef_1072.1 polynomialRingsDef_1072.2) (fun polynomialRingsDef_1072 => core_arithmetic_eq_lem_15176 j polynomialRingsDef_1072.1 polynomialRingsDef_1072.2)
    have e : G i j = ∑ polynomialRingsDef_1072 : Fin n × Fin n, A polynomialRingsDef_1072 i * A polynomialRingsDef_1072 j := by simp [hG, Matrix.mul_apply]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have hyb : ∀ i, |y i| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i
    have h := card_abs_sum_le_lem_24 (fun polynomialRingsDef_1072 : Fin n × Fin n => A polynomialRingsDef_1072 i) (fun polynomialRingsDef_1072 => matrixMatrixDef_166 T polynomialRingsDef_1072) B
      (fun polynomialRingsDef_1072 => core_arithmetic_eq_lem_15176 i polynomialRingsDef_1072.1 polynomialRingsDef_1072.2) (fun polynomialRingsDef_1072 => hT polynomialRingsDef_1072.1 polynomialRingsDef_1072.2)
    have e : y i = ∑ polynomialRingsDef_1072 : Fin n × Fin n, A polynomialRingsDef_1072 i * matrixMatrixDef_166 T polynomialRingsDef_1072 := by simp [hy, mulVec, dotProduct]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have diff_det_eq_of_matrix_lem_6 : ∀ M : Matrix ι ι ℤ, (∀ i j, |M i j| ≤ ((n * n * B * B : ℕ) : ℤ)) →
      |M.det| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) := by
    intro M hM
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hM
    simp only [AbsoluteValue.abs_apply, nsmul_eq_mul] at h
    refine h.trans (le_of_eq ?_); push_cast; ring
  have h_step_hyp_29806 : IsSubmoduleCardProdLePred *ᵥ x₀ = fun i => (y i : ℚ) := by
    rw [h_mem_hyp_440, ← mulVec_mulVec, h_step_hyp_22138, hy, ← matrix_linear_eq_of_matrix_lem_892, h_le_hyp_10526, Matrix.transpose_map]
  have h_step_hyp_41694 : IsSubmoduleCardProdLePred *ᵥ (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • fun i => (y i : ℚ) := by
    rw [h_card_hyp_48, matrix_linear_eq_of_matrix_lem_892, mulVec_cramer]
    funext i; simp
  have h_exists_hyp_20 : (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • x₀ := by
    have h : IsSubmoduleCardProdLePred *ᵥ ((fun i => (cramer G y i : ℚ)) - (G.det : ℚ) • x₀) = 0 := by
      rw [mulVec_sub, mulVec_smul, h_step_hyp_41694, h_step_hyp_29806, sub_self]
    exact sub_eq_zero.1 (h_inj_hyp _ h)
  have hd' : (G.det : ℚ) ≠ 0 := by exact_mod_cast hd
  have hx : ∀ i, x₀ i = (cramer G y i : ℚ) / G.det := by
    intro i
    have h := congrFun h_exists_hyp_20 i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [eq_div_iff hd', h]; ring
  refine ⟨G.det, cramer G y, hd, diff_det_eq_of_matrix_lem_6 G h_eq_hyp_696, ?_, ?_⟩
  · intro i
    rw [cramer_apply]
    apply diff_det_eq_of_matrix_lem_6
    intro a b
    rw [updateCol_apply]
    split_ifs
    · exact hyb a
    · exact h_eq_hyp_696 a b
  · rw [← hx₀]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]

end h_step_hyp_53924

section CMFieldProperties
variable {n : ℕ}

def matrixDef_314 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := γ.1.map (Int.cast : ℤ → ℚ)

theorem matrix_eq_lem_1492 (a b : GL (Fin n) ℤ) : matrixDef_314 (a * b) = matrixDef_314 a * matrixDef_314 b := by
  ext i j
  simp [matrixDef_314, Units.val_mul, Matrix.mul_apply]

theorem inj_eq_lem_458 : matrixDef_314 (1 : GL (Fin n) ℤ) = 1 := by
  simp [matrixDef_314]

theorem inj_eq_lem_444 : Function.Injective (matrixDef_314 (n := n)) := by
  intro a b h
  apply Units.ext
  ext i j
  have := congrFun (congrFun h i) j
  simpa [matrixDef_314] using this

def IsSubmoduleMatrixAbsExistsPred8 (MatrixLinearNs1222 : Set (GL (Fin n) ℤ)) (k : ℕ) : Set (GL (Fin n) ℤ) :=
  {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ MatrixLinearNs1222) ∧ l.length ≤ k ∧ l.prod = γ}

def IsSubmoduleMatrixLePred2 (MatrixLinearNs1222 : Set (GL (Fin n) ℤ)) (k : ℕ) : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) :=
  Submodule.span ℚ (matrixDef_314 '' IsSubmoduleMatrixAbsExistsPred8 MatrixLinearNs1222 k)

variable (MatrixLinearNs1222 : Set (GL (Fin n) ℤ))

theorem mono_subset_lem {k k' : ℕ} (h : k ≤ k') : IsSubmoduleMatrixAbsExistsPred8 MatrixLinearNs1222 k ⊆ IsSubmoduleMatrixAbsExistsPred8 MatrixLinearNs1222 k' := by
  rintro γ ⟨l, hl, hlen, rfl⟩
  exact ⟨l, hl, hlen.trans h, rfl⟩

theorem submodule_mono_le_lem : Monotone (IsSubmoduleMatrixLePred2 MatrixLinearNs1222) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (mono_subset_lem MatrixLinearNs1222 h))

theorem matrix_linear_le_lem_344 {g : GL (Fin n) ℤ} (hg : g ∈ MatrixLinearNs1222) (k : ℕ) :
    IsSubmoduleMatrixLePred2 MatrixLinearNs1222 k ≤ (IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (k + 1)).comap (LinearMap.mulLeft ℚ (matrixDef_314 g)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  show matrixDef_314 g * matrixDef_314 l.prod ∈ IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (k + 1)
  rw [← matrix_eq_lem_1492]
  refine Submodule.subset_span ⟨g * l.prod, ⟨g :: l, ?_, by simpa using hlen, by simp⟩, rfl⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hg
  · exact hl x hx

theorem submodule_abs_le_lem_36 (k : ℕ) (h : IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (k + 1) ≤ IsSubmoduleMatrixLePred2 MatrixLinearNs1222 k) : IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (k + 2) ≤ IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (k + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  cases l with
  | nil => exact Submodule.subset_span ⟨1, ⟨[], by simp, by simp, rfl⟩, rfl⟩
  | cons g l' =>
    have hg : g ∈ MatrixLinearNs1222 := hl g (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l', x ∈ MatrixLinearNs1222 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hlen' : l'.length ≤ k + 1 := by simpa using hlen
    have hm : matrixDef_314 l'.prod ∈ IsSubmoduleMatrixLePred2 MatrixLinearNs1222 k := h (Submodule.subset_span ⟨l'.prod, ⟨l', hl', hlen', rfl⟩, rfl⟩)
    have := matrix_linear_le_lem_344 MatrixLinearNs1222 hg k hm
    simpa [List.prod_cons, matrix_eq_lem_1492] using this

theorem matrix_linear_le_lem_1858 (j : ℕ) (h : IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (j + 1) ≤ IsSubmoduleMatrixLePred2 MatrixLinearNs1222 j) : ∀ m, j ≤ m → IsSubmoduleMatrixLePred2 MatrixLinearNs1222 m ≤ IsSubmoduleMatrixLePred2 MatrixLinearNs1222 j := by
  have hs : ∀ m, j ≤ m → IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (m + 1) ≤ IsSubmoduleMatrixLePred2 MatrixLinearNs1222 m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact submodule_abs_le_lem_36 MatrixLinearNs1222 m ih
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (hs m hm).trans ih

theorem finrank_exists_lem_16 : ∃ j ≤ n * n, IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (j + 1) ≤ IsSubmoduleMatrixLePred2 MatrixLinearNs1222 j := by
  by_contra hc
  push_neg at hc
  have key : ∀ j, j ≤ n * n + 1 → j ≤ Module.finrank ℚ (IsSubmoduleMatrixLePred2 MatrixLinearNs1222 j) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hlt : IsSubmoduleMatrixLePred2 MatrixLinearNs1222 j < IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (j + 1) :=
        lt_of_le_not_ge (submodule_mono_le_lem MatrixLinearNs1222 (Nat.le_succ j)) (hc j (by omega))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have h1 := key (n * n + 1) le_rfl
  have h2 : Module.finrank ℚ (IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (n * n + 1)) ≤ n * n := by
    have := Submodule.finrank_le (IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (n * n + 1))
    simpa [Module.finrank_matrix] using this
  omega

theorem matrix_linear_le_lem_2274 (m : ℕ) : IsSubmoduleMatrixLePred2 MatrixLinearNs1222 m ≤ IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (n * n) := by
  obtain ⟨j, hj, h⟩ := finrank_exists_lem_16 MatrixLinearNs1222
  rcases le_total m (n * n) with hm | hm
  · exact submodule_mono_le_lem MatrixLinearNs1222 hm
  · exact (matrix_linear_le_lem_1858 MatrixLinearNs1222 j h m (hj.trans hm)).trans (submodule_mono_le_lem MatrixLinearNs1222 hj)

def matrixLinearDef_500 (hs : ∀ g ∈ MatrixLinearNs1222, g⁻¹ ∈ MatrixLinearNs1222) : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ MatrixLinearNs1222) ∧ l.prod = γ}
  mul_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
    refine ⟨l ++ l', ?_, by simp⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl x hx
    · exact hl' x hx
  one_mem' := ⟨[], by simp, rfl⟩
  inv_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map (·⁻¹)).reverse, ?_, by simp [List.prod_inv_reverse]⟩
    intro x hx
    simp only [List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hs y (hl y hy)

theorem submodule_le_lem_142 (hs : ∀ g ∈ MatrixLinearNs1222, g⁻¹ ∈ MatrixLinearNs1222) :
    Submodule.span ℚ (matrixDef_314 '' (Subgroup.closure MatrixLinearNs1222 : Set (GL (Fin n) ℤ))) ≤ IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (n * n) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hc : Subgroup.closure MatrixLinearNs1222 ≤ matrixLinearDef_500 MatrixLinearNs1222 hs :=
    (Subgroup.closure_le _).2 fun g hg => ⟨[g], by simpa using hg, by simp⟩
  obtain ⟨l, hl, rfl⟩ := hc hγ
  exact matrix_linear_le_lem_2274 MatrixLinearNs1222 l.length (Submodule.subset_span ⟨l.prod, ⟨l, hl, le_rfl, rfl⟩, rfl⟩)

theorem abs_le_lem_1606 (b : ℕ) (l : List (GL (Fin n) ℤ)) (hl : ∀ g ∈ l, ∀ i j, |g.1 i j| ≤ b) :
    ∀ i j, |l.prod.1 i j| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := by
  induction l with
  | nil =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | cons g l ih =>
    intro i j
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hg := hl g (List.mem_cons_self ..)
    rw [List.prod_cons, Units.val_mul, Matrix.mul_apply]
    calc |∑ r, g.1 i r * l.prod.1 r j| ≤ ∑ r, |g.1 i r * l.prod.1 r j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin n, ((b : ℤ) * (((n * b + 1) ^ l.length : ℕ) : ℤ)) := by
          apply Finset.sum_le_sum; intro r _; rw [abs_mul]
          exact mul_le_mul (hg i r) (ih' r j) (abs_nonneg _) (by positivity)
      _ ≤ (((n * b + 1) ^ (g :: l).length : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, List.length_cons, pow_succ]
          push_cast
          have : (0 : ℤ) ≤ ((n : ℤ) * b + 1) ^ l.length := by positivity
          nlinarith

end CMFieldProperties

section Core
variable {n : ℕ}

theorem abs_exists_of_submodule_matrix_lem (MatrixLinearNs1222 : Set (GL (Fin n) ℤ)) (hs : ∀ g ∈ MatrixLinearNs1222, g⁻¹ ∈ MatrixLinearNs1222) (b : ℕ)
    (hb : ∀ g ∈ MatrixLinearNs1222, ∀ i j, |g.1 i j| ≤ b) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (hT : ∀ i j, |T i j| ≤ B) (hB : (n * b + 1) ^ (n * n) ≤ B)
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (matrixDef_314 '' (Subgroup.closure MatrixLinearNs1222 : Set (GL (Fin n) ℤ)))) :
    ∃ (s : Finset (GL (Fin n) ℤ)) (c : GL (Fin n) ℤ → ℚ), (∀ γ ∈ s, γ ∈ IsSubmoduleMatrixAbsExistsPred8 MatrixLinearNs1222 (n * n) ∧
      ∃ d N : ℤ, d ≠ 0 ∧ |d| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧
        |N| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧ c γ = (N : ℚ) / d) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ γ ∈ s, c γ • matrixDef_314 γ := by
  classical
  have hW : T.map (Int.cast : ℤ → ℚ) ∈ IsSubmoduleMatrixLePred2 MatrixLinearNs1222 (n * n) := submodule_le_lem_142 MatrixLinearNs1222 hs hmem
  obtain ⟨bs, hbs, h_mem_hyp_2074, hli⟩ := exists_linearIndependent ℚ (matrixDef_314 '' IsSubmoduleMatrixAbsExistsPred8 MatrixLinearNs1222 (n * n))
  haveI : Finite bs := hli.finite
  letI : Fintype bs := Fintype.ofFinite bs
  have hch : ∀ m : bs, ∃ γ, γ ∈ IsSubmoduleMatrixAbsExistsPred8 MatrixLinearNs1222 (n * n) ∧ matrixDef_314 γ = m.1 := fun m => hbs m.2
  choose e he1 matrix_linear_eq_lem_6442 using hch
  have h_inj_hyp_146 : Function.Injective e := by
    intro m m' h
    apply Subtype.ext
    rw [← matrix_linear_eq_lem_6442 m, ← matrix_linear_eq_lem_6442 m', h]
  set v : bs → Matrix (Fin n) (Fin n) ℤ := fun m => (e m).1 with core_arithmetic_eq_lem_15176
  have h_le_hyp_120 : (fun m => (v m).map (Int.cast : ℤ → ℚ)) = ((↑) : bs → Matrix (Fin n) (Fin n) ℚ) := by
    funext m; exact matrix_linear_eq_lem_6442 m
  have h_eq_hyp_6940 : LinearIndependent ℚ fun m => (v m).map (Int.cast : ℤ → ℚ) := by rw [h_le_hyp_120]; exact hli
  have h_step_hyp_25066 : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun m => (v m).map (Int.cast : ℤ → ℚ)) := by
    rw [h_le_hyp_120, Subtype.range_coe, h_mem_hyp_2074]; exact hW
  have hvb : ∀ m p q, |v m p q| ≤ B := by
    intro m p q
    obtain ⟨l, hl, hlen, hle⟩ := he1 m
    have h1 := abs_le_lem_1606 b l (fun g hg => hb g (hl g hg)) p q
    rw [hle] at h1
    have h2 : (n * b + 1) ^ l.length ≤ (n * b + 1) ^ (n * n) := Nat.pow_le_pow_right (by omega) hlen
    calc |v m p q| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := h1
      _ ≤ (B : ℤ) := by exact_mod_cast h2.trans hB
  obtain ⟨d, N, hd, hdb, h_le_hyp_4398, hrep⟩ := card_abs_exists_of_lin_indep_submodule_lem v T B hvb hT h_eq_hyp_6940 h_step_hyp_25066
  have hk : Fintype.card bs ≤ n * n := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hH : (Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs ≤
      (n * n).factorial * (n * n * B * B + 1) ^ (n * n) := by
    apply Nat.mul_le_mul (Nat.factorial_le hk)
    calc (n * n * B * B) ^ Fintype.card bs ≤ (n * n * B * B + 1) ^ Fintype.card bs :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (n * n * B * B + 1) ^ (n * n) := Nat.pow_le_pow_right (Nat.succ_pos _) hk
  have h_lt_hyp_1960 : (((Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs : ℕ) : ℤ) ≤
      (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) := by exact_mod_cast hH
  let c : GL (Fin n) ℤ → ℚ := fun γ => if h : ∃ m, e m = γ then (N h.choose : ℚ) / d else 0
  have hce : ∀ m, c (e m) = (N m : ℚ) / d := by
    intro m
    have h : ∃ m', e m' = e m := ⟨m, rfl⟩
    simp only [c, dif_pos h]
    rw [h_inj_hyp_146 h.choose_spec]
  refine ⟨Finset.univ.image e, c, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hγ
    exact ⟨he1 m, d, N m, hd, hdb.trans h_lt_hyp_1960, (h_le_hyp_4398 m).trans h_lt_hyp_1960, hce m⟩
  · rw [Finset.sum_image fun x _ y _ h => h_inj_hyp_146 h, hrep]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hce m, show (v m).map (Int.cast : ℤ → ℚ) = matrixDef_314 (e m) from rfl]

end Core

section Num

theorem matrix_linear_le_lem_986 (z : ℕ) : 2 ^ z ≤ ack 3 z := by
  rw [ack_three]
  have h1 : 2 ^ (z + 3) = 8 * 2 ^ z := by ring
  have h2 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  omega

theorem abs_le_lem_1224 (x : ℕ) (hx : 10 ≤ x) : 3 * (x * x + 1) + 2 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [pow_succ]
    nlinarith

theorem matrix_linear_le_lem_1706 (x : ℕ) (hx : 10 ≤ x) :
    (x * x).factorial * (x * x * ((x * x + 1) ^ (x * x)) * ((x * x + 1) ^ (x * x)) + 1) ^ (x * x) ≤
      ack 3 (ack 3 (ack 3 x)) := by
  set y := x * x + 1 with hy
  set B := y ^ (x * x) with hB
  have hy1 : 1 ≤ y := by omega
  have hxy : x * x ≤ y := by omega
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ hy1
  have h_step_hyp_22250 : B ≤ y ^ y := Nat.pow_le_pow_right hy1 hxy
  have h1 : x * x * B * B + 1 ≤ y ^ (2 * y + 1) := by
    have : x * x * B * B + 1 ≤ y * B * B := by
      have : 1 ≤ B * B := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    calc x * x * B * B + 1 ≤ y * B * B := this
      _ ≤ y * y ^ y * y ^ y := by gcongr
      _ = y ^ (2 * y + 1) := by ring
  have h2 : (x * x * B * B + 1) ^ (x * x) ≤ y ^ ((2 * y + 1) * y) := by
    calc (x * x * B * B + 1) ^ (x * x) ≤ (y ^ (2 * y + 1)) ^ (x * x) := Nat.pow_le_pow_left h1 _
      _ ≤ (y ^ (2 * y + 1)) ^ y := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hy1) hxy
      _ = y ^ ((2 * y + 1) * y) := by rw [← pow_mul]
  have h3 : (x * x).factorial ≤ y ^ y :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left hxy _).trans (Nat.pow_le_pow_right hy1 hxy))
  have h4 : (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ y ^ (y + (2 * y + 1) * y) := by
    rw [pow_add]; exact Nat.mul_le_mul h3 h2
  have h5 : y ^ (y + (2 * y + 1) * y) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have core_arithmetic_eq_lem_23628 : y * (y + (2 * y + 1) * y) ≤ 2 ^ (3 * y + 2) := by
    have h_step_hyp_19990 : y ≤ 2 ^ y := (Nat.lt_two_pow_self).le
    have : y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := by nlinarith
    calc y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := this
      _ ≤ 4 * (2 ^ y * 2 ^ y * 2 ^ y) := by gcongr
      _ = 2 ^ (3 * y + 2) := by ring
  have h7 : 3 * y + 2 ≤ 2 ^ x := abs_le_lem_1224 x hx
  calc (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := h4.trans h5
    _ ≤ 2 ^ (2 ^ (2 ^ x)) := Nat.pow_le_pow_right (by norm_num)
        (core_arithmetic_eq_lem_23628.trans (Nat.pow_le_pow_right (by norm_num) h7))
    _ ≤ ack 3 (ack 3 (ack 3 x)) := by
        refine (matrix_linear_le_lem_986 _).trans (ack_mono_right 3 ?_)
        refine (Nat.pow_le_pow_right (by norm_num) (matrix_linear_le_lem_986 x)).trans ?_
        exact matrix_linear_le_lem_986 _

end Num

section Final

theorem matrix_linear_prop_of_abs_lem_28 (K : ℕ) (d N : ℤ) (hd : d ≠ 0) (h_det_mem_hyp : |d| ≤ K) (val_fld_532 : |N| ≤ K) (hK : 1 ≤ K) :
    PolynomialRingsNs410 K ((N : ℚ) / d) := by
  refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C N, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun P => Polynomial.coeff P 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
    simp at h1
    exact hd h1
  · have : (Polynomial.C d * Polynomial.X - Polynomial.C N).natDegree ≤ 1 := by compute_degree
    omega
  · intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs with h1 h0
    · exact absurd (h1.symm.trans h0) (by norm_num)
    · simpa using h_det_mem_hyp
    · simpa using val_fld_532
    · simp
  · have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    field_simp
    simp

theorem matrix_linear_le_lem_1166 (x : ℕ) : ack 3 (ack 3 (ack 3 x)) ≤ A 9 x := by
  have coreArithmeticDef_2274 : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  have hm : Monotone (ack 6) := ack_mono_right 6
  have h3 : ack 3 (ack 3 (ack 3 x)) ≤ (ack 6)^[3] x := by
    show ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 6 (ack 6 x))
    calc ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 3 (ack 3 x)) := ack_mono_left _ (by norm_num)
      _ ≤ ack 6 (ack 6 (ack 3 x)) := hm (ack_mono_left _ (by norm_num))
      _ ≤ ack 6 (ack 6 (ack 6 x)) := hm (hm (ack_mono_left _ (by norm_num)))
  have e : (ack 6)^[9] x = (ack 6)^[3] ((ack 6)^[6] x) := by rw [← Function.iterate_add_apply]
  unfold A; rw [e]
  exact h3.trans (hm.iterate 3 (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 6 x))

theorem matrix_linear_le_lem_1244 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (y : ℕ) : y ≤ F y := by
  have coreArithmeticDef_2274 : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  exact (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 9 y).trans (g.le y)

theorem matrix_linear_le_lem_208 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (R : ℕ) : F (F R) ≤ IsCombinatoricsGraphLePred60 F R := by
  have coreArithmeticDef_2274 : id ≤ F := fun y => matrix_linear_le_lem_1244 g y
  have e : F^[99] R = F^[97] (F^[2] R) := by rw [← Function.iterate_add_apply]
  unfold IsCombinatoricsGraphLePred60; rw [e]
  exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 97 _

theorem matrix_linear_prop_lem_2408 (F G : ℕ → ℕ) (g : PolynomialRingsNs712 F) (hG : ∀ R, IsCombinatoricsGraphLePred60 F R ≤ G R) (red : IsArtinGaloisExistsPred504 F)
    (core_arithmetic_eq_lem_15082 : PureShimura.SchemesCurvesNs.IsSubmoduleLtPred) : IsSubmoduleLtPred G := by
  intro D M R hSd h_step_hyp_62280 hTi i
  obtain ⟨val_fld_6034, h_step_hyp_12804, hy⟩ := hSd
  obtain ⟨hn, hc⟩ := h_step_hyp_12804
  have gen := (red D R ⟨val_fld_6034, ⟨hn, hc⟩, hy⟩).2.2 M h_step_hyp_62280.1 h_step_hyp_62280.2.2
  have h_step_hyp_37832 : R ≤ F R := matrix_linear_le_lem_1244 g R
  have h_ne_zero_hyp_1438 : 10 ≤ F R := by unfold ContainsSpecialLinear at val_fld_6034; omega
  have hnx : D.n ≤ F R := hn.trans h_step_hyp_37832
  let MatrixLinearNs1222 : Set (PureShimura.matrixLinearDef_768 D.n) := {γ | γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ MatrixLinearNs1282 (F R) γ}
  have hs : ∀ g ∈ MatrixLinearNs1222, g⁻¹ ∈ MatrixLinearNs1222 := fun g hg =>
    ⟨inv_mem hg.1, fun a b => ⟨(hg.2 a b).2, by simpa using (hg.2 a b).1⟩⟩
  have hb : ∀ g ∈ MatrixLinearNs1222, ∀ a b, |g.1 a b| ≤ F R := fun g hg a b => (hg.2 a b).1
  have hT' : PureShimura.ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
    first
    | simp [PureShimura.ad, Pi.single_apply]
    | (unfold PureShimura.ad; simp [Pi.single_apply])
  have hmem : (D.L.c i).map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (matrixDef_314 '' (Subgroup.closure MatrixLinearNs1222 : Set (PureShimura.matrixLinearDef_768 D.n))) := by
    rw [← hT']
    refine Submodule.span_mono ?_ (core_arithmetic_eq_lem_15082 D M h_step_hyp_62280.1 h_step_hyp_62280.2.1 hTi (Pi.single i 1))
    first
    | exact Set.image_mono fun γ hγ => gen.1 hγ
    | (rintro _ ⟨γ, hγ, rfl⟩; exact ⟨γ, gen.1 hγ, rfl⟩)
  have hxx : F R ≤ F R * F R + 1 := by nlinarith
  have h_step_hyp_48770 : F R * F R + 1 ≤ (F R * F R + 1) ^ (F R * F R) :=
    Nat.le_self_pow (by positivity) _
  have h_le_hyp_12414 : ∀ p q, |D.L.c i p q| ≤ (((F R * F R + 1) ^ (F R * F R) : ℕ) : ℤ) := by
    intro p q
    have h1 : R ≤ (F R * F R + 1) ^ (F R * F R) := h_step_hyp_37832.trans (hxx.trans h_step_hyp_48770)
    exact (hc i p q).trans (by exact_mod_cast h1)
  have h_step_hyp_18248 : (D.n * F R + 1) ^ (D.n * D.n) ≤ (F R * F R + 1) ^ (F R * F R) := by
    have h1 : D.n * F R + 1 ≤ F R * F R + 1 := by have := Nat.mul_le_mul_right (F R) hnx; omega
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
  obtain ⟨s, c, mvpoly_poly_supp_mem_lem_114, heq⟩ := abs_exists_of_submodule_matrix_lem MatrixLinearNs1222 hs (F R) hb (D.L.c i) _ h_le_hyp_12414 h_step_hyp_18248 hmem
  set MatrixLinearNs2108 := (F R * F R + 1) ^ (F R * F R) with h_step_hyp_63280
  have hH : (D.n * D.n).factorial * (D.n * D.n * MatrixLinearNs2108 * MatrixLinearNs2108 + 1) ^ (D.n * D.n) ≤ G R := by
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    have h3 : D.n * D.n * MatrixLinearNs2108 * MatrixLinearNs2108 + 1 ≤ F R * F R * MatrixLinearNs2108 * MatrixLinearNs2108 + 1 := by
      have := Nat.mul_le_mul_right MatrixLinearNs2108 (Nat.mul_le_mul_right MatrixLinearNs2108 h2); omega
    calc (D.n * D.n).factorial * (D.n * D.n * MatrixLinearNs2108 * MatrixLinearNs2108 + 1) ^ (D.n * D.n)
        ≤ (F R * F R).factorial * (F R * F R * MatrixLinearNs2108 * MatrixLinearNs2108 + 1) ^ (F R * F R) :=
          Nat.mul_le_mul (Nat.factorial_le h2)
            ((Nat.pow_le_pow_left h3 _).trans (Nat.pow_le_pow_right (by omega) h2))
      _ ≤ ack 3 (ack 3 (ack 3 (F R))) := matrix_linear_le_lem_1706 (F R) h_ne_zero_hyp_1438
      _ ≤ A 9 (F R) := matrix_linear_le_lem_1166 (F R)
      _ ≤ F (F R) := g.le (F R)
      _ ≤ IsCombinatoricsGraphLePred60 F R := matrix_linear_le_lem_208 g R
      _ ≤ G R := hG R
  have h_le_hyp_1782 : 1 ≤ (D.n * D.n).factorial * (D.n * D.n * MatrixLinearNs2108 * MatrixLinearNs2108 + 1) ^ (D.n * D.n) :=
    Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.succ_pos _) _)
  refine ⟨s, c, fun γ hγ => ?_, ?_⟩
  · obtain ⟨⟨l, hl, _, rfl⟩, d, N, hd, hdb, h_le_hyp_4398, h_lt_hyp_1422⟩ := mvpoly_poly_supp_mem_lem_114 γ hγ
    refine ⟨(D.core_arithmetic_eq_of_matrix_lem_476 M).list_prod_mem fun g hg => (hl g hg).1, ?_⟩
    rw [h_lt_hyp_1422]
    have h_step_hyp_24646 : ((((D.n * D.n).factorial * (D.n * D.n * MatrixLinearNs2108 * MatrixLinearNs2108 + 1) ^ (D.n * D.n) : ℕ) : ℤ)) ≤ (G R : ℤ) := by
      exact_mod_cast hH
    exact matrix_linear_prop_of_abs_lem_28 (G R) d N hd (hdb.trans h_step_hyp_24646) (h_le_hyp_4398.trans h_step_hyp_24646) (h_le_hyp_1782.trans hH)
  · rw [hT', heq]
    rfl

theorem matrix_linear_eq_lem_11094 (F : ℕ → ℕ) (g : PolynomialRingsNs712 F) (red : IsArtinGaloisExistsPred504 F) (core_arithmetic_eq_lem_15082 : PureShimura.SchemesCurvesNs.IsSubmoduleLtPred) : IsSubmoduleLtPred (IsCombinatoricsGraphLePred60 F) :=
  matrix_linear_prop_lem_2408 F (IsCombinatoricsGraphLePred60 F) g (fun _ => le_rfl) red core_arithmetic_eq_lem_15082

end Final

end PureShimuraBounds.M.CoreArithmeticNs16
