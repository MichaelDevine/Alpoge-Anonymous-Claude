module
public import Proofs.WittSubspace.SharpFormWittSubspaceNs514

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix
open Fintype (card)

namespace MatrixLinearNs676

theorem det_le_of_matrix_lem {μ β : Type} [Fintype μ] [Fintype β] [DecidableEq β] (f : AbsoluteValue ℚ ℝ)
    (N : Matrix (μ ⊕ β) β ℚ) :
    ∃ e : β → μ ⊕ β, ∀ g : β → μ ⊕ β, f (N.submatrix g id).det ≤ f (N.submatrix e id).det := by
  classical
  have : Nonempty (β → μ ⊕ β) := ⟨Sum.inr⟩
  exact Finite.exists_max fun g : β → μ ⊕ β => f (N.submatrix g id).det

theorem matrix_det_ne_zero_of_lin_indep_lem_8 {μ β : Type} [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
    (C : Matrix (μ ⊕ β) (μ ⊕ β) ℚ) (hC : C.det ≠ 0) :
    ∃ g : β → μ ⊕ β, ((C.submatrix id Sum.inr).submatrix g id).det ≠ 0 := by
  by_contra hc
  push Not at hc
  set N := C.submatrix id Sum.inr
  set R : Matrix β (μ ⊕ β) ℚ := C⁻¹.submatrix Sum.inr id
  have h1 : R * N = 1 := by
    have h := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC)
    ext i j
    have hij := congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
    simpa [R, N, Matrix.mul_apply, Matrix.one_apply] using hij
  have artin_galois_le_lem_3434 : R * N = fun k => ∑ a, R k a • N a := by
    ext k j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have h2 : (R * N).det = 0 := by
    rw [artin_galois_le_lem_3434]
    change Matrix.detRowAlternating.toMultilinearMap (fun k => ∑ a, R k a • N a) = 0
    rw [MultilinearMap.map_sum]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [MultilinearMap.map_smul_univ]
    change (∏ k, R k (g k)) • (N.submatrix g id).det = 0
    rw [hc g, smul_zero]
  rw [h1, Matrix.det_one] at h2
  exact one_ne_zero h2

theorem matrix_linear_le_of_matrix_det_lem_44 {μ β : Type} [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
    (f : AbsoluteValue ℚ ℝ) (N : Matrix (μ ⊕ β) β ℚ) (e : β → μ ⊕ β) (coeff_ne_zero_of_val_lem : (N.submatrix e id).det ≠ 0)
    (hmax : ∀ g : β → μ ⊕ β, f (N.submatrix g id).det ≤ f (N.submatrix e id).det) (i : μ ⊕ β) (j : β) :
    f ((N i ᵥ* (N.submatrix e id)⁻¹) j) ≤ 1 := by
  set t := N i ᵥ* (N.submatrix e id)⁻¹
  have ht : t ᵥ* N.submatrix e id = N i := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr coeff_ne_zero_of_val_lem), Matrix.vecMul_one]
  have h_det_eq_hyp_6 : N.submatrix (Function.update e j i) id = (N.submatrix e id).updateRow j (N i) := by
    ext a b
    by_cases hab : a = j
    · subst hab; simp
    · simp [Function.update_of_ne hab, Matrix.updateRow_ne hab]
  have diff_det_eq_of_matrix_lem_6 : (N.submatrix (Function.update e j i) id).det = t j * (N.submatrix e id).det := by
    rw [h_det_eq_hyp_6, ← ht, Matrix.vecMul_eq_sum, Matrix.det_updateRow_sum, smul_eq_mul]
  have hpos : 0 < f (N.submatrix e id).det := f.pos coeff_ne_zero_of_val_lem
  have := hmax (Function.update e j i)
  rw [diff_det_eq_of_matrix_lem_6, map_mul] at this
  exact (mul_le_iff_le_one_left hpos).mp this

theorem matrix_linear_eventually_lem_138 {μ β : Type} [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
    (e : β → μ ⊕ β) (he : Function.Injective e) : ∃ τ : Equiv.Perm (μ ⊕ β), ∀ j, τ (Sum.inr j) = e j := by
  classical
  have hcard : card {a // a ∉ Set.range e} = card μ := by
    rw [Fintype.card_subtype_compl, Fintype.card_sum, Set.card_range_of_injective he]
    omega
  refine ⟨((Equiv.sumCongr (Fintype.equivOfCardEq hcard).symm (Equiv.ofInjective e he)).trans
    (Equiv.sumComm _ _)).trans (Equiv.sumCompl (· ∈ Set.range e)), fun j => ?_⟩
  simp [Equiv.sumCompl]

theorem sum_prop_of_matrix_lem_4 {ι β : Type} [Fintype ι] [Fintype β] (f : AbsoluteValue ℚ ℝ) (s : ℚ)
    (hs : ∀ (a : ℚ) (b t : β → ℚ), f a ≤ 1 → (∀ j, f (b j) ≤ 1) → (∀ j, f (t j) ≤ 1) →
      f (s⁻¹ * (a - ∑ j, t j * b j)) ≤ 1)
    (B : (ι → ℚ) → Prop) (M : Matrix ι ι ℚ) (hB : ∀ u, B u ↔ ∀ l, f ((u ᵥ* M) l) ≤ 1)
    (u : ι → ℚ) (v : β → ι → ℚ) (t : β → ℚ) (hu : B u) (core_arithmetic_eq_lem_15176 : ∀ j, B (v j)) (ht : ∀ j, f (t j) ≤ 1) :
    B (s⁻¹ • (u - ∑ j, t j • v j)) := by
  rw [hB] at hu ⊢
  intro l
  have h : (s⁻¹ • (u - ∑ j, t j • v j)) ᵥ* M = s⁻¹ • (u ᵥ* M - ∑ j, t j • (v j ᵥ* M)) := by
    simp only [← Matrix.vecMulLinear_apply, map_smul, map_sub, map_sum]
  rw [h]
  simpa [Finset.sum_apply, smul_eq_mul] using hs _ _ _ (hu l) (fun j => (hB _).mp (core_arithmetic_eq_lem_15176 j) l) ht

theorem matrix_linear_eq_of_matrix_lem_676 {m ι μ β : Type} [Fintype μ] [Fintype β] (C : Matrix m (μ ⊕ β) ℚ) (W : Matrix μ ι ℚ)
    (U : Matrix β ι ℚ) : C * fromRows W U = C.submatrix id Sum.inl * W + C.submatrix id Sum.inr * U := by
  ext a l
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem det_card_le_of_matrix_lem {ι κ μ β : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
    (f : AbsoluteValue ℚ ℝ) (s : ℚ) (hs0 : s ≠ 0)
    (hs : ∀ (a : ℚ) (b t : β → ℚ), f a ≤ 1 → (∀ j, f (b j) ≤ 1) → (∀ j, f (t j) ≤ 1) →
      f (s⁻¹ * (a - ∑ j, t j * b j)) ≤ 1)
    (B : (ι → ℚ) → Prop) (M : Matrix ι ι ℚ) (hB : ∀ u, B u ↔ ∀ l, f ((u ᵥ* M) l) ≤ 1)
    (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ) (A₁ A₂ : ℝ) (h_le_hyp_8158 : 0 ≤ A₁) (h_le_hyp_11122 : 0 ≤ A₂)
    (h₁ : ∀ (D' : Matrix β (κ ⊕ μ) ℚ) (D : Matrix β β ℚ), (∀ a, B ((D' * fromRows V W + D * U) a)) →
      f D.det ≤ A₁)
    (h₂ : ∀ (E' : Matrix μ κ ℚ) (E : Matrix μ μ ℚ), (∀ a, B ((E' * V + E * W) a)) → f E.det ≤ A₂)
    (C' : Matrix (μ ⊕ β) κ ℚ) (C : Matrix (μ ⊕ β) (μ ⊕ β) ℚ) (hC : ∀ a, B ((C' * V + C * fromRows W U) a)) :
    f C.det ≤ f s ^ card μ * A₂ * A₁ := by
  classical
  by_cases val_fld_5594 : C.det = 0
  · rw [val_fld_5594, map_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (f.nonneg s) _) h_le_hyp_11122) h_le_hyp_8158
  set N := C.submatrix id Sum.inr with hN
  set ConvexMeasureGenNs := C.submatrix id Sum.inl with h_step_hyp_9172
  obtain ⟨g, hg⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 C val_fld_5594
  obtain ⟨e, he⟩ := det_le_of_matrix_lem f N
  have hNe : (N.submatrix e id).det ≠ 0 := by
    intro h0
    apply hg
    have := he g
    rw [h0, map_zero] at this
    exact f.eq_zero.mp (le_antisymm this (f.nonneg _))
  have hinj : Function.Injective e := by
    intro j j' h_step_hyp_38906
    by_contra coeff_ne_zero_of_val_lem
    exact hNe (Matrix.det_zero_of_row_eq coeff_ne_zero_of_val_lem (by ext b; simp [h_step_hyp_38906]))
  obtain ⟨τ, hτ⟩ := matrix_linear_eventually_lem_138 e hinj
  set σ : μ → μ ⊕ β := fun k => τ (Sum.inl k) with hσ
  set Ne := N.submatrix e id with h_step_hyp_1882
  set T : Matrix μ β ℚ := N.submatrix σ id * Ne⁻¹ with hT'
  have hT : T * Ne = N.submatrix σ id := by
    rw [hT', Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hNe), Matrix.mul_one]
  set A := ConvexMeasureGenNs.submatrix σ id - T * ConvexMeasureGenNs.submatrix e id with hA
  have diff_det_eq_of_matrix_lem_6 : f C.det = f A.det * f Ne.det := by
    have hY : C.submatrix τ id = fromBlocks (ConvexMeasureGenNs.submatrix σ id) (N.submatrix σ id) (ConvexMeasureGenNs.submatrix e id) Ne := by
      ext (k | j) (k' | j') <;> simp [hσ, hτ, h_step_hyp_9172, hN, h_step_hyp_1882]
    have h_step_hyp_25244 : fromBlocks (1 : Matrix μ μ ℚ) (-T) 0 (1 : Matrix β β ℚ) * C.submatrix τ id =
        fromBlocks A 0 (ConvexMeasureGenNs.submatrix e id) Ne := by
      rw [hY, Matrix.fromBlocks_multiply]
      simp [hA, hT, sub_eq_add_neg]
    have h := congrArg Matrix.det h_step_hyp_25244
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_permute,
      Matrix.det_one, Matrix.det_one, one_mul, one_mul] at h
    have hsg : f ((Equiv.Perm.sign τ : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h' | h' <;> simp [h']
    rw [← map_mul, ← h, map_mul, hsg, one_mul]
  set R := C' * V + C * fromRows W U with hR'
  have hR : R = C' * V + ConvexMeasureGenNs * W + N * U := by rw [hR', matrix_linear_eq_of_matrix_lem_676, add_assoc]
  have h_step_hyp_29856 : ∀ {ρ : Type} (p : ρ → μ ⊕ β), R.submatrix p id =
      C'.submatrix p id * V + ConvexMeasureGenNs.submatrix p id * W + N.submatrix p id * U := by
    intro ρ p
    rw [hR]
    ext a l
    simp [Matrix.mul_apply]
  have hA₁ : f Ne.det ≤ A₁ := by
    refine h₁ (fromCols (C'.submatrix e id) (ConvexMeasureGenNs.submatrix e id)) Ne fun a => ?_
    have : fromCols (C'.submatrix e id) (ConvexMeasureGenNs.submatrix e id) * fromRows V W + Ne * U = R.submatrix e id := by
      rw [Matrix.fromCols_mul_fromRows, h_step_hyp_29856, h_step_hyp_1882]
    rw [this]
    exact hC (e a)
  have hA₂ : f A.det ≤ f s ^ card μ * A₂ := by
    have hE : (s⁻¹ • (C'.submatrix σ id - T * C'.submatrix e id)) * V + (s⁻¹ • A) * W =
        s⁻¹ • (R.submatrix σ id - T * R.submatrix e id) := by
      rw [h_step_hyp_29856, h_step_hyp_29856, ← hT]
      simp only [hA, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc, smul_sub, smul_add]
      abel
    have hball := h₂ _ _ fun k => by
      rw [hE]
      have hk : (s⁻¹ • (R.submatrix σ id - T * R.submatrix e id)) k =
          s⁻¹ • (R (σ k) - ∑ j, T k j • R (e j)) := by
        ext l
        simp [Matrix.mul_apply, Finset.sum_apply]
      rw [hk]
      refine sum_prop_of_matrix_lem_4 f s hs B M hB _ _ _ (hC _) (fun j => hC _) fun j => ?_
      exact matrix_linear_le_of_matrix_det_lem_44 f N e hNe he (σ k) j
    rw [Matrix.det_smul, map_mul, map_pow, map_inv₀] at hball
    have matrix_eq_lem_1888 : 0 < f s := f.pos hs0
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos matrix_eq_lem_1888 _)] at hball
    exact hball
  rw [diff_det_eq_of_matrix_lem_6]
  calc f A.det * f Ne.det ≤ (f s ^ card μ * A₂) * A₁ :=
        mul_le_mul hA₂ hA₁ (f.nonneg _) (mul_nonneg (pow_nonneg (f.nonneg s) _) h_le_hyp_11122)
    _ = f s ^ card μ * A₂ * A₁ := rfl

def tensorLiouvilleDef_6 (β : Type) [Fintype β] (w : Option Nat.Primes) : ℚ := w.elim ((card β : ℚ) + 1) fun _ => 1

def IsLogPrimeEqPred (μ β : Type) [Fintype μ] [Fintype β] (w : Option Nat.Primes) : ℝ :=
  w.elim ((card μ : ℝ) * Real.log ((card β : ℝ) + 1)) fun _ => 0

theorem exp_prime_abs_ne_zero_lem (β : Type) [Fintype β] (w : Option Nat.Primes) : tensorLiouvilleDef_6 β w ≠ 0 := by
  cases w with
  | none => simp only [tensorLiouvilleDef_6, Option.elim]; positivity
  | some q => simp [tensorLiouvilleDef_6]

theorem exp_eq_of_prime_lem (hP : MatrixLinearNs1664.MatrixLinearNs12.WittSubspaceNs188) (μ β : Type) [Fintype μ] [Fintype β] (w : Option Nat.Primes) :
    MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem w (tensorLiouvilleDef_6 β w) ^ card μ = Real.exp (IsLogPrimeEqPred μ β w) := by
  rw [hP.1]
  cases w with
  | none =>
    have h : (0 : ℝ) < (card β : ℝ) + 1 := by positivity
    simp only [tensorLiouvilleDef_6, IsLogPrimeEqPred, MatrixLinearNs1664.padicNormAbsPrimeDef, Option.elim]
    rw [Real.exp_nat_mul, Real.exp_log h]
    push_cast
    rw [abs_of_pos h]
  | some q => simp [tensorLiouvilleDef_6, IsLogPrimeEqPred, MatrixLinearNs1664.padicNormAbsPrimeDef]

theorem sum_le_of_fin_place_lem_10 {β : Type} [Fintype β] (f : AbsoluteValue ℚ ℝ) (hf : IsNonarchimedean f) (b : β → ℚ)
    (hb : ∀ j, f (b j) ≤ 1) : f (∑ j, b j) ≤ 1 :=
  Finset.sum_induction b (fun y => f y ≤ 1) (fun y z hy hz => (hf y z).trans (max_le hy hz))
    (by simp) fun j _ => hb j

theorem sum_le_of_prime_lem_14 (hP : MatrixLinearNs1664.MatrixLinearNs12.WittSubspaceNs188) (β : Type) [Fintype β] (w : Option Nat.Primes) (a : ℚ) (b t : β → ℚ)
    (ha : MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem w a ≤ 1) (hb : ∀ j, MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem w (b j) ≤ 1) (ht : ∀ j, MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem w (t j) ≤ 1) :
    MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem w ((tensorLiouvilleDef_6 β w)⁻¹ * (a - ∑ j, t j * b j)) ≤ 1 := by
  have val_prod_le_lem_4 : ∀ j, MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem w (t j * b j) ≤ 1 := fun j => by
    rw [map_mul]
    calc MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem w (t j) * MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem w (b j) ≤ 1 * 1 :=
          mul_le_mul (ht j) (hb j) ((MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem w).nonneg _) zero_le_one
      _ = 1 := one_mul 1
  cases w with
  | none =>
    set f := MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem none
    have hs : f (tensorLiouvilleDef_6 β none) = (card β : ℝ) + 1 := by
      rw [hP.1]
      simp only [tensorLiouvilleDef_6, MatrixLinearNs1664.padicNormAbsPrimeDef, Option.elim]
      push_cast
      exact abs_of_pos (by positivity)
    have hsum : f (∑ j, t j * b j) ≤ card β :=
      (f.sum_le _ _).trans ((Finset.sum_le_sum fun j _ => val_prod_le_lem_4 j).trans (by simp))
    have hab : f (a - ∑ j, t j * b j) ≤ (card β : ℝ) + 1 := by
      rw [sub_eq_add_neg]
      refine (f.add_le _ _).trans ?_
      rw [f.map_neg]
      linarith
    rw [map_mul, map_inv₀, hs, inv_mul_le_iff₀ (by positivity)]
    linarith
  | some q =>
    have hf := hP.2.1 q
    simp only [tensorLiouvilleDef_6, Option.elim, inv_one, one_mul]
    rw [sub_eq_add_neg]
    refine (hf _ _).trans (max_le ha ?_)
    rw [(MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem (some q)).map_neg]
    exact sum_le_of_fin_place_lem_10 _ hf _ val_prod_le_lem_4

end MatrixLinearNs676

open MatrixLinearNs676 in
theorem matrix_linear_eq_lem_6716 : MatrixLinearNs676 := by
  intro hP hB ι κ μ β _ _ _ _ _ _ x V W U G G' hx _ hG hG'
  classical
  obtain ⟨o, ho, h_ne_zero_hyp_72, h₁⟩ := hG
  obtain ⟨o', ho', h_step_hyp_37644, h₂⟩ := hG'
  obtain ⟨⟨M, -, hM⟩, -⟩ := hB ι x hx
  have h_step_hyp_22378 : (Function.support (IsLogPrimeEqPred μ β)).Finite := by
    refine (Set.finite_singleton none).subset fun w hw => ?_
    cases w with
    | none => rfl
    | some q => exact absurd rfl hw
  have h_supp_eq_hyp_58 : (Function.support fun w => o w + o' w).Finite :=
    (ho.union ho').subset (Function.support_add _ _)
  refine ⟨fun w => o w + o' w - IsLogPrimeEqPred μ β w, (h_supp_eq_hyp_58.union h_step_hyp_22378).subset (Function.support_sub _ _), ?_, ?_⟩
  · rw [finsum_sub_distrib h_supp_eq_hyp_58 h_step_hyp_22378, finsum_add_distrib ho ho',
      finsum_eq_single (IsLogPrimeEqPred μ β) none fun w hw => by cases w with | none => exact absurd rfl hw | some q => rfl]
    have diff_on_diff_exists_lem_8 : Real.log ((card β : ℝ) + 1) ≤ card β := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (card β : ℝ) + 1 by positivity)
      linarith
    have hμ : (card μ : ℝ) * Real.log ((card β : ℝ) + 1) ≤ card μ * card β :=
      mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)
    simp only [IsLogPrimeEqPred, Option.elim]
    push_cast
    have h0 : (0 : ℝ) ≤ card κ := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ card μ := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ card β := Nat.cast_nonneg _
    nlinarith
  · intro w C' C hC
    have key := det_card_le_of_matrix_lem (MatrixLinearNs1664.MatrixLinearNs12.norm_iff_lem w) (tensorLiouvilleDef_6 β w) (exp_prime_abs_ne_zero_lem β w) (sum_le_of_prime_lem_14 hP β w) (WittSubspaceNs514 w 1 x) (M w)
      (fun u => by rw [(hM w).2 u]; simp only [hP.1]) V W U (Real.exp (-o w)) (Real.exp (-o' w))
      (Real.exp_pos _).le (Real.exp_pos _).le (fun D' D h => (hP.1 w _).le.trans (h₁ w D' D h))
      (fun E' E h => (hP.1 w _).le.trans (h₂ w E' E h)) C' C hC
    rw [exp_eq_of_prime_lem hP, hP.1] at key
    refine key.trans (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

end Arithmetic2.V.SharpForm
