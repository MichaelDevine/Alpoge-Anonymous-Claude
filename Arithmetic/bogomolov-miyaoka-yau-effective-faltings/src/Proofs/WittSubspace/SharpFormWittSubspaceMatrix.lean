module
public import Proofs.MatrixLinear.SharpFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Arithmetic2.V.SharpForm.PolynomialRingsSizedNs
open Fintype (card)

namespace WittSubspaceNs1070

private lemma witt_subspace_prop_of_matrix_exp_lem (hPL : MatrixLinearNs12.WittSubspaceNs188) {ι A : Type} [Fintype A] (x : ι → ℚ)
    (V : Matrix A ι ℚ) (U₁ : Matrix Unit ι ℚ) (h_eq_hyp_6220 : ℚ) (Λ : ℝ) (h_ne_zero_hyp_728 : h_eq_hyp_6220 ≠ 0)
    (hS : CombinatoricsGraphNs1036 x (fromRows V U₁) (Real.exp (-Λ)) (Sum.elim 0 fun _ => h_eq_hyp_6220)) : MatrixLinearAlgebraNs2 x V U₁ Λ := by
  classical
  have habs : ∀ w t, padicNormAbsPrimeDef w t = MatrixLinearNs12.norm_iff_lem w t := fun w t => (hPL.1 w t).symm
  have hfin := (hPL.2.2 h_eq_hyp_6220 h_ne_zero_hyp_728).1
  have h_prod_hyp_16 : (Function.support fun w : Option Nat.Primes => w.elim Λ fun _ => (0 : ℝ)).Finite :=
    (Set.finite_singleton none).subset fun w hw => by cases w <;> simp_all
  refine ⟨fun w => Real.log (padicNormAbsPrimeDef w h_eq_hyp_6220) + w.elim Λ fun _ => 0, ?_, ?_, ?_⟩
  · refine (hfin.union h_prod_hyp_16).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hw (show Real.log (padicNormAbsPrimeDef w h_eq_hyp_6220) + _ = 0 by rw [hc.1, hc.2, add_zero])
  · rw [finsum_add_distrib hfin h_prod_hyp_16, (hPL.2.2 h_eq_hyp_6220 h_ne_zero_hyp_728).2.1,
      finsum_eq_single _ none fun w hw => by cases w <;> simp_all]
    simp
  · intro w C' C hball
    have core_arithmetic_eq_lem_15176 : Sum.elim (C' ()) (fun _ => C () ()) ᵥ* fromRows V U₁ = (C' * V + C * U₁) () := by
      funext l
      simp [vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
    have hS' := hS w _ (by rw [core_arithmetic_eq_lem_15176]; exact hball ())
    have h_eq_hyp_2950 : Sum.elim (C' ()) (fun _ => C () ()) ⬝ᵥ Sum.elim (0 : A → ℚ) (fun _ : Unit => h_eq_hyp_6220) =
        C () () * h_eq_hyp_6220 := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [h_eq_hyp_2950, habs, map_mul, ← habs, ← habs] at hS'
    have hpos : 0 < padicNormAbsPrimeDef w h_eq_hyp_6220 := by rw [habs]; exact (MatrixLinearNs12.norm_iff_lem w).pos h_ne_zero_hyp_728
    have matrix_linear_eq_lem_5150 : Real.exp (-(Real.log (padicNormAbsPrimeDef w h_eq_hyp_6220) + w.elim Λ fun _ => 0)) =
        Real.exp (-(w.elim Λ fun _ => 0)) / padicNormAbsPrimeDef w h_eq_hyp_6220 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, div_eq_mul_inv,
        mul_comm]
    rw [det_unique, matrix_linear_eq_lem_5150, le_div_iff₀ hpos]
    refine hS'.trans (le_of_eq ?_)
    cases w <;> simp

private lemma witt_subspace_prop_of_prime_lem_6 (core_arithmetic_eq_lem_21894 : MatrixLinearStruct192) (hPL : MatrixLinearNs12.WittSubspaceNs188) (hR : MvpolyPolySumStruct8)
    (h_nat_deg_eq_hyp_30 : PrimeAbsSumStruct) {𝒢 : Germ ℚ} {a X L R r c : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → 𝒢.K} {f₀ g₀ : κ → 𝒢.K}
    {b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K} {ϑ : ℚ} {Λ : ℝ} {S : Finset Nat.Primes}
    (hsa : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) (polynomial_rings_lt_lem_106 : 1 ≤ a) (h_le_hyp_4022 : 𝒢.SchemesCurvesNs180 a X L 0)
    (val_fld_5668 : 𝒢.SchemesCurvesNs180 a X (L + 1 + sumDef_256 a 1) 2) (hU : 𝒢.WittSubspaceNs36 a X L f) (h_step_hyp_46974 : 𝒢.WittSubspaceNs64 X L b)
    (h_step_hyp_18118 : CoreArithmeticNs3768 f₀ g₀ b) (h_step_hyp_14068 : 0 < R) (w : Option Nat.Primes) (I : κ → ι) (γ : κ → 𝒢.K)
    (h_step_hyp_29266 : ∀ x, sumDef_378 (f ∘ I) γ (b x) = sumDef_378 f₀ g₀ (b x)) (matrix_linear_mem_lem_1702 : IsAbsSumEqZeroPred6 R f γ)
    (hγ : ∀ i, 𝒢.MatrixLinearNs2330 X L (γ i) ∧ (padicNormAbsPrimeDef w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R)
    (e e' : Fin r ⊕ Fin c → ℚ)
    (hu : WittSubspaceNs514 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e x • b (.inl x)) (f l)))
    (hu' : WittSubspaceNs514 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e' x • b (.inl x)) (f l))) :
    padicNormAbsPrimeDef w (ϑ * 𝒢.z.val (sumDef_378 f₀ g₀ ⁅∑ x, e x • b (.inl x), ∑ x, e' x • b (.inl x)⁆)) ≤
      Real.exp (w.elim (-Λ + Real.log (2 * card κ))
        fun q => if q ∈ S then Real.log (q : ℕ) else 0) := by
  classical
  have hX1 : 1 ≤ X := by omega
  have habs : ∀ w t, padicNormAbsPrimeDef w t = MatrixLinearNs12.norm_iff_lem w t := fun w t => (hPL.1 w t).symm
  have hL2 : 𝒢.SchemesCurvesNs180 a X L 2 := matrix_linear_prop_lem_1478 val_fld_5668 h_lt_hyp_154 (by omega)
  have h_step_hyp_6868 : ∀ x j, 𝒢.MatrixLinearNs2330 X L (b x (𝒢.T j)) := h_step_hyp_46974.2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hU.2 l).1.1
  have core_arithmetic_eq_zero_lem_46 : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hU.2 l).2
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => matrix_linear_mem_lem_2058 (hfA l) (core_arithmetic_eq_zero_lem_46 l)
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (witt_subspace_prop_lem_768 hR hL2 (hU.2 l).1 (h_step_hyp_6868 x)).1
  set D := ∑ x, e x • b (.inl x) with hD
  set D' := ∑ x, e' x • b (.inl x) with hD'
  have h_step_hyp_63082 : ∀ e : Fin r ⊕ Fin c → ℚ,
      ∑ x, e x • b (.inl x) ∈ Submodule.span 𝒢.K (Set.range b) := fun e =>
    Submodule.sum_mem _ fun x _ => by
      rw [matrix_linear_eq_lem_9468]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have h_step_hyp_62832 : ∀ e : Fin r ⊕ Fin c → ℚ, sumDef_378 f₀ g₀ (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [sum_mem_lem_1346]
    exact Finset.sum_eq_zero fun x _ => by rw [matrix_linear_eq_lem_9254, h_step_hyp_18118.kernel, mul_zero]
  have h_step_hyp_3564 : sumDef_378 (f ∘ I) γ (b (.inr ())) ≠ 0 := by rw [h_step_hyp_29266]; exact h_step_hyp_18118.ne_zero
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_step_hyp_3564
  have h_mem_hyp_1718 : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1.1
  have hv1 : 𝒢.z.val (γ i₁) ≠ 0 := polynomial_rings_ne_zero_lem_4 hR h_le_hyp_4022 (hγ i₁).1 (left_ne_zero_of_mul hi₁)
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => padicNormAbsPrimeDef w (𝒢.z.val (γ i)))
    ⟨i₁, Finset.mem_univ _⟩
  have h_lt_hyp_106 : 0 < padicNormAbsPrimeDef w (𝒢.z.val (γ l)) :=
    (show 0 < padicNormAbsPrimeDef w (𝒢.z.val (γ i₁)) by rw [habs]; exact (MatrixLinearNs12.norm_iff_lem w).pos hv1).trans_le
      (hl i₁ (Finset.mem_univ _))
  have h_step_hyp_914 : 𝒢.z.val (γ l) ≠ 0 := fun h => by
    rw [h, habs, map_zero] at h_lt_hyp_106
    exact lt_irrefl _ h_lt_hyp_106
  have h_ne_zero_hyp_1462 : γ l ≠ 0 := fun h => h_step_hyp_914 (by rw [h, artin_galois_eq_zero_lem_6])
  have h_mem_hyp_3440 : (γ l)⁻¹ ∈ 𝒢.z.A := matrix_linear_mem_lem_2058 (h_mem_hyp_1718 l) h_step_hyp_914
  set g' : κ → 𝒢.K := fun i => γ i / γ l with hg'
  have h_step_hyp_26652 : ∀ i, 𝒢.MatrixLinearNs2330 X (L + 1 + sumDef_256 a 1) (g' i) := fun i => by
    simp only [g', div_eq_mul_inv]
    exact matrix_linear_prop_lem_2382 hR hsa (by omega) hX polynomial_rings_lt_lem_106 (polynomial_rings_le_lem_1544 hX1 le_rfl (by omega) (hγ i).1)
      (matrix_linear_ne_zero_lem_680 hR h_le_hyp_4022 (hγ l).1)
  have h_mem_hyp_3992 : ∀ i, g' i ∈ 𝒢.z.A := fun i => (h_step_hyp_26652 i).1
  have h_step_hyp_2960 : ∀ x i, b x (g' i) ∈ 𝒢.z.A := fun x i =>
    (witt_subspace_prop_lem_768 hR val_fld_5668 (h_step_hyp_26652 i) fun j => polynomial_rings_le_lem_1544 hX1 le_rfl (by omega) (h_step_hyp_6868 x j)).1
  have h_step_hyp_42844 : ∀ i, 𝒢.z.val (g' i) = 𝒢.z.val (γ i) / 𝒢.z.val (γ l) := fun i => by
    simp only [g', div_eq_mul_inv]
    rw [artin_galois_mem_lem_24 (h_mem_hyp_1718 i) h_mem_hyp_3440, abs_ne_zero_lem (h_mem_hyp_1718 l) h_mem_hyp_3440]
  have h_eq_hyp_986 : ∀ (e : Fin r ⊕ Fin c → ℚ) i, (∑ x, e x • b (.inl x)) (g' i) ∈ 𝒢.z.A := fun e i =>
    (sum_mem_lem_398 e (fun x => b (.inl x)) fun x => h_step_hyp_2960 _ i).1
  have hDf : ∀ (e : Fin r ⊕ Fin c → ℚ) l, (∑ x, e x • b (.inl x)) (f l) ∈ 𝒢.z.A := fun e l =>
    (sum_mem_lem_398 e (fun x => b (.inl x)) fun x => hbf _ l).1
  have h_mem_hyp_2074 : ∀ d ∈ Submodule.span 𝒢.K (Set.range b), sumDef_378 (f ∘ I) γ d = sumDef_378 f₀ g₀ d :=
    fun d hd => matrix_linear_eq_of_submodule_lem_28 _ _ _ _ b h_step_hyp_29266 hd
  have det_exists_lem_30 : ∀ e : Fin r ⊕ Fin c → ℚ, sumDef_378 (f ∘ I) g' (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [matrix_linear_eq_lem_11814, h_mem_hyp_2074 _ (h_step_hyp_63082 e), h_step_hyp_62832, mul_zero]
  have h_eq_hyp_322 : sumDef_378 f₀ g₀ ⁅D, D'⁆ = γ l * submoduleSumDef_2 (f ∘ I) g' D D' := by
    rw [← core_arithmetic_eq_lem_21894 𝒢.K κ (f ∘ I) g' D D' (det_exists_lem_30 _) (det_exists_lem_30 _), matrix_linear_eq_lem_11814,
      h_mem_hyp_2074 _ (h_step_hyp_18118.val_fld_5888 D (h_step_hyp_63082 _) D' (h_step_hyp_63082 _)), ← mul_assoc, mul_inv_cancel₀ h_ne_zero_hyp_1462,
      one_mul]
  obtain ⟨h_step_hyp_12200, h_step_hyp_58802⟩ := sum_mem_lem_1174 (f ∘ I) g' D D' (h_eq_hyp_986 _) (h_eq_hyp_986 _) (fun i => hDf _ _)
    (fun i => hDf _ _) (fun i => hfA _) (fun i => hfi _)
  have h_step_hyp_3412 : ∀ i, padicNormAbsPrimeDef w (𝒢.z.val (g' i)) ≤ 1 := fun i => by
    rw [h_step_hyp_42844, habs, map_div₀, ← habs, ← habs]
    exact div_le_one_of_le₀ (hl i (Finset.mem_univ _)) h_lt_hyp_106.le
  have hk : ∀ e : Fin r ⊕ Fin c → ℚ, ∑ i, 𝒢.z.val (g' i) *
      (𝒢.z.val ((∑ x, e x • b (.inl x)) (f (I i))) / 𝒢.z.val (f (I i))) = 0 := fun e => by
    have := sum_eq_lem_1038 (f ∘ I) g' _ h_mem_hyp_3992 (fun i => hDf e _) (fun i => hfA _) (fun i => hfi _)
    rw [det_exists_lem_30, artin_galois_eq_zero_lem_6] at this
    exact this.symm
  have artin_galois_eq_lem_4258 : ∀ n : κ → ℤ,
      𝒢.z.val (∑ i, (n i : 𝒢.K) * g' i) = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) := fun n => by
    rw [(sum_mem_lem_4 Finset.univ fun i => (matrix_linear_mem_lem_1826 (n i) (h_mem_hyp_3992 i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (matrix_linear_mem_lem_1826 (n i) (h_mem_hyp_3992 i)).2
  have h_step_hyp_1336 : ∀ (n : κ → ℤ) (e : Fin r ⊕ Fin c → ℚ),
      𝒢.z.val ((∑ x, e x • b (.inl x)) (∑ i, (n i : 𝒢.K) * g' i)) =
      ∑ i, (n i : ℚ) * 𝒢.z.val ((∑ x, e x • b (.inl x)) (g' i)) := fun n e => by
    rw [map_sum]
    simp only [matrix_linear_eq_lem_10628]
    rw [(sum_mem_lem_4 Finset.univ fun i => (matrix_linear_mem_lem_1826 (n i) (h_eq_hyp_986 e i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (matrix_linear_mem_lem_1826 (n i) (h_eq_hyp_986 e i)).2
  have h_step_hyp_26864 : ∀ n : κ → ℤ, (∀ i, |n i| ≤ R) →
      (∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) = 0 ∧ ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) = 0) ∨
        ∃ l', (𝒢.z.val ∘ f) l' = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) ∧
          𝒢.z.val (D (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) ∧
          𝒢.z.val (D' (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) := fun n hn => by
    rcases matrix_linear_mem_lem_1702 l n hn with h0 | ⟨l', hl'⟩
    · have h_deriv_hyp_28 : ∑ i, (n i : 𝒢.K) * g' i = 0 := h0
      left
      refine ⟨?_, ?_⟩
      · rw [← h_step_hyp_1336 n e, h_deriv_hyp_28, map_zero, artin_galois_eq_zero_lem_6]
      · rw [← h_step_hyp_1336 n e', h_deriv_hyp_28, map_zero, artin_galois_eq_zero_lem_6]
    · have h_step_hyp_2158 : f l' = ∑ i, (n i : 𝒢.K) * g' i := hl'
      right
      exact ⟨l', by simp only [Function.comp_apply]; rw [h_step_hyp_2158, artin_galois_eq_lem_4258], by rw [h_step_hyp_2158, h_step_hyp_1336],
        by rw [h_step_hyp_2158, h_step_hyp_1336]⟩
  have h_ne_zero_hyp_1932 := h_nat_deg_eq_hyp_30 ι κ w R (𝒢.z.val ∘ f) _ _ I (fun i => 𝒢.z.val (g' i))
    (fun i => 𝒢.z.val (D (g' i))) (fun i => 𝒢.z.val (D' (g' i))) h_step_hyp_14068 core_arithmetic_eq_zero_lem_46 hu hu' h_step_hyp_3412
    (hk e) (hk e') h_step_hyp_26864
  rw [h_eq_hyp_322, artin_galois_mem_lem_24 (h_mem_hyp_1718 l) h_step_hyp_12200, h_step_hyp_58802, ← mul_assoc, habs, map_mul, ← habs, ← habs]
  have h1 := (hγ l).2.1
  have hn1 : 0 ≤ padicNormAbsPrimeDef w (ϑ * 𝒢.z.val (γ l)) := by rw [habs]; exact (MatrixLinearNs12.norm_iff_lem w).nonneg _
  have hn2 : 0 ≤ padicNormAbsPrimeDef w (∑ i,
      (𝒢.z.val (D' (g' i)) * (𝒢.z.val (D ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)) -
      𝒢.z.val (D (g' i)) * (𝒢.z.val (D' ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)))) := by
    rw [habs]; exact (MatrixLinearNs12.norm_iff_lem w).nonneg _
  cases w with
  | none =>
    have h_le_hyp_5262 : (0 : ℝ) < 2 * card κ := by
      have : 0 < card κ := Fintype.card_pos_iff.mpr ⟨l⟩
      positivity
    refine (mul_le_mul h1 h_ne_zero_hyp_1932 hn2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [Option.elim]
    rw [Real.exp_add, Real.exp_log h_le_hyp_5262]
  | some q =>
    refine (mul_le_mul h1 h_ne_zero_hyp_1932 hn2 zero_le_one).trans ?_
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
    simp only [Option.elim, one_mul]
    by_cases h_mem_hyp_2486 : q ∈ S
    · simp only [h_mem_hyp_2486, ite_true, Real.exp_log (show (0 : ℝ) < ((q : ℕ) : ℝ) by positivity)]
      split_ifs
      · exact polynomial_rings_eq_lem_774
      · exact le_rfl
    · simp only [h_mem_hyp_2486, ite_false, Real.exp_zero]
      split_ifs with hc
      · exact le_rfl
      · exact absurd (fun i => (hγ i).2.2 q h_mem_hyp_2486) hc

private lemma artin_galois_le_lem_2796 (a r c k : ℕ) (Λ T : ℝ) (hk : k ≤ a) (h_lt_hyp_660 : 0 < k)
    (hrc : r + c + 1 ≤ a) :
    ((c : ℝ) / 2 + 1) * Λ - c / 2 * T - 9 * ((a : ℝ) + 1) ^ 2 ≤
      Λ + (-((c : ℝ) / 2 * (-Λ + Real.log (2 * (k : ℝ)) + T)) - (c : ℝ) ^ 2) -
        4 * ((r + c + 1 + 1 : ℕ) : ℝ) ^ 2 := by
  have hk' : (k : ℝ) ≤ a := by exact_mod_cast hk
  have h_le_hyp_2100 : (r : ℝ) + c + 1 ≤ a := by exact_mod_cast hrc
  have hkp : (0 : ℝ) < k := by exact_mod_cast h_lt_hyp_660
  have diff_on_diff_exists_lem_8 : Real.log (2 * k) ≤ 2 * k :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have e1 : (c : ℝ) / 2 * Real.log (2 * k) ≤ c * a :=
    calc (c : ℝ) / 2 * Real.log (2 * k)
        ≤ c / 2 * (2 * k) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
      _ = c * k := by ring
      _ ≤ c * a := mul_le_mul_of_nonneg_left hk' hc0
  have e2 : (c : ℝ) * a ≤ (a + 1) ^ 2 := by nlinarith
  have matrix_linear_eq_lem_9940 : (c : ℝ) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  have matrix_linear_eq_lem_662 : ((r : ℝ) + c + 1 + 1) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  push_cast
  nlinarith [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]

end WittSubspaceNs1070

open WittSubspaceNs1070 in
theorem witt_subspace_eq_lem_1968 : WittSubspaceNs1070 := by
  intro core_arithmetic_eq_lem_21894 hPL h_mem_hyp_440 h_le_hyp_7698 hR h_finrank_le_hyp_46 h_nat_deg_eq_hyp_30 𝒢 a X L R r c ι κ _ _ f f₀ g₀ b ϑ Λ S h_step_hyp_47454 hU hU₀ hg₀ h_step_hyp_46974
    h_step_hyp_15964 h_step_hyp_18118 val_fld_2606 h_step_hyp_14068 h_step_hyp_47336 h_step_hyp_48474
  classical
  obtain ⟨hsa, h_lt_hyp_154, hX, -⟩ := id h_step_hyp_47454
  have h_step_hyp_592 : sumDef_378 f₀ g₀ (b (.inr ())) ≠ 0 := h_step_hyp_18118.ne_zero
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_step_hyp_592
  have hκ : card κ ≤ a := hU₀.1
  have h_lt_hyp_1132 : 0 < card κ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have polynomial_rings_lt_lem_106 : 1 ≤ a := by omega
  have hc1 : 1000 ≤ sumDef_256 a 1 := by simp only [sumDef_256, pow_one]; omega
  have norm_le_lem_26 : sumDef_256 a 2 = sumDef_256 a 1 * sumDef_256 a 1 := by simp [sumDef_256]; ring
  have h_eq_hyp_1426 : sumDef_256 a 4 = sumDef_256 a 1 * sumDef_256 a 1 * (sumDef_256 a 1 * sumDef_256 a 1) := by simp [sumDef_256]; ring
  have hc0 : sumDef_256 a 0 = 1 := polynomial_rings_eq_lem_1754 a
  have h_step_hyp_33862 : ∀ M k, a ≤ M → M + sumDef_256 a k ≤ L + sumDef_256 a 4 → 𝒢.SchemesCurvesNs180 a X M k := fun M k ha hle =>
    matrix_linear_prop_lem_1478 h_step_hyp_47454 ha hle
  have h_eq_hyp_6070 : sumDef_256 a 1 * sumDef_256 a 1 * 4 ≤ sumDef_256 a 1 * sumDef_256 a 1 * (sumDef_256 a 1 * sumDef_256 a 1) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have h_le_hyp_5128 : sumDef_256 a 1 ≤ sumDef_256 a 1 * sumDef_256 a 1 := Nat.le_mul_of_pos_left _ (by omega)
  set N := L + sumDef_256 a 2 + 4 * sumDef_256 a 1 with hN
  have hN2 : 𝒢.SchemesCurvesNs180 a X N 2 := h_step_hyp_33862 N 2 (by omega) (by rw [hN, norm_le_lem_26, h_eq_hyp_1426]; nlinarith)
  have h_ne_zero_hyp_1684 : 𝒢.SchemesCurvesNs180 a X (N + sumDef_256 a 2) 0 :=
    h_step_hyp_33862 _ 0 (by omega) (by rw [hN, hc0, norm_le_lem_26, h_eq_hyp_1426]; nlinarith)
  have val_fld_4070 : 𝒢.SchemesCurvesNs180 a X N 0 := h_step_hyp_33862 _ 0 (by omega) (by rw [hN, hc0, norm_le_lem_26, h_eq_hyp_1426]; nlinarith)
  have hL2 : 𝒢.SchemesCurvesNs180 a X L 2 := h_step_hyp_33862 L 2 h_lt_hyp_154 (by rw [norm_le_lem_26, h_eq_hyp_1426]; nlinarith)
  have h_le_hyp_4022 : 𝒢.SchemesCurvesNs180 a X L 0 := h_step_hyp_33862 L 0 h_lt_hyp_154 (by rw [hc0, h_eq_hyp_1426]; nlinarith)
  have val_fld_5668 : 𝒢.SchemesCurvesNs180 a X (L + 1 + sumDef_256 a 1) 2 := h_step_hyp_33862 _ 2 (by omega) (by rw [norm_le_lem_26, h_eq_hyp_1426]; nlinarith)
  have h_step_hyp_6868 : ∀ x j, 𝒢.MatrixLinearNs2330 X L (b x (𝒢.T j)) := h_step_hyp_46974.2
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (witt_subspace_prop_lem_768 hR hL2 (hU.2 l).1 (h_step_hyp_6868 x)).1
  have h_step_hyp_24924 : ∀ i, 𝒢.MatrixLinearNs2330 X L (f₀ i) := fun i => (hU₀.2 i).1
  have hcard : r + c + 1 ≤ a := by
    have := h_step_hyp_15964.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at this
    exact this.trans hU.1
  set x : ι → ℚ := 𝒢.z.val ∘ f with hx
  set V := 𝒢.polynomial_rings_eq_lem_4394 (b ∘ .inl ∘ .inl) f with hV
  set W := 𝒢.polynomial_rings_eq_lem_4394 (b ∘ .inl ∘ .inr) f with hW
  set U₁ := 𝒢.polynomial_rings_eq_lem_4394 (b ∘ .inr) f with hU₁
  have hrows : 𝒢.polynomial_rings_eq_lem_4394 b f = fromRows (fromRows V W) U₁ := by
    ext ((j | j) | j) l <;> rfl
  have htarget : 𝒢.polynomial_rings_eq_lem_4394 (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f = fromRows W U₁ := by
    ext (j | j) l <;> rfl
  have h_step_hyp_3692 : 𝒢.MatrixLinearNs2330 X N (sumDef_378 f₀ g₀ (b (.inr ()))) :=
    matrix_linear_prop_lem_1636 hR hsa h_lt_hyp_154 hX polynomial_rings_lt_lem_106 hκ hL2 h_step_hyp_24924 hg₀ (h_step_hyp_6868 _)
  have h_step_hyp_42630 : ϑ * 𝒢.z.val (sumDef_378 f₀ g₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero val_fld_2606 (polynomial_rings_ne_zero_lem_4 hR val_fld_4070 h_step_hyp_3692 h_step_hyp_592)
  have h_step_hyp_32668 : MatrixLinearAlgebraNs2 x (fromRows V W) U₁ Λ := by
    refine witt_subspace_prop_of_matrix_exp_lem hPL x _ U₁ _ Λ h_step_hyp_42630 ?_
    have hθ : (fun x => ϑ * 𝒢.z.val (sumDef_378 f₀ g₀ (b x))) =
        Sum.elim (0 : Fin r ⊕ Fin c → ℚ) fun _ => ϑ * 𝒢.z.val (sumDef_378 f₀ g₀ (b (.inr ()))) := by
      funext y
      rcases y with y | y
      · simp [h_step_hyp_18118.kernel, artin_galois_eq_zero_lem_6]
      · rfl
    rw [← hrows, ← hθ]
    exact h_step_hyp_47336
  obtain ⟨CoreArithmeticNs1920, h_step_hyp_15548⟩ : ∃ CoreArithmeticNs1920 : Matrix (Fin c) (Fin c) 𝒢.K,
      CoreArithmeticNs1920 = Matrix.of fun i j => sumDef_378 f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := ⟨_, rfl⟩
  have h_step_hyp_56810 : ∀ i j, 𝒢.MatrixLinearNs2330 X N (CoreArithmeticNs1920 i j) := fun i j => by
    rw [h_step_hyp_15548, of_apply, core_arithmetic_eq_lem_21894 𝒢.K κ f₀ g₀ _ _ (h_step_hyp_18118.kernel _) (h_step_hyp_18118.kernel _)]
    exact matrix_linear_prop_lem_2418 hR hsa h_lt_hyp_154 hX polynomial_rings_lt_lem_106 hκ hL2 h_step_hyp_24924 hg₀ (h_step_hyp_6868 _) (h_step_hyp_6868 _)
  have h_mem_hyp_3586 : ∀ i j, CoreArithmeticNs1920 i j ∈ 𝒢.z.A := fun i j => (h_step_hyp_56810 i j).1
  have h_det_hyp_34 := ((h_finrank_le_hyp_46 ℚ 𝒢 a X N hN2).2.1 (Fin c) CoreArithmeticNs1920 (by simp only [Fintype.card_fin]; omega) h_step_hyp_56810).1
  have h_det_ne_zero_hyp_36 : 𝒢.z.val CoreArithmeticNs1920.det ≠ 0 := polynomial_rings_ne_zero_lem_4 hR h_ne_zero_hyp_1684 h_det_hyp_34 (by rw [h_step_hyp_15548]; exact h_step_hyp_18118.lin_indep_det_exists_of_matrix_lem)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin c) (Fin c) ℚ, B = Matrix.of fun i j => ϑ * 𝒢.z.val (CoreArithmeticNs1920 i j) :=
    ⟨_, rfl⟩
  have h_det_le_hyp_12 : B.det ≠ 0 := by
    have : B = ϑ • CoreArithmeticNs1920.map 𝒢.z.val := by ext i j; simp [hB]
    rw [this, det_smul, ← det_mem_of_matrix_lem_30 CoreArithmeticNs1920 h_mem_hyp_3586]
    exact mul_ne_zero (pow_ne_zero _ val_fld_2606) h_det_ne_zero_hyp_36
  have abelianHeightsDef_556 : ∀ (matrix_linear_eq_lem_2250 : Fin r → ℚ) (y : Fin c → ℚ),
      matrix_linear_eq_lem_2250 ᵥ* V + y ᵥ* W = fun l => 𝒢.z.val ((∑ x, Sum.elim matrix_linear_eq_lem_2250 y x • b (.inl x)) (f l)) := by
    intro matrix_linear_eq_lem_2250 y
    funext l
    rw [(sum_mem_lem_398 (Sum.elim matrix_linear_eq_lem_2250 y) (fun x => b (.inl x)) fun x => hbf _ l).2]
    simp [hV, hW, Germ.polynomial_rings_eq_lem_4394, vecMul, dotProduct, Fintype.sum_sum_type]
  have h_step_hyp_39752 : ∀ (matrix_linear_eq_lem_2250 h_step_hyp_19446 : Fin r → ℚ) (y y' : Fin c → ℚ), y ⬝ᵥ B *ᵥ y' =
      ϑ * 𝒢.z.val (sumDef_378 f₀ g₀
        ⁅∑ x, Sum.elim matrix_linear_eq_lem_2250 y x • b (.inl x), ∑ x, Sum.elim h_step_hyp_19446 y' x • b (.inl x)⁆) := by
    intro matrix_linear_eq_lem_2250 h_step_hyp_19446 y y'
    have h1 : ∀ i, (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * CoreArithmeticNs1920 i j)) ∈ 𝒢.z.A ∧
        𝒢.z.val (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * CoreArithmeticNs1920 i j)) =
          ∑ j, y i * (y' j * 𝒢.z.val (CoreArithmeticNs1920 i j)) := fun i => by
      obtain ⟨hm, core_arithmetic_eq_lem_15176⟩ := sum_mem_lem_4 Finset.univ fun j =>
        (matrix_linear_mem_lem_1884 (y i) (matrix_linear_mem_lem_1884 (y' j) (h_mem_hyp_3586 i j)).1).1
      refine ⟨hm, core_arithmetic_eq_lem_15176.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      rw [(matrix_linear_mem_lem_1884 _ (matrix_linear_mem_lem_1884 (y' j) (h_mem_hyp_3586 i j)).1).2,
        (matrix_linear_mem_lem_1884 _ (h_mem_hyp_3586 i j)).2]
    have hM : ∀ i j, CoreArithmeticNs1920 i j = sumDef_378 f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := fun i j => by
      rw [h_step_hyp_15548, of_apply]
    rw [sum_eq_lem_1684 f₀ g₀ b h_step_hyp_18118.radical]
    simp only [← hM]
    rw [(sum_mem_lem_4 Finset.univ fun i => (h1 i).1).2, Finset.sum_congr rfl fun i _ => (h1 i).2, hB]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  set matrixMatrixDef_114 : Option Nat.Primes → ℝ := fun w =>
    w.elim (-Λ + Real.log (2 * card κ)) fun q => if q ∈ S then Real.log (q : ℕ) else 0 with h_step_hyp_36460
  have h_supp_eq_hyp_62 : (Function.support (matrixMatrixDef_114 ∘ some)).Finite :=
    S.finite_toSet.subset fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [h_step_hyp_36460, h'])
  have h_supp_eq_hyp_14 : (Function.support matrixMatrixDef_114).Finite := by
    refine ((h_supp_eq_hyp_62.image some).union (Set.finite_singleton none)).subset fun w hw => ?_
    cases w with
    | none => right; rfl
    | some q => left; exact ⟨q, hw, rfl⟩
  have h_sum_hyp_84 : ∑ᶠ w, matrixMatrixDef_114 w = -Λ + Real.log (2 * card κ) + ∑ q ∈ S, Real.log (q : ℕ) := by
    rw [finsum_option h_supp_eq_hyp_62, finsum_eq_sum_of_support_subset _ (s := S) fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [h_step_hyp_36460, h'])]
    simp only [h_step_hyp_36460, Option.elim]
    congr 1
    exact Finset.sum_congr rfl fun q hq => by simp [hq]
  have hbound : ∀ w (matrix_linear_eq_lem_2250 h_step_hyp_19446 : Fin r → ℚ) (y y' : Fin c → ℚ), WittSubspaceNs514 w 1 x (matrix_linear_eq_lem_2250 ᵥ* V + y ᵥ* W) →
      WittSubspaceNs514 w 1 x (h_step_hyp_19446 ᵥ* V + y' ᵥ* W) → padicNormAbsPrimeDef w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (matrixMatrixDef_114 w) := by
    intro w matrix_linear_eq_lem_2250 h_step_hyp_19446 y y' hu hu'
    obtain ⟨I, γ, h_step_hyp_29266, matrix_linear_mem_lem_1702, hγ⟩ := h_step_hyp_48474 w
    rw [abelianHeightsDef_556] at hu hu'
    rw [h_step_hyp_39752 matrix_linear_eq_lem_2250 h_step_hyp_19446 y y']
    exact witt_subspace_prop_of_prime_lem_6 core_arithmetic_eq_lem_21894 hPL hR h_nat_deg_eq_hyp_30 hsa h_lt_hyp_154 hX polynomial_rings_lt_lem_106 h_le_hyp_4022 val_fld_5668 hU h_step_hyp_46974 h_step_hyp_18118 h_step_hyp_14068 w I γ h_step_hyp_29266 matrix_linear_mem_lem_1702 hγ _ _
      hu hu'
  have h_eq_hyp_8580 := h_le_hyp_7698 ι (Fin r) (Fin c) x V W B matrixMatrixDef_114 h_det_le_hyp_12 h_supp_eq_hyp_14 hbound
  have matrix_linear_le_lem_250 := h_mem_hyp_440 ι (Fin r) (Fin c) Unit x V W U₁ Λ _ (fun l => (hU.2 l).2)
    (by rw [← hrows]; exact h_step_hyp_15964) h_step_hyp_32668 h_eq_hyp_8580
  rw [htarget]
  refine matrix_linear_prop_of_matrix_lem_232 matrix_linear_le_lem_250 ?_
  rw [h_sum_hyp_84]
  simp only [Fintype.card_fin, Fintype.card_unit]
  exact artin_galois_le_lem_2796 a r c (card κ) Λ _ hκ h_lt_hyp_1132 hcard

end Arithmetic2.V.SharpForm
