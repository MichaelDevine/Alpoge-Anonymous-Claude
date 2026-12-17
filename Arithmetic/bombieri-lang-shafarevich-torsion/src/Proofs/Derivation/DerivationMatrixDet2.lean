module
public import Proofs.Derivation.DerivationMvpolyMatrixLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.V.AuxNs1303.DerivationMvpolyNs44
open Fintype (card)

namespace AuxNs6041

private lemma of_matrix_exp_lem (hPL : aux_sym_66.AuxNs1230) {ι A : Type} [Fintype A] (x : ι → ℚ)
    (V : Matrix A ι ℚ) (U₁ : Matrix Unit ι ℚ) (h_step_35819 : ℚ) (Λ : ℝ) (h_step_21041 : h_step_35819 ≠ 0)
    (hS : AuxNs6547 x (fromRows V U₁) (Real.exp (-Λ)) (Sum.elim 0 fun _ => h_step_35819)) : AuxNs6593 x V U₁ Λ := by
  classical
  have habs : ∀ w t, aux_sym_5179 w t = aux_sym_66.aux_sym_195 w t := fun w t => (hPL.1 w t).symm
  have hfin := (hPL.2.2 h_step_35819 h_step_21041).1
  have h_step_30417 : (Function.support fun w : Option Nat.Primes => w.elim Λ fun _ => (0 : ℝ)).Finite :=
    (Set.finite_singleton none).subset fun w hw => by cases w <;> simp_all
  refine ⟨fun w => Real.log (aux_sym_5179 w h_step_35819) + w.elim Λ fun _ => 0, ?_, ?_, ?_⟩
  · refine (hfin.union h_step_30417).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hw (show Real.log (aux_sym_5179 w h_step_35819) + _ = 0 by rw [hc.1, hc.2, add_zero])
  · rw [finsum_add_distrib hfin h_step_30417, (hPL.2.2 h_step_35819 h_step_21041).2.1,
      finsum_eq_single _ none fun w hw => by cases w <;> simp_all]
    simp
  · intro w C' C hball
    have aux_sym_6589 : Sum.elim (C' ()) (fun _ => C () ()) ᵥ* fromRows V U₁ = (C' * V + C * U₁) () := by
      funext l
      simp [vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
    have hS' := hS w _ (by rw [aux_sym_6589]; exact hball ())
    have h_step_16954 : Sum.elim (C' ()) (fun _ => C () ()) ⬝ᵥ Sum.elim (0 : A → ℚ) (fun _ : Unit => h_step_35819) =
        C () () * h_step_35819 := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [h_step_16954, habs, map_mul, ← habs, ← habs] at hS'
    have hpos : 0 < aux_sym_5179 w h_step_35819 := by rw [habs]; exact (aux_sym_66.aux_sym_195 w).pos h_step_21041
    have aux_sym_4200 : Real.exp (-(Real.log (aux_sym_5179 w h_step_35819) + w.elim Λ fun _ => 0)) =
        Real.exp (-(w.elim Λ fun _ => 0)) / aux_sym_5179 w h_step_35819 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, div_eq_mul_inv,
        mul_comm]
    rw [det_unique, aux_sym_4200, le_div_iff₀ hpos]
    refine hS'.trans (le_of_eq ?_)
    cases w <;> simp

private lemma aux_lem_1573 (aux_sym_9408 : derivationDef_72) (hPL : aux_sym_66.AuxNs1230) (hR : derivationMvpolyLogDef)
    (h_step_45557 : cardOptionSumDef) {𝒢 : Germ ℚ} {a X L R r c : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → 𝒢.K} {f₀ g₀ : κ → 𝒢.K}
    {b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K} {ϑ : ℚ} {Λ : ℝ} {S : Finset Nat.Primes}
    (hsa : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) (aux_sym_4153 : 1 ≤ a) (h_step_14704 : 𝒢.AuxNs1374 a X L 0)
    (aux_sym_9303 : 𝒢.AuxNs1374 a X (L + 1 + aux_sym_4185 a 1) 2) (hU : 𝒢.AuxNs220 a X L f) (h_step_41498 : 𝒢.aux_sym_311 X L b)
    (h_step_16018 : aux_sym_10374 f₀ g₀ b) (h_step_12408 : 0 < R) (w : Option Nat.Primes) (I : κ → ι) (γ : κ → 𝒢.K)
    (h_step_25849 : ∀ x, aux_sym_6468 (f ∘ I) γ (b x) = aux_sym_6468 f₀ g₀ (b x)) (aux_sym_6778 : sumDef_173 R f γ)
    (hγ : ∀ i, 𝒢.aux_sym_8954 X L (γ i) ∧ (aux_sym_5179 w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R)
    (e e' : Fin r ⊕ Fin c → ℚ)
    (hu : AuxNs3116 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e x • b (.inl x)) (f l)))
    (hu' : AuxNs3116 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e' x • b (.inl x)) (f l))) :
    aux_sym_5179 w (ϑ * 𝒢.z.val (aux_sym_6468 f₀ g₀ ⁅∑ x, e x • b (.inl x), ∑ x, e' x • b (.inl x)⁆)) ≤
      Real.exp (w.elim (-Λ + Real.log (2 * card κ))
        fun q => if q ∈ S then Real.log (q : ℕ) else 0) := by
  classical
  have hX1 : 1 ≤ X := by omega
  have habs : ∀ w t, aux_sym_5179 w t = aux_sym_66.aux_sym_195 w t := fun w t => (hPL.1 w t).symm
  have hL2 : 𝒢.AuxNs1374 a X L 2 := aux_lem_20275 aux_sym_9303 h_step_4123 (by omega)
  have h_step_6004 : ∀ x j, 𝒢.aux_sym_8954 X L (b x (𝒢.T j)) := h_step_41498.2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hU.2 l).1.1
  have aux_sym_706 : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hU.2 l).2
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => aux_mem_lem_2017 (hfA l) (aux_sym_706 l)
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (aux_lem_25744 hR hL2 (hU.2 l).1 (h_step_6004 x)).1
  set D := ∑ x, e x • b (.inl x) with hD
  set D' := ∑ x, e' x • b (.inl x) with hD'
  have h_step_55850 : ∀ e : Fin r ⊕ Fin c → ℚ,
      ∑ x, e x • b (.inl x) ∈ Submodule.span 𝒢.K (Set.range b) := fun e =>
    Submodule.sum_mem _ fun x _ => by
      rw [eq_of_derivation_lem_503]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have h_step_55621 : ∀ e : Fin r ⊕ Fin c → ℚ, aux_sym_6468 f₀ g₀ (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [sum_eq_of_derivation_finset_lem_12]
    exact Finset.sum_eq_zero fun x _ => by rw [eq_of_derivation_lem_490, h_step_16018.kernel, mul_zero]
  have h_step_3131 : aux_sym_6468 (f ∘ I) γ (b (.inr ())) ≠ 0 := by rw [h_step_25849]; exact h_step_16018.ne_zero
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_step_3131
  have h_step_21451 : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1.1
  have hv1 : 𝒢.z.val (γ i₁) ≠ 0 := aux_lem_253 hR h_step_14704 (hγ i₁).1 (left_ne_zero_of_mul hi₁)
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => aux_sym_5179 w (𝒢.z.val (γ i)))
    ⟨i₁, Finset.mem_univ _⟩
  have h_step_2904 : 0 < aux_sym_5179 w (𝒢.z.val (γ l)) :=
    (show 0 < aux_sym_5179 w (𝒢.z.val (γ i₁)) by rw [habs]; exact (aux_sym_66.aux_sym_195 w).pos hv1).trans_le
      (hl i₁ (Finset.mem_univ _))
  have h_step_756 : 𝒢.z.val (γ l) ≠ 0 := fun h => by
    rw [h, habs, map_zero] at h_step_2904
    exact lt_irrefl _ h_step_2904
  have h_step_40523 : γ l ≠ 0 := fun h => h_step_756 (by rw [h, aux_sym_290])
  have h_step_44697 : (γ l)⁻¹ ∈ 𝒢.z.A := aux_mem_lem_2017 (h_step_21451 l) h_step_756
  set g' : κ → 𝒢.K := fun i => γ i / γ l with hg'
  have h_step_23582 : ∀ i, 𝒢.aux_sym_8954 X (L + 1 + aux_sym_4185 a 1) (g' i) := fun i => by
    simp only [g', div_eq_mul_inv]
    exact aux_lem_30819 hR hsa (by omega) hX aux_sym_4153 (aux_sym_8761 hX1 le_rfl (by omega) (hγ i).1)
      (aux_lem_26386 hR h_step_14704 (hγ l).1)
  have h_step_51362 : ∀ i, g' i ∈ 𝒢.z.A := fun i => (h_step_23582 i).1
  have h_step_2563 : ∀ x i, b x (g' i) ∈ 𝒢.z.A := fun x i =>
    (aux_lem_25744 hR aux_sym_9303 (h_step_23582 i) fun j => aux_sym_8761 hX1 le_rfl (by omega) (h_step_6004 x j)).1
  have h_step_37834 : ∀ i, 𝒢.z.val (g' i) = 𝒢.z.val (γ i) / 𝒢.z.val (γ l) := fun i => by
    simp only [g', div_eq_mul_inv]
    rw [aux_lem_585 (h_step_21451 i) h_step_44697, aux_sym_63 (h_step_21451 l) h_step_44697]
  have h_step_5815 : ∀ (e : Fin r ⊕ Fin c → ℚ) i, (∑ x, e x • b (.inl x)) (g' i) ∈ 𝒢.z.A := fun e i =>
    (aux_lem_6052 e (fun x => b (.inl x)) fun x => h_step_2563 _ i).1
  have hDf : ∀ (e : Fin r ⊕ Fin c → ℚ) l, (∑ x, e x • b (.inl x)) (f l) ∈ 𝒢.z.A := fun e l =>
    (aux_lem_6052 e (fun x => b (.inl x)) fun x => hbf _ l).1
  have h_step_26873 : ∀ d ∈ Submodule.span 𝒢.K (Set.range b), aux_sym_6468 (f ∘ I) γ d = aux_sym_6468 f₀ g₀ d :=
    fun d hd => eq_of_derivation_submodule_lem _ _ _ _ b h_step_25849 hd
  have aux_sym_5181 : ∀ e : Fin r ⊕ Fin c → ℚ, aux_sym_6468 (f ∘ I) g' (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [eq_of_derivation_lem_672, h_step_26873 _ (h_step_55850 e), h_step_55621, mul_zero]
  have h_step_2030 : aux_sym_6468 f₀ g₀ ⁅D, D'⁆ = γ l * derivationSumDef_16 (f ∘ I) g' D D' := by
    rw [← aux_sym_9408 𝒢.K κ (f ∘ I) g' D D' (aux_sym_5181 _) (aux_sym_5181 _), eq_of_derivation_lem_672,
      h_step_26873 _ (h_step_16018.submodule_fld_4 D (h_step_55850 _) D' (h_step_55850 _)), ← mul_assoc, mul_inv_cancel₀ h_step_40523,
      one_mul]
  obtain ⟨h_step_10755, h_step_52048⟩ := sum_mem_of_derivation_lem_2 (f ∘ I) g' D D' (h_step_5815 _) (h_step_5815 _) (fun i => hDf _ _)
    (fun i => hDf _ _) (fun i => hfA _) (fun i => hfi _)
  have h_step_2978 : ∀ i, aux_sym_5179 w (𝒢.z.val (g' i)) ≤ 1 := fun i => by
    rw [h_step_37834, habs, map_div₀, ← habs, ← habs]
    exact div_le_one_of_le₀ (hl i (Finset.mem_univ _)) h_step_2904.le
  have hk : ∀ e : Fin r ⊕ Fin c → ℚ, ∑ i, 𝒢.z.val (g' i) *
      (𝒢.z.val ((∑ x, e x • b (.inl x)) (f (I i))) / 𝒢.z.val (f (I i))) = 0 := fun e => by
    have := sum_eq_of_derivation_lem_13 (f ∘ I) g' _ h_step_51362 (fun i => hDf e _) (fun i => hfA _) (fun i => hfi _)
    rw [aux_sym_5181, aux_sym_290] at this
    exact this.symm
  have aux_sym_4750 : ∀ n : κ → ℤ,
      𝒢.z.val (∑ i, (n i : 𝒢.K) * g' i) = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) := fun n => by
    rw [(sum_lem_4 Finset.univ fun i => (aux_eq_lem_10739 (n i) (h_step_51362 i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (aux_eq_lem_10739 (n i) (h_step_51362 i)).2
  have h_step_1138 : ∀ (n : κ → ℤ) (e : Fin r ⊕ Fin c → ℚ),
      𝒢.z.val ((∑ x, e x • b (.inl x)) (∑ i, (n i : 𝒢.K) * g' i)) =
      ∑ i, (n i : ℚ) * 𝒢.z.val ((∑ x, e x • b (.inl x)) (g' i)) := fun n e => by
    rw [map_sum]
    simp only [eq_of_derivation_lem_575]
    rw [(sum_lem_4 Finset.univ fun i => (aux_eq_lem_10739 (n i) (h_step_5815 e i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (aux_eq_lem_10739 (n i) (h_step_5815 e i)).2
  have h_step_23749 : ∀ n : κ → ℤ, (∀ i, |n i| ≤ R) →
      (∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) = 0 ∧ ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) = 0) ∨
        ∃ l', (𝒢.z.val ∘ f) l' = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) ∧
          𝒢.z.val (D (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) ∧
          𝒢.z.val (D' (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) := fun n hn => by
    rcases aux_sym_6778 l n hn with h0 | ⟨l', hl'⟩
    · have h_step_51736 : ∑ i, (n i : 𝒢.K) * g' i = 0 := h0
      left
      refine ⟨?_, ?_⟩
      · rw [← h_step_1138 n e, h_step_51736, map_zero, aux_sym_290]
      · rw [← h_step_1138 n e', h_step_51736, map_zero, aux_sym_290]
    · have h_step_1859 : f l' = ∑ i, (n i : 𝒢.K) * g' i := hl'
      right
      exact ⟨l', by simp only [Function.comp_apply]; rw [h_step_1859, aux_sym_4750], by rw [h_step_1859, h_step_1138],
        by rw [h_step_1859, h_step_1138]⟩
  have h_step_51704 := h_step_45557 ι κ w R (𝒢.z.val ∘ f) _ _ I (fun i => 𝒢.z.val (g' i))
    (fun i => 𝒢.z.val (D (g' i))) (fun i => 𝒢.z.val (D' (g' i))) h_step_12408 aux_sym_706 hu hu' h_step_2978
    (hk e) (hk e') h_step_23749
  rw [h_step_2030, aux_lem_585 (h_step_21451 l) h_step_10755, h_step_52048, ← mul_assoc, habs, map_mul, ← habs, ← habs]
  have h1 := (hγ l).2.1
  have hn1 : 0 ≤ aux_sym_5179 w (ϑ * 𝒢.z.val (γ l)) := by rw [habs]; exact (aux_sym_66.aux_sym_195 w).nonneg _
  have hn2 : 0 ≤ aux_sym_5179 w (∑ i,
      (𝒢.z.val (D' (g' i)) * (𝒢.z.val (D ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)) -
      𝒢.z.val (D (g' i)) * (𝒢.z.val (D' ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)))) := by
    rw [habs]; exact (aux_sym_66.aux_sym_195 w).nonneg _
  cases w with
  | none =>
    have h_step_18868 : (0 : ℝ) < 2 * card κ := by
      have : 0 < card κ := Fintype.card_pos_iff.mpr ⟨l⟩
      positivity
    refine (mul_le_mul h1 h_step_51704 hn2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [Option.elim]
    rw [Real.exp_add, Real.exp_log h_step_18868]
  | some q =>
    refine (mul_le_mul h1 h_step_51704 hn2 zero_le_one).trans ?_
    have aux_sym_1386 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
    simp only [Option.elim, one_mul]
    by_cases h_step_32101 : q ∈ S
    · simp only [h_step_32101, ite_true, Real.exp_log (show (0 : ℝ) < ((q : ℕ) : ℝ) by positivity)]
      split_ifs
      · exact aux_sym_1386
      · exact le_rfl
    · simp only [h_step_32101, ite_false, Real.exp_zero]
      split_ifs with hc
      · exact le_rfl
      · exact absurd (fun i => (hγ i).2.2 q h_step_32101) hc

private lemma aux_le_lem_7862 (a r c k : ℕ) (Λ T : ℝ) (hk : k ≤ a) (h_step_17142 : 0 < k)
    (hrc : r + c + 1 ≤ a) :
    ((c : ℝ) / 2 + 1) * Λ - c / 2 * T - 9 * ((a : ℝ) + 1) ^ 2 ≤
      Λ + (-((c : ℝ) / 2 * (-Λ + Real.log (2 * (k : ℝ)) + T)) - (c : ℝ) ^ 2) -
        4 * ((r + c + 1 + 1 : ℕ) : ℝ) ^ 2 := by
  have hk' : (k : ℝ) ≤ a := by exact_mod_cast hk
  have h_step_7709 : (r : ℝ) + c + 1 ≤ a := by exact_mod_cast hrc
  have hkp : (0 : ℝ) < k := by exact_mod_cast h_step_17142
  have aux_sym_5417 : Real.log (2 * k) ≤ 2 * k :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have e1 : (c : ℝ) / 2 * Real.log (2 * k) ≤ c * a :=
    calc (c : ℝ) / 2 * Real.log (2 * k)
        ≤ c / 2 * (2 * k) := mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
      _ = c * k := by ring
      _ ≤ c * a := mul_le_mul_of_nonneg_left hk' hc0
  have e2 : (c : ℝ) * a ≤ (a + 1) ^ 2 := by nlinarith
  have aux_sym_7858 : (c : ℝ) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  have aux_sym_755 : ((r : ℝ) + c + 1 + 1) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  push_cast
  nlinarith [e1, e2, aux_sym_7858, aux_sym_755]

end AuxNs6041

open AuxNs6041 in
theorem aux_sym_6203 : AuxNs6041 := by
  intro aux_sym_9408 hPL h_step_5078 h_step_27561 hR h_step_14446 h_step_45557 𝒢 a X L R r c ι κ _ _ f f₀ g₀ b ϑ Λ S h_step_41950 hU hU₀ hg₀ h_step_41498
    h_step_14086 h_step_16018 aux_sym_4395 h_step_12408 h_step_41842 h_step_42902
  classical
  obtain ⟨hsa, h_step_4123, hX, -⟩ := id h_step_41950
  have h_step_473 : aux_sym_6468 f₀ g₀ (b (.inr ())) ≠ 0 := h_step_16018.ne_zero
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_step_473
  have hκ : card κ ≤ a := hU₀.1
  have h_step_28070 : 0 < card κ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have aux_sym_4153 : 1 ≤ a := by omega
  have hc1 : 1000 ≤ aux_sym_4185 a 1 := by simp only [aux_sym_4185, pow_one]; omega
  have aux_sym_514 : aux_sym_4185 a 2 = aux_sym_4185 a 1 * aux_sym_4185 a 1 := by simp [aux_sym_4185]; ring
  have h_step_8279 : aux_sym_4185 a 4 = aux_sym_4185 a 1 * aux_sym_4185 a 1 * (aux_sym_4185 a 1 * aux_sym_4185 a 1) := by simp [aux_sym_4185]; ring
  have hc0 : aux_sym_4185 a 0 = 1 := aux_eq_lem_4160 a
  have h_step_29834 : ∀ M k, a ≤ M → M + aux_sym_4185 a k ≤ L + aux_sym_4185 a 4 → 𝒢.AuxNs1374 a X M k := fun M k ha hle =>
    aux_lem_20275 h_step_41950 ha hle
  have h_step_34892 : aux_sym_4185 a 1 * aux_sym_4185 a 1 * 4 ≤ aux_sym_4185 a 1 * aux_sym_4185 a 1 * (aux_sym_4185 a 1 * aux_sym_4185 a 1) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have h_step_18433 : aux_sym_4185 a 1 ≤ aux_sym_4185 a 1 * aux_sym_4185 a 1 := Nat.le_mul_of_pos_left _ (by omega)
  set N := L + aux_sym_4185 a 2 + 4 * aux_sym_4185 a 1 with hN
  have hN2 : 𝒢.AuxNs1374 a X N 2 := h_step_29834 N 2 (by omega) (by rw [hN, aux_sym_514, h_step_8279]; nlinarith)
  have h_step_45803 : 𝒢.AuxNs1374 a X (N + aux_sym_4185 a 2) 0 :=
    h_step_29834 _ 0 (by omega) (by rw [hN, hc0, aux_sym_514, h_step_8279]; nlinarith)
  have aux_sym_6804 : 𝒢.AuxNs1374 a X N 0 := h_step_29834 _ 0 (by omega) (by rw [hN, hc0, aux_sym_514, h_step_8279]; nlinarith)
  have hL2 : 𝒢.AuxNs1374 a X L 2 := h_step_29834 L 2 h_step_4123 (by rw [aux_sym_514, h_step_8279]; nlinarith)
  have h_step_14704 : 𝒢.AuxNs1374 a X L 0 := h_step_29834 L 0 h_step_4123 (by rw [hc0, h_step_8279]; nlinarith)
  have aux_sym_9303 : 𝒢.AuxNs1374 a X (L + 1 + aux_sym_4185 a 1) 2 := h_step_29834 _ 2 (by omega) (by rw [aux_sym_514, h_step_8279]; nlinarith)
  have h_step_6004 : ∀ x j, 𝒢.aux_sym_8954 X L (b x (𝒢.T j)) := h_step_41498.2
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (aux_lem_25744 hR hL2 (hU.2 l).1 (h_step_6004 x)).1
  have h_step_22068 : ∀ i, 𝒢.aux_sym_8954 X L (f₀ i) := fun i => (hU₀.2 i).1
  have hcard : r + c + 1 ≤ a := by
    have := h_step_14086.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at this
    exact this.trans hU.1
  set x : ι → ℚ := 𝒢.z.val ∘ f with hx
  set V := 𝒢.aux_sym_6674 (b ∘ .inl ∘ .inl) f with hV
  set W := 𝒢.aux_sym_6674 (b ∘ .inl ∘ .inr) f with hW
  set U₁ := 𝒢.aux_sym_6674 (b ∘ .inr) f with hU₁
  have hrows : 𝒢.aux_sym_6674 b f = fromRows (fromRows V W) U₁ := by
    ext ((j | j) | j) l <;> rfl
  have htarget : 𝒢.aux_sym_6674 (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f = fromRows W U₁ := by
    ext (j | j) l <;> rfl
  have h_step_3245 : 𝒢.aux_sym_8954 X N (aux_sym_6468 f₀ g₀ (b (.inr ()))) :=
    of_derivation_card_lem_4 hR hsa h_step_4123 hX aux_sym_4153 hκ hL2 h_step_22068 hg₀ (h_step_6004 _)
  have h_step_37634 : ϑ * 𝒢.z.val (aux_sym_6468 f₀ g₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero aux_sym_4395 (aux_lem_253 hR aux_sym_6804 h_step_3245 h_step_473)
  have h_step_28795 : AuxNs6593 x (fromRows V W) U₁ Λ := by
    refine of_matrix_exp_lem hPL x _ U₁ _ Λ h_step_37634 ?_
    have hθ : (fun x => ϑ * 𝒢.z.val (aux_sym_6468 f₀ g₀ (b x))) =
        Sum.elim (0 : Fin r ⊕ Fin c → ℚ) fun _ => ϑ * 𝒢.z.val (aux_sym_6468 f₀ g₀ (b (.inr ()))) := by
      funext y
      rcases y with y | y
      · simp [h_step_16018.kernel, aux_sym_290]
      · rfl
    rw [← hrows, ← hθ]
    exact h_step_41842
  obtain ⟨aux_sym_5046, h_step_13727⟩ : ∃ aux_sym_5046 : Matrix (Fin c) (Fin c) 𝒢.K,
      aux_sym_5046 = Matrix.of fun i j => aux_sym_6468 f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := ⟨_, rfl⟩
  have h_step_50290 : ∀ i j, 𝒢.aux_sym_8954 X N (aux_sym_5046 i j) := fun i j => by
    rw [h_step_13727, of_apply, aux_sym_9408 𝒢.K κ f₀ g₀ _ _ (h_step_16018.kernel _) (h_step_16018.kernel _)]
    exact of_derivation_card_lem_5 hR hsa h_step_4123 hX aux_sym_4153 hκ hL2 h_step_22068 hg₀ (h_step_6004 _) (h_step_6004 _)
  have h_step_46228 : ∀ i j, aux_sym_5046 i j ∈ 𝒢.z.A := fun i j => (h_step_50290 i j).1
  have h_step_16623 := ((h_step_14446 ℚ 𝒢 a X N hN2).2.1 (Fin c) aux_sym_5046 (by simp only [Fintype.card_fin]; omega) h_step_50290).1
  have h_step_31150 : 𝒢.z.val aux_sym_5046.det ≠ 0 := aux_lem_253 hR h_step_45803 h_step_16623 (by rw [h_step_13727]; exact h_step_16018.aux_sym_8781)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin c) (Fin c) ℚ, B = Matrix.of fun i j => ϑ * 𝒢.z.val (aux_sym_5046 i j) :=
    ⟨_, rfl⟩
  have h_step_51131 : B.det ≠ 0 := by
    have : B = ϑ • aux_sym_5046.map 𝒢.z.val := by ext i j; simp [hB]
    rw [this, det_smul, ← det_eq_of_matrix_lem_29 aux_sym_5046 h_step_46228]
    exact mul_ne_zero (pow_ne_zero _ aux_sym_4395) h_step_31150
  have aux_sym_7047 : ∀ (aux_sym_1945 : Fin r → ℚ) (y : Fin c → ℚ),
      aux_sym_1945 ᵥ* V + y ᵥ* W = fun l => 𝒢.z.val ((∑ x, Sum.elim aux_sym_1945 y x • b (.inl x)) (f l)) := by
    intro aux_sym_1945 y
    funext l
    rw [(aux_lem_6052 (Sum.elim aux_sym_1945 y) (fun x => b (.inl x)) fun x => hbf _ l).2]
    simp [hV, hW, Germ.aux_sym_6674, vecMul, dotProduct, Fintype.sum_sum_type]
  have h_step_35105 : ∀ (aux_sym_1945 h_step_17205 : Fin r → ℚ) (y y' : Fin c → ℚ), y ⬝ᵥ B *ᵥ y' =
      ϑ * 𝒢.z.val (aux_sym_6468 f₀ g₀
        ⁅∑ x, Sum.elim aux_sym_1945 y x • b (.inl x), ∑ x, Sum.elim h_step_17205 y' x • b (.inl x)⁆) := by
    intro aux_sym_1945 h_step_17205 y y'
    have h1 : ∀ i, (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * aux_sym_5046 i j)) ∈ 𝒢.z.A ∧
        𝒢.z.val (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * aux_sym_5046 i j)) =
          ∑ j, y i * (y' j * 𝒢.z.val (aux_sym_5046 i j)) := fun i => by
      obtain ⟨hm, aux_sym_6589⟩ := sum_lem_4 Finset.univ fun j =>
        (aux_eq_lem_11178 (y i) (aux_eq_lem_11178 (y' j) (h_step_46228 i j)).1).1
      refine ⟨hm, aux_sym_6589.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      rw [(aux_eq_lem_11178 _ (aux_eq_lem_11178 (y' j) (h_step_46228 i j)).1).2,
        (aux_eq_lem_11178 _ (h_step_46228 i j)).2]
    have hM : ∀ i j, aux_sym_5046 i j = aux_sym_6468 f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := fun i j => by
      rw [h_step_13727, of_apply]
    rw [sum_of_derivation_lem_5 f₀ g₀ b h_step_16018.radical]
    simp only [← hM]
    rw [(sum_lem_4 Finset.univ fun i => (h1 i).1).2, Finset.sum_congr rfl fun i _ => (h1 i).2, hB]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  set aux_sym_3597 : Option Nat.Primes → ℝ := fun w =>
    w.elim (-Λ + Real.log (2 * card κ)) fun q => if q ∈ S then Real.log (q : ℕ) else 0 with h_step_32174
  have h_step_51271 : (Function.support (aux_sym_3597 ∘ some)).Finite :=
    S.finite_toSet.subset fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [h_step_32174, h'])
  have h_step_11911 : (Function.support aux_sym_3597).Finite := by
    refine ((h_step_51271.image some).union (Set.finite_singleton none)).subset fun w hw => ?_
    cases w with
    | none => right; rfl
    | some q => left; exact ⟨q, hw, rfl⟩
  have h_step_16019 : ∑ᶠ w, aux_sym_3597 w = -Λ + Real.log (2 * card κ) + ∑ q ∈ S, Real.log (q : ℕ) := by
    rw [finsum_option h_step_51271, finsum_eq_sum_of_support_subset _ (s := S) fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [h_step_32174, h'])]
    simp only [h_step_32174, Option.elim]
    congr 1
    exact Finset.sum_congr rfl fun q hq => by simp [hq]
  have hbound : ∀ w (aux_sym_1945 h_step_17205 : Fin r → ℚ) (y y' : Fin c → ℚ), AuxNs3116 w 1 x (aux_sym_1945 ᵥ* V + y ᵥ* W) →
      AuxNs3116 w 1 x (h_step_17205 ᵥ* V + y' ᵥ* W) → aux_sym_5179 w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (aux_sym_3597 w) := by
    intro w aux_sym_1945 h_step_17205 y y' hu hu'
    obtain ⟨I, γ, h_step_25849, aux_sym_6778, hγ⟩ := h_step_42902 w
    rw [aux_sym_7047] at hu hu'
    rw [h_step_35105 aux_sym_1945 h_step_17205 y y']
    exact aux_lem_1573 aux_sym_9408 hPL hR h_step_45557 hsa h_step_4123 hX aux_sym_4153 h_step_14704 aux_sym_9303 hU h_step_41498 h_step_16018 h_step_12408 w I γ h_step_25849 aux_sym_6778 hγ _ _
      hu hu'
  have h_step_49040 := h_step_27561 ι (Fin r) (Fin c) x V W B aux_sym_3597 h_step_51131 h_step_11911 hbound
  have aux_sym_1264 := h_step_5078 ι (Fin r) (Fin c) Unit x V W U₁ Λ _ (fun l => (hU.2 l).2)
    (by rw [← hrows]; exact h_step_14086) h_step_28795 h_step_49040
  rw [htarget]
  refine aux_lem_25807 aux_sym_1264 ?_
  rw [h_step_16019]
  simp only [Fintype.card_fin, Fintype.card_unit]
  exact aux_le_lem_7862 a r c (card κ) Λ _ hκ h_step_28070 hcard

end aux_sym_5167.V.AuxNs1303
