import Proofs.MvPolynomial.MvpolyPrimeLog2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 MvPolynomial

namespace AuxNs1286

theorem aux_le_lem_3195 (a b : ℤ) : aux_sym_17 (a * b) ≤ aux_sym_17 a + aux_sym_17 b := by
  unfold aux_sym_17
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  apply max_le
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

theorem sum_prod_le_of_finset_lem_13 {α : Type} (t : Finset α) (x : α → ℤ) : aux_sym_17 (∏ i ∈ t, x i) ≤ ∑ i ∈ t, aux_sym_17 (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [aux_sym_17]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (aux_le_lem_3195 _ _).trans (by linarith)

theorem aux_sym_6644 {ι : Type} (w : ι → ℕ) (U : MvPolynomial ι ℤ) (B : ℕ) (hw : ∀ i, w i ≤ B) :
    aux_sym_1547 w U ≤ U.totalDegree * B := by
  unfold aux_sym_1547
  apply Finset.sup_le
  intro a ha
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

theorem aux_eq_lem_5762 (n k : ℕ) : (aux_sym_6686 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [aux_sym_6686]

theorem aux_sym_420 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold aux_sym_10288
  rw [Nat.ceil_le, aux_eq_lem_5762]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem aux_le_lem_288 (k : ℕ) (hk : 1 ≤ k) : 0 < auxDef_6706 k ∧ auxDef_6706 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_10106 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold auxDef_6706
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem aux_le_lem_6052 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (aux_sym_6686 n k : ℝ) ∧ 1 / (aux_sym_6686 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_21241 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [aux_eq_lem_5762]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h_step_21241⟩

theorem aux_le_lem_9368 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ auxDef_709 n k := by
  have := aux_le_lem_288 k hk
  have := aux_le_lem_6052 n k hk
  unfold auxDef_709
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem aux_le_lem_6374 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_709 n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have aux_sym_2065 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have h_step_3813 : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
  have aux_sym_6804 : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_709 n k = (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold auxDef_709 auxDef_6706 auxDef_12700
    rw [aux_eq_lem_5762]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
  gcongr
  linarith

end AuxNs1286

open AuxNs1286 in
theorem aux_sym_7519 : AuxNs1286 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs aux_sym_10966 J z ρ u g τ γ M aux_sym_5952 hC hM h_step_7713
  obtain ⟨hz, hρ, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have aux_sym_9897 : (auxDef_12700 k : ℝ) = 4 * k := by simp [auxDef_12700]
  have h_step_6777 : (aux_sym_1369 k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [aux_sym_1369]
  have aux_sym_4786 := aux_le_lem_9368 n k hk
  have hT := aux_le_lem_6374 n k hk hnk
  obtain ⟨he0, he1⟩ := aux_le_lem_288 k hk
  obtain ⟨hr0, hr1⟩ := aux_le_lem_6052 n k hk
  have h_step_31637 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by
    gcongr
    linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hw : ∀ l, 0 ≤ aux_decl_585 (s := s) n k τ u l ∧ aux_decl_585 (s := s) n k τ u l ≤ 1 / 4 := by
    intro l
    rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · show 0 ≤ (aux_sym_10288 n k τ l : ℝ) * auxDef_709 n k ∧ (aux_sym_10288 n k τ l : ℝ) * auxDef_709 n k ≤ 1 / 4
      have h_step_29808 : (aux_sym_10288 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
        exact_mod_cast aux_sym_420 n k τ l (hz l).2
      refine ⟨mul_nonneg (Nat.cast_nonneg _) aux_sym_4786, ?_⟩
      calc (aux_sym_10288 n k τ l : ℝ) * auxDef_709 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_709 n k :=
            mul_le_mul_of_nonneg_right h_step_29808 aux_sym_4786
        _ ≤ 1 / 4 := by linarith
    · show 0 ≤ auxDef_709 n k ∧ auxDef_709 n k ≤ 1 / 4
      have := mul_le_mul_of_nonneg_right hN1 aux_sym_4786
      exact ⟨aux_sym_4786, by linarith⟩
    · fin_cases a
      · show 0 ≤ 1 / (4 * (auxDef_12700 k : ℝ)) ∧ 1 / (4 * (auxDef_12700 k : ℝ)) ≤ 1 / 4
        rw [aux_sym_9897]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · show 0 ≤ (aux_sym_1547 (aux_sym_10288 n k τ) (u j f) : ℝ) * auxDef_709 n k ∧ (aux_sym_1547 (aux_sym_10288 n k τ) (u j f) : ℝ) * auxDef_709 n k ≤ 1 / 4
        have h_step_2323 : (aux_sym_1547 (aux_sym_10288 n k τ) (u j f) : ℝ) ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have h1 := aux_sym_6644 (aux_sym_10288 n k τ) (u j f) ((n + 1) * k ^ 2) (fun l => aux_sym_420 n k τ l (hz l).2)
          have h2 : (u j f).totalDegree ≤ k := ((hu j j.isLt).1 f).1.1
          have h3 := Nat.mul_le_mul_right ((n + 1) * k ^ 2) h2
          exact_mod_cast h1.trans h3
        refine ⟨mul_nonneg (Nat.cast_nonneg _) aux_sym_4786, ?_⟩
        calc (aux_sym_1547 (aux_sym_10288 n k τ) (u j f) : ℝ) * auxDef_709 n k ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) * auxDef_709 n k :=
              mul_le_mul_of_nonneg_right h_step_2323 aux_sym_4786
          _ = (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_709 n k) := by ring
          _ ≤ (k : ℝ) * (3 / (40 * (k : ℝ))) := mul_le_mul_of_nonneg_left hT hK0.le
          _ = 3 / 40 := by field_simp
          _ ≤ 1 / 4 := by norm_num
      · show 0 ≤ (1 / 4 + auxDef_6706 k) / (auxDef_12700 k : ℝ) ∧ (1 / 4 + auxDef_6706 k) / (auxDef_12700 k : ℝ) ≤ 1 / 4
        rw [aux_sym_9897]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      · show 0 ≤ (1 / (aux_sym_6686 n k : ℝ) + 2 * auxDef_6706 k) / (auxDef_12700 k : ℝ) ∧
          (1 / (aux_sym_6686 n k : ℝ) + 2 * auxDef_6706 k) / (auxDef_12700 k : ℝ) ≤ 1 / 4
        rw [aux_sym_9897]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
  have aux_sym_7039 : ∀ j < s, (∀ f, g j f ≤ aux_sym_1369 k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      aux_sym_17 (eval z (u j f)) ≤ (auxDef_12700 k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ auxDef_6641 k γ j ∧
      auxDef_6641 k γ j + 1 / (aux_sym_1369 k : ℝ) ≤ ∑ f, g j f * (aux_sym_17 (eval z (u j f)) / (auxDef_12700 k * J)) := by
    intro j hj
    obtain ⟨hf, h_step_38512, h_step_29846, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, h_step_38512, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold aux_sym_1369
      omega
    · unfold M'
      have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      have h2 : (∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f')) ∣ ∏ j' : Fin s, ∏ f', eval z (u j' f') :=
        Finset.dvd_prod_of_mem (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _)
      exact dvd_mul_of_dvd_right (h1.trans h2) M
    · rw [aux_sym_9897]
      have := mul_le_mul_of_nonneg_right hK aux_sym_5952.le
      linarith [(hf f).2.2.2]
    · unfold auxDef_6641
      rw [aux_sym_9897]
      have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    · have hsum : ∑ f, (g j f : ℝ) * (aux_sym_17 (eval z (u j f)) / (auxDef_12700 k * J)) =
          (∑ f, (g j f : ℝ) * (aux_sym_17 (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro f _
        rw [aux_sym_9897]
        ring
      rw [hsum]
      unfold auxDef_6641
      rw [aux_sym_9897, h_step_6777]
      have h_step_41736 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
        have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hK (by norm_num)
        nlinarith
      have e : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) = (γ j + 1 / k) / (4 * k) := by
        ring
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
            ≤ (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) := by linarith
        _ = (γ j + 1 / k) / (4 * k) := e
        _ ≤ _ := by gcongr
  refine ⟨hw, aux_sym_7039, ?_, ?_⟩
  · unfold M'
    refine mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun f _ => ?_)
    exact ((hu j j.isLt).1 f).2.2.1.ne'
  · unfold M'
    have aux_sym_8200 : aux_sym_17 (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, aux_sym_17 (eval z (u j f)) :=
      (sum_prod_le_of_finset_lem_13 _ _).trans (Finset.sum_le_sum fun j _ => sum_prod_le_of_finset_lem_13 _ _)
    have h_step_18220 : ∑ j : Fin s, ∑ f, aux_sym_17 (eval z (u j f)) ≤ ∑ j : Fin s, ∑ _f : φ, J / 4 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
    have h_step_40890 : ∑ _j : Fin s, ∑ _f : φ, J / 4 = (s : ℝ) * (Fintype.card φ : ℝ) * (J / 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring
    have hsK : (s : ℝ) ≤ k := by exact_mod_cast hs
    have h_step_15997 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
    have h_step_55443 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    have h_step_16687 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hK (by norm_num)
    have h_step_54237 : (s : ℝ) * (Fintype.card φ : ℝ) ≤ (k : ℝ) ^ 9 := by
      have := mul_le_mul hsK h_step_15997 (Nat.cast_nonneg _) hK0.le
      nlinarith
    have hA := mul_le_mul_of_nonneg_right h_step_55443 aux_sym_5952.le
    have hB := mul_le_mul_of_nonneg_right h_step_54237 (by linarith : (0 : ℝ) ≤ J / 4)
    have aux_sym_9176 : (0 : ℝ) ≤ (k : ℝ) ^ 9 * J := mul_nonneg (by positivity) aux_sym_5952.le
    have h_step_24403 := aux_le_lem_3195 M (∏ j : Fin s, ∏ f, eval z (u j f))
    rw [h_step_6777, aux_sym_9897]
    nlinarith

end aux_sym_5167.E.AuxNs5223
