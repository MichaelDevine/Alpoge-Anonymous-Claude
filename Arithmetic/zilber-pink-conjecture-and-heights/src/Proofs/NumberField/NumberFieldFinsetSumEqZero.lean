import Proofs.NumberField.NumberFieldPlaceMvpoly8

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (aux_sym_1369 auxDef_12700 auxDef_6641)

namespace AuxNs5750

variable {F : Type} [Field F] [NumberField F]

theorem aux_eq_zero_lem_1488 (hH : numberFieldPlaceDef_4) : aux_sym_4393 (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : aux_sym_2211 (0 : 𝓞 F) = 0 := by simp [aux_sym_5167.aux_sym_349.aux_sym_2211, NumberField.house]
  linarith

theorem finset_sum_le_lem_70 (hH : numberFieldPlaceDef_4) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    aux_sym_4393 (M * ∏ i ∈ Finset.range t, f i) ≤ aux_sym_4393 M + ∑ i ∈ Finset.range t, aux_sym_4393 (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end AuxNs5750

open AuxNs5750 in
theorem aux_lem_8254 : numberFieldDef_190 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M aux_sym_5952 hz hg hM h_step_19980
  have aux_sym_6142 : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6142
  have h_step_17142 : (0 : ℝ) < k := by linarith
  have h_step_50454 : (k : ℝ) ≠ 0 := ne_of_gt h_step_17142
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr h_step_17142
  have hL : ∀ j, 0 ≤ aux_sym_4393 (z (u j)) ∧ aux_sym_4393 (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have aux_sym_8036 : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, aux_eq_zero_lem_1488 hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : aux_decl_868 s z u M ≠ 0 := by
    unfold aux_decl_868
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact aux_sym_8036 j j.isLt
  have aux_sym_9897 : ((auxDef_12700 k : ℕ) : ℝ) = 4 * k := by simp [auxDef_12700]
  have h_step_6777 : ((aux_sym_1369 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [aux_sym_1369]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨h_step_9107, h_step_29846, hγ'⟩ := hg j hj
    have h_step_45845 : (0 : ℝ) < 4 * k := by linarith
    have e1 : auxDef_6641 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [auxDef_6641, aux_sym_9897]
    refine ⟨?_, aux_sym_8036 j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans h_step_9107 (le_trans (Nat.le_self_pow (by norm_num) k) (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold aux_decl_868
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i)) (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [aux_sym_9897]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) h_step_45845.le
    · have e2 : (g j : ℝ) * (aux_sym_4393 (z (u j)) / ((auxDef_12700 k : ℕ) * J)) = (g j * (aux_sym_4393 (z (u j)) / J)) / (4 * k) := by
        rw [aux_sym_9897]; field_simp
      rw [e1, e2, h_step_6777]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) = (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have aux_sym_969 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have h_step_41736 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have aux_sym_2075 : (γ j + 1 / k) / (4 * k) ≤ (g j * (aux_sym_4393 (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have h_step_3617 : aux_sym_4393 (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ aux_sym_5952]; linarith [(hL j).2]
      have h_step_38235 : 0 ≤ aux_sym_4393 (z (u j)) / J := div_nonneg (hL j).1 aux_sym_5952.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast h_step_9107
      have := mul_le_mul hgk h_step_3617 h_step_38235 (by linarith)
      nlinarith
  · have h_step_27164 : aux_sym_4393 (aux_decl_868 s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold aux_decl_868
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (finset_sum_le_lem_70 hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, aux_sym_4393 (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [h_step_6777, aux_sym_9897]
    have h_step_10197 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right h_step_10197 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs5223
