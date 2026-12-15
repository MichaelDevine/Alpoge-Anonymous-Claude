import Proofs.PolynomialRings.WittSubspaceNs908CardStruct148

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville MvPolynomial

namespace PolynomialRingsNs398

theorem log_abs_le_lem_66 (a b : ℤ) : artinGaloisDef (a * b) ≤ artinGaloisDef a + artinGaloisDef b := by
  unfold artinGaloisDef
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  apply max_le
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

theorem mvpoly_poly_tot_deg_le_lem_210 {α : Type} (t : Finset α) (x : α → ℤ) : artinGaloisDef (∏ i ∈ t, x i) ≤ ∑ i ∈ t, artinGaloisDef (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [artinGaloisDef]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (log_abs_le_lem_66 _ _).trans (by linarith)

theorem tot_deg_le_of_mvpoly_poly_lem_220 {ι : Type} (w : ι → ℕ) (U : MvPolynomial ι ℤ) (B : ℕ) (hw : ∀ i, w i ≤ B) :
    mvpolyPolySuppDef_14 w U ≤ U.totalDegree * B := by
  unfold mvpolyPolySuppDef_14
  apply Finset.sup_le
  intro a ha
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

theorem polynomial_rings_le_lem_672 (n k : ℕ) : (polynomialRingsDef_772 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [polynomialRingsDef_772]

theorem artin_galois_le_lem_42 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : ackermannBound n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound
  rw [Nat.ceil_le, polynomial_rings_le_lem_672]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem polynomial_rings_le_lem_62 (k : ℕ) (hk : 1 ≤ k) : 0 < polynomialRingsDef_600 k ∧ polynomialRingsDef_600 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold polynomialRingsDef_600
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem polynomial_rings_le_lem_1116 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (polynomialRingsDef_772 n k : ℝ) ∧ 1 / (polynomialRingsDef_772 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_dvd_hyp_98 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [polynomial_rings_le_lem_672]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h_dvd_hyp_98⟩

theorem polynomial_rings_le_lem_1710 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ absDef_50 n k := by
  have := polynomial_rings_le_lem_62 k hk
  have := polynomial_rings_le_lem_1116 n k hk
  unfold absDef_50
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem polynomial_rings_le_lem_1188 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * absDef_50 n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have val_fld_1100 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have h_ne_zero_hyp_120 : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
  have val_fld_4070 : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * absDef_50 n k = (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold absDef_50 polynomialRingsDef_600 polynomialRingsDef_1130
    rw [polynomial_rings_le_lem_672]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
  gcongr
  linarith

end PolynomialRingsNs398

open PolynomialRingsNs398 in
theorem core_arithmetic_eq_lem_17460 : PolynomialRingsNs398 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs IsAbsExistsPred382 J z ρ u g τ γ M matrix_eq_zero_lem_168 hC hM h_step_hyp_8770
  obtain ⟨hz, hρ, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have mvpoly_poly_supp_mem_lem_114 : (polynomialRingsDef_1130 k : ℝ) = 4 * k := by simp [polynomialRingsDef_1130]
  have h_le_hyp_1824 : (polynomialRingsDef_150 k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [polynomialRingsDef_150]
  have val_fld_2864 := polynomial_rings_le_lem_1710 n k hk
  have hT := polynomial_rings_le_lem_1188 n k hk hnk
  obtain ⟨he0, he1⟩ := polynomial_rings_le_lem_62 k hk
  obtain ⟨hr0, hr1⟩ := polynomial_rings_le_lem_1116 n k hk
  have h_eq_hyp_5498 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by
    gcongr
    linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hw : ∀ l, 0 ≤ mvpolyPolyDef_390 (s := s) n k τ u l ∧ mvpolyPolyDef_390 (s := s) n k τ u l ≤ 1 / 4 := by
    intro l
    rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · show 0 ≤ (ackermannBound n k τ l : ℝ) * absDef_50 n k ∧ (ackermannBound n k τ l : ℝ) * absDef_50 n k ≤ 1 / 4
      have h_le_hyp_8318 : (ackermannBound n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
        exact_mod_cast artin_galois_le_lem_42 n k τ l (hz l).2
      refine ⟨mul_nonneg (Nat.cast_nonneg _) val_fld_2864, ?_⟩
      calc (ackermannBound n k τ l : ℝ) * absDef_50 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * absDef_50 n k :=
            mul_le_mul_of_nonneg_right h_le_hyp_8318 val_fld_2864
        _ ≤ 1 / 4 := by linarith
    · show 0 ≤ absDef_50 n k ∧ absDef_50 n k ≤ 1 / 4
      have := mul_le_mul_of_nonneg_right hN1 val_fld_2864
      exact ⟨val_fld_2864, by linarith⟩
    · fin_cases a
      · show 0 ≤ 1 / (4 * (polynomialRingsDef_1130 k : ℝ)) ∧ 1 / (4 * (polynomialRingsDef_1130 k : ℝ)) ≤ 1 / 4
        rw [mvpoly_poly_supp_mem_lem_114]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · show 0 ≤ (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) : ℝ) * absDef_50 n k ∧ (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) : ℝ) * absDef_50 n k ≤ 1 / 4
        have h_le_hyp_642 : (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) : ℝ) ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have h1 := tot_deg_le_of_mvpoly_poly_lem_220 (ackermannBound n k τ) (u j f) ((n + 1) * k ^ 2) (fun l => artin_galois_le_lem_42 n k τ l (hz l).2)
          have h2 : (u j f).totalDegree ≤ k := ((hu j j.isLt).1 f).1.1
          have h3 := Nat.mul_le_mul_right ((n + 1) * k ^ 2) h2
          exact_mod_cast h1.trans h3
        refine ⟨mul_nonneg (Nat.cast_nonneg _) val_fld_2864, ?_⟩
        calc (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) : ℝ) * absDef_50 n k ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) * absDef_50 n k :=
              mul_le_mul_of_nonneg_right h_le_hyp_642 val_fld_2864
          _ = (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2 * absDef_50 n k) := by ring
          _ ≤ (k : ℝ) * (3 / (40 * (k : ℝ))) := mul_le_mul_of_nonneg_left hT hK0.le
          _ = 3 / 40 := by field_simp
          _ ≤ 1 / 4 := by norm_num
      · show 0 ≤ (1 / 4 + polynomialRingsDef_600 k) / (polynomialRingsDef_1130 k : ℝ) ∧ (1 / 4 + polynomialRingsDef_600 k) / (polynomialRingsDef_1130 k : ℝ) ≤ 1 / 4
        rw [mvpoly_poly_supp_mem_lem_114]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      · show 0 ≤ (1 / (polynomialRingsDef_772 n k : ℝ) + 2 * polynomialRingsDef_600 k) / (polynomialRingsDef_1130 k : ℝ) ∧
          (1 / (polynomialRingsDef_772 n k : ℝ) + 2 * polynomialRingsDef_600 k) / (polynomialRingsDef_1130 k : ℝ) ≤ 1 / 4
        rw [mvpoly_poly_supp_mem_lem_114]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
  have matrix_linear_eq_lem_8968 : ∀ j < s, (∀ f, g j f ≤ polynomialRingsDef_150 k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      artinGaloisDef (eval z (u j f)) ≤ (polynomialRingsDef_1130 k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ polynomialRingsDef_592 k γ j ∧
      polynomialRingsDef_592 k γ j + 1 / (polynomialRingsDef_150 k : ℝ) ≤ ∑ f, g j f * (artinGaloisDef (eval z (u j f)) / (polynomialRingsDef_1130 k * J)) := by
    intro j hj
    obtain ⟨hf, h_eq_hyp_6708, h_le_hyp_8336, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, h_eq_hyp_6708, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold polynomialRingsDef_150
      omega
    · unfold M'
      have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      have h2 : (∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f')) ∣ ∏ j' : Fin s, ∏ f', eval z (u j' f') :=
        Finset.dvd_prod_of_mem (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _)
      exact dvd_mul_of_dvd_right (h1.trans h2) M
    · rw [mvpoly_poly_supp_mem_lem_114]
      have := mul_le_mul_of_nonneg_right hK matrix_eq_zero_lem_168.le
      linarith [(hf f).2.2.2]
    · unfold polynomialRingsDef_592
      rw [mvpoly_poly_supp_mem_lem_114]
      have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    · have hsum : ∑ f, (g j f : ℝ) * (artinGaloisDef (eval z (u j f)) / (polynomialRingsDef_1130 k * J)) =
          (∑ f, (g j f : ℝ) * (artinGaloisDef (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro f _
        rw [mvpoly_poly_supp_mem_lem_114]
        ring
      rw [hsum]
      unfold polynomialRingsDef_592
      rw [mvpoly_poly_supp_mem_lem_114, h_le_hyp_1824]
      have h_step_hyp_47216 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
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
  refine ⟨hw, matrix_linear_eq_lem_8968, ?_, ?_⟩
  · unfold M'
    refine mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun f _ => ?_)
    exact ((hu j j.isLt).1 f).2.2.1.ne'
  · unfold M'
    have mvpoly_poly_tot_deg_le_lem_206 : artinGaloisDef (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, artinGaloisDef (eval z (u j f)) :=
      (mvpoly_poly_tot_deg_le_lem_210 _ _).trans (Finset.sum_le_sum fun j _ => mvpoly_poly_tot_deg_le_lem_210 _ _)
    have h_sum_hyp_90 : ∑ j : Fin s, ∑ f, artinGaloisDef (eval z (u j f)) ≤ ∑ j : Fin s, ∑ _f : φ, J / 4 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
    have h_card_hyp_132 : ∑ _j : Fin s, ∑ _f : φ, J / 4 = (s : ℝ) * (Fintype.card φ : ℝ) * (J / 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring
    have hsK : (s : ℝ) ≤ k := by exact_mod_cast hs
    have h_step_hyp_18098 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
    have h_le_hyp_15258 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    have h_le_hyp_4600 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hK (by norm_num)
    have h_card_le_hyp_416 : (s : ℝ) * (Fintype.card φ : ℝ) ≤ (k : ℝ) ^ 9 := by
      have := mul_le_mul hsK h_step_hyp_18098 (Nat.cast_nonneg _) hK0.le
      nlinarith
    have hA := mul_le_mul_of_nonneg_right h_le_hyp_15258 matrix_eq_zero_lem_168.le
    have hB := mul_le_mul_of_nonneg_right h_card_le_hyp_416 (by linarith : (0 : ℝ) ≤ J / 4)
    have val_fld_5594 : (0 : ℝ) ≤ (k : ℝ) ^ 9 * J := mul_nonneg (by positivity) matrix_eq_zero_lem_168.le
    have h_le_hyp_6798 := log_abs_le_lem_66 M (∏ j : Fin s, ∏ f, eval z (u j f))
    rw [h_le_hyp_1824, mvpoly_poly_supp_mem_lem_114]
    nlinarith

end Arithmetic2.E.WittSubspaceNs908
