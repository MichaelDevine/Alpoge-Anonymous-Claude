import Proofs.PolynomialRings.PolynomialRingsNs340PolynomialRingsStruct210

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville MvPolynomial

private theorem log_abs_le_lem_66 (a b : ℤ) : Arithmetic2.artinGaloisDef (a * b) ≤ Arithmetic2.artinGaloisDef a + Arithmetic2.artinGaloisDef b := by
  unfold Arithmetic2.artinGaloisDef
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le ?_ ?_)
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · push_cast
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

private theorem mvpoly_poly_tot_deg_le_lem_210 {α : Type} (t : Finset α) (x : α → ℤ) :
    Arithmetic2.artinGaloisDef (∏ i ∈ t, x i) ≤ ∑ i ∈ t, Arithmetic2.artinGaloisDef (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Arithmetic2.artinGaloisDef]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (log_abs_le_lem_66 _ _).trans (by linarith)

private theorem tot_deg_le_of_mvpoly_poly_lem_96 {ι : Type} {w : ι → ℕ} {B : ℕ} (U : MvPolynomial ι ℤ)
    (hw : ∀ i, w i ≤ B) :
    mvpolyPolySuppDef_94 w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private theorem polynomial_rings_eq_lem_526 {n k : ℕ} :
    (polynomialRingsDef_386 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [polynomialRingsDef_386]

private theorem polynomial_rings_le_lem_1084 {ι : Type} {n k : ℕ} {τ : ι → ℝ} {l : ι} (h : τ l ≤ 1 / 4) :
    mvpolyPolyDef_696 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [mvpolyPolyDef_696, Nat.ceil_le, polynomial_rings_eq_lem_526]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

private theorem polynomial_rings_le_lem_796 {k : ℕ} (hk : 1 ≤ k) :
    0 < polynomialRingsDef_998 k ∧ polynomialRingsDef_998 k ≤ 1 / 40 := by
  have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hk)
  exact ⟨by unfold polynomialRingsDef_998; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem polynomial_rings_le_lem_1836 {n k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (polynomialRingsDef_386 n k : ℝ) ∧ 1 / (polynomialRingsDef_386 n k : ℝ) ≤ 1 / 4 := by
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [polynomial_rings_eq_lem_526]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

private theorem polynomial_rings_le_lem_1564 {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    0 ≤ mvpolyPolyAbsDef_38 n k ∧
      ((n : ℝ) + 1) * (k : ℝ) ^ 2 * mvpolyPolyAbsDef_38 n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have val_fld_1100 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * mvpolyPolyAbsDef_38 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold mvpolyPolyAbsDef_38 polynomialRingsDef_998 polynomialRingsDef_464
    rw [polynomial_rings_eq_lem_526]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_⟩
  · unfold mvpolyPolyAbsDef_38
    have := (polynomial_rings_le_lem_796 hk).1
    have := (polynomial_rings_le_lem_1836 (n := n) hk).1
    positivity
  · rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
    gcongr
    linarith

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem card_le_lem_1114 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    Fintype.card (PolynomialRingsStruct210 ι φ s) ≤ polynomialRingsDef_1110 k ∧
      Fintype.card (PolynomialRingsStruct410 κ φ s) ≤ polynomialRingsDef_1110 k ∧
      Fintype.card φ ≤ polynomialRingsDef_1110 k ∧ n ≤ polynomialRingsDef_1110 k ∧ s ≤ polynomialRingsDef_1110 k ∧ k < polynomialRingsDef_1110 k ∧
      1 ≤ k := by
  have hk : 1 ≤ k := by omega
  have h_eq_hyp_7938 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have h_card_le_hyp_416 : s * Fintype.card φ ≤ k ^ 2 := sq k ▸ Nat.mul_le_mul hs hφ
  simp only [polynomialRingsDef_1110, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

theorem polynomial_rings_le_of_mvpoly_poly_lem_102 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {IsAbsExistsPred382 : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {M : ℤ} (matrix_eq_zero_lem_168 : 0 < J) (hC : Arithmetic2.ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ) (hM : M
        ≠ 0)
    (h_matrix_hyp_10 : Arithmetic2.artinGaloisDef M ≤ k * J) :
    (∀ l, 0 ≤ mvpolyPolyDef_734 (s := s) n k τ u l ∧ mvpolyPolyDef_734 (s := s) n k τ u l ≤ 1 / 4) ∧
    (∀ j < s, (∀ f, g j f ≤ polynomialRingsDef_1110 k ∧ 0 < eval z (u j f) ∧
        eval z (u j f) ∣ prodMvpolyPolyDef s z u M ∧ Arithmetic2.artinGaloisDef (eval z (u j f)) ≤ (polynomialRingsDef_464 k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ polynomialRingsDef_254 k γ j ∧
      polynomialRingsDef_254 k γ j + 1 / (polynomialRingsDef_1110 k : ℝ) ≤
        ∑ f, g j f * (Arithmetic2.artinGaloisDef (eval z (u j f)) / (polynomialRingsDef_464 k * J))) ∧
    prodMvpolyPolyDef s z u M ≠ 0 ∧
      Arithmetic2.artinGaloisDef (prodMvpolyPolyDef s z u M) ≤ (polynomialRingsDef_1110 k : ℝ) * (polynomialRingsDef_464 k * J) := by
  obtain ⟨hz, -, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have mvpoly_poly_supp_mem_lem_114 : (polynomialRingsDef_464 k : ℝ) = 4 * k := by simp [polynomialRingsDef_464]
  have h_le_hyp_1824 : (polynomialRingsDef_1110 k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [polynomialRingsDef_1110]
  obtain ⟨val_fld_2864, hT⟩ := polynomial_rings_le_lem_1564 hk hnk
  obtain ⟨he0, he1⟩ := polynomial_rings_le_lem_796 hk
  obtain ⟨hr0, hr1⟩ := polynomial_rings_le_lem_1836 (n := n) hk
  have h_eq_hyp_5498 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by gcongr; linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h_eq_hyp_7540 : ∀ l, (mvpolyPolyDef_696 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := fun l => by
    exact_mod_cast polynomial_rings_le_lem_1084 (hz l).2
  refine ⟨fun l => ?_, fun j hj => ?_, ?_, ?_⟩
  · rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · change 0 ≤ (mvpolyPolyDef_696 n k τ l : ℝ) * mvpolyPolyAbsDef_38 n k ∧
        (mvpolyPolyDef_696 n k τ l : ℝ) * mvpolyPolyAbsDef_38 n k ≤ 1 / 4
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right (h_eq_hyp_7540 l) val_fld_2864]⟩
    · change 0 ≤ mvpolyPolyAbsDef_38 n k ∧ mvpolyPolyAbsDef_38 n k ≤ 1 / 4
      exact ⟨val_fld_2864, by nlinarith [mul_le_mul_of_nonneg_right hN1 val_fld_2864]⟩
    · fin_cases a
      · change 0 ≤ 1 / (4 * (polynomialRingsDef_464 k : ℝ)) ∧ 1 / (4 * (polynomialRingsDef_464 k : ℝ)) ≤ 1 / 4
        rw [mvpoly_poly_supp_mem_lem_114]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · change 0 ≤ (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (u j f) : ℝ) * mvpolyPolyAbsDef_38 n k ∧
          (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (u j f) : ℝ) * mvpolyPolyAbsDef_38 n k ≤ 1 / 4
        have hE : (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (u j f) : ℝ) ≤
            k * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have := (tot_deg_le_of_mvpoly_poly_lem_96 (u j f) fun l => polynomial_rings_le_lem_1084 (hz l).2).trans
            (Nat.mul_le_mul_right ((n + 1) * k ^ 2) ((hu j j.isLt).1 f).1.1)
          exact_mod_cast this
        have : (k : ℝ) * (3 / (40 * k)) = 3 / 40 := by field_simp
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hE val_fld_2864, mul_le_mul_of_nonneg_left hT hK0.le]
      · change 0 ≤ (1 / 4 + polynomialRingsDef_998 k) / (polynomialRingsDef_464 k : ℝ) ∧
          (1 / 4 + polynomialRingsDef_998 k) / (polynomialRingsDef_464 k : ℝ) ≤ 1 / 4
        rw [mvpoly_poly_supp_mem_lem_114, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
      · change 0 ≤ (1 / (polynomialRingsDef_386 n k : ℝ) + 2 * polynomialRingsDef_998 k) / (polynomialRingsDef_464 k : ℝ) ∧
          (1 / (polynomialRingsDef_386 n k : ℝ) + 2 * polynomialRingsDef_998 k) / (polynomialRingsDef_464 k : ℝ) ≤ 1 / 4
        rw [mvpoly_poly_supp_mem_lem_114, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
  · obtain ⟨hf, h_eq_hyp_6708, h_le_hyp_8336, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, h_eq_hyp_6708, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold polynomialRingsDef_1110
      omega
    · have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem
        (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _))) M
    · rw [mvpoly_poly_supp_mem_lem_114]
      nlinarith [(hf f).2.2.2, mul_le_mul_of_nonneg_right hK matrix_eq_zero_lem_168.le]
    · exact div_nonneg (add_nonneg h_le_hyp_8336 (by positivity)) (Nat.cast_nonneg _)
    · have hsum : ∑ f, (g j f : ℝ) * (Arithmetic2.artinGaloisDef (eval z (u j f)) / (polynomialRingsDef_464 k * J)) =
          (∑ f, (g j f : ℝ) * (Arithmetic2.artinGaloisDef (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [mvpoly_poly_supp_mem_lem_114]
        ring
      have h_step_hyp_47216 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_le_pow_right₀ hK (by norm_num : 2 ≤ 8)]
      rw [hsum, polynomialRingsDef_254, mvpoly_poly_supp_mem_lem_114, h_le_hyp_1824]
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
          ≤ (γ j + 1 / k) / (4 * k) := by
            rw [show (γ j + 1 / k) / (4 * k) = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) +
              1 / (2 * k) / (4 * k) by ring]
            linarith
        _ ≤ _ := by gcongr
  · exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun f _ => ((hu j j.isLt).1 f).2.2.1.ne')
  · have mvpoly_poly_tot_deg_le_lem_206 : Arithmetic2.artinGaloisDef (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ (s * Fintype.card φ : ℕ) * (J / 4) :=
      calc Arithmetic2.artinGaloisDef (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, Arithmetic2.artinGaloisDef (eval z (u j
          f)) :=
            (mvpoly_poly_tot_deg_le_lem_210 _ _).trans (Finset.sum_le_sum fun j _ => mvpoly_poly_tot_deg_le_lem_210 _ _)
        _ ≤ ∑ _j : Fin s, ∑ _f : φ, J / 4 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
        _ = (s * Fintype.card φ : ℕ) * (J / 4) := by simp [mul_assoc]
    have h_card_le_hyp_416 : ((s * Fintype.card φ : ℕ) : ℝ) ≤ (k : ℝ) ^ 9 := by
      have : s * Fintype.card φ ≤ k ^ 9 :=
        (Nat.mul_le_mul hs hφ).trans (sq k ▸ Nat.pow_le_pow_right hk (by norm_num))
      exact_mod_cast this
    have h_le_hyp_15258 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    rw [prodMvpolyPolyDef, h_le_hyp_1824, mvpoly_poly_supp_mem_lem_114]
    nlinarith [log_abs_le_lem_66 M (∏ j : Fin s, ∏ f, eval z (u j f)),
      mul_le_mul_of_nonneg_right h_le_hyp_15258 matrix_eq_zero_lem_168.le,
      mul_le_mul_of_nonneg_right h_card_le_hyp_416 (by linarith : (0 : ℝ) ≤ J / 4)]

end ExplicitBounds.PolynomialRingsNs340
