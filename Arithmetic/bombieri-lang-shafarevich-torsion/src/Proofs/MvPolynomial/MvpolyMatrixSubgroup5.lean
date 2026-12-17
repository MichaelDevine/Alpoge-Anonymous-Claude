import Proofs.MvPolynomial.MvpolyMatrixSubmodule5
import Proofs.MvPolynomial.MvpolyMatrixCoprime2
import Proofs.Finset.ExpFinsetCardLe
import Proofs.MvPolynomial.MvpolyMatrixComplex38
import Proofs.MvPolynomial.MvpolyPolyMatrixEq16
import Proofs.MvPolynomial.MvpolyPolyMatrixEq18
import Proofs.General.AuxLemmas96
import Proofs.Matrix.MatrixDetComplexLe11
import Proofs.Matrix.MatrixComplexEq8
import Proofs.MvPolynomial.MvpolyMatrixComplex13
import Proofs.Matrix.MatrixComplexNormEq

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.N
open aux_sym_9078.aux_sym_956 aux_sym_5167.aux_sym_6953 Matrix Complex MvPolynomial

theorem aux_decl_980 : AuxNs6654.matrixComplexDef_201 fun g => 2 * auxDef_7779 g (aux_sym_27 g) := by
  have h := aux_lem_11173 _
    (fun g c => max (AuxNs6654.expCardOptionDef g c) (auxDef_7779 g (aux_sym_27 g))) aux_lem_33507 aux_lem_9667
    (fun g c hc M hM => aux_lem_10857 g c hc M ((le_max_left _ _).trans hM))
    (aux_lem_27182 aux_lem_33507 aux_lem_11113
      aux_lem_23042)
  convert h using 3 with g
  rw [max_eq_right (show _ ≤ auxDef_7779 g (aux_sym_27 g) from ExpFinsetNs3.aux_le_lem_9617 g (aux_lt_lem_743 g)), max_eq_left (Nat.succ_pos _)]

theorem aux_lem_30686 : AuxNs6654.complexFinsetEvalDef_6 auxDef_13846 := by
  have h := aux_lem_20173 _ (fun g c => max (AuxNs6654.auxDef_1986 g c) (auxDef_1896 g (aux_sym_27 g)))
    aux_lem_33507 aux_lem_9667 aux_lem_11113 aux_lem_23042
    fun g c hc M hM => aux_lem_32708 g c hc M ((le_max_left _ _).trans hM)
  have h' : AuxNs6654.finsetEvalDef_3 fun g => 2 * auxDef_1896 g (aux_sym_27 g) := by
    convert h using 3 with g
    rw [max_eq_right (show _ ≤ auxDef_1896 g (aux_sym_27 g) from ExpFinsetNs3.aux_le_lem_2786 g (aux_lt_lem_743 g)), max_eq_left (Nat.succ_pos _)]
  exact aux_lem_4746 _ _ (aux_lem_7085 aux_lem_23042)
    (aux_lem_32743 aux_lem_33507 aux_lem_10562) aux_decl_980 aux_lem_23042 h'
    aux_lem_10541 aux_lem_25853
    (aux_lem_9150 aux_lem_4678 aux_lem_2690)
    aux_lem_6041

theorem aux_lem_32615 (g M n : ℕ) (hn : 0 < n) (hM : auxDef_1896 g n ≤ M) : normExpSumDef g M n := by
  haveI : NeZero M := ⟨by unfold auxDef_1896 at hM; omega⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have aux_sym_10106 : (1 : ℝ) ≤ (6 * (n : ℝ) ^ 2) ^ g := one_le_pow₀ (by nlinarith)
  rintro τ ⟨hτ, r1, r2, aux_sym_1252, aux_sym_8663⟩
  obtain ⟨⟨c', aux_sym_5336⟩, aux_sym_5555, aux_sym_3657⟩ := norm_exp_le_of_matrix_lem_13 g (1 / n) (by positivity) M ((ExpFinsetNs3.aux_le_lem_2786 g hn).trans hM) _ aux_sym_10106
    (fun c => tsum_le_of_sum_le' (by positivity) (ExpFinsetNs3.exp_sum_le_of_finset_lem_3 hn
      (by have : 0 ≤ Real.pi * (1 / (n : ℝ)) ^ 2 := by positivity
          linarith)
      (fun i => by positivity) fun i => (div_le_one hM').2 (Nat.cast_le.2 (c.1 i).2.le))) τ
    ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), aux_sym_1252, aux_sym_8663⟩
  have e : (aux_decl_456 g n : ℝ) = ((6 * (n : ℝ) ^ 2) ^ g) ^ 4 ^ g + 32 * n := by rw [aux_decl_456, ← pow_mul]; push_cast; rfl
  have h7 := le_self_pow₀ aux_sym_10106 (by positivity : 4 ^ g ≠ 0)
  have hδ : 1 / (aux_decl_456 g n : ℝ) ≤ min (1 / 2) (Real.pi * (1 / n) / 32) := by
    refine (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 32 * n) (by linarith)).trans
      (le_min (one_div_le_one_div_of_le two_pos (by linarith)) ?_)
    rw [show Real.pi * (1 / (n : ℝ)) / 32 = Real.pi / (32 * n) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
  refine ⟨⟨aux_sym_78.symm c', hδ.trans ?_⟩, fun i => ?_, fun T hT => ?_⟩
  · rwa [aux_eq_lem_4366, norm_mul, norm_eq_lem_98, one_mul, Equiv.apply_symm_apply]
  · rw [aux_eq_lem_4366, norm_mul, norm_eq_lem_98, one_mul]; linarith [aux_sym_5555 (aux_sym_78 i)]
  · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => norm_eq_lem_98 i, one_mul, aux_eq_lem_8482]
    refine (aux_sym_3657 _ ((iff_of_finset_lem_30 T).1 (iff_of_finset_lem_5.1 hT))).trans ?_
    rw [Finset.card_map, card_eq_of_finset_lem_4 (iff_of_finset_lem_5.1 hT)]
    have aux_sym_6778 : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => le_trans (by positivity) (r1 i)
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδ aux_sym_6778)))
      (Real.exp_pos _).le (Nat.cast_nonneg _)

theorem aux_lem_29563 : aux_sym_7775 := by
  intro g n M hn hM hd
  haveI : NeZero M := ⟨hM.ne'⟩
  have aux_sym_2286 : auxDef_13846 g ∣ M := ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans hd
  have aux_sym_5663 : 4 ∣ M := dvd_trans ⟨auxDef_7779 g (aux_sym_27 g) * auxDef_1896 g (aux_sym_27 g), by rw [auxDef_13846]; ring⟩ aux_sym_2286
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ aux_sym_5663
  have h₁ := aux_lem_32615 g M n hn (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd))
  have h₂ := (aux_lem_30686 g).2 M hM aux_sym_2286
  have h₃ := aux_lem_1106 g M hM (((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans hd)
  have h₄ := (aux_lem_30703 g 2 le_rfl).2 M hM aux_sym_5663 d2
  have h₅ := (aux_decl_980 g).2 M hM ((dvd_mul_right _ _).trans aux_sym_2286)
  refine ⟨aux_sym_5663, ⟨matrix_complex_mem_lem_6, fun T hT => card_eq_of_finset_lem_4 (iff_of_finset_lem_5.1 hT), det_complex_eq_lem_7 d2, prod_ne_zero_lem_13 aux_sym_5663,
    ⟨_, _, one_div_pos.2 (Nat.cast_pos.2 (by unfold aux_decl_456; positivity)), h₁⟩, ?_, ?_, ?_, eq_zero_of_complex_deriv_lem_3 h₅⟩, h₁⟩
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (toAuxStruct76 x) (fun P h_step_1237 => by
        show eval (toAuxStruct76 x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, aux_sym_1855⟩ := AuxNs394.eval_of_mvpoly_linear_map_lem (homogeneousComponent_isHomogeneous k P) (toAuxStruct76 (g := g) (M := M))
        refine (aux_sym_1855 x).trans (hP k Q hQ fun τ hτ => (aux_sym_1855 _).symm.trans ?_)
        show eval (toAuxStruct76 (aux_sym_9136 M τ)) _ = 0
        rw [aux_eq_lem_8482]
        exact eval_of_mvpoly_lem_14 P _ (fun s => h_step_1237 _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (iff_of_finset_lem_30 T).1 (iff_of_finset_lem_5.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • aux_sym_9136 M τ := complex_injective_lem_2 (by rw [map_smul, aux_eq_lem_8482]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [card_eq_of_finset_lem_4 (iff_of_finset_lem_5.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, h_step_54949⟩ := (aux_iff_lem_698 τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, h_step_54949⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (aux_iff_lem_698 _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', h_step_51736, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (h_step_51736 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := aux_lem_1897 AuxNs6580.aux_lem_19046 g M τ c hM d2 hτ
    have aux_sym_5336 := e1 0 c'
    have aux_sym_5555 := e2 0 c
    rw [mulVec_zero] at aux_sym_5336 aux_sym_5555
    have aux_sym_3657 : κ * matrixComplexDef_138 M τ c' = h 0 * ε c' * matrixComplexDef_138 M τ c' := by
      rw [← e] at aux_sym_5336
      exact (congrFun h_step_54949 c').symm.trans aux_sym_5336
    have aux_sym_9236 : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn aux_sym_3657, mul_div_cancel_left₀ _ (h0 0)]
    rw [aux_sym_9236] at aux_sym_5555
    exact aux_sym_5555
  · intro γ hγ
    obtain ⟨τ, hτ, h_step_31574⟩ := aux_lem_32277 g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (aux_sym_47 γ.1 τ) hτ (aux_lem_29930 g _ _ γ.2 hτ).2
      ((aux_iff_lem_698 _ _).1 (aux_mem_lem_2286 hγ τ hτ))
    let d : aux_sym_5458 g := ⟨δ, hδ⟩
    have hM' := aux_lem_18577 g
    have hfix : matrixComplexDef_3 (d⁻¹ * γ).1 τ = τ := by
      rw [show matrixComplexDef_3 (d⁻¹ * γ).1 τ = matrixComplexDef_3 d⁻¹.1 (aux_sym_47 γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show matrixComplexDef_3 (d⁻¹ * d).1 τ = matrixComplexDef_3 d⁻¹.1 (matrixComplexDef_3 δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact aux_lem_9224 g τ
    have h_step_34342 : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases h_step_31574 _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [h_step_34342, h1, mul_one]; exact hcg
    · right; rw [h_step_34342, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem aux_lem_29554 : ringHomComplexDef_64 := by
  intro g L hL hd σ k hk τ hτ
  have aux_sym_5663 : 4 ∣ L := dvd_trans ⟨auxDef_7779 g (aux_sym_27 g) * auxDef_1896 g (aux_sym_27 g), by rw [auxDef_13846]; ring⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, aux_sym_6527⟩ := aux_eq_lem_7901 (L := 2 * L ^ 2) (by positivity) k
  have h_step_38411 : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast aux_sym_6527
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, eq_of_complex_lem_256, map_zpow₀, hk, ← eq_of_complex_lem_256, mul_div_assoc]
  have h_step_21305 : σ (complexExpDef_8 L 1) = complexExpDef_8 L k' := by
    have e1 : complexExpDef_8 L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [complexExpDef_8, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, complexExpDef_8, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [h_step_38411]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (complexExpDef_8 L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [complexExpDef_8] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : complexExpDef_8 L k' = complexExpDef_8 L 1 ^ k' := by
      rw [complexExpDef_8, complexExpDef_8, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [h_step_21305, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := aux_lem_23465 g L hL k' hcop
  have hε : ∀ c : aux_sym_10374 g L, complexExpSumDef_5 L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := aux_lem_4083 g L hL aux_sym_5663 τ hτ
  have hχ' : ∀ c ∈ T, matrixComplexDef_138 L τ c ≠ 0 := by
    rw [mvpolyComplexFinsetDef_19, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [aux_sym_5297] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := (aux_lem_30686 g).2 L hL hd
    (fun c => σ (matrixComplexDef_138 L τ (w.symm c)) / complexExpSumDef_5 L k' (w.symm c))
    (fun P hP => by
      have := aux_lem_12545 g L hL σ k' hcop h_step_21305 w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, aux_lem_11605 g L hL k' aux_sym_5663 hcop w hw T hT, by
      rw [mvpolyComplexFinsetDef_19, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (matrixComplexDef_138 L τ c) = complexExpSumDef_5 L k' c * (s * matrixComplexDef_138 L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, aux_sym_5297] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => aux_eq_lem_7901 hL (-y (.inr j))
    choose b q hq using fun j => aux_eq_lem_7901 hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have h_step_38291 : ∀ j, ((fromBlocks (k • 1) 0 0 1 : AuxNs196 g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : AuxNs196 g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [aux_eq_lem_7111 τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      aux_eq_lem_7111 τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, h_step_38291]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * h_step_38411),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [complexExpSumDef_5, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [h_step_38291, yr, hw, auxDef_13416]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end aux_sym_9078.N
