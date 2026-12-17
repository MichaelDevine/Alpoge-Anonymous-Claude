import Proofs.MvPolynomial.MvpolyMatrixComplexEq7
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g : ℕ}

theorem aux_eq_lem_10794 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (γ : aux_sym_5458 g) (v : complexDef_360 g) (aux_sym_6589 : v ∈ aux_sym_7103 g) : sym (auxDef_2809 γ v) = aux_sym_47 γ.1 (sym v) := by
  obtain ⟨hd, -, e, -⟩ := (aux_sym_4350 g).2.2.2 γ v aux_sym_6589
  rw [← Matrix.fromBlocks_toBlocks (aux_sym_2041 ℂ γ), Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul] at e
  have e1 := (Matrix.fromRows_inj e).1
  rw [Matrix.mul_one] at e1
  have e2 : aux_sym_47 γ.1 (sym v) = ((aux_sym_2041 ℂ γ).toBlocks₁₁ * sym v + (aux_sym_2041 ℂ γ).toBlocks₁₂) * (den γ.1 (sym v))⁻¹ := rfl
  rw [e2, e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.mul_one]

theorem aux_exists_lem_319 (A : AuxNs196 g ℝ) : ∃ B, aux_sym_5701 B A :=
  ⟨∑ p : aux_sym_6975 g × aux_sym_6975 g, ‖A p.1 p.2‖, fun i j =>
    Finset.single_le_sum (f := fun p : aux_sym_6975 g × aux_sym_6975 g => ‖A p.1 p.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, j))⟩

theorem aux_le_lem_4109 (τ : aux_sym_3628 g) (hτ : τ ∈ aux_sym_5808 g) (x : aux_sym_6975 g → ℝ) : 0 ≤ aux_decl_70 τ x := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  rw [hx, aux_lem_2437 τ hτ.1]
  exact add_nonneg (hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg _) (hτ.2.posSemidef.dotProduct_mulVec_nonneg _)

theorem aux_eq_lem_7904 {R : Type} [Ring R] (ν : R) (h : ν * ν = 0) (n : ℕ) : (1 + ν) ^ n = 1 + n • ν := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, succ_nsmul]; abel

theorem aux_sym_10044 : auxDef_5406 := by
  intro aux_sym_4350 aux_sym_725 aux_sym_2347 aux_sym_8664 aux_sym_3790 aux_sym_5201 g m β T han hm hm0 hT hper
  obtain ⟨C, aux_sym_9197, hC⟩ := aux_sym_2347 g
  have hyI : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ AuxNs14 := fun y hy => by simpa [AuxNs14] using hy
  have aux_sym_1264 : ∀ u ∈ AuxNs14, ∀ n : ℕ, u + n * m ∈ AuxNs14 := fun u hu n => by simpa [AuxNs14] using hu
  have iter : ∀ u ∈ AuxNs14, ∀ n : ℕ, β (u + n * m) = auxDef_2809 (T ^ n) (β u) := by
    intro u hu n
    induction n with
    | zero => rw [pow_zero, (aux_sym_4350 g).2.2.1 _ (hm hu)]; simp
    | succ n ih =>
      rw [pow_succ', ((aux_sym_4350 g).2.2.2 _ _ (hm hu)).2.2.2, ← ih, ← hper _ (aux_sym_1264 u hu n)]
      congr 1
      push_cast
      ring
  have eqv : ∀ y : ℝ, 0 < y → ∀ n : ℕ,
      Eqv ((n * m / y) ^ 2 + 4) (sym (β (y * I))) (sym (auxDef_2809 (T ^ n) (β (y * I)))) := by
    intro y hy n
    have h := aux_sym_8664 g β han hm _ (hyI y hy) _ (aux_sym_1264 _ (hyI y hy) n)
    rw [iter _ (hyI y hy)] at h
    have e : ‖(y : ℂ) * I + n * m - (starRingEnd ℂ) (y * I)‖ ^ 2 / (((y : ℂ) * I + n * m).im * ((y : ℂ) * I).im) =
        (n * m / y) ^ 2 + 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      field_simp
      ring
    rwa [e] at h
  have aux_sym_6938 : ∀ y : ℝ, 0 < y → ∀ (n : ℕ) x,
      aux_decl_70 (sym (β (y * I))) (aux_sym_2041 ℝ (T ^ n) *ᵥ x) ≤ ((n * m / y) ^ 2 + 4) * aux_decl_70 (sym (β (y * I))) x := by
    intro y hy n x
    rw [← aux_eq_lem_4333 aux_sym_725 (T ^ n) _ (hm (hyI y hy)) x]
    exact (eqv y hy n _).2
  have hν : (T.1 - 1) * (T.1 - 1) = 0 := by
    have h1 : sym (β ((1 : ℝ) * I)) ∈ aux_sym_5808 g := hm (hyI 1 one_pos)
    obtain ⟨B, hB⟩ := aux_exists_lem_319 (aux_sym_822 (sym (β ((1 : ℝ) * I))))
    refine aux_sym_3790 _ T.1 (C * B * (m + 2)) hT fun n i j => ?_
    have := ((hC _ h1).2.2.2 _ h1).1 B ((m + 2) * (n + 1)) (aux_sym_2041 ℝ (T ^ n)) (by positivity) hB hB (fun x =>
      (aux_sym_6938 1 one_pos n x).trans (mul_le_mul_of_nonneg_right (by
        have a1 : (0 : ℝ) ≤ n := by positivity
        have a2 : (0 : ℝ) ≤ m := by positivity
        have a3 : (n * m + 2 : ℝ) ≤ (m + 2) * (n + 1) := by nlinarith
        have aux_sym_6438 := pow_le_pow_left₀ (by positivity) a3 2
        rw [div_one]
        nlinarith [mul_nonneg a1 a2]) (aux_le_lem_4109 _ h1 x))) i j
    rw [mul_assoc (C * B), ← SubmonoidClass.coe_pow, ← Int.norm_cast_real]
    exact this
  have aux_sym_3753 : T = 1 → ∃ b, AuxNs6770 β b ∧ Eqv (4 * m) (sym (β I)) (sym b) := fun h =>
    aux_sym_5201 g m β han hm hm0 fun u hu => by rw [hper u hu, h, (aux_sym_4350 g).2.2.1 _ (hm hu)]
  have hrec : AuxNs3567 β → T = 1 := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (C * B * 4) 0)
    have aux_sym_1930 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    obtain ⟨y, ⟨γ, hγ⟩, hy⟩ := (hB.and_eventually (eventually_ge_atTop ((n : ℝ) * m))).exists
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
    have aux_sym_6589 := hm (hyI y hy0)
    have hv' : sym (auxDef_2809 γ (β (y * I))) ∈ aux_sym_5808 g := ((aux_sym_4350 g).2.2.2 γ _ aux_sym_6589).2.1
    have h_step_30644 : (aux_sym_2041 ℝ T - 1) * (aux_sym_2041 ℝ T - 1) = 0 := by
      have := congrArg (Int.castRingHom ℝ).mapMatrix hν
      rw [map_mul, map_sub, map_one, map_zero] at this
      exact this
    have hp : aux_sym_2041 ℝ (T ^ n) = 1 + n • (aux_sym_2041 ℝ T - 1) := by
      rw [← aux_eq_lem_7904 _ h_step_30644, add_sub_cancel]
      exact map_pow (Int.castRingHom ℝ).mapMatrix T.1 n
    have h1 : ∀ x, aux_decl_70 (sym (β (y * I))) ((aux_sym_2041 ℝ T - 1) *ᵥ x) ≤ (4 / n) ^ 2 * aux_decl_70 (sym (β (y * I))) x := by
      intro x
      have a1 := aux_sym_6938 y hy0 n x
      have a2 := aux_le_lem_4109 _ aux_sym_6589 x
      have a3 : ((n * m / y) ^ 2 + 4 : ℝ) ≤ 5 := by
        have := pow_le_one₀ (n := 2) (by positivity) ((div_le_one hy0).2 hy)
        linarith
      have aux_sym_6438 := aux_le_lem_4109 _ aux_sym_6589 ((2 : ℝ) • x + (n : ℝ) • ((aux_sym_2041 ℝ T - 1) *ᵥ x))
      rw [hp, ← Nat.cast_smul_eq_nsmul ℝ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at a1
      generalize (aux_sym_2041 ℝ T - 1) *ᵥ x = z at a1 aux_sym_6438 ⊢
      have aux_sym_6135 := a1.trans (mul_le_mul_of_nonneg_right a3 a2)
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      simp only [aux_decl_70, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at a2 aux_sym_6438 aux_sym_6135 ⊢
      nlinarith
    have hi : aux_sym_2041 ℝ γ * aux_sym_2041 ℝ γ⁻¹ = 1 := by rw [← aux_eq_lem_12344, mul_inv_cancel, aux_eq_lem_1697]
    have e : aux_sym_2041 ℝ (γ * T * γ⁻¹) - 1 = aux_sym_2041 ℝ γ * ((aux_sym_2041 ℝ T - 1) * aux_sym_2041 ℝ γ⁻¹) := by
      rw [aux_eq_lem_12344, aux_eq_lem_12344, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hi, Matrix.mul_assoc]
    have h2 := ((hC _ hv').2.2.2 _ hv').1 B (4 / n) (aux_sym_2041 ℝ (γ * T * γ⁻¹) - 1) (by positivity) hγ hγ fun x => by
      rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, aux_eq_lem_4333 aux_sym_725 γ _ aux_sym_6589]
      refine (h1 _).trans (le_of_eq ?_)
      rw [← aux_eq_lem_4333 aux_sym_725 γ _ aux_sym_6589, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
    have h3 : C * B * (4 / n) < 1 := by
      rw [← mul_div_assoc, div_lt_one aux_sym_1930]
      exact lt_of_le_of_lt (le_max_left _ _) hn
    have h4 : γ * T * γ⁻¹ = 1 := by
      refine Subtype.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_))
      have a1 := lt_of_le_of_lt (h2 i j) h3
      have a2 : (aux_sym_2041 ℝ (γ * T * γ⁻¹) - 1) i j = ((((γ * T * γ⁻¹).1 - (1 : aux_sym_5458 g).1) i j : ℤ) : ℝ) := by
        rw [← aux_eq_lem_1697, Matrix.sub_apply, Matrix.sub_apply, Int.cast_sub]
        rfl
      rw [a2, Real.norm_eq_abs, ← Int.cast_abs] at a1
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast a1)
    simpa using h4
  refine ⟨hν, ?_, fun h => (aux_sym_3753 h).imp fun _ h => h.1, hrec, ?_, fun b hb => ?_⟩
  · have h1 := SymplecticGroup.mem_iff'.1 T.2
    have h2 : T.1 * (1 - (T.1 - 1)) = 1 := by
      have : T.1 * (1 - (T.1 - 1)) = 1 - (T.1 - 1) * (T.1 - 1) := by noncomm_ring
      rw [this, hν, sub_zero]
    have h3 : T.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * (1 - (T.1 - 1)) := by
      conv_rhs => rw [← h1, Matrix.mul_assoc, h2, Matrix.mul_one]
    unfold aux_sym_2941
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, h3]
    noncomm_ring
  · have := eqv 1 one_pos 1
    rw [pow_one, aux_eq_lem_10794 aux_sym_4350 _ _ (hm (hyI 1 one_pos))] at this
    simpa using this
  · obtain ⟨B, hB⟩ := aux_exists_lem_319 (aux_sym_10930 b)
    have h1 : ∀ᶠ y : ℝ in atTop, ∀ i j, ‖aux_sym_10930 (β (y * I)) i j‖ ≤ B + 1 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have := (((aux_sym_725 g).2.1 i j b hb.1).continuousAt.tendsto.comp hb.2).norm
      exact this.eventually_le_const (lt_of_le_of_lt (hB i j) (lt_add_one B))
    obtain ⟨b', hb', hE⟩ := aux_sym_3753 (hrec ⟨B + 1, ((h1.and (eventually_gt_atTop 0)).mono fun y hy =>
      ⟨1, by rw [(aux_sym_4350 g).2.2.1 _ (hm (hyI y hy.2))]; exact hy.1⟩).frequently⟩)
    rwa [tendsto_nhds_unique hb.2 hb'.2]

end aux_sym_9078.aux_sym_6091
