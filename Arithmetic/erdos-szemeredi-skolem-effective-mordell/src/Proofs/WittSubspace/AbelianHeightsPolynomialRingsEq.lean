module
public import Proofs.WittSubspace.AbelianHeightsWittSubspace512

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f : σ → A)
    (p : MvPolynomial σ ℤ) : φ (aeval f p) = aeval (φ ∘ f) p := by
  simp only [aeval_def, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

private lemma witt_subspace_eq_of_mvpoly_poly_lem_212 {A σ : Type*} [CommRing A] (w : σ → ℕ) (f : σ → A) (t : A)
    {m : ℕ} (p : MvPolynomial σ ℤ) (hp : p.IsWeightedHomogeneous w m) :
    aeval (fun v => t ^ w v * f v) p = t ^ m * aeval f p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hp (mem_support_iff.mp hd)
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul, mul_comm (w _)]
  ring

private lemma sum_eq_of_mvpoly_poly_lem_92 {A ι κ : Type*} [CommRing A] {n G : ℕ}
    (d : Fin n → MvPolynomial (ι ⊕ κ) ℤ)
    (hd : ∀ j, (d j).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1)) ((j + 1) * G))
    (u : ι → A) (v : κ → A) (t V : A) :
    (V * t ^ G) ^ n + ∑ j : Fin n, aeval (Sum.elim u fun c => v c * t) (d j) *
        (V * t ^ G) ^ (n - 1 - (j : ℕ)) =
      t ^ (G * n) * (V ^ n + ∑ j : Fin n, aeval (Sum.elim u v) (d j) * V ^ (n - 1 - (j : ℕ))) := by
  have hsub : (Sum.elim u fun c => v c * t) = fun s =>
      t ^ (Sum.elim (fun _ => 0) (fun _ => 1) s : ℕ) * Sum.elim u v s := by
    funext s
    cases s <;> simp [mul_comm]
  rw [hsub, mul_add, Finset.mul_sum]
  congr 1
  · rw [mul_pow, ← pow_mul, mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [witt_subspace_eq_of_mvpoly_poly_lem_212 _ _ _ _ (hd j), mul_pow, ← pow_mul]
    have hj : (j + 1 : ℕ) + (n - 1 - j) = n := by omega
    have : G * n = (j + 1) * G + G * (n - 1 - j) := by
      conv_lhs => rw [← hj]
      ring
    rw [this, pow_add]
    ring

private lemma witt_subspace_prop_of_sum_lem_8 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (c : Fin n → R) (w : A)
    (h : w ^ n + ∑ j : Fin n, algebraMap R A (c j) * w ^ (n - 1 - (j : ℕ)) = 0) :
    IsIntegral R w := by
  classical
  refine ⟨Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (n - 1 - (j : ℕ)),
    ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rcases n with _ | n
    · simp
    · refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j _ => ?_
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast (by omega : n + 1 - 1 - (j : ℕ) < n + 1)
  · simpa [Polynomial.eval₂_finsetSum] using h

theorem witt_subspace_eq_lem_1770 : IsWittSubspaceLtPred26 := by
  intro hq matrix_linear_eq_lem_5150 h_step_hyp_45128 hbase hinj h_step_hyp_23690 hrw hχ g M hM N₁ h4 hU τ hτ L _ _ i y κ hκ _ F _ _ ρ hρ m₀
    h_eq_hyp_8974 L' _ _ _ K' _ _ _ _ _ _ b a β hyb hx0 sumDef_264 hdu
  classical
  have hθ : ∀ c, matrixDef_668 M τ c = κ * i (y c) := fun c => by
    simpa using congrFun hκ c
  have h_le_hyp_5262 : κ ≠ 0 := by
    rintro rfl
    obtain ⟨T, hT, coeff_ne_zero_of_val_lem⟩ := hχ g M hM h4 τ hτ
    obtain ⟨c, h_card_hyp_30, -⟩ := hT.2.surjOn (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} by simp)
    apply coeff_ne_zero_of_val_lem
    simp only [mvpolyPolyProdDef_52, map_prod, eval_X, matrixDef_484]
    exact Finset.prod_eq_zero (Finset.mem_coe.mp h_card_hyp_30) (by simp [hθ])
  have polynomial_rings_eq_lem_496 : matrixDef_668 M τ b ≠ 0 := by
    rw [hθ]
    exact mul_ne_zero h_le_hyp_5262 ((map_ne_zero i).mpr hyb)
  have key : ∀ e : Fin (g + 1) → CoreArithmeticNs3768 g M, ∃ V : mvpolyPolyDef_804 hM ρ,
      wittSubspaceDef_512 L (fun j => IsDiffMatrixMatrixEventuallyPred hM ρ (e j)) =
        (V * algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2)) • m₀.primeSpectrumCoeffDef L _ ∧
      ∃ (n : ℕ) (d : Fin n → MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℤ),
        (∀ j, (d j).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1))
          ((j + 1) * (g + 1))) ∧
        ((N₁ : mvpolyPolyDef_804 hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (mvpolyPolyDef_804 hM ρ) (y c / y b))
            (IsDiffMatrixMatrixEventuallyPred hM ρ)) (d j) * ((N₁ : mvpolyPolyDef_804 hM ρ) * V) ^ (n - 1 - (j : ℕ))
          = 0 := by
    intro e
    obtain ⟨c, hc⟩ := h_step_hyp_45128 g L (mvpolyPolyDef_804 hM ρ) m₀
      (wittSubspaceDef_512 L fun j => IsDiffMatrixMatrixEventuallyPred hM ρ (e j))
    have hA : algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2) ≠ 0 :=
      (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
    obtain ⟨V, h_mem_hyp_452⟩ : ∃ V, V * algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2) = c :=
      ⟨c / algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2), div_mul_cancel₀ c hA⟩
    refine ⟨V, by rw [h_mem_hyp_452]; exact hc, ?_⟩
    obtain ⟨n, d, hd, coreArithmeticDef_2274⟩ := hU (fun s => Option.elim s (e 0) fun j => e j.succ) b
    refine ⟨n, d, hd, ?_⟩
    have h_eq_hyp_6764 := hrw g M hM τ hτ L i y κ hκ h_le_hyp_5262 F ρ hρ m₀ h_eq_hyp_8974 b e V hyb
      (by rw [smul_smul, h_mem_hyp_452]; exact hc)
    let subst : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M →
        MvPolynomial (Option (CoreArithmeticNs3768 g M)) L :=
      Sum.elim (fun c => MvPolynomial.C (y c / y b)) (fun c => X (some c))
    let P : MvPolynomial (Option (CoreArithmeticNs3768 g M)) L :=
      ((N₁ : MvPolynomial (Option (CoreArithmeticNs3768 g M)) L) * X none) ^ n + ∑ j : Fin n,
        aeval subst (d j) * ((N₁ : MvPolynomial (Option (CoreArithmeticNs3768 g M)) L) * X none) ^
          (n - 1 - (j : ℕ))
    let k : Option (CoreArithmeticNs3768 g M) → mvpolyPolyDef_804 hM ρ :=
      fun o => Option.elim o V (IsDiffMatrixMatrixEventuallyPred hM ρ)
    have h_mvpoly_poly_eq_hyp_24 : (⇑(aeval k : MvPolynomial _ L →ₐ[L] mvpolyPolyDef_804 hM ρ).toRingHom ∘ subst) =
        Sum.elim (fun c => algebraMap L (mvpolyPolyDef_804 hM ρ) (y c / y b))
          (IsDiffMatrixMatrixEventuallyPred hM ρ) := by
      funext s
      cases s <;> simp [subst, k]
    have primeZmodDef_58 : aeval k P = ((N₁ : mvpolyPolyDef_804 hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (mvpolyPolyDef_804 hM ρ) (y c / y b))
            (IsDiffMatrixMatrixEventuallyPred hM ρ)) (d j) *
            ((N₁ : mvpolyPolyDef_804 hM ρ) * V) ^ (n - 1 - (j : ℕ)) := by
      simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, aeval_X]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      rw [← h_mvpoly_poly_eq_hyp_24, ← polynomial_rings_eq_of_mvpoly_poly_lem_142]
      rfl
    rw [← primeZmodDef_58]
    apply hinj g M hM L i τ F ρ hτ hρ
    obtain ⟨hr, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_step_hyp_23690 g M hM L i τ F ρ hτ hρ
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12 _ P k, MeasureTheory.ae_all_iff.2 hr, h_eq_hyp_6764] with z hz h_ne_zero_hyp_1034 h_norm_le_hyp_4
    rw [hz]
    set t := (matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM))⁻¹
    set val_prod_le_lem := fun o => mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ
      ((k o : mvpolyPolyDef_804 hM ρ) : F) z
    have hs : (⇑(eval₂Hom i val_prod_le_lem) ∘ subst) = Sum.elim
        (fun c => matrixDef_668 M τ c / matrixDef_668 M τ b)
        (fun c => matrixDef_362 M τ z c * t) := by
      funext s
      cases s with
      | inl c => simp [subst, hθ, map_div₀, mul_div_mul_left _ _ h_le_hyp_5262]
      | inr c => simp [subst, val_prod_le_lem, k, h_ne_zero_hyp_1034 c, div_eq_mul_inv, t]
    have h_eq_hyp_8526 : val_prod_le_lem none =
        matrixDef_166 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b *
          t ^ (g + 1) := by
      simp [val_prod_le_lem, k, h_norm_le_hyp_4, div_eq_mul_inv, inv_pow, t]
    show eval₂Hom i val_prod_le_lem P = 0
    have h_abs_hyp_36 : ∀ j, eval₂Hom i val_prod_le_lem (aeval subst (d j)) = aeval (Sum.elim
        (fun c => matrixDef_668 M τ c / matrixDef_668 M τ b)
        (fun c => matrixDef_362 M τ z c * t)) (d j) := fun j => by
      rw [← hs]
      exact polynomial_rings_eq_of_mvpoly_poly_lem_142 _ _ _
    simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, eval₂Hom_X', h_abs_hyp_36, h_eq_hyp_8526]
    rw [show ∀ w : ℂ, (N₁ : ℂ) * (w * t ^ (g + 1)) = N₁ * w * t ^ (g + 1) from fun w => by ring,
      sum_eq_of_mvpoly_poly_lem_92 d hd (fun c => matrixDef_668 M τ c / matrixDef_668 M τ b)
        (fun c => matrixDef_362 M τ z c) t, coreArithmeticDef_2274 τ hτ polynomial_rings_eq_lem_496 z, mul_zero]

  choose V hVW h_step_hyp_53082 using key
  set x0 : K' := mvpolyPolyDef_894 hM ρ (a 0)
  have hW : wittSubspaceDef_512 L' (fun j => (mvpolyPolyDef_894 hM ρ (a j) : K')) =
      ∑ e : Fin (g + 1) → CoreArithmeticNs3768 g M, (∏ j, algebraMap L' K' (a j (e j))) •
        ((algebraMap (mvpolyPolyDef_804 hM ρ) K' (V e) * algebraMap L K' (y b ^ 2)) •
          m₀.primeSpectrumCoeffDef L' K') := by
    rw [show (fun j => (mvpolyPolyDef_894 hM ρ (a j) : K')) = fun j => ∑ c, algebraMap L' K' (a j c) *
        algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c) from rfl, matrix_linear_eq_lem_5150]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hb := hbase g L (mvpolyPolyDef_804 hM ρ) m₀ L' K' (fun j => IsDiffMatrixMatrixEventuallyPred hM ρ (e j)) _
      (hVW e)
    rw [map_mul, ← IsScalarTower.algebraMap_apply] at hb
    exact congrArg _ hb
  have h_step_hyp_27074 : x0 ^ (g + 1) • exteriorPower.ιMulti K' g (fun j : Fin g =>
      KaehlerDifferential.D L' K' ((mvpolyPolyDef_894 hM ρ (a j.succ) : K') / x0)) =
      wittSubspaceDef_512 L' (fun j => (mvpolyPolyDef_894 hM ρ (a j) : K')) :=
    hq g L' K' (fun j => (mvpolyPolyDef_894 hM ρ (a j) : K')) hx0
  have coeff_ne_zero_of_val_lem : algebraMap L K' (y b ^ 2) • m₀.primeSpectrumCoeffDef L' K' ≠ 0 :=
    smul_ne_zero ((map_ne_zero _).2 (pow_ne_zero 2 hyb)) sumDef_264
  have hβ : x0 ^ (g + 1) * β = ∑ e : Fin (g + 1) → CoreArithmeticNs3768 g M,
      (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (mvpolyPolyDef_804 hM ρ) K' (V e) := by
    apply smul_left_injective K' coeff_ne_zero_of_val_lem
    simp only
    rw [← smul_smul, ← hdu, h_step_hyp_27074, hW, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mul_smul]
  have hY : ∀ c, algebraMap L K' (y c / y b) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun IsDerivExistsPred14 : Fin (g + 1) × CoreArithmeticNs3768 g M => algebraMap L' K' (a IsDerivExistsPred14.1 IsDerivExistsPred14.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, rfl⟩))
  have hR : ∀ c, algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c) / x0 ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun IsDerivExistsPred14 : Fin (g + 1) × CoreArithmeticNs3768 g M => algebraMap L' K' (a IsDerivExistsPred14.1 IsDerivExistsPred14.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)
  have hA : ∀ j c, algebraMap L' K' (a j c) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun IsDerivExistsPred14 : Fin (g + 1) × CoreArithmeticNs3768 g M => algebraMap L' K' (a IsDerivExistsPred14.1 IsDerivExistsPred14.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c) / x0)) :=
    fun j c => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(j, c), rfl⟩)))
  have hint : ∀ e, IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun IsDerivExistsPred14 : Fin (g + 1) × CoreArithmeticNs3768 g M => algebraMap L' K' (a IsDerivExistsPred14.1 IsDerivExistsPred14.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c) / x0)))
      ((N₁ : K') * algebraMap (mvpolyPolyDef_804 hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    intro e
    obtain ⟨n, d, hd, hE⟩ := h_step_hyp_53082 e
    refine witt_subspace_prop_of_sum_lem_8
      (fun j => aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) _ ?_
    have h_step_hyp_24874 : ∀ j, algebraMap (Algebra.adjoin ℤ
        (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
          Set.range (fun IsDerivExistsPred14 : Fin (g + 1) × CoreArithmeticNs3768 g M => algebraMap L' K' (a IsDerivExistsPred14.1 IsDerivExistsPred14.2)) ∪
          Set.range (fun c => algebraMap L K' (y c / y b)) ∪
          Set.range (fun c => algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c) / x0)))
        K' (aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) =
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c) * x0⁻¹)) (d j) := by
      intro j
      rw [← RingHom.coe_coe (algebraMap _ K'), polynomial_rings_eq_of_mvpoly_poly_lem_142]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [div_eq_mul_inv]
    simp only [h_step_hyp_24874]
    rw [sum_eq_of_mvpoly_poly_lem_92 d hd (fun c => algebraMap L K' (y c / y b))
      (fun c => algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c)) x0⁻¹]
    have h_exp_le_hyp_114 : ((N₁ : K') * algebraMap (mvpolyPolyDef_804 hM ρ) K' (V e)) ^ n + ∑ j : Fin n,
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c))) (d j) *
        ((N₁ : K') * algebraMap (mvpolyPolyDef_804 hM ρ) K' (V e)) ^ (n - 1 - (j : ℕ)) = 0 := by
      have h := congrArg (algebraMap (mvpolyPolyDef_804 hM ρ) K') hE
      rw [map_zero] at h
      rw [← h]
      simp only [map_add, map_pow, map_mul, map_natCast, map_sum]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      refine congrArg₂ _ ?_ rfl
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_142]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [← IsScalarTower.algebraMap_apply]
    rw [h_exp_le_hyp_114, mul_zero]
  have h_not_hyp_44 : (N₁ : K') * β = ∑ e : Fin (g + 1) → CoreArithmeticNs3768 g M,
      (∏ j, algebraMap L' K' (a j (e j))) *
        ((N₁ : K') * algebraMap (mvpolyPolyDef_804 hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    have hx : x0 ^ (g + 1) ≠ 0 := pow_ne_zero _ hx0
    have hβ' : β = (∑ e : Fin (g + 1) → CoreArithmeticNs3768 g M,
        (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (mvpolyPolyDef_804 hM ρ) K' (V e)) *
          x0⁻¹ ^ (g + 1) := by
      rw [← hβ, inv_pow]
      field_simp
    rw [hβ', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h_not_hyp_44]
  refine IsIntegral.sum _ fun e _ => IsIntegral.mul (IsIntegral.prod _ fun j _ => ?_) (hint e)
  exact isIntegral_algebraMap (x := (⟨_, hA j (e j)⟩ : Algebra.adjoin ℤ _))

end Arithmetic2.AbelianHeights
