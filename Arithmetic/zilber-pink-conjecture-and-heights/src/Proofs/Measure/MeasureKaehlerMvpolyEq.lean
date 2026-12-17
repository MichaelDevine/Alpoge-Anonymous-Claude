module
public import Proofs.NumberField.NumberFieldKaehlerMvpoly2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private lemma aeval_of_mvpoly_lem_11 {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f : σ → A)
    (p : MvPolynomial σ ℤ) : φ (aeval f p) = aeval (φ ∘ f) p := by
  simp only [aeval_def, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

private lemma aeval_eq_of_mvpoly_lem_116 {A σ : Type*} [CommRing A] (w : σ → ℕ) (f : σ → A) (t : A)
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

private lemma aeval_sum_of_mvpoly_lem_8 {A ι κ : Type*} [CommRing A] {n G : ℕ}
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
    rw [aeval_eq_of_mvpoly_lem_116 _ _ _ _ (hd j), mul_pow, ← pow_mul]
    have hj : (j + 1 : ℕ) + (n - 1 - j) = n := by omega
    have : G * n = (j + 1) * G + G * (n - 1 - j) := by
      conv_lhs => rw [← hj]
      ring
    rw [this, pow_add]
    ring

private lemma of_alg_hom_sum_lem_2 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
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

theorem aux_lem_16514 : auxDef_6048 := by
  intro hq aux_sym_4200 h_step_39849 hbase hinj h_step_20985 hrw hχ g M hM N₁ h4 hU τ hτ L _ _ i y κ hκ _ F _ _ ρ hρ m₀
    h_step_51422 L' _ _ _ K' _ _ _ _ _ _ b a β hyb hx0 aux_sym_4336 hdu
  classical
  have hθ : ∀ c, matrixComplexDef_138 M τ c = κ * i (y c) := fun c => by
    simpa using congrFun hκ c
  have h_step_18868 : κ ≠ 0 := by
    rintro rfl
    obtain ⟨T, hT, aux_sym_8036⟩ := hχ g M hM h4 τ hτ
    obtain ⟨c, h_step_14040, -⟩ := hT.2.surjOn (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} by simp)
    apply aux_sym_8036
    simp only [mvpolyComplexFinsetDef_19, map_prod, eval_X, aux_sym_5297]
    exact Finset.prod_eq_zero (Finset.mem_coe.mp h_step_14040) (by simp [hθ])
  have aux_sym_989 : matrixComplexDef_138 M τ b ≠ 0 := by
    rw [hθ]
    exact mul_ne_zero h_step_18868 ((map_ne_zero i).mpr hyb)
  have key : ∀ e : Fin (g + 1) → aux_sym_10374 g M, ∃ V : intermediateFieldMvpolyAlgHomDef_5 hM ρ,
      kaehlerSumDef L (fun j => auxDef_13540 hM ρ (e j)) =
        (V * algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2)) • m₀.kaehlerAlgHomCoeffDef L _ ∧
      ∃ (n : ℕ) (d : Fin n → MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℤ),
        (∀ j, (d j).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1))
          ((j + 1) * (g + 1))) ∧
        ((N₁ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y c / y b))
            (auxDef_13540 hM ρ)) (d j) * ((N₁ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * V) ^ (n - 1 - (j : ℕ))
          = 0 := by
    intro e
    obtain ⟨c, hc⟩ := h_step_39849 g L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) m₀
      (kaehlerSumDef L fun j => auxDef_13540 hM ρ (e j))
    have hA : algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2) ≠ 0 :=
      (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
    obtain ⟨V, h_step_5169⟩ : ∃ V, V * algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2) = c :=
      ⟨c / algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2), div_mul_cancel₀ c hA⟩
    refine ⟨V, by rw [h_step_5169]; exact hc, ?_⟩
    obtain ⟨n, d, hd, aux_sym_8526⟩ := hU (fun s => Option.elim s (e 0) fun j => e j.succ) b
    refine ⟨n, d, hd, ?_⟩
    have h_step_38824 := hrw g M hM τ hτ L i y κ hκ h_step_18868 F ρ hρ m₀ h_step_51422 b e V hyb
      (by rw [smul_smul, h_step_5169]; exact hc)
    let subst : aux_sym_10374 g M ⊕ aux_sym_10374 g M →
        MvPolynomial (Option (aux_sym_10374 g M)) L :=
      Sum.elim (fun c => MvPolynomial.C (y c / y b)) (fun c => X (some c))
    let P : MvPolynomial (Option (aux_sym_10374 g M)) L :=
      ((N₁ : MvPolynomial (Option (aux_sym_10374 g M)) L) * X none) ^ n + ∑ j : Fin n,
        aeval subst (d j) * ((N₁ : MvPolynomial (Option (aux_sym_10374 g M)) L) * X none) ^
          (n - 1 - (j : ℕ))
    let k : Option (aux_sym_10374 g M) → intermediateFieldMvpolyAlgHomDef_5 hM ρ :=
      fun o => Option.elim o V (auxDef_13540 hM ρ)
    have h_step_22817 : (⇑(aeval k : MvPolynomial _ L →ₐ[L] intermediateFieldMvpolyAlgHomDef_5 hM ρ).toRingHom ∘ subst) =
        Sum.elim (fun c => algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y c / y b))
          (auxDef_13540 hM ρ) := by
      funext s
      cases s <;> simp [subst, k]
    have aux_sym_10693 : aeval k P = ((N₁ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y c / y b))
            (auxDef_13540 hM ρ)) (d j) *
            ((N₁ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * V) ^ (n - 1 - (j : ℕ)) := by
      simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, aeval_X]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      rw [← h_step_22817, ← aeval_of_mvpoly_lem_11]
      rfl
    rw [← aux_sym_10693]
    apply hinj g M hM L i τ F ρ hτ hρ
    obtain ⟨hr, aux_sym_398⟩ := h_step_20985 g M hM L i τ F ρ hτ hρ
    filter_upwards [aux_sym_398 _ P k, MeasureTheory.ae_all_iff.2 hr, h_step_38824] with z hz h_step_28515 h_step_2787
    rw [hz]
    set t := (aux_sym_3667 M τ z (aux_sym_5276 hM))⁻¹
    set aux_sym_5600 := fun o => mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
      ((k o : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z
    have hs : (⇑(eval₂Hom i aux_sym_5600) ∘ subst) = Sum.elim
        (fun c => matrixComplexDef_138 M τ c / matrixComplexDef_138 M τ b)
        (fun c => aux_sym_3667 M τ z c * t) := by
      funext s
      cases s with
      | inl c => simp [subst, hθ, map_div₀, mul_div_mul_left _ _ h_step_18868]
      | inr c => simp [subst, aux_sym_5600, k, h_step_28515 c, div_eq_mul_inv, t]
    have h_step_48820 : aux_sym_5600 none =
        matrixComplexOptionDef_5 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b *
          t ^ (g + 1) := by
      simp [aux_sym_5600, k, h_step_2787, div_eq_mul_inv, inv_pow, t]
    show eval₂Hom i aux_sym_5600 P = 0
    have h_step_12338 : ∀ j, eval₂Hom i aux_sym_5600 (aeval subst (d j)) = aeval (Sum.elim
        (fun c => matrixComplexDef_138 M τ c / matrixComplexDef_138 M τ b)
        (fun c => aux_sym_3667 M τ z c * t)) (d j) := fun j => by
      rw [← hs]
      exact aeval_of_mvpoly_lem_11 _ _ _
    simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, eval₂Hom_X', h_step_12338, h_step_48820]
    rw [show ∀ w : ℂ, (N₁ : ℂ) * (w * t ^ (g + 1)) = N₁ * w * t ^ (g + 1) from fun w => by ring,
      aeval_sum_of_mvpoly_lem_8 d hd (fun c => matrixComplexDef_138 M τ c / matrixComplexDef_138 M τ b)
        (fun c => aux_sym_3667 M τ z c) t, aux_sym_8526 τ hτ aux_sym_989 z, mul_zero]

  choose V hVW h_step_46993 using key
  set x0 : K' := mvpolyAlgHomSumDef hM ρ (a 0)
  have hW : kaehlerSumDef L' (fun j => (mvpolyAlgHomSumDef hM ρ (a j) : K')) =
      ∑ e : Fin (g + 1) → aux_sym_10374 g M, (∏ j, algebraMap L' K' (a j (e j))) •
        ((algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (V e) * algebraMap L K' (y b ^ 2)) •
          m₀.kaehlerAlgHomCoeffDef L' K') := by
    rw [show (fun j => (mvpolyAlgHomSumDef hM ρ (a j) : K')) = fun j => ∑ c, algebraMap L' K' (a j c) *
        algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c) from rfl, aux_sym_4200]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hb := hbase g L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) m₀ L' K' (fun j => auxDef_13540 hM ρ (e j)) _
      (hVW e)
    rw [map_mul, ← IsScalarTower.algebraMap_apply] at hb
    exact congrArg _ hb
  have h_step_23945 : x0 ^ (g + 1) • exteriorPower.ιMulti K' g (fun j : Fin g =>
      KaehlerDifferential.D L' K' ((mvpolyAlgHomSumDef hM ρ (a j.succ) : K') / x0)) =
      kaehlerSumDef L' (fun j => (mvpolyAlgHomSumDef hM ρ (a j) : K')) :=
    hq g L' K' (fun j => (mvpolyAlgHomSumDef hM ρ (a j) : K')) hx0
  have aux_sym_8036 : algebraMap L K' (y b ^ 2) • m₀.kaehlerAlgHomCoeffDef L' K' ≠ 0 :=
    smul_ne_zero ((map_ne_zero _).2 (pow_ne_zero 2 hyb)) aux_sym_4336
  have hβ : x0 ^ (g + 1) * β = ∑ e : Fin (g + 1) → aux_sym_10374 g M,
      (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (V e) := by
    apply smul_left_injective K' aux_sym_8036
    simp only
    rw [← smul_smul, ← hdu, h_step_23945, hW, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mul_smul]
  have hY : ∀ c, algebraMap L K' (y c / y b) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun aux_sym_7980 : Fin (g + 1) × aux_sym_10374 g M => algebraMap L' K' (a aux_sym_7980.1 aux_sym_7980.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, rfl⟩))
  have hR : ∀ c, algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c) / x0 ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun aux_sym_7980 : Fin (g + 1) × aux_sym_10374 g M => algebraMap L' K' (a aux_sym_7980.1 aux_sym_7980.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)
  have hA : ∀ j c, algebraMap L' K' (a j c) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun aux_sym_7980 : Fin (g + 1) × aux_sym_10374 g M => algebraMap L' K' (a aux_sym_7980.1 aux_sym_7980.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c) / x0)) :=
    fun j c => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(j, c), rfl⟩)))
  have hint : ∀ e, IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun aux_sym_7980 : Fin (g + 1) × aux_sym_10374 g M => algebraMap L' K' (a aux_sym_7980.1 aux_sym_7980.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c) / x0)))
      ((N₁ : K') * algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    intro e
    obtain ⟨n, d, hd, hE⟩ := h_step_46993 e
    refine of_alg_hom_sum_lem_2
      (fun j => aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) _ ?_
    have h_step_22021 : ∀ j, algebraMap (Algebra.adjoin ℤ
        (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
          Set.range (fun aux_sym_7980 : Fin (g + 1) × aux_sym_10374 g M => algebraMap L' K' (a aux_sym_7980.1 aux_sym_7980.2)) ∪
          Set.range (fun c => algebraMap L K' (y c / y b)) ∪
          Set.range (fun c => algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c) / x0)))
        K' (aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) =
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c) * x0⁻¹)) (d j) := by
      intro j
      rw [← RingHom.coe_coe (algebraMap _ K'), aeval_of_mvpoly_lem_11]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [div_eq_mul_inv]
    simp only [h_step_22021]
    rw [aeval_sum_of_mvpoly_lem_8 d hd (fun c => algebraMap L K' (y c / y b))
      (fun c => algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c)) x0⁻¹]
    have h_step_42058 : ((N₁ : K') * algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (V e)) ^ n + ∑ j : Fin n,
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c))) (d j) *
        ((N₁ : K') * algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (V e)) ^ (n - 1 - (j : ℕ)) = 0 := by
      have h := congrArg (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K') hE
      rw [map_zero] at h
      rw [← h]
      simp only [map_add, map_pow, map_mul, map_natCast, map_sum]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      refine congrArg₂ _ ?_ rfl
      rw [aeval_of_mvpoly_lem_11]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [← IsScalarTower.algebraMap_apply]
    rw [h_step_42058, mul_zero]
  have h_step_11470 : (N₁ : K') * β = ∑ e : Fin (g + 1) → aux_sym_10374 g M,
      (∏ j, algebraMap L' K' (a j (e j))) *
        ((N₁ : K') * algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    have hx : x0 ^ (g + 1) ≠ 0 := pow_ne_zero _ hx0
    have hβ' : β = (∑ e : Fin (g + 1) → aux_sym_10374 g M,
        (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (V e)) *
          x0⁻¹ ^ (g + 1) := by
      rw [← hβ, inv_pow]
      field_simp
    rw [hβ', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h_step_11470]
  refine IsIntegral.sum _ fun e _ => IsIntegral.mul (IsIntegral.prod _ fun j _ => ?_) (hint e)
  exact isIntegral_algebraMap (x := (⟨_, hA j (e j)⟩ : Algebra.adjoin ℤ _))

end aux_sym_5167.aux_sym_6953
