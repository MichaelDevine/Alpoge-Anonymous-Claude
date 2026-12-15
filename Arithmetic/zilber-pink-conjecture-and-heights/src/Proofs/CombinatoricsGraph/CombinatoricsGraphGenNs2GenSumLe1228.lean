import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680

set_option autoImplicit false

noncomputable section

namespace OptimalSubvarieties.CombinatoricsGraphGenNs.CombinatoricsGraphGenNs2
open NumberField Finset

section gen
variable {K : Type} [Field K]

theorem sum_le_lem_1228 {ι : Type} (v : AbsoluteValue K ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (s : Finset ι)
    (f : ι → K) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem matrix_det_abs_le_lem_14 (v : AbsoluteValue K ℝ) (u : ℤˣ) (p : K) : v (u • p) = v p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.smul_def]; simp

theorem det_prod_le_of_matrix_lem_12 {r : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ r.factorial * ∏ j, M j := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, A (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin r), v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), ∏ j, M j := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [matrix_det_abs_le_lem_14, map_prod]
        exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)
    _ = r.factorial * ∏ j, M j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem det_prod_le_of_matrix_lem_10 {r : ℕ} (v : AbsoluteValue K ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ ∏ j, M j := by
  rw [Matrix.det_apply]
  refine sum_le_lem_1228 v core_arithmetic_eq_lem_15176 _ _ _ (Finset.prod_nonneg fun j _ => hM j) fun σ _ => ?_
  rw [matrix_det_abs_le_lem_14, map_prod]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)

theorem prod_le_lem_68 {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (f : Fin r → R) : v (∏ j, x j (f j)) ≤ ∏ j, ⨆ a, v (x j a) := by
  rw [map_prod]
  exact Finset.prod_le_prod₀ (fun j _ => v.nonneg _)
    (fun j _ => le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) (f j))

theorem prod_le_lem_254 {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (coeff_ne_zero_of_val_lem : ∀ j, ∃ a, x j a ≠ 0) : ∃ f : Fin r → R, ∏ j, ⨆ a, v (x j a) ≤ v (∏ j, x j (f j)) := by
  have hm : ∀ j, ∃ a, ∀ a', v (x j a') ≤ v (x j a) := by
    intro j
    obtain ⟨a0, -⟩ := coeff_ne_zero_of_val_lem j
    haveI : Nonempty R := ⟨a0⟩
    exact Finite.exists_max (fun a => v (x j a))
  choose f hf using hm
  refine ⟨f, ?_⟩
  rw [map_prod]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · obtain ⟨a0, -⟩ := coeff_ne_zero_of_val_lem j
    exact (v.nonneg _).trans (le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) a0)
  · obtain ⟨a0, -⟩ := coeff_ne_zero_of_val_lem j
    haveI : Nonempty R := ⟨a0⟩
    exact ciSup_le (hf j)

theorem witt_subspace_lt_of_matrix_det_lem {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (y : R → K) (a0 : R) (h : y a0 ≠ 0) :
    0 < ⨆ a, v (y a) := (v.pos h).trans_le (le_ciSup (Finite.bddAbove_range (fun a => v (y a))) a0)

theorem inf_place_prod_le_lem_2 {α : Type} (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : 1 ≤ ∏ᶠ a, f a :=
  finprod_induction (fun t => 1 ≤ t) le_rfl (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) h

theorem inf_place_prop_of_prod_lem_16 [NumberField K] (g : AbsoluteValue K ℝ → ℝ) :
    ((NumberField.multisetInfinitePlace K).map g).prod =
      ∏ w : InfinitePlace K, g w.1 ^ w.mult := by
  simp only [NumberField.multisetInfinitePlace, Multiset.map_bind, Multiset.prod_bind,
    Multiset.map_replicate, Multiset.prod_replicate]
  rfl

theorem card_le_lem_380 {G H : Type} [Group G] [Fintype G] [Group H] [DecidableEq H]
    (s : G →* H) (σ : H) :
    ((Finset.univ : Finset G).filter fun e => s e = σ).card ≤ Nat.card s.ker := by
  classical
  rcases ((Finset.univ : Finset G).filter fun e => s e = σ).eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
  · simp [h]
  · have hk : Nat.card s.ker = ((Finset.univ : Finset G).filter fun e => s e = 1).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => MonoidHom.mem_ker)
    rw [hk]
    refine card_le_card_of_injOn (fun e => e₀⁻¹ * e) ?_ ?_
    · intro e he
      simp only [mem_coe, Finset.mem_univ, true_and, mem_filter] at he₀ he ⊢
      rw [map_mul, map_inv, he₀, he, inv_mul_cancel]
    · intro a _ b _ hab
      exact mul_left_cancel hab

end gen

section galois_mem_lem_4
variable {K : IntermediateField ℚ ℂ} [NumberField K]

def IsCoreArithmeticEqPred10 (τ : K ≃ₐ[ℚ] K) : K →+* ℂ := (K.val : K →+* ℂ).comp (τ : K →+* K)

theorem inf_place_norm_eq_lem (τ : K ≃ₐ[ℚ] K) (y : K) :
    (InfinitePlace.mk (IsCoreArithmeticEqPred10 τ)).1 y = ‖((τ y : K) : ℂ)‖ :=
  InfinitePlace.apply _ _

theorem inf_place_prop_of_galois_lem_2 [IsGalois ℚ K] (g : AbsoluteValue K ℝ → ℝ) :
    ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (IsCoreArithmeticEqPred10 τ)).1 =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
  classical
  have hinj : Function.Injective (IsCoreArithmeticEqPred10 : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) := by
    intro τ τ' h
    exact AlgEquiv.ext fun y => Subtype.ext (RingHom.congr_fun h y)
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = Fintype.card (K →+* ℂ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, NumberField.Embeddings.card]
  have hb : Function.Bijective (IsCoreArithmeticEqPred10 : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  calc ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (IsCoreArithmeticEqPred10 τ)).1
      = ∑ φ : K →+* ℂ, g (InfinitePlace.mk φ).1 :=
        hb.sum_comp (fun φ => g (InfinitePlace.mk φ).1)
    _ = ∑ w : InfinitePlace K, ∑ φ ∈ (Finset.univ : Finset (K →+* ℂ)).filter (fun φ => InfinitePlace.mk φ = w),
          g (InfinitePlace.mk φ).1 :=
        (Finset.sum_fiberwise Finset.univ InfinitePlace.mk _).symm
    _ = ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2], Finset.sum_const,
          nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

end galois_mem_lem_4

end OptimalSubvarieties.CombinatoricsGraphGenNs.CombinatoricsGraphGenNs2

namespace OptimalSubvarieties.CombinatoricsGraphGenNs.CombinatoricsGraphGenNs2

def AbsStruct50 (r : ℕ) (R : Type) : Option (Fin r) → Type := fun o => Option.elim o (Fin r → R) (fun _ => R)

instance h_step_hyp_37352 (r : ℕ) (R : Type) [Fintype R] : ∀ o, Fintype (AbsStruct50 r R o)
  | none => inferInstanceAs (Fintype (Fin r → R))
  | some _ => inferInstanceAs (Fintype R)

def wittSubspaceDef_382 {K : Type} {r : ℕ} {R : Type} (Y : (Fin r → R) → K) (x : Fin r → R → K) : ∀ o, AbsStruct50 r R o → K
  | none => Y
  | some j => x j

def combinatoricsGraphDef_350 (r : ℕ) : Option (Fin r) → ℤ := fun o => Option.elim o 1 (fun _ => -1)

end OptimalSubvarieties.CombinatoricsGraphGenNs.CombinatoricsGraphGenNs2

namespace OptimalSubvarieties.CombinatoricsGraphGenNs

open NumberField Finset OptimalSubvarieties.CombinatoricsGraphGenNs.CombinatoricsGraphGenNs2
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560)

theorem combinatorics_graph_eq_lem_4604 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct → OptimalSubvarieties.MatrixLinearNs1842.BinaryPolynomial := by
  intro h_ne_zero_hyp_280 K _ _ G R _ _ _ s d r x A η γ IsPolyCoeffNatDegLePred6 diff_det_eq_of_matrix_lem_6 hη hA hx hσ
  classical
  obtain ⟨D, hD⟩ : ∃ D : K, D = A.det := ⟨_, rfl⟩
  rw [← hD] at diff_det_eq_of_matrix_lem_6 hσ
  set matrix_linear_eq_zero_lem_172 : AbsoluteValue K ℝ := (InfinitePlace.mk (IsCoreArithmeticEqPred10 (1 : K ≃ₐ[ℚ] K))).1
  have coeff_ne_zero_of_val_lem : ∀ j, ∃ a, x j a ≠ 0 := by
    intro j
    by_contra hc
    push_neg at hc
    apply diff_det_eq_of_matrix_lem_6
    rw [hD]
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have h1 : matrix_linear_eq_zero_lem_172 (A i j) ≤ 0 :=
      (hA i j matrix_linear_eq_zero_lem_172).trans (Real.iSup_le (fun a => by rw [hc a, map_zero]) le_rfl)
    exact (AbsoluteValue.eq_zero matrix_linear_eq_zero_lem_172).mp (le_antisymm h1 (matrix_linear_eq_zero_lem_172.nonneg _))
  set n : ℕ := Module.finrank ℚ K with h_step_hyp_57984
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨Y, h_step_hyp_54166⟩ : ∃ Y : (Fin r → R) → K, Y = fun f => ∏ j, x j (f j) := ⟨_, rfl⟩
  obtain ⟨W, h_eq_hyp_5796⟩ : ∃ W : (Fin r → R) → K, W = fun f => D⁻¹ * Y f := ⟨_, rfl⟩
  have hsup : ∀ (v : AbsoluteValue K ℝ) j, 0 < ⨆ a, v (x j a) := fun v j => by
    obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem j
    exact witt_subspace_lt_of_matrix_det_lem v (x j) a ha
  have hY : ∀ v : AbsoluteValue K ℝ, ∃ f, ∏ j, ⨆ a, v (x j a) ≤ v (Y f) := fun v => by
    rw [h_step_hyp_54166]; exact prod_le_lem_254 v x coeff_ne_zero_of_val_lem
  have h_step_hyp_41574 : ∀ (v : AbsoluteValue K ℝ) f, v (Y f) ≤ ∏ j, ⨆ a, v (x j a) := fun v f => by
    rw [h_step_hyp_54166]; exact prod_le_lem_68 v x f
  have h_step_hyp_57874 : ∀ v : AbsoluteValue K ℝ, ⨆ f, v (Y f) = ∏ j, ⨆ a, v (x j a) := by
    intro v
    obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46⟩ := hY v
    haveI : Nonempty (Fin r → R) := ⟨linear_recurrence_eq_lem_96⟩
    exact le_antisymm (ciSup_le (h_step_hyp_41574 v)) (core_arithmetic_eq_zero_lem_46.trans (le_ciSup (Finite.bddAbove_range (fun f => v (Y f))) linear_recurrence_eq_lem_96))
  have h_prod_lt_hyp : ∀ v : AbsoluteValue K ℝ, 0 < ∏ j, ⨆ a, v (x j a) :=
    fun v => Finset.prod_pos fun j _ => hsup v j
  have h_step_hyp_36436 : Y ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := hY matrix_linear_eq_zero_lem_172
    rw [congrFun h0 f] at hf
    have := h_prod_lt_hyp matrix_linear_eq_zero_lem_172
    simp only [Pi.zero_apply, map_zero] at hf
    linarith
  have h_step_hyp_43102 : ∀ v : AbsoluteValue K ℝ, 0 < v D := fun v => v.pos diff_det_eq_of_matrix_lem_6
  have h_nonempty_hyp_16 : W ≠ 0 := by
    intro h0
    apply h_step_hyp_36436
    funext f
    have h1 := congrFun h0 f
    rw [h_eq_hyp_5796] at h1
    simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero] at h1 ⊢
    exact h1.resolve_left diff_det_eq_of_matrix_lem_6
  have hWY : ∀ (v : AbsoluteValue K ℝ) f, v (W f) = v (Y f) / v D := by
    intro v f
    rw [h_eq_hyp_5796]
    simp only [map_mul, map_inv₀]
    ring
  have hB : absDef_560 (fun f => (Y f : ℂ)) ≤ ∑ j, absDef_560 (fun a => (x j a : ℂ)) := by
    have diff_on_diff_exists_lem_8 : ∀ v : AbsoluteValue K ℝ,
        ∑ o, (combinatoricsGraphDef_350 r o : ℝ) * Real.log (⨆ k, v (wittSubspaceDef_382 Y x o k)) ≤ 0 := by
      intro v
      rw [Fintype.sum_option]
      simp only [combinatoricsGraphDef_350, wittSubspaceDef_382, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
        Finset.sum_neg_distrib]
      change Real.log (⨆ f : Fin r → R, v (Y f)) + -∑ j, Real.log (⨆ a, v (x j a)) ≤ 0
      rw [h_step_hyp_57874 v, Real.log_prod (fun j _ => (hsup v j).ne')]
      linarith
    have h2 := h_ne_zero_hyp_280.2 K (Option (Fin r)) (AbsStruct50 r R) (wittSubspaceDef_382 Y x) (combinatoricsGraphDef_350 r) 0
      (fun o => by
        cases o with
        | none => exact h_step_hyp_36436
        | some j =>
          intro h
          obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem j
          exact ha (congrFun h a))
      diff_on_diff_exists_lem_8 (fun v _ => diff_on_diff_exists_lem_8 v)
    rw [Fintype.sum_option] at h2
    simp only [combinatoricsGraphDef_350, wittSubspaceDef_382, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
      Finset.sum_neg_distrib] at h2
    change absDef_560 (fun f : Fin r → R => (Y f : ℂ)) + -∑ j, absDef_560 (fun a => (x j a : ℂ)) ≤ 0 at h2
    linarith
  have h_step_hyp_35220 : absDef_560 (fun f => (Y f : ℂ)) = Height.logHeight W / n := by
    refine ((h_ne_zero_hyp_280.1 (Fin r → R) (fun f => (Y f : ℂ))).1 (Height.logHeight W / n)
      ⟨K, inferInstance, W, (D : ℂ), by exact_mod_cast diff_det_eq_of_matrix_lem_6, h_nonempty_hyp_16, fun f => ?_, ?_⟩).1
    · have e : D * W f = Y f := by rw [h_eq_hyp_5796]; exact mul_inv_cancel_left₀ diff_det_eq_of_matrix_lem_6 _
      show ((Y f : K) : ℂ) = (D : ℂ) * ((W f : K) : ℂ)
      rw [← e]
      norm_cast
    · rw [div_mul_cancel₀]
      exact_mod_cast hn.ne'
  have h_step_hyp_6884 : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ f, v (W f) := by
    intro v
    obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46⟩ : ∃ f, W f ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h_nonempty_hyp_16 (funext hc)
    exact witt_subspace_lt_of_matrix_det_lem v W linear_recurrence_eq_lem_96 core_arithmetic_eq_zero_lem_46
  have h_coeff_deg_lt_hyp : ∀ v : AbsoluteValue K ℝ,
      ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) ≤ Real.log (⨆ f, v (W f)) := by
    intro v
    obtain ⟨f, hf⟩ := hY v
    rw [← Real.log_prod (fun j _ => (hsup v j).ne'), ← Real.log_div (h_prod_lt_hyp v).ne' (h_step_hyp_43102 v).ne']
    apply Real.log_le_log (div_pos (h_prod_lt_hyp v) (h_step_hyp_43102 v))
    calc (∏ j, ⨆ a, v (x j a)) / v D ≤ v (Y f) / v D := div_le_div_of_nonneg_right hf (h_step_hyp_43102 v).le
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → 1 ≤ ⨆ f, v (W f) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨f, hf⟩ := hY v
    have h_prod_le_hyp_10 : v D ≤ ∏ j, ⨆ a, v (x j a) := by
      rw [hD]; exact det_prod_le_of_matrix_lem_10 v core_arithmetic_eq_lem_15176 A _ (fun j => (hsup v j).le) (fun i j => hA i j v)
    calc (1 : ℝ) ≤ v (Y f) / v D := by rw [le_div_iff₀ (h_step_hyp_43102 v), one_mul]; linarith
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have h_step_hyp_14410 : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) ≤
      Height.logHeight W := by
    unfold Height.logHeight
    rw [Height.mulHeight_eq h_nonempty_hyp_16]
    have e : (Height.AdmissibleAbsValues.archAbsVal : Multiset (AbsoluteValue K ℝ)) =
      NumberField.multisetInfinitePlace K := rfl
    rw [e, inf_place_prop_of_prod_lem_16]
    have hP : 0 < ∏ w : InfinitePlace K, (⨆ f, w.1 (W f)) ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (h_step_hyp_6884 _) _
    have hF : 1 ≤ ∏ᶠ v : (Height.AdmissibleAbsValues.nonarchAbsVal : Set (AbsoluteValue K ℝ)),
        ⨆ f, (v : AbsoluteValue K ℝ) (W f) :=
      inf_place_prod_le_lem_2 _ fun v => hnon v (Height.AdmissibleAbsValues.isNonarchimedean _ v.2)
    rw [Real.log_mul hP.ne' (by linarith), Real.log_prod (fun w _ => (pow_pos (h_step_hyp_6884 _) _).ne')]
    have := Real.log_nonneg hF
    simp only [Real.log_pow]
    linarith
  obtain ⟨MatrixLinearNs1836, hGf⟩ : ∃ MatrixLinearNs1836 : AbsoluteValue K ℝ → ℝ,
      MatrixLinearNs1836 = fun v => ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) := ⟨_, rfl⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_sum_eq_hyp_24 : ∑ τ : K ≃ₐ[ℚ] K, MatrixLinearNs1836 (InfinitePlace.mk (IsCoreArithmeticEqPred10 τ)).1 ≤ n * (r * η) := by
    rw [inf_place_prop_of_galois_lem_2]
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * MatrixLinearNs1836 w.1
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (by rw [hGf]; exact h_coeff_deg_lt_hyp w.1) (Nat.cast_nonneg _)
      _ ≤ Height.logHeight W := h_step_hyp_14410
      _ = n * absDef_560 (fun f => (Y f : ℂ)) := by rw [h_step_hyp_35220]; field_simp
      _ ≤ n * (r * η) := by
          refine mul_le_mul_of_nonneg_left (hB.trans ?_) (Nat.cast_nonneg _)
          calc ∑ j, absDef_560 (fun a => (x j a : ℂ)) ≤ ∑ _j : Fin r, η := Finset.sum_le_sum fun j _ => hx j
            _ = r * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_eq_hyp_2206 : Real.log ((r : ℝ) ^ r) = r * Real.log r := Real.log_pow _ _
  have h_finrank_lt_hyp_28 : (0 : ℝ) < (r : ℝ) ^ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h]; simp
    · exact pow_pos (by exact_mod_cast h) _
  have h_step_hyp_42154 : ∀ v : AbsoluteValue K ℝ, 0 ≤ MatrixLinearNs1836 v + r * Real.log r := by
    intro v
    have h1 := det_prod_le_of_matrix_lem_12 v A (fun j => ⨆ a, v (x j a)) (fun i j => hA i j v)
    rw [← hD] at h1
    have h2 : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    have h3 : v D ≤ (r : ℝ) ^ r * ∏ j, ⨆ a, v (x j a) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (h_prod_lt_hyp v).le)
    have h4 := Real.log_le_log (h_step_hyp_43102 v) h3
    rw [Real.log_mul h_finrank_lt_hyp_28.ne' (h_prod_lt_hyp v).ne', h_eq_hyp_2206, Real.log_prod (fun j _ => (hsup v j).ne')] at h4
    rw [hGf]
    linarith
  have hγ : ∀ e : G, γ e ≤ MatrixLinearNs1836 (InfinitePlace.mk (IsCoreArithmeticEqPred10 (s e))).1 + r * Real.log r := by
    intro e
    have h1 := hσ e
    have hp : 0 < ∏ j, ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      have := h_prod_lt_hyp (InfinitePlace.mk (IsCoreArithmeticEqPred10 (s e))).1
      simpa only [inf_place_norm_eq_lem] using this
    have h_step_hyp_15138 : 0 < ‖((s e D : K) : ℂ)‖ := by
      have := h_step_hyp_43102 (InfinitePlace.mk (IsCoreArithmeticEqPred10 (s e))).1
      simpa only [inf_place_norm_eq_lem] using this
    have hsj : ∀ j, 0 < ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      intro j
      have := hsup (InfinitePlace.mk (IsCoreArithmeticEqPred10 (s e))).1 j
      simpa only [inf_place_norm_eq_lem] using this
    have h4 := Real.log_le_log h_step_hyp_15138 h1
    rw [Real.log_mul (mul_pos h_finrank_lt_hyp_28 (Real.exp_pos _)).ne' hp.ne',
      Real.log_mul h_finrank_lt_hyp_28.ne' (Real.exp_pos _).ne', Real.log_exp, h_eq_hyp_2206,
      Real.log_prod (fun j _ => (hsj j).ne')] at h4
    rw [hGf]
    simp only [inf_place_norm_eq_lem]
    linarith
  set Q : (K ≃ₐ[ℚ] K) → ℝ := fun τ => MatrixLinearNs1836 (InfinitePlace.mk (IsCoreArithmeticEqPred10 τ)).1 + r * Real.log r
    with hQ
  have h_ne_zero_hyp_604 : ∀ τ, 0 ≤ Q τ := fun τ => h_step_hyp_42154 _
  have h_step_hyp_26934 : ∑ e, Q (s e) ≤ Nat.card s.ker * ∑ τ, Q τ := by
    rw [← sum_fiberwise (Finset.univ : Finset G) s (fun e => Q (s e)), mul_sum]
    refine sum_le_sum fun τ _ => ?_
    have : ∑ e ∈ (Finset.univ : Finset G) with s e = τ, Q (s e) =
        ((Finset.univ : Finset G).filter fun e => s e = τ).card * Q τ := by
      rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_lem_380 s τ) (h_ne_zero_hyp_604 τ)
  have h_card_eq_hyp_86 : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) = n := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have h_sum_hyp_250 : ∑ τ, Q τ ≤ n * (r * (η + Real.log r)) := by
    simp only [hQ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_card_eq_hyp_86]
    linarith [h_sum_eq_hyp_24]
  have hGcard : Nat.card G = Nat.card s.ker * Nat.card s.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have h_card_hyp_132 : ((Nat.card s.ker : ℝ) * n) ≤ d * Nat.card G := by
    have : Nat.card s.ker * n ≤ d * Nat.card G := by
      rw [hGcard]
      calc Nat.card s.ker * n ≤ Nat.card s.ker * (d * Nat.card s.range) := Nat.mul_le_mul_left _ IsPolyCoeffNatDegLePred6
        _ = d * (Nat.card s.ker * Nat.card s.range) := by ring
    exact_mod_cast this
  have hr0 : 0 ≤ (r : ℝ) * (η + Real.log r) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hη (Real.log_natCast_nonneg r))
  calc ∑ e, γ e ≤ ∑ e, Q (s e) := Finset.sum_le_sum fun e _ => hγ e
    _ ≤ Nat.card s.ker * ∑ τ, Q τ := h_step_hyp_26934
    _ ≤ Nat.card s.ker * (n * (r * (η + Real.log r))) :=
        mul_le_mul_of_nonneg_left h_sum_hyp_250 (Nat.cast_nonneg _)
    _ = (Nat.card s.ker * n) * (r * (η + Real.log r)) := by ring
    _ ≤ d * Nat.card G * (r * (η + Real.log r)) := mul_le_mul_of_nonneg_right h_card_hyp_132 hr0

end OptimalSubvarieties.CombinatoricsGraphGenNs

end
