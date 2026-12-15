import Mathlib
import Proofs.ArtinGalois.CombinatoricsGraphNs948MvpolyPolyStruct30

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open MvPolynomial

theorem lin_indep_eq_lem_84 {G ι : Type} [Fintype ι] (L : IntermediateField ℚ ℂ) (b : ι → G → L)
    (hb : LinearIndependent L b) : LinearIndependent ℂ (fun i g => ((b i g : L) : ℂ)) := by
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro z hz i
  let B := Module.Basis.ofVectorSpace L ℂ
  have key : ∀ β, ∀ i, B.repr (z i) β = 0 := by
    intro β
    apply hb (fun i => B.repr (z i) β)
    funext g
    have h1 := congrFun hz g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
    have h3 : (∑ i, (b i g) • z i) = ∑ i, z i * ((b i g : L) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_comm]
    have h2 : B.repr (∑ i, (b i g) • z i) β = ∑ i, B.repr (z i) β * b i g := by
      simp only [map_sum, LinearEquiv.map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rw [← h2, h3, h1, map_zero, Finsupp.zero_apply]
  have : B.repr (z i) = 0 := Finsupp.ext fun β => key β i
  simpa using this

theorem finrank_submodule_le_lem_14 {G : Type} [Fintype G] (L : IntermediateField ℚ ℂ) (X : Set (G → L)) :
    Module.finrank L (Submodule.span L X) ≤
      Module.finrank ℂ (Submodule.span ℂ ((fun v g => ((v g : L) : ℂ)) '' X)) := by
  classical
  obtain ⟨b, h_le_hyp_12828, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent L X
  have hfin : b.Finite := hli.setFinite
  letI := hfin.fintype
  rw [← mvpoly_poly_submodule_exists_lem_6, finrank_span_set_eq_card hli, Set.toFinset_card]
  have h_lin_indep_hyp_158 := lin_indep_eq_lem_84 L (fun v : b => (v : G → L)) hli
  rw [← finrank_span_eq_card h_lin_indep_hyp_158]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨v, rfl⟩
  exact ⟨v, h_le_hyp_12828 v.2, rfl⟩

theorem sum_eq_zero_lem_246 {G W : Type} [Fintype G] [Finite W] (MatrixLinearNs540 : W → G → ℂ) (ρ : ℕ)
    (T : (G → ℂ) →ₗ[ℂ] (Fin ρ → ℂ)) (hT : ∀ c, T c = 0 → ∀ w, ∑ g, MatrixLinearNs540 w g * c g = 0) :
    ∃ (m' : ℕ) (IsCoreArithmeticExistsPred526 : Fin m' → W), m' ≤ ρ ∧ ∀ c : G → ℂ, (∀ i, ∑ g, MatrixLinearNs540 (IsCoreArithmeticExistsPred526 i) g * c g = 0) →
      ∀ w, ∑ g, MatrixLinearNs540 w g * c g = 0 := by
  classical
  obtain ⟨b, h_le_hyp_6578, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent ℂ (Set.range MatrixLinearNs540)
  have hfin : b.Finite := (Set.finite_range MatrixLinearNs540).subset h_le_hyp_6578
  letI := hfin.fintype
  let u : Fin (Fintype.card b) → G → ℂ := fun i => ((Fintype.equivFin b).symm i : G → ℂ)
  have hu : ∀ i, ∃ w, MatrixLinearNs540 w = u i := fun i => h_le_hyp_6578 ((Fintype.equivFin b).symm i).2
  choose IsCoreArithmeticExistsPred526 prop_fld_1984 using hu
  refine ⟨Fintype.card b, IsCoreArithmeticExistsPred526, ?_, ?_⟩
  · have h_lin_indep_hyp_114 : LinearIndependent ℂ u := hli.comp _ (Fintype.equivFin b).symm.injective
    let A : Matrix (Fin (Fintype.card b)) G ℂ := Matrix.of u
    have hr : A.rank = Fintype.card b := by
      rw [Matrix.rank_eq_finrank_span_row, show Set.range A.row = Set.range u from rfl,
        finrank_span_eq_card h_lin_indep_hyp_114, Fintype.card_fin]
    have det_exists_lem_30 : LinearMap.ker T ≤ LinearMap.ker A.mulVecLin := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      funext i
      have := hT c hc (IsCoreArithmeticExistsPred526 i)
      rw [prop_fld_1984 i] at this
      simpa [A, Matrix.mulVec, dotProduct] using this
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    have h3 := Submodule.finrank_mono det_exists_lem_30
    have h4 : Module.finrank ℂ (LinearMap.range T) ≤ ρ := by
      have := Submodule.finrank_le (LinearMap.range T); simpa using this
    have h5 : A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin) := rfl
    omega
  · intro c hc w
    let φ : (G → ℂ) →ₗ[ℂ] ℂ := ∑ g, c g • LinearMap.proj g
    have hφ : ∀ v, φ v = ∑ g, v g * c g := by
      intro v; simp [φ, mul_comm]
    have hb : b ⊆ LinearMap.ker φ := by
      intro v core_arithmetic_eq_lem_15176
      have := hc ((Fintype.equivFin b) ⟨v, core_arithmetic_eq_lem_15176⟩)
      rw [prop_fld_1984] at this
      simp only [u, Equiv.symm_apply_apply] at this
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]; exact this
    have hw : MatrixLinearNs540 w ∈ LinearMap.ker φ := by
      have h := Submodule.span_le.mpr hb
      rw [mvpoly_poly_submodule_exists_lem_6] at h
      exact h (Submodule.subset_span ⟨w, rfl⟩)
    rw [LinearMap.mem_ker, hφ] at hw; exact hw

theorem matrix_linear_le_of_finrank_submodule_lem {M G : Type} [AddCommGroup M] [Module ℂ M] [Fintype G]
    (π : (G → ℂ) →ₗ[ℂ] M) (U : Submodule ℂ (G → ℂ)) (E : Submodule ℂ M) (s : ℕ)
    (f : Fin (s + 1) → M) (hf : ∀ i, f i ∈ LinearMap.range π)
    (hfE : ∀ a : Fin (s + 1) → ℂ, ∑ i, a i • f i ∈ E → a = 0)
    (hU : Fintype.card G ≤ s + Module.finrank ℂ U) : ¬ U ≤ E.comap π := by
  intro hle
  choose c hc using hf
  have hπ : ∀ a : Fin (s + 1) → ℂ, π (∑ i, a i • c i) = ∑ i, a i • f i := by
    intro a; simp [map_sum, hc]
  have hli : LinearIndependent ℂ c := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have : ∑ i, a i • f i ∈ E := by rw [← hπ, ha, map_zero]; exact E.zero_mem
    exact congrFun (hfE a this)
  have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range c)) = s + 1 := by
    rw [finrank_span_eq_card hli]; simp
  have hinf : U ⊓ Submodule.span ℂ (Set.range c) = ⊥ := by
    rw [eq_bot_iff]; intro v core_arithmetic_eq_lem_15176
    obtain ⟨hvU, h_step_hyp_192⟩ := Submodule.mem_inf.mp core_arithmetic_eq_lem_15176
    rw [Submodule.mem_span_range_iff_exists_fun] at h_step_hyp_192
    obtain ⟨a, rfl⟩ := h_step_hyp_192
    have hE : ∑ i, a i • f i ∈ E := by
      have := hle hvU; rw [Submodule.mem_comap, hπ] at this; exact this
    have := hfE a hE; subst this; simp
  have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ (Set.range c))
  rw [hinf, finrank_bot, add_zero] at this
  have h2 := Submodule.finrank_le (U ⊔ Submodule.span ℂ (Set.range c))
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

theorem sum_le_of_submodule_lem {M : Type} [AddCommGroup M] [Module ℂ M] (N : ℕ) (E : Fin N → Submodule ℂ M)
    (y : Fin N → M) (hy : ∀ t, y t ∉ E t) :
    ∃ a : Fin N → ℕ, (∀ t, a t ≤ N) ∧ ∀ t, ∑ s, (a s : ℂ) • y s ∉ E t := by
  classical
  have key : ∀ S : Finset (Fin N), ∃ a : Fin N → ℕ, (∀ t, a t ≤ N) ∧
      ∀ t, (∃ s ∈ S, y s ∉ E t) → ∑ s ∈ S, (a s : ℂ) • y s ∉ E t := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun _ => Nat.zero_le _, fun t ⟨s, hs, _⟩ => absurd hs (Finset.notMem_empty s)⟩
    | insert s₀ S hs₀ ih =>
      obtain ⟨a, ha, hS⟩ := ih
      set z := ∑ s ∈ S, (a s : ℂ) • y s with hz
      let schemes_curves_prop_lem_1272 : Fin N → Finset ℕ := fun t =>
        (Finset.range (N + 1)).filter (fun n => z + (n : ℂ) • y s₀ ∈ E t)
      let rel : Finset (Fin N) := Finset.univ.filter (fun t => z ∉ E t ∨ y s₀ ∉ E t)
      have h_step_hyp_23802 : ∀ t ∈ rel, (schemes_curves_prop_lem_1272 t).card ≤ 1 := by
        intro t ht
        simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.card_le_one]
        intro n₁ h₁ n₂ h₂
        simp only [schemes_curves_prop_lem_1272, Finset.mem_filter] at h₁ h₂
        by_contra coeff_ne_zero_of_val_lem
        have hsub : ((n₁ : ℂ) - n₂) • y s₀ ∈ E t := by
          have := (E t).sub_mem h₁.2 h₂.2; rw [sub_smul]; convert this using 1; abel
        have hne' : ((n₁ : ℂ) - n₂) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast coeff_ne_zero_of_val_lem
        have hy0 : y s₀ ∈ E t := by
          have := (E t).smul_mem ((n₁ : ℂ) - n₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at this
        have h_step_hyp_21172 : z ∈ E t := by
          have := (E t).sub_mem h₁.2 ((E t).smul_mem (n₁ : ℂ) hy0); simpa using this
        rcases ht with h | h <;> contradiction
      have hcard : (rel.biUnion schemes_curves_prop_lem_1272).card < (Finset.range (N + 1)).card := by
        calc (rel.biUnion schemes_curves_prop_lem_1272).card ≤ ∑ t ∈ rel, (schemes_curves_prop_lem_1272 t).card := Finset.card_biUnion_le
          _ ≤ ∑ t ∈ rel, 1 := Finset.sum_le_sum h_step_hyp_23802
          _ = rel.card := by simp
          _ ≤ N := by simpa using Finset.card_le_univ rel
          _ < _ := by simp
      obtain ⟨n, hn, hnb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨Function.update a s₀ n, ?_, ?_⟩
      · intro t
        by_cases h : t = s₀
        · subst h; simp only [Function.update_self]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        · simp only [Function.update_of_ne h]; exact ha t
      · intro t ht
        rw [Finset.sum_insert hs₀]
        have hsum : ∑ s ∈ S, ((Function.update a s₀ n s : ℕ) : ℂ) • y s = z := by
          rw [hz]
          exact Finset.sum_congr rfl fun s hs => by
            rw [Function.update_of_ne (by rintro rfl; exact hs₀ hs)]
        rw [hsum, Function.update_self, add_comm]
        have matrix_linear_mem_lem_1702 : t ∈ rel := by
          simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨s, hs, hsy⟩ := ht
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact Or.inr hsy
          · exact Or.inl (hS t ⟨s, hs, hsy⟩)
        intro hmem
        apply hnb
        rw [Finset.mem_biUnion]
        exact ⟨t, matrix_linear_mem_lem_1702, Finset.mem_filter.mpr ⟨hn, hmem⟩⟩
  obtain ⟨a, ha, h⟩ := key Finset.univ
  exact ⟨a, ha, fun t => h t ⟨t, Finset.mem_univ _, hy t⟩⟩

theorem matrix_linear_eq_lem_8438 (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (ψ : L →+* ℂ) :
    ∃ τ : ℂ ≃+* ℂ, ∀ a : L, τ a = ψ a := by
  classical
  let ψ' : L →ₐ[ℚ] ℂ := ψ.toRatAlgHom
  let S : IntermediateField ℚ ℂ := ψ'.fieldRange
  let e0 : L ≃ₐ[ℚ] S := AlgEquiv.ofInjectiveField ψ'
  haveI : FiniteDimensional ℚ S := LinearEquiv.finiteDimensional e0.toLinearEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis L ℂ
  have h_le_hyp_532 : IsTranscendenceBasis ℚ ((↑) : s → ℂ) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ L).mpr hs
  have hsS : IsTranscendenceBasis S ((↑) : s → ℂ) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ S).mp h_le_hyp_532
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → ℂ) hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → ℂ) hsS
  let e : Algebra.adjoin L (Set.range ((↑) : s → ℂ)) ≃+* Algebra.adjoin S (Set.range ((↑) : s → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s e0.toRingEquiv).trans hsS.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e (algebraMap L _ a)
  have h2 : e (algebraMap L _ a) = algebraMap S _ (e0 a) := by
    show hsS.1.aevalEquiv (MvPolynomial.mapEquiv s e0.toRingEquiv
      (hs.1.aevalEquiv.symm (algebraMap L _ a))) = _
    rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  rw [h2] at h
  have h3 : (algebraMap (Algebra.adjoin L (Set.range ((↑) : s → ℂ))) ℂ (algebraMap L _ a)) = (a : ℂ) := rfl
  rw [h3] at h
  rw [h]
  show ((e0 a : S) : ℂ) = ψ a
  rfl

theorem log_height_finrank_le_of_exp_norm_lem_4 (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] (y : ι → K) (B : ℝ)
    (hB : 0 ≤ B) (hint : ∀ i, IsIntegral ℤ (y i)) (hle : ∀ (φ : K →+* ℂ) i, ‖φ (y i)‖ ≤ Real.exp B) :
    Height.logHeight y ≤ B * Module.finrank ℚ K := by
  classical
  by_cases hy : y = 0
  · subst hy; simp only [Height.logHeight_zero]; positivity
  obtain ⟨i₀, _⟩ : ∃ i, y i ≠ 0 := by
    by_contra h; push_neg at h; exact hy (funext h)
  haveI : Nonempty ι := ⟨i₀⟩
  have hfin : (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (y i)) ≤ 1 := by
    have h1 : ∀ v : NumberField.FinitePlace K, (⨆ i, v (y i)) ≤ 1 := by
      intro v
      refine ciSup_le fun i => ?_
      rw [← NumberField.FinitePlace.norm_embedding_eq]
      exact NumberField.FinitePlace.norm_le_one (K := K) (v := v.maximalIdeal)
        (x := (⟨y i, hint i⟩ : NumberField.RingOfIntegers K))
    have h0 : ∀ v : NumberField.FinitePlace K, 0 ≤ (⨆ i, v (y i)) :=
      fun v => le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (by positivity)
    by_cases H : (fun v : NumberField.FinitePlace K => ⨆ i, v (y i)).HasFiniteMulSupport
    · calc (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (y i)) ≤ ∏ᶠ _ : NumberField.FinitePlace K, (1 : ℝ) :=
            finprod_le_finprod₀ H h0 (by fun_prop) h1
        _ = 1 := finprod_one
    · rw [finprod_of_not_hasFiniteMulSupport H]
  have h_coeff_eq_zero_hyp_8 : ∀ v : NumberField.InfinitePlace K, 0 ≤ (⨆ i, v (y i)) :=
    fun v => le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (by positivity)
  have hinf : (∏ v : NumberField.InfinitePlace K, (⨆ i, v (y i)) ^ v.mult) ≤
      Real.exp B ^ (Module.finrank ℚ K) := by
    rw [← NumberField.totalWeight_eq_finrank, NumberField.totalWeight_eq_sum_mult,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (h_coeff_eq_zero_hyp_8 v) _) fun v _ => ?_
    refine pow_le_pow_left₀ (h_coeff_eq_zero_hyp_8 v) (ciSup_le fun i => ?_) _
    rw [← NumberField.InfinitePlace.norm_embedding_eq]
    exact hle _ i
  have hpos := Height.mulHeight_pos y
  rw [Height.logHeight_eq_log_mulHeight]
  have hm : Height.mulHeight y ≤ Real.exp B ^ (Module.finrank ℚ K) := by
    rw [NumberField.mulHeight_eq hy]
    have hA : 0 ≤ ∏ v : NumberField.InfinitePlace K, (⨆ i, v (y i)) ^ v.mult :=
      Finset.prod_nonneg fun v _ => pow_nonneg (h_coeff_eq_zero_hyp_8 v) _
    calc _ ≤ (∏ v : NumberField.InfinitePlace K, (⨆ i, v (y i)) ^ v.mult) * 1 :=
          mul_le_mul_of_nonneg_left hfin hA
      _ ≤ _ := by rw [mul_one]; exact hinf
  calc Real.log (Height.mulHeight y) ≤ Real.log (Real.exp B ^ (Module.finrank ℚ K)) :=
        Real.log_le_log hpos hm
    _ = B * Module.finrank ℚ K := by rw [Real.log_pow, Real.log_exp, mul_comm]

theorem log_le_lem_920 (A : ℝ) (hA : 0 ≤ A) (k : ℕ) :
    A * Real.log (k + 1) ≤ k + 1 + (A + 1) * Real.log (A + 1) := by
  have hA1 : 0 < A + 1 := by linarith
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hk hA1)
  rw [Real.log_div hk.ne' hA1.ne'] at h1
  have hl : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have h2 : (A + 1) * (Real.log (k + 1) - Real.log (A + 1)) ≤ (A + 1) * ((k + 1) / (A + 1) - 1) :=
    mul_le_mul_of_nonneg_left h1 hA1.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hA1.ne', mul_one] at h2
  nlinarith

theorem log_exp_abs_le_lem_24 (c₀ e m D N h_le_hyp_672 k j q d : ℕ) (C P η Δ : ℝ) (hP : 0 ≤ P) (hη : 0 ≤ η) (hq : 0 < q)
    (hn : h_le_hyp_672 ≤ m * (k + 1) ^ (e + 1)) :
    (h_le_hyp_672 : ℝ) * ((N : ℝ) + 1) ^ 2 * (((D : ℝ) + h_le_hyp_672 + 2) ^ c₀ *
      Real.exp (c₀ * Δ / D + (|C| + (k + j) * P + (k + j * d) * η) / q)) * Real.exp (C + k * P) ≤
    Real.exp ((C + |C| + 2 * Real.log (N + 1) + c₀ * Δ / D + (c₀ + 1) * Real.log (D + m + 2) + 1 +
      ((c₀ + 1) * (e + 1) + 1) * Real.log ((c₀ + 1) * (e + 1) + 1)) + k * (P + 1) +
      (k + j) * (P + (d + 1) * η) / q) := by
  set X : ℝ := (D : ℝ) + h_le_hyp_672 + 2 with hX
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_hyp_61424 : 0 < X := by positivity
  have h_le_hyp_11888 : (h_le_hyp_672 : ℝ) ≤ X := by rw [hX]; linarith
  have h1 : (h_le_hyp_672 : ℝ) * X ^ c₀ ≤ X ^ (c₀ + 1) := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left h_le_hyp_11888 (by positivity)
  have h_log_le_hyp_1170 : X ≤ ((D : ℝ) + m + 2) * ((k : ℝ) + 1) ^ (e + 1) := by
    have hn' : (h_le_hyp_672 : ℝ) ≤ m * ((k : ℝ) + 1) ^ (e + 1) := by exact_mod_cast hn
    have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (e + 1) := one_le_pow₀ (by linarith)
    rw [hX]; nlinarith
  have h2 : X ^ (c₀ + 1) ≤ Real.exp ((c₀ + 1) * Real.log (D + m + 2) +
      ((c₀ + 1) * (e + 1)) * Real.log (k + 1)) := by
    rw [← Real.exp_log (pow_pos h_step_hyp_61424 _)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow]
    have := Real.log_le_log h_step_hyp_61424 h_log_le_hyp_1170
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    push_cast at this ⊢
    have hc : (0 : ℝ) ≤ c₀ + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  have h3 : ((N : ℝ) + 1) ^ 2 = Real.exp (2 * Real.log (N + 1)) := by
    rw [show (2 : ℝ) * Real.log (N + 1) = Real.log (((N : ℝ) + 1) ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have h4 := log_le_lem_920 ((c₀ + 1) * (e + 1)) (by positivity) k
  have h5 : (|C| + (k + j) * P + (k + j * d) * η) / q ≤ |C| + (k + j) * (P + (d + 1) * η) / q := by
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by linarith
    rw [add_assoc, add_div]
    have : |C| / q ≤ |C| := div_le_self (abs_nonneg C) polynomial_rings_eq_lem_774
    have : ((k + j) * P + (k + j * d) * η) / q ≤ (k + j) * (P + (d + 1) * η) / q := by
      apply div_le_div_of_nonneg_right _ polynomial_rings_eq_lem_1442.le
      nlinarith [mul_nonneg (mul_nonneg core_arithmetic_exists_lem_758 core_arithmetic_exists_lem_828) hη, mul_nonneg hj0 hη]
    linarith
  calc (h_le_hyp_672 : ℝ) * ((N : ℝ) + 1) ^ 2 * (X ^ c₀ *
        Real.exp (c₀ * Δ / D + (|C| + (k + j) * P + (k + j * d) * η) / q)) * Real.exp (C + k * P)
      = ((h_le_hyp_672 : ℝ) * X ^ c₀) * (((N : ℝ) + 1) ^ 2 * (Real.exp (c₀ * Δ / D +
          (|C| + (k + j) * P + (k + j * d) * η) / q) * Real.exp (C + k * P))) := by ring
    _ ≤ X ^ (c₀ + 1) * (((N : ℝ) + 1) ^ 2 * (Real.exp (c₀ * Δ / D +
          (|C| + (k + j) * P + (k + j * d) * η) / q) * Real.exp (C + k * P))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ Real.exp ((c₀ + 1) * Real.log (D + m + 2) + ((c₀ + 1) * (e + 1)) * Real.log (k + 1)) *
        (((N : ℝ) + 1) ^ 2 * (Real.exp (c₀ * Δ / D +
          (|C| + (k + j) * P + (k + j * d) * η) / q) * Real.exp (C + k * P))) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = Real.exp ((c₀ + 1) * Real.log (D + m + 2) + ((c₀ + 1) * (e + 1)) * Real.log (k + 1) +
        (2 * Real.log (N + 1) + ((c₀ * Δ / D + (|C| + (k + j) * P + (k + j * d) * η) / q) +
          (C + k * P)))) := by
        rw [h3]; simp only [Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith

theorem matrix_linear_prop_lem_136 {σ R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (χ : R →ₐ[ℂ] ℂ)
    (hx : ∀ i, IsIntegral ℤ (χ (x i))) (r : R) (hr : MatrixLinearNs2282 x MvpolyPolyStruct30 r) : IsIntegral ℤ (χ r) := by
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hr
  let h : MvPolynomial σ MvpolyPolyStruct30 →+* ℂ := χ.toRingHom.comp (matrixDetDef_42 x MvpolyPolyStruct30)
  have hint : ∀ q, h q ∈ integralClosure ℤ ℂ := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have : h (MvPolynomial.C a) = (a : ℂ) := by simp [h, matrixDetDef_42]; rfl
      rw [this]; exact a.2
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]; refine mul_mem hp ?_
      have : h (MvPolynomial.X i) = χ (x i) := by simp [h, matrixDetDef_42]
      rw [this]; exact hx i
  let h' : MvPolynomial σ MvpolyPolyStruct30 →+* integralClosure ℤ ℂ := h.codRestrict (integralClosure ℤ ℂ) hint
  have hI : IsIntegral (integralClosure ℤ ℂ) (χ r) := by
    refine ⟨p.map h', matrix_linear_eq_lem_7668.map h', ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (algebraMap (integralClosure ℤ ℂ) ℂ).comp h' = h := by ext q <;> rfl
    rw [e1]
    have := Polynomial.hom_eval₂ p (matrixDetDef_42 x MvpolyPolyStruct30) χ.toRingHom r
    rw [hp, map_zero] at this
    exact this.symm
  exact isIntegral_trans (χ r) hI

theorem matrix_linear_eq_lem_13150 : IsArtinGaloisEqPred2152 := by
  intro h_step_hyp_43648 h_step_hyp_46080 e
  obtain ⟨c₀, hS⟩ := h_step_hyp_43648
  obtain ⟨_, hK⟩ := h_step_hyp_46080 e
  refine ⟨0, ?_⟩
  intro R _ _ V x δ 𝔇 d h_le_hyp_3060 m φ κ n P C K A ev O Ξ η N h_eq_hyp_1350 hJt hP hη h_step_hyp_60028
  classical
  obtain ⟨_, _, h_step_hyp_12532, h_eq_hyp_5496⟩ := hK R V x δ 𝔇 d h_le_hyp_3060
  have h_step_hyp_17044 := h_eq_hyp_5496 A ev O hJt
  have hx1 : ∀ i, x i ∈ V 1 := h_le_hyp_3060.matrixLinearDef_1292.2.1
  have finrank_le_lem_260 : ∀ b ∈ Ξ, ∃ s : ℂ, s ≠ 0 ∧ ∀ i, W.CombinatoricsGraphNs186 η (s * ev b 1 (x i)) := by
    intro b hb
    obtain ⟨_, s, hs0, hs⟩ := (h_step_hyp_60028 b hb).2
    exact ⟨s, hs0, hs⟩
  choose! artin_galois_le_lem_2234 h_ne_zero_hyp_2062 h_step_hyp_7960 using finrank_le_lem_260
  have matrix_linear_exists_lem_288 : ∀ b i, ev b (artin_galois_le_lem_2234 b) (x i) = artin_galois_le_lem_2234 b * ev b 1 (x i) := by
    intro b i; rw [hJt.hom b (artin_galois_le_lem_2234 b) 1 (x i) (hx1 i), pow_one]
  have h_step_hyp_19872 : ∀ b ∈ Ξ, ∀ i, IsIntegral ℤ (ev b (artin_galois_le_lem_2234 b) (x i)) := by
    intro b hb i; rw [matrix_linear_exists_lem_288]; exact (h_step_hyp_7960 b hb i).1
  have h_log_norm_eq_hyp_4 : ∀ b ∈ Ξ, ∀ a, IsIntegral ℤ (ev b (artin_galois_le_lem_2234 b) (φ a)) :=
    fun b hb a => matrix_linear_prop_lem_136 x (ev b (artin_galois_le_lem_2234 b)) (h_step_hyp_19872 b hb) _ (h_eq_hyp_1350.pos.2.2 a)
  let S0 : Finset ℂ := (Ξ ×ˢ (Finset.univ : Finset (Fin (e + 1)))).image
      (fun p => ev p.1 (artin_galois_le_lem_2234 p.1) (x p.2)) ∪
    (Ξ ×ˢ (Finset.univ : Finset (Fin m))).image (fun p => ev p.1 (artin_galois_le_lem_2234 p.1) (φ p.2))
  have hS0 : ∀ z ∈ (S0 : Set ℂ), IsIntegral ℚ z := by
    intro z hz
    simp only [S0, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hz
    rcases hz with ⟨⟨b, i⟩, hb, rfl⟩ | ⟨⟨b, a⟩, hb, rfl⟩
    · exact (h_step_hyp_19872 b hb i).tower_top
    · exact (h_log_norm_eq_hyp_4 b hb a).tower_top
  let L : IntermediateField ℚ ℂ := K ⊔ IntermediateField.adjoin ℚ (S0 : Set ℂ)
  haveI : FiniteDimensional ℚ K := h_eq_hyp_1350.pos.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S0 : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin hS0
  haveI : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField L := @NumberField.mk _ _ inferInstance inferInstance
  have hKL : ∀ z ∈ K, z ∈ L := fun z hz => (le_sup_left : K ≤ L) hz
  have h_mem_hyp_3712 : ∀ z ∈ S0, z ∈ L := fun z hz =>
    (le_sup_right : IntermediateField.adjoin ℚ (S0 : Set ℂ) ≤ L)
      (IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hz))
  have hxL : ∀ b ∈ Ξ, ∀ i, ev b (artin_galois_le_lem_2234 b) (x i) ∈ L := fun b hb i => h_mem_hyp_3712 _ (by
    simp only [S0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    exact Or.inl ⟨(b, i), hb, rfl⟩)
  have h_mvpoly_poly_hyp_50 : ∀ b ∈ Ξ, ∀ a, ev b (artin_galois_le_lem_2234 b) (φ a) ∈ L := fun b hb a => h_mem_hyp_3712 _ (by
    simp only [S0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    exact Or.inr ⟨(b, a), hb, rfl⟩)
  have h_mem_hyp_2984 : ∀ b ∈ Ξ, ∀ k' r, CoreArithmeticNs3620 x φ κ K k' r → ev b (artin_galois_le_lem_2234 b) r ∈ L := by
    intro b hb k' r hr
    let M : AddSubmonoid R :=
      { carrier := {r | ev b (artin_galois_le_lem_2234 b) r ∈ L}
        add_mem' := fun {u v} hu core_arithmetic_eq_lem_15176 => by
          simp only [Set.mem_setOf_eq, map_add] at *; exact add_mem hu core_arithmetic_eq_lem_15176
        zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact zero_mem _ }
    refine (AddSubmonoid.closure_le (S := M)).mpr ?_ hr
    rintro _ ⟨c, hc, g, ⟨a, μ, _, rfl⟩, rfl⟩
    show ev b (artin_galois_le_lem_2234 b) (c • (aeval x (monomial μ (1 : ℂ)) * φ a)) ∈ L
    rw [map_smul, map_mul, smul_eq_mul]
    refine mul_mem (hKL c hc) (mul_mem ?_ (h_mvpoly_poly_hyp_50 b hb a))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_monomial, map_one, one_mul,
      Finsupp.prod]
    exact prod_mem fun i _ => pow_mem (hxL b hb i) _
  set D : ℕ := Module.finrank ℚ L with hD
  set Δ : ℝ := Real.log |(NumberField.discr L : ℝ)| with hΔ
  refine ⟨C + |C| + 2 * Real.log (N + 1) + c₀ * Δ / D + (c₀ + 1) * Real.log (D + m + 2) + 1 +
      ((c₀ + 1) * (e + 1) + 1) * Real.log ((c₀ + 1) * (e + 1) + 1), ?_⟩
  intro k j q ρ Λ E hq h_le_hyp_12146 hΛ hE
  let G := {p : Fin m × (Fin (e + 1) → Fin (k + 1)) // ∑ i, ((p.2 i : ℕ)) + κ p.1 = k}
  let matrixLinearDef_1624 : G → R := fun p => (∏ i, x i ^ ((p.1.2 i : ℕ))) * φ p.1.1
  have h_step_hyp_15664 : ∀ p, matrixLinearDef_1624 p ∈ complex_analytic_eq_lem_98 x φ κ k := by
    intro p
    refine ⟨p.1.1, Finsupp.equivFunOnFinite.symm (fun i => (p.1.2 i : ℕ)), ?_, ?_⟩
    · rw [Finsupp.degree_eq_sum]; simpa using p.2
    · simp only [matrixLinearDef_1624, MvPolynomial.aeval_monomial, map_one, one_mul]
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp
  have h_le_hyp_7624 : ∀ g ∈ complex_analytic_eq_lem_98 x φ κ k, ∃ p, matrixLinearDef_1624 p = g := by
    rintro _ ⟨a, μ, hμ, rfl⟩
    have hle : ∀ i, μ i < k + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i μ).trans (by omega))
    refine ⟨⟨(a, fun i => ⟨μ i, hle i⟩), ?_⟩, ?_⟩
    · simp only; rw [← Finsupp.degree_eq_sum]; exact hμ
    · simp only [matrixLinearDef_1624, MvPolynomial.aeval_monomial, map_one, one_mul]
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have h_ne_zero_hyp_784 : Fintype.card G ≤ m * (k + 1) ^ (e + 1) := by
    calc Fintype.card G ≤ Fintype.card (Fin m × (Fin (e + 1) → Fin (k + 1))) :=
          Fintype.card_subtype_le _
      _ = m * (k + 1) ^ (e + 1) := by simp [Fintype.card_prod, Fintype.card_fun]
  set h_le_hyp_672 := Fintype.card G with h_step_hyp_6080
  let h_le_hyp_10430 := Fintype.equivFin G
  let convexMeasureDef_860 : Fin h_le_hyp_672 → R := fun combinatoricsGraphDef_306 => matrixLinearDef_1624 (h_le_hyp_10430.symm combinatoricsGraphDef_306)
  let π : (Fin h_le_hyp_672 → ℂ) →ₗ[ℂ] R := Fintype.linearCombination ℂ convexMeasureDef_860
  have hπ : ∀ c, π c = ∑ combinatoricsGraphDef_306, c combinatoricsGraphDef_306 • convexMeasureDef_860 combinatoricsGraphDef_306 := fun c => Fintype.linearCombination_apply ℂ convexMeasureDef_860 c
  have hgen : ∀ combinatoricsGraphDef_306, CoreArithmeticNs930 V x δ 𝔇 d n P (C + k * P) k (convexMeasureDef_860 combinatoricsGraphDef_306) := fun combinatoricsGraphDef_306 =>
    ((h_eq_hyp_1350.gen k).2 _ (h_step_hyp_15664 _)).1
  have h_step_hyp_21130 : ∀ combinatoricsGraphDef_306 (l : List (Fin (e + 1))), CoreArithmeticNs3620 x φ κ K (k + l.length * d) (CombinatoricsGraphNs300 x δ 𝔇 l (convexMeasureDef_860 combinatoricsGraphDef_306)) :=
    fun combinatoricsGraphDef_306 l => ((h_eq_hyp_1350.gen k).2 _ (h_step_hyp_15664 _)).2 l
  have h_step_hyp_30716 : ∀ c, π c ∈ V k := fun c => by
    rw [hπ]; exact Submodule.sum_mem _ fun combinatoricsGraphDef_306 _ => Submodule.smul_mem _ _ (hgen combinatoricsGraphDef_306).1
  have h_step_hyp_40604 : ∀ r ∈ V k, r ∈ LinearMap.range π := by
    intro r hr
    refine (Submodule.span_le.mpr ?_) (h_le_hyp_12146 hr)
    rintro r' ⟨h_step_hyp_24550, h_step_hyp_59304⟩
    have hG := (h_eq_hyp_1350.gen k).1 r' h_step_hyp_24550 h_step_hyp_59304
    refine (AddSubmonoid.closure_le (S := (LinearMap.range π).toAddSubmonoid)).mpr ?_ hG
    rintro _ ⟨c, -, g, hg, rfl⟩
    obtain ⟨p, rfl⟩ := h_le_hyp_7624 g hg
    refine ⟨Pi.single (h_le_hyp_10430 p) c, ?_⟩
    rw [hπ]
    simp [convexMeasureDef_860, Pi.single_apply, ite_smul]
  have complex_analytic_eq_lem_858 : ∀ (l : List (Fin (e + 1))) (c : Fin h_le_hyp_672 → ℂ),
      polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l (π c) = ∑ combinatoricsGraphDef_306, c combinatoricsGraphDef_306 • polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l (convexMeasureDef_860 combinatoricsGraphDef_306) := by
    intro l c
    simp only [polynomial_rings_le_of_nat_deg_lem]
    rw [hπ, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun combinatoricsGraphDef_306 _ => ?_
    rw [map_smul, smul_comm]

  let ConvexMeasureNs1494 := Ξ × (Σ i : Fin j, Fin i → Fin (e + 1))
  let lw : ConvexMeasureNs1494 → List (Fin (e + 1)) := fun w => List.ofFn w.2.2
  let MatrixLinearNs540 : ConvexMeasureNs1494 → Fin h_le_hyp_672 → ℂ := fun w combinatoricsGraphDef_306 => ev w.1.1 (artin_galois_le_lem_2234 w.1.1) (polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n (lw w) (convexMeasureDef_860 combinatoricsGraphDef_306))
  have matrixLinearDef_1242 : ∀ w (c : Fin h_le_hyp_672 → ℂ), ∑ combinatoricsGraphDef_306, MatrixLinearNs540 w combinatoricsGraphDef_306 * c combinatoricsGraphDef_306 =
      ev w.1.1 (artin_galois_le_lem_2234 w.1.1) (polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n (lw w) (π c)) := by
    intro w c; rw [complex_analytic_eq_lem_858, map_sum]
    refine Finset.sum_congr rfl fun combinatoricsGraphDef_306 _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have h_log_height_eq_hyp_10 : ∀ w, (lw w).length < j := fun w => by simp [lw]
  have h_mem_hyp_1406 : ∀ b ∈ Ξ, ∀ r ∈ V k, r ∈ O b j → ∀ l : List (Fin (e + 1)), l.length < j →
      ev b (artin_galois_le_lem_2234 b) (polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l r) = 0 := by
    intro b hb r hr hO l hl
    have h1 := (h_step_hyp_17044 b k (j - l.length) r hr).1 l (by rwa [Nat.sub_add_cancel hl.le])
    have h2 : ev b 1 (CombinatoricsGraphNs300 x δ 𝔇 l r) = 0 :=
      ((hJt.ord b).2 (j - l.length - 1) (CombinatoricsGraphNs300 x δ 𝔇 l r) (by rwa [Nat.sub_add_cancel (by omega)])).2
    simp only [polynomial_rings_le_of_nat_deg_lem, map_smul, smul_eq_mul]
    rw [hJt.hom b (artin_galois_le_lem_2234 b) _ _ (h_step_hyp_12532 k l r hr), h2, mul_zero, mul_zero]
  have hT : ∀ c, (Λ ∘ₗ π) c = 0 → ∀ w, ∑ combinatoricsGraphDef_306, MatrixLinearNs540 w combinatoricsGraphDef_306 * c combinatoricsGraphDef_306 = 0 := by
    intro c hc w
    rw [matrixLinearDef_1242]
    exact h_mem_hyp_1406 w.1.1 w.1.2 _ (h_step_hyp_30716 c) (hΛ _ (h_step_hyp_30716 c) hc _ w.1.2) _ (h_log_height_eq_hyp_10 w)
  obtain ⟨m', IsCoreArithmeticExistsPred526, hm', prop_fld_1984⟩ := sum_eq_zero_lem_246 MatrixLinearNs540 ρ (Λ ∘ₗ π) hT
  have h_step_hyp_30772 : ∀ w combinatoricsGraphDef_306, MatrixLinearNs540 w combinatoricsGraphDef_306 ∈ L := by
    intro w combinatoricsGraphDef_306
    simp only [MatrixLinearNs540, polynomial_rings_le_of_nat_deg_lem, map_smul, smul_eq_mul]
    refine mul_mem ?_ (h_mem_hyp_2984 w.1.1 w.1.2 _ _ (h_step_hyp_21130 combinatoricsGraphDef_306 _))
    exact div_mem (pow_mem (natCast_mem L n) _) (natCast_mem L (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 (lw w)))
  have hBi : ∀ w combinatoricsGraphDef_306, IsIntegral ℤ (MatrixLinearNs540 w combinatoricsGraphDef_306) := fun w combinatoricsGraphDef_306 =>
    matrix_linear_prop_lem_136 x (ev w.1.1 (artin_galois_le_lem_2234 w.1.1)) (h_step_hyp_19872 w.1.1 w.1.2) _ ((hgen combinatoricsGraphDef_306).2 (lw w)).1
  set H : ℝ := |C| + (k + j) * P + (k + j * d) * η with h_step_hyp_47006
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_ne_zero_hyp_280 : 0 ≤ H := add_nonneg (add_nonneg (abs_nonneg C) (mul_nonneg (by positivity) hP))
    (mul_nonneg (by positivity) hη)
  have h_mem_hyp_868 : ∀ (τ : ℂ ≃+* ℂ) w combinatoricsGraphDef_306, ‖τ (MatrixLinearNs540 w combinatoricsGraphDef_306)‖ ≤ Real.exp H := by
    intro τ w combinatoricsGraphDef_306
    have h_step_hyp_28524 := ((hgen combinatoricsGraphDef_306).2 (lw w)).2 τ (τ.toRingHom.comp (ev w.1.1 (artin_galois_le_lem_2234 w.1.1)).toRingHom)
      (fun c => by simp)
    have hxb : ‖(τ.toRingHom.comp (ev w.1.1 (artin_galois_le_lem_2234 w.1.1)).toRingHom) ∘ x‖ ≤ Real.exp η := by
      refine (pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).mpr fun i => ?_
      simp only [Function.comp_apply, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [matrix_linear_exists_lem_288]; exact (h_step_hyp_7960 _ w.1.2 i).2 τ
    have hl : ((lw w).length : ℝ) ≤ j := by exact_mod_cast (h_log_height_eq_hyp_10 w).le
    calc ‖τ (MatrixLinearNs540 w combinatoricsGraphDef_306)‖ ≤ Real.exp (C + k * P + (lw w).length * P) *
          ‖(τ.toRingHom.comp (ev w.1.1 (artin_galois_le_lem_2234 w.1.1)).toRingHom) ∘ x‖ ^ (k + (lw w).length * d) := h_step_hyp_28524
      _ ≤ Real.exp (C + k * P + (lw w).length * P) * Real.exp η ^ (k + (lw w).length * d) := by
          gcongr
      _ = Real.exp (C + k * P + (lw w).length * P + (k + (lw w).length * d) * η) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp H := Real.exp_le_exp.mpr (by
          have := le_abs_self C
          nlinarith [mul_le_mul_of_nonneg_right hl hP,
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) core_arithmetic_exists_lem_828) hη])
  let MatrixLinearNs298 : Matrix (Fin m') (Fin h_le_hyp_672) L := fun i combinatoricsGraphDef_306 => ⟨MatrixLinearNs540 (IsCoreArithmeticExistsPred526 i) combinatoricsGraphDef_306, h_step_hyp_30772 _ _⟩
  have hint' : ∀ w combinatoricsGraphDef_306, IsIntegral ℤ (⟨MatrixLinearNs540 w combinatoricsGraphDef_306, h_step_hyp_30772 w combinatoricsGraphDef_306⟩ : L) := fun w combinatoricsGraphDef_306 =>
    (isIntegral_algHom_iff ((L.val : L →+* ℂ).toIntAlgHom) Subtype.val_injective).mp (hBi w combinatoricsGraphDef_306)
  have hrows : ∀ i, Height.logHeight (MatrixLinearNs298 i) ≤ H * Module.finrank ℚ L := by
    intro i
    refine log_height_finrank_le_of_exp_norm_lem_4 L (MatrixLinearNs298 i) H h_ne_zero_hyp_280 (fun combinatoricsGraphDef_306 => hint' _ _) fun ψ combinatoricsGraphDef_306 => ?_
    obtain ⟨τ, hτ⟩ := matrix_linear_eq_lem_8438 L ψ
    rw [← hτ]; exact h_mem_hyp_868 τ _ _
  have hdim := hS L m' h_le_hyp_672 q MatrixLinearNs298 H hrows h_ne_zero_hyp_280 hq
  obtain ⟨CombinatoricsGraphNs270, hXs, h_le_hyp_68⟩ : ∃ CombinatoricsGraphNs270 : Set (Fin h_le_hyp_672 → L), (∀ y ∈ CombinatoricsGraphNs270, Matrix.mulVec MatrixLinearNs298 y = 0 ∧ ∀ combinatoricsGraphDef_306,
      IsIntegral ℤ (y combinatoricsGraphDef_306) ∧ NumberField.house (y combinatoricsGraphDef_306) ≤ ((D : ℝ) + h_le_hyp_672 + 2) ^ c₀ * Real.exp (c₀ * Δ / D + H / q)) ∧
      h_le_hyp_672 ≤ (q + 1) * m' + Module.finrank L (Submodule.span L CombinatoricsGraphNs270) := ⟨_, fun y hy => hy, hdim⟩

  have hwit : ∀ t, ∃ y ∈ CombinatoricsGraphNs270, π (fun combinatoricsGraphDef_306 => ((y combinatoricsGraphDef_306 : L) : ℂ)) ∉ E t := by
    intro t
    by_contra hcon
    push_neg at hcon
    obtain ⟨f, h_cont_hyp_40, hfE⟩ := hE t
    have hU : Submodule.span ℂ ((fun v g => ((v g : L) : ℂ)) '' CombinatoricsGraphNs270) ≤ (E t).comap π := by
      rw [Submodule.span_le]; rintro _ ⟨y, hy, rfl⟩; exact hcon y hy
    refine matrix_linear_le_of_finrank_submodule_lem π _ (E t) ((q + 1) * ρ) f (fun i => h_step_hyp_40604 _ (h_cont_hyp_40 i)) hfE ?_ hU
    have h1 := finrank_submodule_le_lem_14 L CombinatoricsGraphNs270
    have h2 : (q + 1) * m' ≤ (q + 1) * ρ := Nat.mul_le_mul_left _ hm'
    rw [Fintype.card_fin]
    exact h_le_hyp_68.trans (add_le_add h2 h1)
  choose convex_measure_eq_lem_4552 polynomial_rings_le_lem_1006 h_step_hyp_18348 using hwit
  obtain ⟨a, ha, hFE⟩ := sum_le_of_submodule_lem N E (fun t => π (fun combinatoricsGraphDef_306 => ((convex_measure_eq_lem_4552 t combinatoricsGraphDef_306 : L) : ℂ))) h_step_hyp_18348
  let cF : Fin h_le_hyp_672 → L := ∑ s, (a s : L) • convex_measure_eq_lem_4552 s
  have hcF : ∀ combinatoricsGraphDef_306, ((cF combinatoricsGraphDef_306 : L) : ℂ) = ∑ s, (a s : ℂ) * ((convex_measure_eq_lem_4552 s combinatoricsGraphDef_306 : L) : ℂ) := by
    intro combinatoricsGraphDef_306; simp [cF, Finset.sum_apply]
  let F := π (fun combinatoricsGraphDef_306 => ((cF combinatoricsGraphDef_306 : L) : ℂ))
  have h_sum_mem_hyp_122 : F = ∑ s, (a s : ℂ) • π (fun combinatoricsGraphDef_306 => ((convex_measure_eq_lem_4552 s combinatoricsGraphDef_306 : L) : ℂ)) := by
    simp only [F, ← map_smul, ← map_sum]
    congr 1; funext combinatoricsGraphDef_306; rw [hcF]; simp [Finset.sum_apply]
  set CoreArithmeticNs2000 : ℝ := ((D : ℝ) + h_le_hyp_672 + 2) ^ c₀ * Real.exp (c₀ * Δ / D + H / q) with h_step_hyp_60686
  have h_le_hyp_1190 : 0 ≤ CoreArithmeticNs2000 := by positivity
  have h_step_hyp_21510 : ∀ combinatoricsGraphDef_306, IsIntegral ℤ ((cF combinatoricsGraphDef_306 : L) : ℂ) := by
    intro combinatoricsGraphDef_306; rw [hcF]
    refine IsIntegral.sum _ fun s _ => IsIntegral.mul ?_ ?_
    · simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ((a s : ℕ) : ℤ)))
    · exact (isIntegral_algHom_iff ((L.val : L →+* ℂ).toIntAlgHom) Subtype.val_injective).mpr
        ((hXs _ (polynomial_rings_le_lem_1006 s)).2 combinatoricsGraphDef_306).1
  have h_step_hyp_39872 : ∀ τ : ℂ ≃+* ℂ, ∀ combinatoricsGraphDef_306, ‖τ ((cF combinatoricsGraphDef_306 : L) : ℂ)‖ ≤ ((N : ℝ) + 1) ^ 2 * CoreArithmeticNs2000 := by
    intro τ combinatoricsGraphDef_306
    rw [hcF, map_sum]
    have hs : ∀ s, ‖τ ((a s : ℂ) * ((convex_measure_eq_lem_4552 s combinatoricsGraphDef_306 : L) : ℂ))‖ ≤ N * CoreArithmeticNs2000 := by
      intro s
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      have h1 : ‖τ ((convex_measure_eq_lem_4552 s combinatoricsGraphDef_306 : L) : ℂ)‖ ≤ CoreArithmeticNs2000 :=
        (NumberField.norm_embedding_le_house (convex_measure_eq_lem_4552 s combinatoricsGraphDef_306) (τ.toRingHom.comp (L.val : L →+* ℂ))).trans
          ((hXs _ (polynomial_rings_le_lem_1006 s)).2 combinatoricsGraphDef_306).2
      have h2 : (a s : ℝ) ≤ N := by exact_mod_cast ha s
      exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    calc ‖∑ s, τ ((a s : ℂ) * ((convex_measure_eq_lem_4552 s combinatoricsGraphDef_306 : L) : ℂ))‖ ≤ ∑ s, ‖τ ((a s : ℂ) * ((convex_measure_eq_lem_4552 s combinatoricsGraphDef_306 : L) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _s : Fin N, (N : ℝ) * CoreArithmeticNs2000 := Finset.sum_le_sum fun s _ => hs s
      _ = (N : ℝ) * (N * CoreArithmeticNs2000) := by simp
      _ ≤ ((N : ℝ) + 1) ^ 2 * CoreArithmeticNs2000 := by
          have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          nlinarith [mul_nonneg hN h_le_hyp_1190, mul_nonneg (mul_nonneg hN hN) h_le_hyp_1190]
  have h_le_hyp_14100 : Matrix.mulVec MatrixLinearNs298 cF = 0 := by
    show MatrixLinearNs298.mulVecLin cF = 0
    simp only [cF, map_sum, map_smul]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Matrix.mulVecLin_apply, (hXs _ (polynomial_rings_le_lem_1006 s)).1, smul_zero]
  have hF' : ∀ l, polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l F = ∑ combinatoricsGraphDef_306, ((cF combinatoricsGraphDef_306 : L) : ℂ) • polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l (convexMeasureDef_860 combinatoricsGraphDef_306) := fun l => complex_analytic_eq_lem_858 l _
  refine ⟨F, ⟨h_step_hyp_30716 _, fun l => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rw [hF' l]
    refine Finset.sum_induction _ (fun r => (matrixDetDef_42 x MvpolyPolyStruct30).IsIntegralElem r)
      (fun _ _ h1 h2 => RingHom.IsIntegralElem.add _ h1 h2)
      (by simpa using (matrixDetDef_42 x MvpolyPolyStruct30).isIntegralElem_map (x := 0)) fun combinatoricsGraphDef_306 _ => ?_
    have hc : ((cF combinatoricsGraphDef_306 : L) : ℂ) ∈ MvpolyPolyStruct30 := h_step_hyp_21510 combinatoricsGraphDef_306
    have : ((cF combinatoricsGraphDef_306 : L) : ℂ) • polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l (convexMeasureDef_860 combinatoricsGraphDef_306) =
        matrixDetDef_42 x MvpolyPolyStruct30 (MvPolynomial.C ⟨_, hc⟩) * polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l (convexMeasureDef_860 combinatoricsGraphDef_306) := by
      rw [Algebra.smul_def]; simp [matrixDetDef_42]; rfl
    rw [this]
    exact RingHom.IsIntegralElem.mul _ ((matrixDetDef_42 x MvpolyPolyStruct30).isIntegralElem_map) ((hgen combinatoricsGraphDef_306).2 l).1
  · intro τ χ hχ
    rw [hF' l, map_sum]
    have h_abs_hyp_36 : ∀ combinatoricsGraphDef_306, ‖χ (((cF combinatoricsGraphDef_306 : L) : ℂ) • polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l (convexMeasureDef_860 combinatoricsGraphDef_306))‖ ≤
        (((N : ℝ) + 1) ^ 2 * CoreArithmeticNs2000) * (Real.exp (C + k * P + l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
      intro combinatoricsGraphDef_306
      rw [Algebra.smul_def, map_mul, hχ, norm_mul]
      exact mul_le_mul (h_step_hyp_39872 τ combinatoricsGraphDef_306) (((hgen combinatoricsGraphDef_306).2 l).2 τ χ hχ) (norm_nonneg _) (by positivity)
    have h_eq_hyp_6764 := log_exp_abs_le_lem_24 c₀ e m D N h_le_hyp_672 k j q d C P η Δ hP hη hq h_ne_zero_hyp_784
    calc ‖∑ combinatoricsGraphDef_306, χ (((cF combinatoricsGraphDef_306 : L) : ℂ) • polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l (convexMeasureDef_860 combinatoricsGraphDef_306))‖
        ≤ ∑ combinatoricsGraphDef_306, ‖χ (((cF combinatoricsGraphDef_306 : L) : ℂ) • polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l (convexMeasureDef_860 combinatoricsGraphDef_306))‖ := norm_sum_le _ _
      _ ≤ ∑ h_step_hyp_12676 : Fin h_le_hyp_672, (((N : ℝ) + 1) ^ 2 * CoreArithmeticNs2000) *
            (Real.exp (C + k * P + l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) :=
          Finset.sum_le_sum fun combinatoricsGraphDef_306 _ => h_abs_hyp_36 combinatoricsGraphDef_306
      _ = ((h_le_hyp_672 : ℝ) * ((N : ℝ) + 1) ^ 2 * CoreArithmeticNs2000 * Real.exp (C + k * P)) *
            (Real.exp (l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_add]; ring
      _ ≤ _ * (Real.exp (l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) :=
          mul_le_mul_of_nonneg_right h_eq_hyp_6764 (by positivity)
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]
  · intro b hb
    apply (h_step_hyp_17044 b k j F (h_step_hyp_30716 _)).2 (h_step_hyp_60028 b hb).1
    intro l hl
    let w : ConvexMeasureNs1494 := (⟨b, hb⟩, ⟨⟨l.length, hl⟩, l.get⟩)
    have hw : lw w = l := List.ofFn_get l
    have h0 : ∑ combinatoricsGraphDef_306, MatrixLinearNs540 w combinatoricsGraphDef_306 * ((cF combinatoricsGraphDef_306 : L) : ℂ) = 0 := by
      apply prop_fld_1984 _ _ w
      intro i
      have := congrArg (fun z : L => (z : ℂ)) (congrFun h_le_hyp_14100 i)
      simpa [Matrix.mulVec, dotProduct, MatrixLinearNs298] using this
    rw [matrixLinearDef_1242, hw] at h0
    simp only [polynomial_rings_le_of_nat_deg_lem, map_smul, smul_eq_mul] at h0
    rw [hJt.hom b (artin_galois_le_lem_2234 b) _ _ (h_step_hyp_12532 k l F (h_step_hyp_30716 _))] at h0
    have matrix_eq_lem_2288 : linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
    have mvpoly_poly_supp_mem_lem_114 : ((n : ℂ) ^ (2 * l.length) / (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℂ)) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr h_eq_hyp_1350.pos.1.ne')) (Nat.cast_ne_zero.mpr matrix_eq_lem_2288)
    have mvpoly_poly_submodule_exists_lem_6 : artin_galois_le_lem_2234 b ^ (k + l.length * d) ≠ 0 := pow_ne_zero _ (h_ne_zero_hyp_2062 b hb)
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h mvpoly_poly_supp_mem_lem_114
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h mvpoly_poly_submodule_exists_lem_6
    exact h
  · intro t; rw [h_sum_mem_hyp_122]; exact hFE t

end PureShimura.CombinatoricsGraphNs948
