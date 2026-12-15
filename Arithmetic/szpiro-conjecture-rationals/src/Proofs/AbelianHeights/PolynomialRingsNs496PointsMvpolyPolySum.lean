module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs
public import Proofs.CombinatoricsGraph.PolynomialRingsNs496CombinatoricsGraphProd
public import Proofs.PolynomialRings.PolynomialRingsNs496SchemesCurvesEq

@[expose] public section

noncomputable section
open NumberField Height IsDedekindDomain Module MvPolynomial

namespace Arithmetic2.V.PolynomialRingsNs496

theorem mvpoly_poly_sum_exists_lem_24 {K : Type} [Field K] [Algebra ℚ K] {n : ℕ} {t : Fin n → K}
    (ht : AlgebraicIndependent ℚ t) {y : K}
    (hy : ¬ AlgebraicIndependent ℚ (Fin.cons y t : Fin (n + 1) → K)) :
    ∃ (L : ℕ) (Q : Fin (L + 1) → MvPolynomial (Fin n) ℚ),
      ∑ l, aeval t (Q l) * y ^ (l : ℕ) = 0 ∧ aeval t (Q (Fin.last L)) ≠ 0 := by
  rw [algebraicIndependent_iff] at hy
  push Not at hy
  obtain ⟨R, h_step_hyp_14068, hR⟩ := hy
  set p := finSuccEquiv ℚ n R with hp
  have hp0 : p ≠ 0 := fun h => hR ((finSuccEquiv ℚ n).injective (h.trans (map_zero _).symm))
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom y).toRatAlgHom.comp (finSuccEquiv ℚ n).toAlgHom =
      aeval (Fin.cons y t : Fin (n + 1) → K) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
  have h1 : aeval (Fin.cons y t : Fin (n + 1) → K) R = Polynomial.eval₂ (aeval t).toRingHom y p := by
    rw [← key]
    rfl
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range (fun i => (aeval t).toRingHom (p.coeff i) * y ^ i)] at h1
  refine ⟨p.natDegree, fun l => p.coeff l, ?_, ?_⟩
  · rw [← h_step_hyp_14068, h1]
    rfl
  · intro h
    have h2 : (aeval t) p.leadingCoeff = 0 := by simpa using h
    exact (Polynomial.leadingCoeff_ne_zero.2 hp0) (algebraicIndependent_iff.1 ht _ h2)

section Points

variable {K F : Type} [Field K] [Algebra ℚ K] [Field F] [CharZero F] [AdmissibleAbsValues F] {n : ℕ}

theorem log_height_ne_zero_lem_2 (f : Fin (n + 1) → K) (core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0) (A : Subalgebra ℚ K) (hf : ∀ i, f i ∈ A)
    (hinv : (f 0)⁻¹ ∈ A) (φ : A →ₐ[ℚ] F) :
    φ ⟨f 0, hf 0⟩ ≠ 0 ∧ φ ⟨(f 0)⁻¹, hinv⟩ = (φ ⟨f 0, hf 0⟩)⁻¹ ∧
      logHeight (Fin.cons 1 (fun j => φ ⟨f j.succ, hf j.succ⟩ * (φ ⟨f 0, hf 0⟩)⁻¹) : Fin (n + 1) → F) =
        logHeight (fun i => φ ⟨f i, hf i⟩) := by
  have h1 : φ ⟨f 0, hf 0⟩ * φ ⟨(f 0)⁻¹, hinv⟩ = 1 := by
    rw [← map_mul, ← map_one φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ core_arithmetic_eq_zero_lem_46)
  have hw0 : φ ⟨f 0, hf 0⟩ ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨hw0, eq_inv_of_mul_eq_one_right h1, ?_⟩
  have : (Fin.cons 1 (fun j => φ ⟨f j.succ, hf j.succ⟩ * (φ ⟨f 0, hf 0⟩)⁻¹) : Fin (n + 1) → F) =
      (φ ⟨f 0, hf 0⟩)⁻¹ • fun i => φ ⟨f i, hf i⟩ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hw0]
    · simp [mul_comm]
  rw [this, logHeight_smul_eq_logHeight _ (inv_ne_zero hw0)]

theorem abelian_heights_exists_of_mvpoly_poly_lem_2 {M : ℕ} (f : Fin (n + 1) → K) (core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0) (x : Fin (M + 1) → K)
    {L : Fin (M + 1) → ℕ} (Q : ∀ b, Fin (L b + 1) → MvPolynomial (Fin n) ℚ)
    (hQ : ∀ b, ∑ l, aeval (fun j => f j.succ / f 0) (Q b l) * x b ^ (l : ℕ) = 0)
    (hlead : ∀ b, aeval (fun j => f j.succ / f 0) (Q b (Fin.last (L b))) ≠ 0) :
    ∃ (E C : ℝ), 0 ≤ E ∧ ∀ (A : Subalgebra ℚ K) (hx : ∀ b, x b ∈ A) (hf : ∀ i, f i ∈ A) (_ : (f 0)⁻¹ ∈ A)
      (_ : ∀ b, (aeval (fun j => f j.succ / f 0) (Q b (Fin.last (L b))))⁻¹ ∈ A) (φ : A →ₐ[ℚ] F),
      logHeight (fun b => φ ⟨x b, hx b⟩) ≤ E * logHeight (fun i => φ ⟨f i, hf i⟩) + C := by
  choose e C matrix_linear_eq_of_mvpoly_poly_lem_444 using fun b => mvpoly_poly_log_height_le_lem_12 (K := F) (Q b)
  refine ⟨∑ b, (e b : ℝ), ∑ b, (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) *
    Real.log (L b + 1) + C b), Finset.sum_nonneg fun b _ => Nat.cast_nonneg _, ?_⟩
  intro A hx hf hinv hl φ
  obtain ⟨hw0, h_step_hyp_38952, hcons⟩ := log_height_ne_zero_lem_2 f core_arithmetic_eq_zero_lem_46 A hf hinv φ
  set w : Fin (n + 1) → F := fun i => φ ⟨f i, hf i⟩ with hw
  set t : Fin n → K := fun j => f j.succ / f 0 with ht
  have htA : ∀ j, t j ∈ A := fun j => by
    simp only [t, div_eq_mul_inv]
    exact A.mul_mem (hf _) hinv
  set artinGaloisDef_970 : Fin n → A := fun j => ⟨t j, htA j⟩ with h_step_hyp_296
  set z : Fin n → F := fun j => φ ⟨f j.succ, hf j.succ⟩ * (φ ⟨f 0, hf 0⟩)⁻¹ with hz
  have hφt : ∀ j, φ (artinGaloisDef_970 j) = z j := fun j => by
    have : artinGaloisDef_970 j = ⟨f j.succ, hf j.succ⟩ * ⟨(f 0)⁻¹, hinv⟩ := Subtype.ext (div_eq_mul_inv _ _)
    rw [this, map_mul, h_step_hyp_38952]
  have hcoe : ∀ q : MvPolynomial (Fin n) ℚ, ((aeval artinGaloisDef_970 q : A) : K) = aeval t q := fun q => by
    have := comp_aeval_apply (f := artinGaloisDef_970) A.val q
    exact this
  have hφa : ∀ q : MvPolynomial (Fin n) ℚ, φ (aeval artinGaloisDef_970 q) = aeval z q := fun q => by
    rw [comp_aeval_apply]
    exact congrArg (fun g => aeval g q) (funext hφt)
  have hbound : ∀ b, logHeight₁ (φ ⟨x b, hx b⟩) ≤
      e b * logHeight w + (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) * Real.log (L b + 1) + C b) := by
    intro b
    have hrel : (∑ l, aeval artinGaloisDef_970 (Q b l) * (⟨x b, hx b⟩ : A) ^ (l : ℕ)) = 0 := by
      apply Subtype.val_injective
      have h := hQ b
      simp only [← hcoe] at h
      simpa using h
    have hu : (aeval artinGaloisDef_970 (Q b (Fin.last (L b)))) * ⟨_, hl b⟩ = 1 :=
      Subtype.ext (by simp only [Subalgebra.coe_mul, hcoe, Subalgebra.coe_one]; exact mul_inv_cancel₀ (hlead b))
    have hu0 : aeval z (Q b (Fin.last (L b))) ≠ 0 := by
      rw [← hφa]
      exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, hu, map_one])
    have h_sum_eq_hyp_40 : ∑ l, aeval z (Q b l) * (φ ⟨x b, hx b⟩) ^ (l : ℕ) = 0 := by
      have := congrArg φ hrel
      simp only [map_sum, map_mul, map_pow, hφa, map_zero] at this
      exact this
    have hr := log_height_log_le_of_sum_lem (fun l => aeval z (Q b l)) hu0 _ h_sum_eq_hyp_40
    have hp := matrix_linear_eq_of_mvpoly_poly_lem_444 b z
    rw [hcons] at hp
    linarith
  calc logHeight (fun b => φ ⟨x b, hx b⟩) ≤ ∑ b, logHeight₁ (φ ⟨x b, hx b⟩) := log_height_sum_le_lem_16 _
    _ ≤ ∑ b, (e b * logHeight w + (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) *
          Real.log (L b + 1) + C b)) := Finset.sum_le_sum fun b _ => hbound b
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]

end Points

end Arithmetic2.V.PolynomialRingsNs496

namespace AbcStatement
open Arithmetic2.V.PolynomialRingsNs496

theorem abelian_heights_eq_lem_1456 : IsAbelianHeightsExistsPred142 → IsSumLePred70 := by
  intro hV P m f hn diff_on_diff_exists_lem_8 hind F _ _ B
  classical
  set t : Fin P.n → P.K := fun j => f j.succ / f 0 with ht
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := by
    intro h0
    have h := hind.transcendental ⟨0, hn⟩
    simp only [t, h0, div_zero] at h
    exact absurd isAlgebraic_zero h
  have h_lin_indep_not_hyp := fun y => mvpoly_poly_sum_exists_lem_24 hind (polynomial_rings_not_lem_6 P.deriv_sum_eq_of_coeff_lem (Fin.cons y t))
  choose L Q hQ hlead using fun b => h_lin_indep_not_hyp (P.x b)
  obtain ⟨E, C1, hE, hcomp⟩ := abelian_heights_exists_of_mvpoly_poly_lem_2 (F := F) f core_arithmetic_eq_zero_lem_46 P.x Q hQ hlead
  have h_lt_hyp_842 : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set ε : ℝ := 1 / (2 * (E + 1)) with hε
  have h_lt_hyp_2054 : 0 < ε := by positivity
  have h_step_hyp_29292 : ε * E ≤ 1 / 2 := by
    have e : ε * E = E / (2 * (E + 1)) := by rw [hε]; ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨U, C, hU⟩ := hV P m 0 (P.n + 1) f diff_on_diff_exists_lem_8 (Module.finrank ℚ F) ε h_lt_hyp_2054
  set H0 : ℝ := 2 * ((Module.finrank ℚ F : ℝ) * (m * B) + ε * C1 +
    (Module.finrank ℚ F : ℝ) * (C * (1 + Real.log |(discr F : ℝ)|))) with h_ne_zero_hyp_280
  have hfin := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H0
  set S := hfin.toFinset with hS
  set ideal_zmod_eventually_lem : Fin P.n := ⟨0, hn⟩ with hj0
  set g : P.K := ∏ a ∈ S, Polynomial.aeval (t ideal_zmod_eventually_lem) (minpoly ℚ a) with hg
  have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ h =>
    (hind.transcendental ideal_zmod_eventually_lem) ⟨minpoly ℚ a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) a), h⟩
  set E' : Finset P.K := insert (f 0)⁻¹ (insert g⁻¹
    (Finset.univ.image fun b => (aeval t (Q b (Fin.last (L b))))⁻¹)) with h_exp_le_hyp_114
  set A' : Subalgebra ℚ P.K := U.A ⊔ Algebra.adjoin ℚ (E' : Set P.K) with hA'
  have hsub : ∀ a ∈ E', a ∈ A' := fun a ha =>
    (le_sup_right : Algebra.adjoin ℚ (E' : Set P.K) ≤ A') (Algebra.subset_adjoin ha)
  have hxA : ∀ b, P.x b ∈ A' := fun b => (le_sup_left : U.A ≤ A') (U.matrix_linear_mem_lem_1556 b)
  have hfA : ∀ i, f i ∈ A' := fun i => (le_sup_left : U.A ≤ A') (U.artin_galois_mem_lem_482 i)
  have h_step_hyp_62490 : (f 0)⁻¹ ∈ A' := hsub _ (Finset.mem_insert_self _ _)
  have hgA : g⁻¹ ∈ A' := hsub _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h_step_hyp_25724 : ∀ b, (aeval t (Q b (Fin.last (L b))))⁻¹ ∈ A' := fun b =>
    hsub _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))))
  have htA : ∀ j, t j ∈ A' := fun j => by
    simp only [t, div_eq_mul_inv]
    exact A'.mul_mem (hfA _) h_step_hyp_62490
  refine ⟨⟨A', U.fg.sup (Subalgebra.fg_adjoin_finset E'), hxA, hfA⟩, fun φ => ?_⟩
  by_contra hT
  push Not at hT
  have val_fld_6406 : P.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨P.x i, hxA i⟩) ≤ B := hT
  have h1 := hU F rfl (φ.comp (Subalgebra.inclusion (le_sup_left : U.A ≤ A')))
  have e1 : (fun i => (φ.comp (Subalgebra.inclusion (le_sup_left : U.A ≤ A'))) ⟨f i, U.artin_galois_mem_lem_482 i⟩) =
      fun i => φ ⟨f i, hfA i⟩ := rfl
  have e2 : (fun i => (φ.comp (Subalgebra.inclusion (le_sup_left : U.A ≤ A'))) ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩) =
      fun i => φ ⟨P.x i, hxA i⟩ := rfl
  rw [e1, e2] at h1
  have h2 := hcomp A' hxA hfA h_step_hyp_62490 h_step_hyp_25724 φ
  obtain ⟨-, h_step_hyp_38952, hcons⟩ := log_height_ne_zero_lem_2 f core_arithmetic_eq_zero_lem_46 A' hfA h_step_hyp_62490 φ
  have h3 : logHeight₁ (φ ⟨t ideal_zmod_eventually_lem, htA ideal_zmod_eventually_lem⟩) ≤ logHeight (fun i => φ ⟨f i, hfA i⟩) := by
    have e : (⟨t ideal_zmod_eventually_lem, htA ideal_zmod_eventually_lem⟩ : A') = ⟨f ideal_zmod_eventually_lem.succ, hfA _⟩ * ⟨(f 0)⁻¹, h_step_hyp_62490⟩ := Subtype.ext (div_eq_mul_inv _ _)
    rw [e, map_mul, h_step_hyp_38952, ← hcons]
    exact log_height_le_lem_38 (fun j => φ ⟨f j.succ, hfA j.succ⟩ * (φ ⟨f 0, hfA 0⟩)⁻¹) ideal_zmod_eventually_lem
  set IsDiffOnDiffNormMemPred := logHeight (fun i => φ ⟨f i, hfA i⟩) with h_eq_hyp_2402
  set Hx := logHeight (fun i => φ ⟨P.x i, hxA i⟩) with h_step_hyp_45232
  have h_le_hyp_9890 : 0 ≤ IsDiffOnDiffNormMemPred := logHeight_nonneg _
  rw [div_le_iff₀ h_lt_hyp_842] at h1
  have h_eq_hyp_8490 : IsDiffOnDiffNormMemPred ≤ (Module.finrank ℚ F : ℝ) * (m * P.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨P.x i, hxA i⟩)) + ε * Hx +
      (Module.finrank ℚ F : ℝ) * (C * (1 + Real.log |(discr F : ℝ)|)) := by
    refine h1.trans (le_of_eq ?_)
    calc _ = (Module.finrank ℚ F : ℝ) * (m * P.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨P.x i, hxA i⟩)) +
          ε * (Hx / (Module.finrank ℚ F : ℝ) * (Module.finrank ℚ F : ℝ)) +
          (Module.finrank ℚ F : ℝ) * (C * (1 + Real.log |(discr F : ℝ)|)) := by push_cast; ring
      _ = _ := by rw [div_mul_cancel₀ _ h_lt_hyp_842.ne']
  have hT' : (Module.finrank ℚ F : ℝ) * (m * P.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨P.x i, hxA i⟩)) ≤
      (Module.finrank ℚ F : ℝ) * (m * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left val_fld_6406 (Nat.cast_nonneg m)) h_lt_hyp_842.le
  have h_le_hyp_7406 : ε * Hx ≤ ε * (E * IsDiffOnDiffNormMemPred) + ε * C1 := by
    calc ε * Hx ≤ ε * (E * IsDiffOnDiffNormMemPred + C1) := mul_le_mul_of_nonneg_left h2 h_lt_hyp_2054.le
      _ = _ := by ring
  have h_step_hyp_11192 : ε * (E * IsDiffOnDiffNormMemPred) ≤ IsDiffOnDiffNormMemPred / 2 := by
    calc ε * (E * IsDiffOnDiffNormMemPred) = (ε * E) * IsDiffOnDiffNormMemPred := by ring
      _ ≤ (1 / 2) * IsDiffOnDiffNormMemPred := mul_le_mul_of_nonneg_right h_step_hyp_29292 h_le_hyp_9890
      _ = IsDiffOnDiffNormMemPred / 2 := by ring
  have h_le_hyp_6770 : IsDiffOnDiffNormMemPred ≤ H0 := by rw [h_ne_zero_hyp_280]; linarith
  have hmem : φ ⟨t ideal_zmod_eventually_lem, htA ideal_zmod_eventually_lem⟩ ∈ S := by
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    linarith
  set h_step_hyp_60420 : A' := ⟨t ideal_zmod_eventually_lem, htA ideal_zmod_eventually_lem⟩ with h_step_hyp_40798
  set cont_mem_lem_4 : A' := ∏ a ∈ S, Polynomial.aeval h_step_hyp_60420 (minpoly ℚ a) with h_step_hyp_27382
  have h_step_hyp_9972 : A'.val cont_mem_lem_4 = g := by
    rw [h_step_hyp_27382, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  have matrix_linear_le_lem_796 : cont_mem_lem_4 * ⟨g⁻¹, hgA⟩ = 1 := Subtype.ext (by
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
    rw [show (cont_mem_lem_4 : P.K) = g from h_step_hyp_9972]
    exact mul_inv_cancel₀ hg0)
  have hφg : φ cont_mem_lem_4 = 0 := by
    rw [h_step_hyp_27382, map_prod]
    exact Finset.prod_eq_zero hmem (by rw [← Polynomial.aeval_algHom_apply]; exact minpoly.aeval ℚ _)
  have := congrArg φ matrix_linear_le_lem_796
  rw [map_mul, hφg, zero_mul, map_one] at this
  exact zero_ne_one this

end AbcStatement
