module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.AbelianHeights.CorollariesAbelianHeights154
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart51
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart5

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma zmod_eq_lem_778 (p : ℕ) (γ : SL(2, ℤ)) :
    γ.1.map ((↑) : ℤ → ZMod p) * (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 ∧
      (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * γ.1.map ((↑) : ℤ → ZMod p) = 1 := by
  have key : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B = 1 →
      A.map ((↑) : ℤ → ZMod p) * B.map ((↑) : ℤ → ZMod p) = 1 := by
    intro A B h
    have := congrArg (Int.castRingHom (ZMod p)).mapMatrix h
    simpa [map_mul, RingHom.mapMatrix_apply] using this
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  · rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma zmod_eq_lem_314 (h_mem_hyp_660 : IsPrimeZmodEqPred4) (k : Fin 3) (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (τ : ℍ) :
    absZmodDef_24 k p a (γ • τ) = absZmodDef_24 k p (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ := by
  have h := h_mem_hyp_660 k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ
  rwa [Matrix.mulVec_mulVec, (zmod_eq_lem_778 p γ).1, Matrix.one_mulVec] at h

private def zmodMatrixZmodDef_2 {p : ℕ} (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)) (h₁ : M' * M = 1)
    (h₂ : M * M' = 1) : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0} where
  toFun i := ⟨M *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₁, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  invFun i := ⟨M' *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₂, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  left_inv i := Subtype.ext (by
    change M' *ᵥ (M *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec])
  right_inv i := Subtype.ext (by
    change M *ᵥ (M' *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec])

private lemma abs_eq_lem_1528 {c : ℕ} (hc : c = 0 ∨ c = 1728) : discrMatrixDef (abelianHeightsDef_154 c) = c := by
  rcases hc with rfl | rfl
  · have h : abelianHeightsDef_154 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [abelianHeightsDef_154, UpperHalfPlane.ρ]
    rw [h, core_arithmetic_eq_zero_lem_18]
    simp
  · have h : abelianHeightsDef_154 1728 = UpperHalfPlane.I := by simp [abelianHeightsDef_154]
    rw [h, matrix_linear_eq_lem_4524]
    norm_num

private lemma prime_eq_zero_lem_34 (p : ℕ) (τ : ℍ) : zmodZmodDef_50 p 0 τ = 0 := by
  simp [zmodZmodDef_50, polynomialRingsDef_88, PeriodPair.weierstrassP_zero]

private lemma abelian_heights_prop_of_prime_lem_42 (p : ℕ) [Fact p.Prime] {z : ℂ}
    (hz : z ∈ matrixZmodPrimeDef p) : IsIntegral ℚ z := by
  have hζ : IsIntegral ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    have h : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    rw [h]
    exact isIntegral_one
  have hle : matrixZmodPrimeDef p ≤ (integralClosure ℚ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma artin_galois_prop_of_coeff_lem {Q : Polynomial ℂ} (hQ : Q.Monic)
    (hc : ∀ n, IsIntegral ℚ (Q.coeff n)) {x : ℂ} (hx : Q.eval x = 0) : IsIntegral ℚ x := by
  have hl : Q ∈ Polynomial.lifts (algebraMap (integralClosure ℚ ℂ) ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQ
  have h : IsIntegral (integralClosure ℚ ℂ) x :=
    ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, hx]⟩
  exact isIntegral_trans x h

private lemma abelian_heights_prop_of_prime_zmod_lem_20 (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_lt_hyp_898 : PolyIdealHasSumStruct)
    (p : ℕ) [Fact p.Prime] {τ₀ : ℍ} (hj : IsIntegral ℚ (discrMatrixDef τ₀)) (k : Fin 3)
    (v : Fin 2 → ZMod p) : IsIntegral ℚ (absZmodDef_24 k p v τ₀) := by
  by_cases core_arithmetic_eq_lem_15176 : v = 0
  · subst core_arithmetic_eq_lem_15176
    have h : absZmodDef_24 k p 0 τ₀ = 0 := by fin_cases k <;> simp [absZmodDef_24, prime_eq_zero_lem_34]
    rw [h]
    exact isIntegral_zero
  let F : {v : Fin 2 → ZMod p // v ≠ 0} → ℍ → ℂ := fun i τ =>
    abelianHeightsDef_274 k p * absZmodDef_24 k p i.1 τ
  have hβ : ∀ i : {v : Fin 2 → ZMod p // v ≠ 0}, ∃ β : ℕ → ℂ,
      (∀ n, β n ∈ matrixZmodPrimeDef p) ∧ PolynomialRingsNs2194 p p (F i) β := fun i => h_le_hyp_7008 k p i.1 i.2
  choose β h_le_hyp_6160 h_step_hyp_9710 using hβ
  have h_step_hyp_4030 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0},
      ∀ i (τ : ℍ), F i (γ • τ) = F (e i) τ := by
    intro γ
    obtain ⟨h₁, h₂⟩ := zmod_eq_lem_778 p γ
    refine ⟨zmodMatrixZmodDef_2 _ _ h₁ h₂, fun i τ => ?_⟩
    simp only [F, zmodMatrixZmodDef_2, Equiv.coe_fn_mk]
    rw [zmod_eq_lem_314 h_mem_hyp_660]
  have hsym := h_lt_hyp_898 (matrixZmodPrimeDef p) ⊤ {v : Fin 2 → ZMod p // v ≠ 0} F p p
    (fun i n => ⟨β i n, h_le_hyp_6160 i n⟩) (Fact.out : p.Prime).pos h_step_hyp_4030 (fun _ _ => Submodule.mem_top)
    (fun i τ => (h_step_hyp_9710 i).2 τ)
  set s := Finset.univ.val.map fun i => F i τ₀ with hs
  have hesymm : ∀ m, IsIntegral ℚ (s.esymm m) := by
    intro m
    obtain ⟨P, -, -, hP⟩ := hsym m
    rw [hP τ₀, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Subalgebra.sum_mem (integralClosure ℚ ℂ) fun n _ => ?_
    exact Subalgebra.mul_mem _ (abelian_heights_prop_of_prime_lem_42 p (P.coeff n).2)
      (Subalgebra.pow_mem _ hj _)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : IsIntegral ℚ (F ⟨v, core_arithmetic_eq_lem_15176⟩ τ₀) := by
    refine artin_galois_prop_of_coeff_lem (Q := (s.map fun a => Polynomial.X - Polynomial.C a).prod)
      (Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a)
      (fun n => ?_) ?_
    · by_cases hn : n ≤ Multiset.card s
      · rw [Multiset.prod_X_sub_C_coeff s hn]
        exact (isIntegral_one.neg.pow _).mul (hesymm _)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
        exact isIntegral_zero
    · refine Polynomial.isRoot_of_mem_roots ?_
      rw [Polynomial.roots_multiset_prod_X_sub_C]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  have hm : (abelianHeightsDef_274 k p : ℂ) ≠ 0 := by
    simp [abelianHeightsDef_274, (Fact.out : p.Prime).ne_zero]
  have h : absZmodDef_24 k p v τ₀ = ((abelianHeightsDef_274 k p : ℚ)⁻¹ : ℚ) • F ⟨v, core_arithmetic_eq_lem_15176⟩ τ₀ := by
    rw [Rat.smul_def]
    simp only [F]
    push_cast
    field_simp
  rw [h]
  exact witt_subspace_prop_of_mvpoly_poly_lem_138.smul _

private lemma abs_mem_lem_280 {V : Set ℂ} (hV : V.Finite) {n : ℕ} (hn : 0 < n) :
    {y : ℂ | y ^ n ∈ V}.Finite := by
  refine (hV.biUnion fun z _ => (Polynomial.nthRoots n z).toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  exact ⟨y ^ n, hy, (Polynomial.mem_nthRoots hn).2 rfl⟩

private lemma abelian_heights_exists_of_zmod_lem {τ : ℍ} {c : ℕ} (hc : c = 0 ∨ c = 1728) (matrix_eq_zero_lem_168 : zmodDef_170 τ = c)
    (p : ℕ) (a b : Fin 2 → ZMod p) :
    zmodDef_236 p a b τ = 0 ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 2 = absZmodDef_24 1 p a τ ∧ y₂ ^ 2 = absZmodDef_24 1 p b τ ∧
        zmodDef_236 p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 4)) ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 3 = absZmodDef_24 2 p a τ ∧ y₂ ^ 3 = absZmodDef_24 2 p b τ ∧
        zmodDef_236 p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 2)) := by
  have h_step_hyp_61278 : abelianHeightsDef_74 τ = (abelianHeightsDef_246 τ ^ 3 - abelianHeightsDef_328 τ ^ 2) / 1728 := rfl
  have hR : zmodDef_236 p a b τ = (zmodZmodDef_50 p a τ - zmodZmodDef_50 p b τ) ^ 12 / abelianHeightsDef_74 τ ^ 2 := rfl
  have h1 : absZmodDef_24 1 p a τ = abelianHeightsDef_246 τ ^ 2 * zmodZmodDef_50 p a τ ^ 2 / abelianHeightsDef_74 τ := rfl
  have h_eq_hyp_8490 : absZmodDef_24 1 p b τ = abelianHeightsDef_246 τ ^ 2 * zmodZmodDef_50 p b τ ^ 2 / abelianHeightsDef_74 τ := rfl
  have h2 : absZmodDef_24 2 p a τ = abelianHeightsDef_328 τ * zmodZmodDef_50 p a τ ^ 3 / abelianHeightsDef_74 τ := rfl
  have h2' : absZmodDef_24 2 p b τ = abelianHeightsDef_328 τ * zmodZmodDef_50 p b τ ^ 3 / abelianHeightsDef_74 τ := rfl
  have hJ' : abelianHeightsDef_246 τ ^ 3 / abelianHeightsDef_74 τ = c := matrix_eq_zero_lem_168
  generalize abelianHeightsDef_74 τ = D at h_step_hyp_61278 hR h1 h_eq_hyp_8490 h2 h2' hJ'
  generalize abelianHeightsDef_246 τ = C₄ at h_step_hyp_61278 h1 h_eq_hyp_8490 hJ'
  generalize abelianHeightsDef_328 τ = C₆ at h_step_hyp_61278 h2 h2'
  generalize zmodZmodDef_50 p a τ = xa at hR h1 h2
  generalize zmodZmodDef_50 p b τ = coreArithmeticDef_2134 at hR h_eq_hyp_8490 h2'
  rw [hR, h1, h_eq_hyp_8490, h2, h2']
  by_cases hD : D = 0
  · left
    simp [hD]
  rcases hc with rfl | rfl
  · have h_le_hyp_8496 : C₄ = 0 := by simpa [hD] using hJ'
    have h_le_hyp_10510 : C₆ ^ 2 = -1728 * D := by
      rw [h_step_hyp_61278, h_le_hyp_8496]
      ring
    have h_ne_zero_hyp_838 : C₆ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination h_le_hyp_10510 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₆) (by norm_num : 0 < 3)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD h_ne_zero_hyp_838
    right; right
    refine ⟨xa / s, coreArithmeticDef_2134 / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow,    show s ^ 12 = (s ^ 3) ^ 4 by ring, hs]
      field_simp
      rw [show C₆ ^ 4 = (C₆ ^    2) ^ 2 by ring, h_le_hyp_10510]
      ring
  · have h3 : C₄ ^ 3 = 1728 * D := by
      field_simp at hJ'
      push_cast at hJ'
      linear_combination hJ'
    have h_le_hyp_10510 : C₆ = 0 := by
      have h : C₆ ^ 2 = 0 := by
        linear_combination 1728 * h_step_hyp_61278 + h3
      exact pow_eq_zero_iff (by norm_num) |>.1 h
    have h_le_hyp_8496 : C₄ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination -h3 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₄ ^ 2) (by norm_num : 0 < 2)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD fun h => h_le_hyp_8496 (pow_eq_zero_iff (by norm_num) |>.1 h)
    right; left
    refine ⟨xa / s, coreArithmeticDef_2134 / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow, show s ^ 12 = (s ^ 2) ^ 6 by ring, hs]
      field_simp
      rw [show C₄ ^ 12 = (C₄ ^ 3) ^ 4 by ring, h3]
      ring

theorem zmod_mem_of_prime_lem (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_step_hyp_20798 : IsPrimeZmodExistsPred22)
    (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_lt_hyp_898 : PolyIdealHasSumStruct) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : c = 0 ∨ c = 1728) :
    ∃ S : Set ℂ, S.Finite ∧ (∀ s ∈ S, IsAlgebraic ℚ s) ∧ ∀ (γ : SL(2, ℤ)) (k : Fin 3)
      (a b : Fin 2 → ZMod p), absZmodDef_24 k p a (γ • abelianHeightsDef_154 c) ∈ S ∧
        zmodDef_236 p a b (γ • abelianHeightsDef_154 c) ∈ S := by
  have hj : discrMatrixDef (abelianHeightsDef_154 c) = c := abs_eq_lem_1528 hc
  have h_le_hyp_2860 : IsIntegral ℚ (discrMatrixDef (abelianHeightsDef_154 c)) := by
    rw [hj, ← map_natCast (algebraMap ℚ ℂ)]
    exact isIntegral_algebraMap
  have hint : ∀ k v, IsIntegral ℚ (absZmodDef_24 k p v (abelianHeightsDef_154 c)) :=
    abelian_heights_prop_of_prime_zmod_lem_20 h_mem_hyp_660 h_le_hyp_7008 h_lt_hyp_898 p h_le_hyp_2860
  set V : Set ℂ := Set.range fun q : Fin 3 × (Fin 2 → ZMod p) =>
    absZmodDef_24 q.1 p q.2 (abelianHeightsDef_154 c) with hV
  have h_step_hyp_4658 : V.Finite := Set.finite_range _
  have h_witt_ne_hyp : ∀ z ∈ V, IsIntegral ℚ z := by
    rintro _ ⟨q, rfl⟩
    exact hint q.1 q.2
  have h_submodule_mem_hyp_26 : ∀ (γ : SL(2, ℤ)) k a, absZmodDef_24 k p a (γ • abelianHeightsDef_154 c) ∈ V := fun γ k a =>
    ⟨(k, ((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a), (zmod_eq_lem_314 h_mem_hyp_660 k p γ a _).symm⟩
  let D : ℕ → ℂ → Set ℂ := fun n r => (fun y : ℂ × ℂ => (y.1 - y.2) ^ 12 * r) ''
    ({y : ℂ | y ^ n ∈ V} ×ˢ {y : ℂ | y ^ n ∈ V})
  have hDf : ∀ n r, 0 < n → (D n r).Finite := fun n r hn =>
    ((abs_mem_lem_280 h_step_hyp_4658 hn).prod (abs_mem_lem_280 h_step_hyp_4658 hn)).image _
  have h_le_hyp_12454 : ∀ n r, 0 < n → IsIntegral ℚ r → ∀ z ∈ D n r, IsIntegral ℚ z := by
    rintro n r hn hr _ ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ((((h_witt_ne_hyp _ hy₁).of_pow hn).sub ((h_witt_ne_hyp _ hy₂).of_pow hn)).pow 12).mul hr
  have hr : ∀ m : ℕ, IsIntegral ℚ (1 / 1728 ^ m : ℂ) := fun m => by
    have h := isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := 1 / 1728 ^ m)
    simpa using h
  refine ⟨V ∪ D 2 (1 / 1728 ^ 4) ∪ D 3 (1 / 1728 ^ 2) ∪ {0}, ?_, ?_, ?_⟩
  · exact ((h_step_hyp_4658.union (hDf 2 _ (by norm_num))).union (hDf 3 _ (by norm_num))).union
      (Set.finite_singleton 0)
  · rintro s (((hs | hs) | hs) | hs)
    · exact (h_witt_ne_hyp s hs).isAlgebraic
    · exact (h_le_hyp_12454 2 _ (by norm_num) (hr 4) s hs).isAlgebraic
    · exact (h_le_hyp_12454 3 _ (by norm_num) (hr 2) s hs).isAlgebraic
    · rw [Set.mem_singleton_iff.1 hs]
      exact isAlgebraic_zero
  · intro γ k a b
    refine ⟨Or.inl (Or.inl (Or.inl (h_submodule_mem_hyp_26 γ k a))), ?_⟩
    have h_mem_hyp_3202 : zmodDef_170 (γ • abelianHeightsDef_154 c) = c := by rw [matrix_eq_zero_lem_168, core_arithmetic_mem_lem_484, hj]
    rcases abelian_heights_exists_of_zmod_lem hc h_mem_hyp_3202 p a b with h | ⟨y₁, y₂, h₁, h₂, h⟩ | ⟨y₁, y₂, h₁, h₂, h⟩
    · exact Or.inr h
    · refine Or.inl (Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩))
      · change y₁ ^ 2 ∈ V
        rw [h₁]
        exact h_submodule_mem_hyp_26 γ 1 a
      · change y₂ ^ 2 ∈ V
        rw [h₂]
        exact h_submodule_mem_hyp_26 γ 1 b
    · refine Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩)
      · change y₁ ^ 3 ∈ V
        rw [h₁]
        exact h_submodule_mem_hyp_26 γ 2 a
      · change y₂ ^ 3 ∈ V
        rw [h₂]
        exact h_submodule_mem_hyp_26 γ 2 b

theorem abelian_heights_exists_of_prime_spectrum_lem_4 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (S : Set ℂ) (hS : S.Finite) (h_sum_hyp_320 : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), S ⊆ K ∧
      IsPrimeSpectrumPropPred2 ι w K hK v' := by
  set E : IntermediateField ℚ ℂ := ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S with hE
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun s hs => (h_sum_hyp_320 s hs).isIntegral
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := ⟨⟩
  have h_step_hyp_9734 : ∀ x : L, ι x ∈ E := fun x => le_sup_left (a := ι.toRatAlgHom.fieldRange) ⟨x, rfl⟩
  let _ : Algebra L E := (ι.codRestrict E h_step_hyp_9734).toAlgebra
  have := w.isMaximal
  obtain ⟨Q, h_eq_hyp_5318, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  let W : HeightOneSpectrum (𝓞 E) := ⟨Q, h_eq_hyp_5318.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have h_step_hyp_52242 : IsPrimeSpectrumIdealPrimeSpectrumEqPred W w := hQl.over.symm
  have he : 0 < primeSpectrumIdealPrimeSpectrumDef (F := L) W := W.asIdeal.ramificationIdx_pos (𝓞 L)
  set e := primeSpectrumIdealPrimeSpectrumDef (F := L) W with h_step_hyp_55846
  set c : ℝ≥0 := 2 ^ ((e : ℝ)⁻¹) with hc
  have hc1 : 1 < c := NNReal.one_lt_rpow (by norm_num) (by positivity)
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
  let zmodDef_278 : Valuation E ℝ≥0 := (W.valuation E).map (WithZeroMulInt.toNNReal hc0)
    (WithZeroMulInt.toNNReal_strictMono hc1).monotone
  let g : E.toSubfield →+* E := RingHom.id E
  refine ⟨E.toSubfield, h_step_hyp_9734, zmodDef_278.comap g, fun s hs => le_sup_right (a := ι.toRatAlgHom.fieldRange)
    (IntermediateField.subset_adjoin ℚ S hs), ?_⟩
  intro x hx
  have hy : W.valuation E (algebraMap L E x) ≠ 0 := by simp [hx]
  change WithZeroMulInt.toNNReal hc0 (W.valuation E (algebraMap L E x)) = _
  rw [WithZeroMulInt.toNNReal_neg_apply hc0 hy]
  have diff_on_diff_exists_lem_8 : (WithZero.unzero hy).toAdd = WithZero.log (W.valuation E (algebraMap L E x)) := by
    conv_rhs => rw [← WithZero.coe_unzero hy]
    rfl
  have h_step_hyp_30152 : WithZero.log (W.valuation E (algebraMap L E x)) = -valPrimeSpectrumDef_6 W (algebraMap L E x) := by
    simp [valPrimeSpectrumDef_6]
  rw [diff_on_diff_exists_lem_8, h_step_hyp_30152, abelian_heights_eq_of_prime_spectrum_lem_44 h_step_hyp_52242 x, hc, ← NNReal.rpow_intCast, ← NNReal.rpow_mul,
    ← NNReal.rpow_intCast]
  congr 1
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  field_simp
  rfl

end Corollaries
