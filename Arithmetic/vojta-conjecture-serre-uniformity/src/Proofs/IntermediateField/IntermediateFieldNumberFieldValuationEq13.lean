module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.NumberField.NumberFieldValuationMatrix4
public import Proofs.NumberField.NumberFieldPlaceMatrixEq15
public import Proofs.Matrix.MatrixComplexFilterEqZero
public import Proofs.Topology.ComplexFilterEq3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma zmod_eq_lem_178 (p : ℕ) (γ : SL(2, ℤ)) :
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

private lemma zmod_lem_43 (h_step_8035 : matrixZmodDef_19) (k : Fin 3) (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (τ : ℍ) :
    zmodComplexDef_17 k p a (γ • τ) = zmodComplexDef_17 k p (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ := by
  have h := h_step_8035 k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ
  rwa [Matrix.mulVec_mulVec, (zmod_eq_lem_178 p γ).1, Matrix.one_mulVec] at h

private def matrixZmodDef_12 {p : ℕ} (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)) (h₁ : M' * M = 1)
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

private lemma aux_eq_lem_16248 {c : ℕ} (hc : c = 0 ∨ c = 1728) : aux_sym_10519 (complexDef_102 c) = c := by
  rcases hc with rfl | rfl
  · have h : complexDef_102 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [complexDef_102, UpperHalfPlane.ρ]
    rw [h, aux_eq_zero_lem_29]
    simp
  · have h : complexDef_102 1728 = UpperHalfPlane.I := by simp [complexDef_102]
    rw [h, aux_eq_lem_5386]
    norm_num

private lemma aux_eq_zero_lem_1477 (p : ℕ) (τ : ℍ) : weierstrassZmodComplexDef p 0 τ = 0 := by
  simp [weierstrassZmodComplexDef, aux_sym_728, PeriodPair.weierstrassP_zero]

private lemma of_prime_lem_134 (p : ℕ) [Fact p.Prime] {z : ℂ}
    (hz : z ∈ aux_sym_540 p) : IsIntegral ℚ z := by
  have hζ : IsIntegral ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    have h : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    rw [h]
    exact isIntegral_one
  have hle : aux_sym_540 p ≤ (integralClosure ℚ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma of_poly_coeff_lem_13 {Q : Polynomial ℂ} (hQ : Q.Monic)
    (hc : ∀ n, IsIntegral ℚ (Q.coeff n)) {x : ℂ} (hx : Q.eval x = 0) : IsIntegral ℚ x := by
  have hl : Q ∈ Polynomial.lifts (algebraMap (integralClosure ℚ ℂ) ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQ
  have h : IsIntegral (integralClosure ℚ ℂ) x :=
    ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, hx]⟩
  exact isIntegral_trans x h

private lemma of_zmod_prime_lem_14 (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_22712 : polyIdealAlgHomDef)
    (p : ℕ) [Fact p.Prime] {τ₀ : ℍ} (hj : IsIntegral ℚ (aux_sym_10519 τ₀)) (k : Fin 3)
    (v : Fin 2 → ZMod p) : IsIntegral ℚ (zmodComplexDef_17 k p v τ₀) := by
  by_cases aux_sym_6589 : v = 0
  · subst aux_sym_6589
    have h : zmodComplexDef_17 k p 0 τ₀ = 0 := by fin_cases k <;> simp [zmodComplexDef_17, aux_eq_zero_lem_1477]
    rw [h]
    exact isIntegral_zero
  let F : {v : Fin 2 → ZMod p // v ≠ 0} → ℍ → ℂ := fun i τ =>
    aux_sym_3180 k p * zmodComplexDef_17 k p i.1 τ
  have hβ : ∀ i : {v : Fin 2 → ZMod p // v ≠ 0}, ∃ β : ℕ → ℂ,
      (∀ n, β n ∈ aux_sym_540 p) ∧ AuxNs6518 p p (F i) β := fun i => h_step_25124 k p i.1 i.2
  choose β h_step_22145 h_step_8540 using hβ
  have h_step_3546 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0},
      ∀ i (τ : ℍ), F i (γ • τ) = F (e i) τ := by
    intro γ
    obtain ⟨h₁, h₂⟩ := zmod_eq_lem_178 p γ
    refine ⟨matrixZmodDef_12 _ _ h₁ h₂, fun i τ => ?_⟩
    simp only [F, matrixZmodDef_12, Equiv.coe_fn_mk]
    rw [zmod_lem_43 h_step_8035]
  have hsym := h_step_22712 (aux_sym_540 p) ⊤ {v : Fin 2 → ZMod p // v ≠ 0} F p p
    (fun i n => ⟨β i n, h_step_22145 i n⟩) (Fact.out : p.Prime).pos h_step_3546 (fun _ _ => Submodule.mem_top)
    (fun i τ => (h_step_8540 i).2 τ)
  set s := Finset.univ.val.map fun i => F i τ₀ with hs
  have hesymm : ∀ m, IsIntegral ℚ (s.esymm m) := by
    intro m
    obtain ⟨P, -, -, hP⟩ := hsym m
    rw [hP τ₀, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Subalgebra.sum_mem (integralClosure ℚ ℂ) fun n _ => ?_
    exact Subalgebra.mul_mem _ (of_prime_lem_134 p (P.coeff n).2)
      (Subalgebra.pow_mem _ hj _)
  have aux_sym_5102 : IsIntegral ℚ (F ⟨v, aux_sym_6589⟩ τ₀) := by
    refine of_poly_coeff_lem_13 (Q := (s.map fun a => Polynomial.X - Polynomial.C a).prod)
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
  have hm : (aux_sym_3180 k p : ℂ) ≠ 0 := by
    simp [aux_sym_3180, (Fact.out : p.Prime).ne_zero]
  have h : zmodComplexDef_17 k p v τ₀ = ((aux_sym_3180 k p : ℚ)⁻¹ : ℚ) • F ⟨v, aux_sym_6589⟩ τ₀ := by
    rw [Rat.smul_def]
    simp only [F]
    push_cast
    field_simp
  rw [h]
  exact aux_sym_5102.smul _

private lemma complex_mem_lem_57 {V : Set ℂ} (hV : V.Finite) {n : ℕ} (hn : 0 < n) :
    {y : ℂ | y ^ n ∈ V}.Finite := by
  refine (hV.biUnion fun z _ => (Polynomial.nthRoots n z).toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  exact ⟨y ^ n, hy, (Polynomial.mem_nthRoots hn).2 rfl⟩

private lemma aux_sym_3990 {τ : ℍ} {c : ℕ} (hc : c = 0 ∨ c = 1728) (aux_sym_5952 : aux_sym_4549 τ = c)
    (p : ℕ) (a b : Fin 2 → ZMod p) :
    zmodComplexDef_13 p a b τ = 0 ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 2 = zmodComplexDef_17 1 p a τ ∧ y₂ ^ 2 = zmodComplexDef_17 1 p b τ ∧
        zmodComplexDef_13 p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 4)) ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 3 = zmodComplexDef_17 2 p a τ ∧ y₂ ^ 3 = zmodComplexDef_17 2 p b τ ∧
        zmodComplexDef_13 p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 2)) := by
  have h_step_54219 : complexDef_55 τ = (complexDef_157 τ ^ 3 - complexDef_214 τ ^ 2) / 1728 := rfl
  have hR : zmodComplexDef_13 p a b τ = (weierstrassZmodComplexDef p a τ - weierstrassZmodComplexDef p b τ) ^ 12 / complexDef_55 τ ^ 2 := rfl
  have h1 : zmodComplexDef_17 1 p a τ = complexDef_157 τ ^ 2 * weierstrassZmodComplexDef p a τ ^ 2 / complexDef_55 τ := rfl
  have h_step_48525 : zmodComplexDef_17 1 p b τ = complexDef_157 τ ^ 2 * weierstrassZmodComplexDef p b τ ^ 2 / complexDef_55 τ := rfl
  have h2 : zmodComplexDef_17 2 p a τ = complexDef_214 τ * weierstrassZmodComplexDef p a τ ^ 3 / complexDef_55 τ := rfl
  have h2' : zmodComplexDef_17 2 p b τ = complexDef_214 τ * weierstrassZmodComplexDef p b τ ^ 3 / complexDef_55 τ := rfl
  have hJ' : complexDef_157 τ ^ 3 / complexDef_55 τ = c := aux_sym_5952
  generalize complexDef_55 τ = D at h_step_54219 hR h1 h_step_48525 h2 h2' hJ'
  generalize complexDef_157 τ = C₄ at h_step_54219 h1 h_step_48525 hJ'
  generalize complexDef_214 τ = C₆ at h_step_54219 h2 h2'
  generalize weierstrassZmodComplexDef p a τ = xa at hR h1 h2
  generalize weierstrassZmodComplexDef p b τ = aux_sym_7898 at hR h_step_48525 h2'
  rw [hR, h1, h_step_48525, h2, h2']
  by_cases hD : D = 0
  · left
    simp [hD]
  rcases hc with rfl | rfl
  · have h_step_30400 : C₄ = 0 := by simpa [hD] using hJ'
    have h_step_37439 : C₆ ^ 2 = -1728 * D := by
      rw [h_step_54219, h_step_30400]
      ring
    have h_step_23754 : C₆ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination h_step_37439 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₆) (by norm_num : 0 < 3)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD h_step_23754
    right; right
    refine ⟨xa / s, aux_sym_7898 / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow,    show s ^ 12 = (s ^ 3) ^ 4 by ring, hs]
      field_simp
      rw [show C₆ ^ 4 = (C₆ ^    2) ^ 2 by ring, h_step_37439]
      ring
  · have h3 : C₄ ^ 3 = 1728 * D := by
      field_simp at hJ'
      push_cast at hJ'
      linear_combination hJ'
    have h_step_37439 : C₆ = 0 := by
      have h : C₆ ^ 2 = 0 := by
        linear_combination 1728 * h_step_54219 + h3
      exact pow_eq_zero_iff (by norm_num) |>.1 h
    have h_step_30400 : C₄ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination -h3 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₄ ^ 2) (by norm_num : 0 < 2)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD fun h => h_step_30400 (pow_eq_zero_iff (by norm_num) |>.1 h)
    right; left
    refine ⟨xa / s, aux_sym_7898 / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow, show s ^ 12 = (s ^ 2) ^ 6 by ring, hs]
      field_simp
      rw [show C₄ ^ 12 = (C₄ ^ 3) ^ 4 by ring, h3]
      ring

theorem zmod_complex_mem_of_prime_lem (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_18403 : zmodComplexDef_18)
    (h_step_19722 : mvpolyPolyRingHomDef) (h_step_22712 : polyIdealAlgHomDef) (aux_sym_5952 : auxDef_3268) (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : c = 0 ∨ c = 1728) :
    ∃ S : Set ℂ, S.Finite ∧ (∀ s ∈ S, IsAlgebraic ℚ s) ∧ ∀ (γ : SL(2, ℤ)) (k : Fin 3)
      (a b : Fin 2 → ZMod p), zmodComplexDef_17 k p a (γ • complexDef_102 c) ∈ S ∧
        zmodComplexDef_13 p a b (γ • complexDef_102 c) ∈ S := by
  have hj : aux_sym_10519 (complexDef_102 c) = c := aux_eq_lem_16248 hc
  have h_step_10507 : IsIntegral ℚ (aux_sym_10519 (complexDef_102 c)) := by
    rw [hj, ← map_natCast (algebraMap ℚ ℂ)]
    exact isIntegral_algebraMap
  have hint : ∀ k v, IsIntegral ℚ (zmodComplexDef_17 k p v (complexDef_102 c)) :=
    of_zmod_prime_lem_14 h_step_8035 h_step_25124 h_step_22712 p h_step_10507
  set V : Set ℂ := Set.range fun q : Fin 3 × (Fin 2 → ZMod p) =>
    zmodComplexDef_17 q.1 p q.2 (complexDef_102 c) with hV
  have h_step_4081 : V.Finite := Set.finite_range _
  have h_step_1174 : ∀ z ∈ V, IsIntegral ℚ z := by
    rintro _ ⟨q, rfl⟩
    exact hint q.1 q.2
  have h_step_14838 : ∀ (γ : SL(2, ℤ)) k a, zmodComplexDef_17 k p a (γ • complexDef_102 c) ∈ V := fun γ k a =>
    ⟨(k, ((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a), (zmod_lem_43 h_step_8035 k p γ a _).symm⟩
  let D : ℕ → ℂ → Set ℂ := fun n r => (fun y : ℂ × ℂ => (y.1 - y.2) ^ 12 * r) ''
    ({y : ℂ | y ^ n ∈ V} ×ˢ {y : ℂ | y ^ n ∈ V})
  have hDf : ∀ n r, 0 < n → (D n r).Finite := fun n r hn =>
    ((complex_mem_lem_57 h_step_4081 hn).prod (complex_mem_lem_57 h_step_4081 hn)).image _
  have h_step_44711 : ∀ n r, 0 < n → IsIntegral ℚ r → ∀ z ∈ D n r, IsIntegral ℚ z := by
    rintro n r hn hr _ ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ((((h_step_1174 _ hy₁).of_pow hn).sub ((h_step_1174 _ hy₂).of_pow hn)).pow 12).mul hr
  have hr : ∀ m : ℕ, IsIntegral ℚ (1 / 1728 ^ m : ℂ) := fun m => by
    have h := isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := 1 / 1728 ^ m)
    simpa using h
  refine ⟨V ∪ D 2 (1 / 1728 ^ 4) ∪ D 3 (1 / 1728 ^ 2) ∪ {0}, ?_, ?_, ?_⟩
  · exact ((h_step_4081.union (hDf 2 _ (by norm_num))).union (hDf 3 _ (by norm_num))).union
      (Set.finite_singleton 0)
  · rintro s (((hs | hs) | hs) | hs)
    · exact (h_step_1174 s hs).isAlgebraic
    · exact (h_step_44711 2 _ (by norm_num) (hr 4) s hs).isAlgebraic
    · exact (h_step_44711 3 _ (by norm_num) (hr 2) s hs).isAlgebraic
    · rw [Set.mem_singleton_iff.1 hs]
      exact isAlgebraic_zero
  · intro γ k a b
    refine ⟨Or.inl (Or.inl (Or.inl (h_step_14838 γ k a))), ?_⟩
    have h_step_41477 : aux_sym_4549 (γ • complexDef_102 c) = c := by rw [aux_sym_5952, aux_eq_lem_5892, hj]
    rcases aux_sym_3990 hc h_step_41477 p a b with h | ⟨y₁, y₂, h₁, h₂, h⟩ | ⟨y₁, y₂, h₁, h₂, h⟩
    · exact Or.inr h
    · refine Or.inl (Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩))
      · change y₁ ^ 2 ∈ V
        rw [h₁]
        exact h_step_14838 γ 1 a
      · change y₂ ^ 2 ∈ V
        rw [h₂]
        exact h_step_14838 γ 1 b
    · refine Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩)
      · change y₁ ^ 3 ∈ V
        rw [h₁]
        exact h_step_14838 γ 2 a
      · change y₂ ^ 3 ∈ V
        rw [h₂]
        exact h_step_14838 γ 2 b

theorem valuation_subfield_mem_of_number_field_lem {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (S : Set ℂ) (hS : S.Finite) (h_step_49188 : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), S ⊆ K ∧
      numberFieldValuationRingHomDef ι w K hK v' := by
  set E : IntermediateField ℚ ℂ := ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S with hE
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun s hs => (h_step_49188 s hs).isIntegral
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := ⟨⟩
  have h_step_8562 : ∀ x : L, ι x ∈ E := fun x => le_sup_left (a := ι.toRatAlgHom.fieldRange) ⟨x, rfl⟩
  let _ : Algebra L E := (ι.codRestrict E h_step_8562).toAlgebra
  have := w.isMaximal
  obtain ⟨Q, h_step_30683, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  let W : HeightOneSpectrum (𝓞 E) := ⟨Q, h_step_30683.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have h_step_46242 : algHomComapDef_4 W w := hQl.over.symm
  have he : 0 < auxDef_3039 (F := L) W := W.asIdeal.ramificationIdx_pos (𝓞 L)
  set e := auxDef_3039 (F := L) W with h_step_49467
  set c : ℝ≥0 := 2 ^ ((e : ℝ)⁻¹) with hc
  have hc1 : 1 < c := NNReal.one_lt_rpow (by norm_num) (by positivity)
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
  let aux_sym_7866 : Valuation E ℝ≥0 := (W.valuation E).map (WithZeroMulInt.toNNReal hc0)
    (WithZeroMulInt.toNNReal_strictMono hc1).monotone
  let g : E.toSubfield →+* E := RingHom.id E
  refine ⟨E.toSubfield, h_step_8562, aux_sym_7866.comap g, fun s hs => le_sup_right (a := ι.toRatAlgHom.fieldRange)
    (IntermediateField.subset_adjoin ℚ S hs), ?_⟩
  intro x hx
  have hy : W.valuation E (algebraMap L E x) ≠ 0 := by simp [hx]
  change WithZeroMulInt.toNNReal hc0 (W.valuation E (algebraMap L E x)) = _
  rw [WithZeroMulInt.toNNReal_neg_apply hc0 hy]
  have aux_sym_5417 : (WithZero.unzero hy).toAdd = WithZero.log (W.valuation E (algebraMap L E x)) := by
    conv_rhs => rw [← WithZero.coe_unzero hy]
    rfl
  have h_step_26621 : WithZero.log (W.valuation E (algebraMap L E x)) = -aux_sym_7900 W (algebraMap L E x) := by
    simp [aux_sym_7900]
  rw [aux_sym_5417, h_step_26621, alg_hom_eq_lem_345 h_step_46242 x, hc, ← NNReal.rpow_intCast, ← NNReal.rpow_mul,
    ← NNReal.rpow_intCast]
  congr 1
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  field_simp
  rfl

end AuxNs3019
