module

public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section

namespace Arithmetic2.Deduction.BinaryValues

open MvPolynomial

namespace PolynomialRingsNs1460

theorem witt_subspace_eq_lem_2214 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (f : BinaryPolynomial) (z : ℚ × ℚ) : ev (σ f) z = ev f (CombinatoricsGraphNs350 σ z) := by
  have h : (aeval ![z.1, z.2]).comp (σ : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial) =
      aeval ![ev (σ (X 0)) z, ev (σ (X 1)) z] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ev]
  have := congrArg (fun φ : BinaryPolynomial →ₐ[ℚ] ℚ => φ f) h
  simpa [ev, CombinatoricsGraphNs350] using this

theorem polynomial_rings_eq_lem_5600 (σ τ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (z : ℚ × ℚ) :
    CombinatoricsGraphNs350 (σ.trans τ) z = CombinatoricsGraphNs350 σ (CombinatoricsGraphNs350 τ z) := by
  change (ev (τ (σ (X 0))) z, ev (τ (σ (X 1))) z) =
    (ev (σ (X 0)) (CombinatoricsGraphNs350 τ z), ev (σ (X 1)) (CombinatoricsGraphNs350 τ z))
  rw [witt_subspace_eq_lem_2214 τ (σ (X 0)) z, witt_subspace_eq_lem_2214 τ (σ (X 1)) z]

theorem polynomial_rings_eq_lem_3852 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (z : ℚ × ℚ) : CombinatoricsGraphNs350 σ.symm (CombinatoricsGraphNs350 σ z) = z := by
  change (ev (σ.symm (X 0)) (CombinatoricsGraphNs350 σ z), ev (σ.symm (X 1)) (CombinatoricsGraphNs350 σ z)) = z
  rw [← witt_subspace_eq_lem_2214, ← witt_subspace_eq_lem_2214]
  simp [ev]

theorem polynomial_rings_eq_lem_2860 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (z : ℚ × ℚ) : CombinatoricsGraphNs350 σ (CombinatoricsGraphNs350 σ.symm z) = z := by
  simpa using polynomial_rings_eq_lem_3852 σ.symm z

theorem witt_eq_of_coeff_lem (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (c : ℚ) : σ (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact σ.commutes c

theorem polynomial_rings_eq_zero_lem_20 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : CombinatoricsGraphNs350 σ 0 = 0) (i : Fin 2) :
    constantCoeff (σ (X i)) = 0 := by
  have hz : (![(0 : ℚ), 0] : Fin 2 → ℚ) = 0 := by
    funext j
    fin_cases j <;> rfl
  fin_cases i
  · have := congrArg Prod.fst h0
    simpa [CombinatoricsGraphNs350, ev, hz, eval_zero] using this
  · have := congrArg Prod.snd h0
    simpa [CombinatoricsGraphNs350, ev, hz, eval_zero] using this

theorem polynomial_rings_dvd_lem_4 (p : BinaryPolynomial) (hp : constantCoeff p = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 →
      ∃ w : ℤ, M ∣ w ∧ ev p ((z.1 : ℚ), (z.2 : ℚ)) = w := by
  set D : ℤ := ∏ m ∈ p.support, ((p.coeff m).den : ℤ)
  have hD0 : 0 < D := Finset.prod_pos fun m _ => by exact_mod_cast (p.coeff m).pos
  refine ⟨M * D, mul_pos hM hD0, fun z h1 h2 => ?_⟩
  set artinGaloisDef_98 : Fin 2 → ℤ := ![z.1, z.2]
  have witt_subspace_prop_lem_538 : ∀ i, M * D ∣ artinGaloisDef_98 i := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
  set Z : (Fin 2 →₀ ℕ) → ℤ := fun m => ∏ i, artinGaloisDef_98 i ^ m i
  have hc0 : p.coeff 0 = 0 := by
    rw [← hp, constantCoeff_eq]
  have IsConvexMeasureExistsPred82 : ∀ m ∈ p.support, ((p.coeff m).den : ℤ) * M ∣ Z m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.mp hm) hc0
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by simpa using Finsupp.ne_iff.mp hm0
    have hden : ((p.coeff m).den : ℤ) * M ∣ M * D := by
      rw [mul_comm]
      exact mul_dvd_mul_left M (Finset.dvd_prod_of_mem _ hm)
    exact hden.trans ((witt_subspace_prop_lem_538 i).trans ((dvd_pow_self (artinGaloisDef_98 i) hi).trans
      (Finset.dvd_prod_of_mem (fun j => artinGaloisDef_98 j ^ m j) (Finset.mem_univ i))))
  refine ⟨∑ m ∈ p.support, (p.coeff m).num * (Z m / (p.coeff m).den),
    Finset.dvd_sum fun m hm => ?_, ?_⟩
  · exact Dvd.dvd.mul_left (Int.dvd_div_of_mul_dvd (IsConvexMeasureExistsPred82 m hm)) _
  · have hcast : ![(z.1 : ℚ), (z.2 : ℚ)] = fun i => (artinGaloisDef_98 i : ℚ) := by
      funext i
      fin_cases i <;> simp [artinGaloisDef_98]
    rw [ev, hcast, eval_eq', Int.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Int.cast_mul, Int.cast_div ((dvd_mul_right _ _).trans (IsConvexMeasureExistsPred82 m hm))
      (by exact_mod_cast (p.coeff m).den_nz)]
    simp only [Z, Int.cast_prod, Int.cast_pow]
    conv_lhs => rw [← Rat.num_div_den (p.coeff m)]
    push_cast
    ring

theorem submodule_eq_lem_8 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : CombinatoricsGraphNs350 σ 0 = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
      CombinatoricsGraphNs350 σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ)) := by
  obtain ⟨A, hA, hA'⟩ := polynomial_rings_dvd_lem_4 (σ (X 0)) (polynomial_rings_eq_zero_lem_20 σ h0 0) M hM
  obtain ⟨B, hB, hB'⟩ := polynomial_rings_dvd_lem_4 (σ (X 1)) (polynomial_rings_eq_zero_lem_20 σ h0 1) M hM
  refine ⟨A * B, mul_pos hA hB, fun z h1 h2 => ?_⟩
  obtain ⟨a, ha, matrix_linear_eq_lem_13958⟩ := hA' z ((dvd_mul_right A B).trans h1) ((dvd_mul_right A B).trans h2)
  obtain ⟨b, hb, artin_galois_le_lem_2990⟩ := hB' z ((dvd_mul_left B A).trans h1) ((dvd_mul_left B A).trans h2)
  exact ⟨(a, b), ha, hb, Prod.ext matrix_linear_eq_lem_13958 artin_galois_le_lem_2990⟩

theorem polynomial_rings_prop_lem_368 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : CombinatoricsGraphNs350 σ 0 = 0) (f : BinaryPolynomial) (S : Set (ℚ × ℚ))
    (h : Below f S) : Below (σ f) (CombinatoricsGraphNs350 σ ⁻¹' S) := by
  obtain ⟨M, b, hM, hb⟩ := h
  obtain ⟨M', hM', hL⟩ := submodule_eq_lem_8 σ h0 M hM
  refine ⟨M', b, hM', fun z hz h1 h2 => ?_⟩
  obtain ⟨w, hw1, core_arithmetic_exists_lem_718, hw⟩ := hL z h1 h2
  have h_step_hyp_60128 : ((w.1 : ℚ), (w.2 : ℚ)) ∈ S := by
    rw [← hw]
    exact hz
  calc b ≤ val f w := hb w h_step_hyp_60128 hw1 core_arithmetic_exists_lem_718
    _ = val (σ f) z := by rw [val, val, witt_subspace_eq_lem_2214, hw]

theorem polynomial_rings_eq_lem_1216 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (f : BinaryPolynomial) (h : CoreArithmeticNs198 (σ f)) : CoreArithmeticNs198 f := by
  have hf : f = σ.symm (σ f) := (σ.symm_apply_apply f).symm
  rcases h with ⟨P, Q, hP, h⟩ | ⟨u, v, Δ, c, e, hΔ, h⟩
  · refine Or.inl ⟨P, σ.symm Q, hP, ?_⟩
    conv_lhs => rw [hf]
    rw [h, Polynomial.aeval_algHom_apply]
  · refine Or.inr ⟨σ.symm u, σ.symm v, Δ, c, e, hΔ, ?_⟩
    conv_lhs => rw [hf]
    rw [h]
    simp [witt_eq_of_coeff_lem]

theorem polynomial_rings_prop_lem_246 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : CombinatoricsGraphNs350 σ 0 = 0) (f : BinaryPolynomial) (h : IsPolyExistsPred6 (σ f)) :
    IsPolyExistsPred6 f := by
  obtain ⟨τ, c, b, g, hτ, h⟩ := h
  refine ⟨σ.trans τ, c, b, g, ?_, ?_⟩
  · rw [polynomial_rings_eq_lem_5600, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact h

theorem log_eq_lem_120 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : CombinatoricsGraphNs350 σ 0 = 0) (f : BinaryPolynomial) (S : Set (ℚ × ℚ))
    (h : IsPrimeZmodLtPred8 (σ f) (CombinatoricsGraphNs350 σ ⁻¹' S)) : IsPrimeZmodLtPred8 f S := by
  obtain ⟨τ, c₀, hτ, IsPolyCoeffNatDegLePred6, hS⟩ := h
  refine ⟨σ.trans τ, c₀, ?_, ?_, fun c hc => ?_⟩
  · rw [polynomial_rings_eq_lem_5600, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact IsPolyCoeffNatDegLePred6
  · obtain ⟨t₀, ht⟩ := hS c hc
    exact ⟨t₀, fun t h_ne_hyp_304 => by
      rw [polynomial_rings_eq_lem_5600]
      exact ht t h_ne_hyp_304⟩

theorem polynomial_rings_prop_lem_1174 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : CombinatoricsGraphNs350 σ 0 = 0) (f : BinaryPolynomial) (S : Set (ℚ × ℚ))
    (h : WittSubspaceNs904 (σ f) (CombinatoricsGraphNs350 σ ⁻¹' S)) : WittSubspaceNs904 f S := by
  rcases h with h | h | ⟨hq, hb⟩
  · exact Or.inl (log_eq_lem_120 σ h0 f S h)
  · exact Or.inr (Or.inl (polynomial_rings_eq_lem_1216 σ f h))
  · exact Or.inr (Or.inr ⟨polynomial_rings_prop_lem_246 σ h0 f hq, fun hB => hb (polynomial_rings_prop_lem_368 σ h0 f S hB)⟩)

theorem polynomial_rings_prop_lem_1556 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (f : BinaryPolynomial) (S : Set (ℚ × ℚ))
    (hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, CombinatoricsGraphNs350 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (h : IsAbsEqZeroPred28 (σ f) S) : IsAbsEqZeroPred28 f (CombinatoricsGraphNs350 σ '' S) := by
  obtain ⟨H, δ, C, hH, hδ, hC⟩ := h
  choose g hg using hint
  have hinv : ∀ z : ℤ × ℤ,
      (((g z).1 : ℚ), ((g z).2 : ℚ)) = CombinatoricsGraphNs350 σ.symm ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    rw [← hg z, polynomial_rings_eq_lem_3852]
  have hinj : Function.Injective g := by
    intro z z' e
    have := hg z
    rw [e, hg z'] at this
    exact Prod.ext (by simpa using (congrArg Prod.fst this).symm)
      (by simpa using (congrArg Prod.snd this).symm)
  have h_lt_hyp_1960 : σ.symm H ≠ 0 := fun e => hH (by simpa using congrArg σ e)
  refine ⟨σ.symm H, δ, C, h_lt_hyp_1960, hδ, fun N hN T hT => ?_⟩
  rw [← Finset.card_image_of_injective T hinj]
  refine hC N hN _ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨s, hs, hs'⟩, h_mem_hyp_3410, h_le_hyp_13008⟩ := hT z hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, ← hs', polynomial_rings_eq_lem_3852]
    exact hs
  · rw [val, hinv, ← witt_subspace_eq_lem_2214]
    exact h_mem_hyp_3410
  · rw [val, witt_subspace_eq_lem_2214, hg z]
    exact h_le_hyp_13008

end PolynomialRingsNs1460

theorem convex_measure_le_lem_14 : IsMatrixLinearExistsPred6 := by
  intro σ f S h0
  exact ⟨PolynomialRingsNs1460.witt_subspace_eq_lem_2214 σ f,
    Function.bijective_iff_has_inverse.mpr
      ⟨CombinatoricsGraphNs350 σ.symm, PolynomialRingsNs1460.polynomial_rings_eq_lem_3852 σ, PolynomialRingsNs1460.polynomial_rings_eq_lem_2860 σ⟩,
    PolynomialRingsNs1460.submodule_eq_lem_8 σ h0, PolynomialRingsNs1460.polynomial_rings_eq_lem_1216 σ f, PolynomialRingsNs1460.polynomial_rings_prop_lem_246 σ h0 f,
    PolynomialRingsNs1460.polynomial_rings_prop_lem_1174 σ h0 f S, PolynomialRingsNs1460.polynomial_rings_prop_lem_1556 σ f S⟩

end Arithmetic2.Deduction.BinaryValues
