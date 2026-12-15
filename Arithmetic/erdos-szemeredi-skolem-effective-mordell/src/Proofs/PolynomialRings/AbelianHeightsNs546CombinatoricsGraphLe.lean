module
public import Proofs.AbelianHeights.AbelianHeightsNs546AbelianHeightsNe
public import Proofs.PolynomialRings.AbelianHeightsNs546WittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped Nat

private theorem combinatorics_graph_le_lem_1434 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem mvpoly_poly_eq_of_abs_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : ∀ n b, b ≤ G^[n] b
  | 0, _ => le_rfl
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (combinatorics_graph_le_lem_1434 hG b).trans (mvpoly_poly_eq_of_abs_lem hG n (G b))

private theorem mvpoly_poly_deriv_eq_lem_156 {σ K : Type} [DecidableEq σ] [CommRing K] (w : σ → K) (l i : σ) :
    aeval w (pderiv l (X i : MvPolynomial σ ℤ)) = if l = i then 1 else 0 := by
  by_cases h : l = i
  · subst h; simp
  · simp [pderiv_X, Pi.single_apply, h, Ne.symm h]

private theorem deriv_eq_of_mvpoly_poly_lem_214 {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (w : σ → K) (p : MvPolynomial σ ℤ) :
    D (aeval w p) = ∑ l, aeval w (pderiv l p) * D (w l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, mvpoly_poly_deriv_eq_lem_156, add_mul,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.mul_sum, mul_assoc]

private theorem deriv_sum_eq_zero_of_mvpoly_poly_lem_20 {s : ℕ} {E : ArtinGaloisNs758} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {deriv_sum_eq_of_coeff_lem : E.τ → Derivation ℚ E.K E.K} {x : ι → F}
    {v : E.τ → ι → F} (hgen : ArtinGaloisNs1996 s E w a₀ T deriv_sum_eq_of_coeff_lem x v) (t : E.τ) (P : MvPolynomial ι ℤ) (hP : aeval w P = 0) :
    ∑ l, v t l * aeval x (pderiv l P) = 0 := by
  have key := hgen.mvpoly_poly_eq_lem_874 (∑ l, rename Sum.inl (pderiv l P) * X (Sum.inr (t, l))) (by
    simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr]
    rw [← deriv_eq_of_mvpoly_poly_lem_214, hP, map_zero])
  simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr] at key
  rw [← key]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem polynomial_rings_eq_zero_lem_352 {s : ℕ} {E : ArtinGaloisNs758} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {deriv_sum_eq_of_coeff_lem : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : ArtinGaloisNs1996 s E w a₀ T deriv_sum_eq_of_coeff_lem x v) (t : E.τ) : v t a₀ = 0 := by
  have key := hgen.mvpoly_poly_eq_lem_874 (X (Sum.inr (t, a₀))) (by
    rw [aeval_X, Sum.elim_inr, hgen.one, Derivation.map_one_eq_zero])
  rwa [aeval_X, Sum.elim_inr] at key

private theorem polynomial_rings_eq_lem_5952 {s : ℕ} {E : ArtinGaloisNs758} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {deriv_sum_eq_of_coeff_lem : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : ArtinGaloisNs1996 s E w a₀ T deriv_sum_eq_of_coeff_lem x v) (t t' : E.τ) : v t (T t') = if t = t' then 1 else 0 := by
  have hy : w (T t') = E.y t' := congrFun hgen.free t'
  have hd := hgen.dual t t'
  rw [← hy] at hd
  by_cases h : t = t'
  · rw [if_pos h] at hd ⊢
    have key := hgen.mvpoly_poly_eq_lem_874 (X (Sum.inr (t, T t')) - 1) (by
      rw [map_sub, aeval_X, Sum.elim_inr, map_one, hd, sub_self])
    rwa [map_sub, aeval_X, Sum.elim_inr, map_one, sub_eq_zero] at key
  · rw [if_neg h] at hd ⊢
    have key := hgen.mvpoly_poly_eq_lem_874 (X (Sum.inr (t, T t'))) (by rw [aeval_X, Sum.elim_inr, hd])
    rwa [aeval_X, Sum.elim_inr] at key

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_226 {ι K : Type} [Field K] [CharZero K] {s : ℕ} {I : Ideal (MvPolynomial ι ℤ)}
    {f : Fin s → MvPolynomial ι ℤ} (h_mem_hyp_2074 : ∀ F ∈ I, ∃ a : ℕ, s ! ^ a • F ∈ Ideal.span (Set.range f))
    {w : ι → K} (core_arithmetic_eq_zero_lem_46 : ∀ j, aeval w (f j) = 0) : ∀ P ∈ I, aeval w P = 0 := by
  have det_exists_lem_30 : Ideal.span (Set.range f) ≤ RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K) :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.mpr (core_arithmetic_eq_zero_lem_46 j))
  intro P hP
  obtain ⟨a, ha⟩ := h_mem_hyp_2074 P hP
  have h0 := RingHom.mem_ker.mp (det_exists_lem_30 ha)
  rw [map_nsmul, nsmul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero s)))

public theorem polynomial_rings_eq_lem_3882 : IsAbelianHeightsNeZeroPred := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T deriv_sum_eq_of_coeff_lem x v E₀ f₀ hS artin_galois_eq_lem_7136 hgen hx hD hW
  have h_step_hyp_58122 : PolynomialRingsNs10.IsMvpolyPolyExistsPred G := hT.1.1.2.2.2.2.2.2.2.2.1
  have mvpoly_poly_submodule_exists_lem_6 : Specialises w x := by
    have h := polynomial_rings_prop_lem_566 Sum.inl hgen.mvpoly_poly_eq_lem_874
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inl] at h
  have coeff_ne_zero_of_val_lem : ∀ p : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ, aeval x p ≠ 0 → aeval w p ≠ 0 := fun p hp h => hp (mvpoly_poly_submodule_exists_lem_6 p h)
  obtain ⟨f, hf, h_mem_hyp_2074⟩ := hS.generated
  by_cases core_arithmetic_eq_zero_lem_46 : ∃ j, aeval w (f j) ≠ 0
  · left
    obtain ⟨j, hj⟩ := core_arithmetic_eq_zero_lem_46
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := h_step_hyp_58122 E e (𝒞.θ ⊕ 𝒞.η) w (Sum.inl ∘ T) (f j) hgen.free
      (fun l => hgen.lin_indep_exists_lem.2.2 l) (witt_subspace_prop_of_mvpoly_poly_lem_190 artin_galois_eq_lem_7136 (hf j).2) hj
    have hle : G e ≤ G^[9] e := by
      rw [Function.iterate_succ_apply]
      exact mvpoly_poly_eq_of_abs_lem hG 8 (G e)
    exact ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 hle h_step_hyp_60686, h_step_hyp_24646 F x mvpoly_poly_submodule_exists_lem_6 (hx.1 _ (hf j).1)⟩
  · have hI := polynomial_rings_eq_zero_of_mvpoly_poly_lem_226 h_mem_hyp_2074 (w := w) (fun j => not_not.mp fun h => core_arithmetic_eq_zero_lem_46 ⟨j, h⟩)
    refine Or.inr ⟨⟨hI, ?_⟩, coeff_ne_zero_of_val_lem _ hD, coeff_ne_zero_of_val_lem _ hW, fun t => ⟨fun P hP => deriv_sum_eq_zero_of_mvpoly_poly_lem_20 hgen t P (hI P hP),
      polynomial_rings_eq_zero_lem_352 hgen t, fun t' => polynomial_rings_eq_lem_5952 hgen t t'⟩⟩
    obtain ⟨α, hα⟩ := hx.2
    exact ⟨α, (coeff_ne_zero_of_val_lem _ hα.ne_zero).isUnit⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
