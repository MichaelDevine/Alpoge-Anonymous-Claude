import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336
import Proofs.ArtinGalois.CurveReductionValIff282

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.I
open MvPolynomial
open MatrixLinearNs2372.CurveReduction

section
variable {σ L : Type} [Field L] [CharZero L] {m X Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L}
  {ev : mvpolyPolyDef_588 T →+* ℂ}

theorem artin_galois_mem_lem_56 (h : ArtinGaloisNs80 S X Z T ξ ev N) (i) : ξ i ∈ mvpolyPolyDef_588 T := by
  have := mul_mem (mvpoly_poly_mem_lem_24 T (N : ℚ)⁻¹) (h.hs i).artin_galois_le_lem_2152
  rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this

theorem norm_le_lem_1214 (h : ArtinGaloisNs80 S X Z T ξ ev N) (φ : mvpolyPolyDef_588 T →+* ℂ) {ρ : ℝ} (h1 : 1 ≤ ρ)
    (h2 : ∀ i, ‖val φ (T i)‖ ≤ ρ) (i) : ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := by
  have := (h.hs i).2 φ ρ h1 h2
  rw [artin_galois_mem_lem_24 φ (natCast_mem _ N) (artin_galois_mem_lem_56 h i), norm_mul] at this
  exact (le_mul_of_one_le_left (norm_nonneg _) (by simpa using Nat.succ_le_of_lt h.pos)).trans this

theorem finrank_nat_deg_le_lem_6 {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] {a}
    (ha : a ∈ IntermediateField.adjoin K (Set.range ξ)) :
    (minpoly K a).natDegree ≤ Module.finrank K (IntermediateField.adjoin K (Set.range ξ)) := by
  have := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range ξ) fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact (congrArg Polynomial.natDegree (IntermediateField.minpoly_eq
    (⟨a, ha⟩ : IntermediateField.adjoin K (Set.range ξ)))).ge.trans
    (minpoly.natDegree_le _)

theorem convex_measure_le_lem_1108 (h : ArtinGaloisNs80 S X Z T ξ ev N) {a} (ha : a ∈ IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ)) :
    deg_ne_lem T a ≤ X := by
  have := h.basis.isAlgebraic_field
  exact (finrank_nat_deg_le_lem_6 ha).trans h.rank

end

theorem rel (p1 : CurveReduction.PolynomialRingsNs244) (st : CurveReduction.PolynomialRingsStruct424) : MvpolyPolyStruct108 := fun m => ⟨5, fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX IsConvexMeasureExistsPred82 f hf e => by
  have a1 := artin_galois_mem_lem_56 h
  have v : ∀ φ : mvpolyPolyDef_588 T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [artin_galois_mem_lem_24 φ (pow_mem (natCast_mem _ N) _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ a1 f), artin_galois_eq_zero_lem_8 φ (natCast_mem _ N),
      mvpoly_poly_mem_lem_304 φ a1]
    simp
  have linear_recurrence_eq_lem_486 := Nat.mul_le_mul_right Y hX
  have linear_recurrence_eq_lem_500 : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ IsConvexMeasureExistsPred82)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (convex_measure_le_lem_1108 h (mul_mem (pow_mem (natCast_mem _ N) _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans linear_recurrence_eq_lem_500) linear_recurrence_eq_lem_500
    (by rw [v, funext h.mvpoly_poly_eq_lem_994, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (norm_le_lem_1214 h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩

theorem card_prod_mem_lem_46 {ι σ : Type} (s : Finset ι) (k : ι → σ) : MatrixLinearNs1270 (∏ c ∈ s, X (k c)) s.card 1 :=
  fun t ρ _ h => by
    simp only [map_prod, aeval_X, norm_prod, one_mul, ← Finset.prod_const]
    gcongr with c
    exact h _

theorem artin_galois_eq_lem_8610 (r : MvpolyPolyStruct108) : IsPolynomialRingsExistsPred160 := fun g M m => by
  obtain ⟨c, H⟩ := r m
  refine ⟨(2 * g + 2) * c, fun σ _ L _ _ _ S X Z T ξ ev N I t h core_arithmetic_le_lem_5742 IsConvexMeasureExistsPred82 => ?_⟩
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ IsConvexMeasureExistsPred82⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, MatrixLinearNs1270 f D B → MatrixLinearNs1270 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_val_hyp_172 _ (((p.mono d le_rfl).core_arithmetic_prop_lem_12 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := MatrixLinearNs1270.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (card_prod_mem_lem_46 T I.u)) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (card_prod_mem_lem_46 T I.u')) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).core_arithmetic_prop_lem_12 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).core_arithmetic_prop_lem_12 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, h1, h2, h3, h4, q⟩
    refine ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (MatrixLinearNs1270.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := matrix_linear_ne_zero_lem_334 c
      have := matrix_linear_ne_zero_lem_334 c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)

end MatrixLinearNs2372.ComplexAnalyticNs108.I
