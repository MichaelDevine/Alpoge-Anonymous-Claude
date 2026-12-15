import Proofs.ArtinGalois.CoreArithmeticNs3696MvpolyPolyIff
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearEqPart5
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace MixedShimura.CoreArithmeticNs3696
open MvPolynomial Filter OptimalSubvarieties
open Matrix hiding vec
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088 ex)
open MatrixLinearNs2372.F (AlgebraicNumbers)

section
variable {κ κ' ι ι' : Type} {K : Subfield ℂ} {x : κ → ℂ} {x' : κ' → ℂ} {y : ι → ℂ}
theorem tensor_liouville_le_lem_186 (n' : x' ≠ 0) : polynomialRingsDef_528 K x ≤ polynomialRingsDef_528 K (mkPlacedTensor x x') := by
  obtain ⟨o, h⟩ := Function.ne_iff.1 n'
  refine sup_le le_sup_left (Subfield.closure_le.2 ?_)
  rintro _ ⟨c₀, c, rfl⟩
  have := matrix_linear_mem_lem_1694 K (mkPlacedTensor x x') (c₀, o) (c, o)
  rwa [artin_galois_eq_lem_1594, div_self h, mul_one] at this
theorem tensor_liouville_mem_lem_8 (n : x ≠ 0) (n' : x' ≠ 0) (h : ∀ c₀ c, y c / y c₀ ∈ polynomialRingsDef_528 K x) (c₀ c) :
    mkPlacedTensor y x' c / mkPlacedTensor y x' c₀ ∈ polynomialRingsDef_528 K (mkPlacedTensor x x') := by
  obtain ⟨o, ho⟩ := Function.ne_iff.1 n
  have := matrix_linear_mem_lem_1694 K (mkPlacedTensor x x') (o, c₀.2) (o, c.2)
  rw [artin_galois_eq_lem_1594, div_self ho, one_mul] at this
  rw [artin_galois_eq_lem_1594]
  exact mul_mem (tensor_liouville_le_lem_186 n' (h _ _)) this
theorem tensor_liouville_eq_lem_878 (R : IsFinrankSubmoduleAbsLePred) [Fintype κ] [Fintype ι] [IsAlgClosed K] {n : ℕ} {t : Fin n → ℂ} (linear_recurrence_eq_lem_486 : AlgebraicIndependent ℚ t)
    (linear_recurrence_eq_lem_844 : ∀ j, t j ∈ K) (linear_recurrence_eq_lem_372 : ∀ s ∈ K, IsAlgebraic (Subfield.closure (Set.range t)) s) (x0 : x ≠ 0) (sumDef_200 : y ≠ 0)
    (h1 : ∀ j, t j ∈ polynomialRingsDef_528 AlgebraicNumbers x) (h2 : ∀ E c₀ c, y c / y c₀ ∈ polynomialRingsDef_528 E x)
    (h3 : ∀ E, (∀ j, t j ∈ E) → ∀ c₀ c, x c / x c₀ ∈ polynomialRingsDef_528 E y) : artinGaloisDef_56 AlgebraicNumbers x = artinGaloisDef_56 K y + n := by
  have t0 : (fun o : Option (Fin n) => o.elim 1 t) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have prodDef_40 : ∀ E : Subfield ℂ, (∀ j, t j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 t / o'.elim 1 t : ℂ) ∈ E :=
    fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
  generalize hK₀ : polynomialRingsDef_528 AlgebraicNumbers (fun o : Option (Fin n) => o.elim 1 t) = K₀
  have h_ne_zero_hyp_520 : ∀ j, t j ∈ K₀ := fun j => by
    have := matrix_linear_mem_lem_1694 AlgebraicNumbers (fun o : Option (Fin n) => o.elim 1 t) none (some j)
    rw [hK₀] at this; simpa using this
  have matrix_linear_mem_lem_1976 : K₀ ≤ K := by
    rw [← hK₀]
    exact sup_le (artin_galois_le_lem_1376 K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact prodDef_40 K linear_recurrence_eq_lem_844 _ _))
  have r1 := (R _ _ AlgebraicNumbers _ _ t0 x0).2.1
  have r2 := (R _ _ AlgebraicNumbers _ _ x0 t0).2.2.1.1 fun o o' => artin_galois_prop_lem_440 (prodDef_40 _ h1 _ _)
  have matrix_linear_le_lem_238 := artin_galois_le_lem_2340 R x0 sumDef_200 fun i i' => artin_galois_prop_lem_440 (h2 K₀ i i')
  have matrix_linear_le_lem_1950 := artin_galois_le_lem_2340 R sumDef_200 x0 fun i i' => artin_galois_prop_lem_440 (h3 K₀ h_ne_zero_hyp_520 i i')
  have val_fld_864 := ((R _ _ K₀ _ _ sumDef_200 sumDef_200).2.2.2 K matrix_linear_mem_lem_1976).2 fun s hs =>
    artin_galois_le_lem_2018 (Subfield.closure_le.2 (Set.range_subset_iff.2 h_ne_zero_hyp_520)) (linear_recurrence_eq_lem_372 s hs)
  rw [matrix_linear_eq_lem_354 R linear_recurrence_eq_lem_486, hK₀] at r1
  omega
theorem tensor_liouville_eq_of_mvpoly_poly_lem {α : ι → ι' →₀ ℕ} {N k : ℕ} (hN : ∀ i, (α i).degree = N) (π : ι' → κ) {t : ι' → ℂ} (ht : ∀ i, t i ∈ K)
    {𝒰 : Ultrafilter ℕ} {u : ℕ → κ → ℂ} {v : ℕ → κ' → ℂ} {c c'} (h : ArtinGaloisNs3122 K 𝒰 (fun m => Sum.elim (fun i => u m i / u m c)
      fun i => v m i / v m c') (Sum.elim (fun i => x i / x c) fun i => x' i / x' c'))
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), u m c ≠ 0 ∧ v m c' ≠ 0) (h0 : x c ≠ 0) (h_deriv_hyp_28 : x' c' ≠ 0) {P : MvPolynomial (ι × κ') ℂ}
    (hP : P.IsHomogeneous k) (o : Over K P) : eval (mkPlacedTensor (prod_eq_lem_2 α fun i => x (π i) * t i) x') P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (mkPlacedTensor (prod_eq_lem_2 α fun i => u m (π i) * t i) (v m)) P = 0 := by
  have e : ∀ (x : κ → ℂ) (y : κ' → ℂ), x c ≠ 0 → y c' ≠ 0 → (eval (mkPlacedTensor (prod_eq_lem_2 α fun i => x (π i) * t i) y) P = 0 ↔
      eval (mkPlacedTensor (prod_eq_lem_2 α fun i => x (π i) / x c * t i) fun i => y i / y c') P = 0) := fun x y a b =>
    convex_measure_eq_zero_lem_1000 (θ := id) (K := Set.univ) ⟨k, P, hP, fun _ => trivial, rfl⟩ (artin_galois_eq_lem_9848 (matrix_linear_prop_of_deg_lem hN ⟨x c, a, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ a]⟩) (core_arithmetic_eq_lem_20128 b))
  have := h.polynomial_rings_eq_lem_4 (fun i : ι × κ' => bind₁ (fun j => X (.inl (π j)) * C (t j)) (monomial (α i.1) 1) * X (.inr i.2))
    (fun i => (artin_galois_prop_of_mvpoly_poly_lem_398 (schemes_curves_iff_lem.2 ⟨monomial (α i.1) 1, by simp⟩) _ fun j => (mvpoly_poly_mem_lem_214 K _).mul (mvpoly_poly_eq_lem_490 (ht j))).mul
      (mvpoly_poly_mem_lem_214 K _)) P o
  simp only [map_mul, matrix_linear_eq_lem_13820, eval_X, eval_C, ← deg_eq_lem_28 α, Sum.elim_inl, Sum.elim_inr] at this
  exact (e x x' h0 h_deriv_hyp_28).trans (this.trans (eventually_congr (ev.mono fun m y => (e _ _ y.1 y.2).symm)))
end

theorem tensor_liouville_mem_lem_42 (a : CoreArithmeticStruct268) {g r M n k : ℕ} {c 𝒯} (hg : CoreArithmeticNs3170 g M c 𝒯) {𝔲 : OptimalSubvarieties.Sub r} {h_step_hyp_2372 : OptimalSubvarieties.Sub (r + n)} (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲)
    (D' : OptimalSubvarieties.TensorLiouvilleNs16 g (r + n) M h_step_hyp_2372) (hu : ∀ S', S' ∈ h_step_hyp_2372 ↔ ∃ S ∈ 𝔲, S' = (convex_measure_eq_zero_lem_18 r n)ᵀ * S * convex_measure_eq_zero_lem_18 r n) {κ w : Fin n → ℂ}
    (hw : ∀ j, ex (w j / 2) = κ j + k) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (hX : IsCoreArithmeticEqPred10 T w ∈ absDef_574 g (r + n)) :
    (∀ j, κ j ∈ polynomialRingsDef_528 AlgebraicNumbers (D'.θ (IsCoreArithmeticEqPred10 T w))) ∧ ∀ E, (∀ i i', D.θ T i' / D.θ T i ∈ polynomialRingsDef_528 E (D'.θ (IsCoreArithmeticEqPred10 T w))) ∧
      ((∀ j, κ j ∈ E) → ∀ i i', D'.θ (IsCoreArithmeticEqPred10 T w) i' / D'.θ (IsCoreArithmeticEqPred10 T w) i ∈ polynomialRingsDef_528 E (D.θ T)) := by
  choose ρ hρ using abs_eq_lem_238 (r := r) (n := n)
  choose ι h_step_hyp_53702 ι2 using core_arithmetic_eq_of_zmod_lem_216 (r := r) n
  obtain ⟨c₀, h₀⟩ := ((a.b.val_fld_5832 g r M c 𝒯 hg).off T hT).2 none
  refine ⟨fun j => ?_, fun E => ⟨fun i i' => ?_, fun hE i i' => ?_⟩⟩
  · let o : complexAnalyticDef_96 (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
    have v1 : ∀ i, suppCoeffDef o (Fin.castAdd n i) = suppCoeffDef none i := fun i => by simp [o, suppCoeffDef, abelian_heights_ne_lem_18]
    have := matrix_linear_mem_lem_1982 D' AlgebraicNumbers hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
      ⟨by simp, fun S' hS' => by
        obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), matrix_linear_eq_of_matrix_lem_1000 (matrix_linear_eq_lem_12964 n), matrix_linear_eq_of_matrix_lem_1000 (matrix_linear_eq_lem_12964 n)]
        simp only [v1]; rfl⟩
    simp only [mvpolyPolySumDef_62, Finsupp.prod_single_index, pow_zero, pow_one] at this
    rw [prod_eq_lem_494 a.l a.b.hB1 hT _ v1, prod_eq_lem_494 a.l a.b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
      Finset.prod_eq_single j (fun j' _ h => by simp [o, suppCoeffDef, h, ex]) (by simp)] at this
    have e1 : suppCoeffDef o (Fin.natAdd r j) = 1 := by simp [o, suppCoeffDef]
    simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
    simp only [suppCoeffDef, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
      Finset.prod_const_one, div_one] at this
    simpa using sub_mem this (natCast_mem _ k)
  · have := matrix_linear_mem_lem_1982 D' E hX (matrix_linear_prop_lem_688 (fun x => (ι x.1, x.2)) (fun S' hS' => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact ⟨S, hS, fun x => by rw [matrix_linear_eq_of_matrix_lem_1000 (matrix_linear_eq_lem_12964 n)]; simp only [h_step_hyp_53702]⟩) (D.hom i' i))
    have e : ∀ x : tensorLiouvilleDef_74 g r M, co M (IsCoreArithmeticEqPred10 T w) (ι x.1, x.2) = co M T x := fun x => by
      rw [prod_eq_lem_494 a.l a.b.hB1 hT _ (h_step_hyp_53702 x.1)]; simp [ι2, ex]
    simp only [matrix_linear_eq_lem_9498, e] at this
    exact this
  · have := matrix_linear_mem_lem_1982 D E hT (matrix_linear_prop_lem_688 (fun x => (ρ x.1, x.2)) (fun S hS =>
      ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [matrix_linear_eq_of_matrix_lem_1000 (matrix_linear_eq_lem_12964 n)]; simp only [hρ]⟩) (D'.hom i' i))
    have e : co M (IsCoreArithmeticEqPred10 T w) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => prod_eq_lem_494 a.l a.b.hB1 hT _ (hρ x.1) x.2
    have schemesCurvesDef_850 : ∀ β, mvpolyPolySumDef_62 (fun x : tensorLiouvilleDef_74 g (r + n) M => ∏ j, ex ((suppCoeffDef x.1 (Fin.natAdd r j) : ℂ) *
        (w j * suppCoeffDef x.1 (Fin.natAdd r j)) / 2)) β ∈ polynomialRingsDef_528 E (D.θ T) := fun β =>
      prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ polynomialRingsDef_528 E _) (prod_mem fun j _ => by
        rcases abs_eq_zero_lem_122 x.1 (Fin.natAdd r j) with h | h
        · simp [h, ex]
        · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k))) _
    simp only [matrix_linear_eq_lem_9498] at this
    change mvpolyPolySumDef_62 _ _ / mvpolyPolySumDef_62 _ _ ∈ _
    rw [e, prod_eq_lem_376, prod_eq_lem_376, mul_div_mul_comm]
    exact mul_mem this (div_mem (schemesCurvesDef_850 _) (schemesCurvesDef_850 _))

theorem tensor_liouville_eq_lem_842 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) : IsComplexAnalyticEqPred202 := by
  intro l1 _ _ al S g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_5882 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.emb g) (al g)))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, mu, em, al⟩ abelian_heights_eq_lem_2914 f ⟨r, 𝔲, D, B⟩ n κ K linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372
  have poly_prop_of_coeff_lem_4 := ((S.C B.D).base M M0 abelian_heights_eq_lem_2914).1
  let φ : MatrixLinearNs1734 r ℚ →ₗ[ℚ] MatrixLinearNs1734 (r + n) ℚ :=
    { toFun := fun S => (convex_measure_eq_zero_lem_18 r n)ᵀ * S * convex_measure_eq_zero_lem_18 r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (convex_measure_eq_zero_lem_18 r n)ᵀ * S * convex_measure_eq_zero_lem_18 r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  have fr := (Submodule.equivMapOfInjective φ (fun S S' e => (matrix_eq_lem_634 (matrix_linear_eq_lem_12964 n) S).symm.trans
    ((congrArg (convex_measure_eq_zero_lem_18 r n * · * (convex_measure_eq_zero_lem_18 r n)ᵀ) e).trans (matrix_eq_lem_634 (matrix_linear_eq_lem_12964 n) S'))) 𝔲).finrank_eq
  generalize 𝔲.map φ = h_step_hyp_2372 at hu fr
  obtain ⟨D'⟩ := mu (r + n) h_step_hyp_2372 fun S' h => by
    obtain ⟨S, h', rfl⟩ := (hu S').1 h
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, (D.symm S h').eq, Matrix.mul_assoc]
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => linear_recurrence_eq_lem_486.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * Complex.I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu linear_recurrence_eq_lem_486 K w linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 hw
  choose π τ h_step_hyp_50132 h_step_hyp_3768 using e1
  refine ⟨⟨r + n, h_step_hyp_2372, D', B⟩, fun k p => (IsCoreArithmeticEqPred10 p.1 (w k), p.2), fun p hp => ?_, fun 𝒰 p hp => ?_⟩
  · have sd : ∀ r 𝔲 (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲), ∀ p ∈ B.X r, (f ⟨r, 𝔲, D, B⟩).coreArithmeticDef_62.sd p + Module.finrank ℚ 𝔲 + MatrixLinearNs2372.sd (tau_2 p.1) =
        finrankDef_12 (tensorLiouvilleDef_70 𝔲 p.1) p.1 + B.E.sd (B.IsMatrixLinearLePred p) := fun r 𝔲 D p hp =>
      let L := (l1 g r B).1 𝔲 D.symm p hp
      (congrArg (· + _) (al r 𝔲 D abelian_heights_eq_lem_2914 B _ _ _ poly_prop_of_coeff_lem_4 _ p (((l1 g r B).2 _ p).1 L.1).1 le_sup_right).2).trans L.2.2.2
    have ar : ∀ {s s' u t m m' e : ℕ}, s + u + t = m + e → s' + u + t = m' + e →
        (m' ≤ m + n → s' ≤ s + n) ∧ (m + n ≤ m' → s + n ≤ s') := by omega
    have s2 := fun k => ar (sd r 𝔲 D p hp) (by
      have t : tau_2 (IsCoreArithmeticEqPred10 p.1 (w k)) = tau_2 p.1 :=
        (matrix_linear_mem_lem_2696 a.l (matrix_linear_mem_lem_686 a.l _ hp.1).1 (isSymm_diagonal _)).2.1.trans (matrix_linear_mem_lem_686 a.l _ hp.1).2.1
      have := sd _ _ D' (IsCoreArithmeticEqPred10 p.1 (w k), p.2) ⟨(h_step_hyp_3768 k _ hp.1).1, hp.2⟩
      rwa [← fr, CoreArithmeticNs3622.IsMatrixLinearLePred, t] at this)
    obtain ⟨matrix_linear_eq_lem_9940, k, matrix_linear_eq_lem_662⟩ := e2 _ hp.1
    refine ⟨fun k => ⟨⟨(h_step_hyp_3768 k _ hp.1).1, hp.2⟩, ?_, (s2 k).1 (matrix_linear_eq_lem_9940 k).2⟩, k, ((s2 k).1 (matrix_linear_eq_lem_9940 k).2).antisymm ((s2 k).2 matrix_linear_eq_lem_662)⟩
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := tensor_liouville_mem_lem_42 a hg D D' hu (hw k) hp.1 (h_step_hyp_3768 k _ hp.1).1
    have n1 := D.matrix_linear_ne_zero_of_matrix_lem_2 hp.1
    have polynomial_rings_not_lem_24 := D'.matrix_linear_ne_zero_of_matrix_lem_2 (h_step_hyp_3768 k _ hp.1).1
    have convexMeasureDef_106 := poly_prop_of_coeff_lem_4.model.ne _ hp.2
    exact tensor_liouville_eq_lem_878 a.k.hRK linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 (core_arithmetic_ne_zero_lem_66 polynomial_rings_not_lem_24 convexMeasureDef_106) (core_arithmetic_ne_zero_lem_66 n1 convexMeasureDef_106) (fun j => tensor_liouville_le_lem_186 convexMeasureDef_106 (u1 j))
      (fun E => tensor_liouville_mem_lem_8 polynomial_rings_not_lem_24 convexMeasureDef_106 (core_arithmetic_eq_lem_20322 E).1) fun E h => tensor_liouville_mem_lem_8 n1 convexMeasureDef_106 ((core_arithmetic_eq_lem_20322 E).2 h)
  · have hc : Countable (Subfield.closure (Set.range κ)) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
    obtain ⟨⟨h_step_hyp_59978, hm⟩, hd⟩ := a.b.val_fld_2890 g r M c 𝒯 hg
    have hd' := tensor_liouville_prop_of_cont_abs_lem a.G.f.val_fld_1230 (fun i => ((x.matrix_linear_eq_lem_3836 B.D).2.1 _ (poly_prop_of_coeff_lem_4.artin_galois_prop_lem_1672 i).1).1) poly_prop_of_coeff_lem_4.model.ne fun z h =>
      closure_mono (fun _ m => by exact ⟨m.1.1, fun i j => matrix_linear_eq_lem_9136 a x y _ _ M _ M0 abelian_heights_eq_lem_2914 m.2 j i⟩)
        ((x.abs_subset_lem B.D).2.2 ⊤ z ⟨h, fun _ _ _ _ => trivial, PureShimura.L.matrix_linear_mem_lem_2534⟩)
    obtain ⟨c₀, T, hT, ev⟩ := prod_eventually_lem hm 𝒰 fun m => (hp m).1
    obtain ⟨h_step_hyp_55408, T', hT', matrix_linear_ne_zero_of_mvpoly_poly_lem_16⟩ := prod_eventually_lem poly_prop_of_coeff_lem_4.model 𝒰 fun m => (hp m).2
    obtain ⟨ξ, hξ⟩ := (a.k.val_fld_2644 _ K 𝒰 (fun m => Sum.elim (MatrixLinearNs2372.F.linear_recurrence_le_lem (co M) c₀ (p m).1) (MatrixLinearNs2372.F.linear_recurrence_le_lem ((S.C B.D).θ M) h_step_hyp_55408 (p m).2))
      ((Algebraic.countable (Subfield.closure (Set.range κ)) ℂ).mono linear_recurrence_eq_lem_372).to_subtype).1
    obtain ⟨q, a1, a2, a3⟩ := tensor_liouville_exists_of_prod_lem hm hd (artin_galois_le_lem_1376 K) (fun m => (hp m).1) hT ev (hξ.comp Sum.inl)
    obtain ⟨q', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := tensor_liouville_exists_of_prod_lem poly_prop_of_coeff_lem_4.model hd' (artin_galois_le_lem_1376 K) (fun m => (hp m).2) hT' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (hξ.comp Sum.inr)
    rw [← Sum.elim_comp_inl_inr ξ, show ξ ∘ _ = _ from a3.symm, show ξ ∘ _ = _ from polynomial_rings_eq_lem_3516.symm] at hξ
    have polynomial_rings_eq_of_mvpoly_poly_lem_288 := (ev.and matrix_linear_ne_zero_of_mvpoly_poly_lem_16).mono fun m h => And.intro h.1.1 h.2.1
    obtain ⟨N, hN⟩ := deg_abs_exists_lem D
    obtain ⟨N', hN'⟩ := deg_abs_exists_lem D'
    refine ⟨(q, q'), ⟨⟨a1, mvpoly_poly_eq_lem_1986⟩, ?_⟩, fun k => ⟨⟨(h_step_hyp_3768 k _ a1).1, mvpoly_poly_eq_lem_1986⟩, ?_⟩⟩ <;> rintro _ ⟨j, P, h1, h2, rfl⟩
    · have := tensor_liouville_eq_of_mvpoly_poly_lem hN id (t := fun _ => 1) (fun _ => K.one_mem) hξ polynomial_rings_eq_of_mvpoly_poly_lem_288 a2 polynomial_rings_eq_lem_4406 h1 h2
      simp only [id, mul_one] at this
      exact this
    · have := tensor_liouville_eq_of_mvpoly_poly_lem hN' (π k) (h_step_hyp_50132 k) hξ polynomial_rings_eq_of_mvpoly_poly_lem_288 a2 polynomial_rings_eq_lem_4406 h1 fun m => artin_galois_le_lem_1376 K (h2 m)
      simp only [← (h_step_hyp_3768 k _ a1).2, fun m => funext fun i => ((h_step_hyp_3768 k _ (hp m).1).2 i).symm] at this
      exact this
end MixedShimura.CoreArithmeticNs3696
