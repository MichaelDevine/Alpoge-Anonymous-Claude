import Proofs.PolynomialRings.EffectiveFormAbsExists312
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace PolynomialRingsNs414
open MvPolynomial CoreArithmeticNs3662
open scoped Classical

theorem card_sum_le_lem_144 (h_eq_hyp_4996 : IsMatrixLinearEqPred566) {K : Type} [Field K] [Algebra ℂ K] [MatrixLinearNs232 ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, mvpolyPolyDef_1002 ℂ (f i) ≤ c) : mvpolyPolyDef_1002 ℂ (∑ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (h_eq_hyp_4996 ℂ K).const 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact ((h_eq_hyp_4996 ℂ K).add _ _).trans (by linarith [h j])

theorem card_prod_le_lem_10 (h_eq_hyp_4996 : IsMatrixLinearEqPred566) {K : Type} [Field K] [Algebra ℂ K] [MatrixLinearNs232 ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, mvpolyPolyDef_1002 ℂ (f i) ≤ c) : mvpolyPolyDef_1002 ℂ (∏ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (h_eq_hyp_4996 ℂ K).const 1
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    exact ((h_eq_hyp_4996 ℂ K).mul _ _).trans (by linarith [h j])

theorem polynomial_rings_eq_lem_1406 {ι K : Type} (S f : Finset ι → K) (op : K → K → K) (g : ι → K) (h0 : f ∅ = S ∅)
    (hS : ∀ s j, j ∉ s → S (insert j s) = op (S s) (g j)) (hf : ∀ s j, j ∉ s → f (insert j s) = op (f s) (g j)) :
    f = S := by
  funext s
  induction s using Finset.induction_on with
  | empty => exact h0
  | insert j s hj ih => rw [hf _ _ hj, ih, hS _ _ hj]

section
variable (hD : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) (hK : MatrixLinearStruct204)
variable {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732}
include hD hT hK

omit hT in
theorem polynomial_rings_prop_lem_18 (hC : ConvexMeasureNs1422 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (matrix_eq_zero_lem_168 : FewOptimal J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : ArtinGaloisNs2468 Γ C J φ) (S : ∀ π x, Finset (J π) → (C π x).K) (op : ∀ π x, (C π x).K → (C π x).K → (C π x).K)
    (complex_analytic_eq_lem_858 : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) a b, ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) a → ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) b →
      ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) fun π x => op (ρ.par π) (ρ.pt x) (a π x) (b π x))
    (hu : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ), ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) fun π x => S (ρ.par π) (ρ.pt x) ∅)
    (hs : ∀ π x s j, j ∉ s → S π x (insert j s) = op π x (S π x s) (φ π x j))
    {e : Γ.P → ℕ} (core_arithmetic_eq_lem_17194 : ArtinGaloisNs2378 e) (hb : ∀ π x s, mvpolyPolyDef_1002 ℂ (S π x s) ≤ e π) :
    ArtinGaloisNs1644 Γ C fun π x => S π x Finset.univ := by
  refine hK.graph hC core_arithmetic_eq_lem_17194 (fun π x => hb π x _) fun Γ' ρ ψ hψ => ?_
  refine PolynomialRingsNs30.congr (hK.ex (W := fun π => Finset (J (ρ.par π)))
    (R := fun π x f => f ∅ = S (ρ.par π) (ρ.pt x) ∅ ∧ (∀ sj : Finset (J (ρ.par π)) × J (ρ.par π), sj.2 ∉ sj.1 →
      f (insert sj.2 sj.1) = op (ρ.par π) (ρ.pt x) (f sj.1) (φ (ρ.par π) (ρ.pt x) sj.2)) ∧ ψ π x = f Finset.univ)
    (fun π => e (ρ.par π)) (hC.pull ρ) (core_arithmetic_eq_lem_17194.comp ρ.core_arithmetic_prop_of_prime_lem_8) (fun π x f hf => ⟨f, fun s => ?_, hf⟩)
      fun Γ'' ρ' f hf => ?_)
    fun π x => ⟨fun h => ⟨S (ρ.par π) (ρ.pt x), rfl, fun sj hj => hs _ _ _ _ hj, h⟩, fun ⟨f, h0, h1, h2⟩ => ?_⟩
  · rw [polynomial_rings_eq_lem_1406 (S (ρ.par π) (ρ.pt x)) f _ _ hf.1 (fun s j hj => hs _ _ s j hj) fun s j hj => hf.2.1 (s, j) hj]
    exact hb _ _ s
  · have A : PolynomialRingsNs30 Γ'' fun π x => f π x ∅ = S (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) ∅ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (ArtinGaloisNs2468.core_arithmetic_exists_lem_24 hf (Hom.core_arithmetic_eq_lem_114 Γ'') fun _ => ∅) (hu Γ'' (ρ'.trans ρ))
    have B : PolynomialRingsNs30 Γ'' fun π x => ∀ sj : Finset (J (ρ.par (ρ'.par π))) × J (ρ.par (ρ'.par π)), sj.2 ∉ sj.1 →
        f π x (insert sj.2 sj.1) = op (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) (f π x sj.1)
          (φ (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) sj.2) :=
      hD.prop_fld_812 (FewOptimal.sum_prod_mem_of_mvpoly_poly_lem (FewOptimal.matrix_linear_eq_of_submodule_lem_4 (matrix_eq_zero_lem_168.comp (ρ'.trans ρ).core_arithmetic_prop_of_prime_lem_8)) (matrix_eq_zero_lem_168.comp (ρ'.trans ρ).core_arithmetic_prop_of_prime_lem_8)) fun h_step_hyp_53862 h_eq_hyp_936 sj =>
        PolynomialRingsNs30.congr (hD.imp (hD.pure (Γ := h_step_hyp_53862) fun π => (sj π).2 ∉ (sj π).1)
          (hK.eq (hC.pull (h_eq_hyp_936.trans (ρ'.trans ρ))) (ArtinGaloisNs2468.core_arithmetic_exists_lem_24 hf h_eq_hyp_936 fun π => insert (sj π).2 (sj π).1)
            (complex_analytic_eq_lem_858 h_step_hyp_53862 (h_eq_hyp_936.trans (ρ'.trans ρ)) _ _ (ArtinGaloisNs2468.core_arithmetic_exists_lem_24 hf h_eq_hyp_936 fun π => (sj π).1)
              (ArtinGaloisNs2468.core_arithmetic_exists_lem_24 hφ (h_eq_hyp_936.trans (ρ'.trans ρ)) fun π => (sj π).2)))) fun _ _ => Iff.rfl
    have CoreArithmeticNs966 : PolynomialRingsNs30 Γ'' fun π x => ψ (ρ'.par π) (ρ'.pt x) = f π x Finset.univ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (hψ.pull ρ') (ArtinGaloisNs2468.core_arithmetic_exists_lem_24 hf (Hom.core_arithmetic_eq_lem_114 Γ'') fun _ => Finset.univ)
    exact PolynomialRingsNs30.congr (hD.and A (hD.and B CoreArithmeticNs966)) fun _ _ => Iff.rfl
  · rw [h2, polynomial_rings_eq_lem_1406 (S (ρ.par π) (ρ.pt x)) f _ _ h0 (fun s j hj => hs _ _ s j hj) fun s j hj => h1 (s, j) hj]

theorem sum_eq_lem_320 (h_eq_hyp_4996 : IsMatrixLinearEqPred566) (hC : ConvexMeasureNs1422 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (matrix_eq_zero_lem_168 : FewOptimal J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : ArtinGaloisNs2468 Γ C J φ) : ArtinGaloisNs1644 Γ C fun π x => ∑ j, φ π x j := by
  obtain ⟨c, prod_eq_of_matrix_sum_lem, hc⟩ := hφ.1
  obtain ⟨c', h_step_hyp_60830, hc'⟩ := prod_eq_of_matrix_sum_lem.ncard_eq_lem
  exact polynomial_rings_prop_lem_18 hD hK hC matrix_eq_zero_lem_168 hφ (fun π x s => ∑ j ∈ s, φ π x j) (fun _ _ a b => a + b)
    (fun _ ρ _ _ ha hb => hK.add (hC.pull ρ) ha hb)
    (fun _ ρ => ArtinGaloisNs1644.congr (polynomial_rings_eq_lem_4240 hT hK (hC.pull ρ)) fun _ _ => Finset.sum_empty)
    (fun π x s j hj => by rw [Finset.sum_insert hj, add_comm]) (matrix_eq_zero_lem_168.2.mul h_step_hyp_60830) fun π x s =>
      (card_sum_le_lem_144 h_eq_hyp_4996 s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem prod_eq_lem_242 (h_eq_hyp_4996 : IsMatrixLinearEqPred566) (hC : ConvexMeasureNs1422 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (matrix_eq_zero_lem_168 : FewOptimal J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : ArtinGaloisNs2468 Γ C J φ) : ArtinGaloisNs1644 Γ C fun π x => ∏ j, φ π x j := by
  obtain ⟨c, prod_eq_of_matrix_sum_lem, hc⟩ := hφ.1
  obtain ⟨c', h_step_hyp_60830, hc'⟩ := prod_eq_of_matrix_sum_lem.ncard_eq_lem
  exact polynomial_rings_prop_lem_18 hD hK hC matrix_eq_zero_lem_168 hφ (fun π x s => ∏ j ∈ s, φ π x j) (fun _ _ a b => a * b)
    (fun _ ρ _ _ ha hb => hK.mul (hC.pull ρ) ha hb)
    (fun _ ρ => ArtinGaloisNs1644.congr (core_arithmetic_eq_lem_12084 hT hK (hC.pull ρ)) fun _ _ => Finset.prod_empty)
    (fun π x s j hj => by rw [Finset.prod_insert hj, mul_comm]) (matrix_eq_zero_lem_168.2.mul h_step_hyp_60830) fun π x s =>
      (card_prod_le_lem_10 h_eq_hyp_4996 s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem polynomial_rings_eq_lem_562 (h_eq_hyp_4996 : IsMatrixLinearEqPred566) (hC : ConvexMeasureNs1422 Γ C) {φ : ∀ π x, (C π x).K} (hφ : ArtinGaloisNs1644 Γ C φ) {n : Γ.P → ℕ}
    (mkPlacedTensor : ArtinGaloisNs2378 n) : ArtinGaloisNs1644 Γ C fun π x => φ π x ^ n π :=
  ArtinGaloisNs1644.congr (prod_eq_lem_242 hD hT hK h_eq_hyp_4996 hC (FewOptimal.fin mkPlacedTensor) (φ := fun π x _ => φ π x) (ArtinGaloisNs2468.intro fun _ ρ _ => hφ.pull ρ))
    fun _ _ => (Fin.prod_const _ _).symm

theorem polynomial_rings_eq_lem_1760 (h_eq_hyp_4996 : IsMatrixLinearEqPred566) (hC : ConvexMeasureNs1422 Γ C) {φ : ∀ π x, (C π x).K} (hφ : ArtinGaloisNs1644 Γ C φ) {n : Γ.P → ℤ}
    (mkPlacedTensor : ArtinGaloisNs2378 n) : ArtinGaloisNs1644 Γ C fun π x => φ π x ^ n π :=
  ArtinGaloisNs1644.congr (hK.mul hC (polynomial_rings_eq_lem_562 hD hT hK h_eq_hyp_4996 hC hφ (mkPlacedTensor.computable_eq_lem_44.core_arithmetic_le_lem_78 fun π => by omega))
    (hK.inv hC (polynomial_rings_eq_lem_562 hD hT hK h_eq_hyp_4996 hC hφ (mkPlacedTensor.computable_eq_lem_44.core_arithmetic_le_lem_78 fun π => by omega)))) fun _ _ => abs_exists_lem_312 _ _

theorem polynomial_rings_eq_lem_3966 (h_eq_hyp_4996 : IsMatrixLinearEqPred566) (hC : ConvexMeasureNs1422 Γ C) {φ ψ : ∀ π x, (C π x).K} {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    {D : Γ.P → ℕ} (coreArithmeticDef_2268 : ArtinGaloisNs2378 D) (hφ : ArtinGaloisNs1644 Γ C φ) (hψ : ArtinGaloisNs1644 Γ C ψ) (hy : PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) y) :
    ArtinGaloisNs1644 Γ C fun π x => aeval ![φ π x, ψ π x] (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x)) := by
  have matrix_eq_zero_lem_168 : FewOptimal fun π => Fin (D π + 1) × Fin (D π + 1) :=
    (FewOptimal.fin (coreArithmeticDef_2268.add (ArtinGaloisNs2378.const 1))).sum_prod_mem_of_mvpoly_poly_lem (FewOptimal.fin (coreArithmeticDef_2268.add (ArtinGaloisNs2378.const 1)))
  refine ArtinGaloisNs1644.congr (sum_eq_lem_320 hD hT hK h_eq_hyp_4996 hC matrix_eq_zero_lem_168 (φ := fun π x j => algebraMap ℂ _ (y π x ((j.1 : ℕ), (j.2 : ℕ))) *
    φ π x ^ (j.1 : ℕ) * ψ π x ^ (j.2 : ℕ)) (ArtinGaloisNs2468.intro fun Γ' ρ j => ?_)) fun π x => ?_
  · have t1 : ArtinGaloisNs2378 fun π => ((j π).1 : ℕ) := (coreArithmeticDef_2268.comp ρ.core_arithmetic_prop_of_prime_lem_8).core_arithmetic_le_lem_78 fun π => Nat.lt_succ_iff.mp (j π).1.isLt
    have t2 : ArtinGaloisNs2378 fun π => ((j π).2 : ℕ) := (coreArithmeticDef_2268.comp ρ.core_arithmetic_prop_of_prime_lem_8).core_arithmetic_le_lem_78 fun π => Nat.lt_succ_iff.mp (j π).2.isLt
    exact hK.mul (hC.pull ρ) (hK.mul (hC.pull ρ) (hK.const (hC.pull ρ)
      (PolynomialRingsNs1110.core_arithmetic_exists_lem_24 hy ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ)))) (polynomial_rings_eq_lem_562 hD hT hK h_eq_hyp_4996 (hC.pull ρ) (hφ.pull ρ) t1))
        (polynomial_rings_eq_lem_562 hD hT hK h_eq_hyp_4996 (hC.pull ρ) (hψ.pull ρ) t2)
  · simp only [matrix_linear_eq_of_mvpoly_poly_lem_274, map_sum, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [Finset.sum_product, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]

end
end PolynomialRingsNs414
end Arithmetic2.EffectiveForm

