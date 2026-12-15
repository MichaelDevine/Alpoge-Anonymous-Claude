import Proofs.ComplexAnalytic.ProjectiveVarietiesDefsConvexMeasureNs106

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.SchemesCurvesNs650
open MvPolynomial
variable {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (g h Y : Matrix (Fin N) (Fin N) A) (F : PolynomialRingsNs1434 s N A)
theorem mvpoly_poly_eq_lem : matrixSumMatrixDef_20 1 F = F := by
  have : (fun q => ∑ j, C ((1 : Matrix (Fin N) (Fin N) A) q.2 j) * X (q.1, j) : ConvexMeasureNs106 s N → PolynomialRingsNs1434 s N A) = X := funext fun i => by
    simp [Matrix.one_apply, apply_ite C]
  rw [matrixSumMatrixDef_20, this, aeval_X_left_apply]
theorem mul : matrixSumMatrixDef_20 h (matrixSumMatrixDef_20 g F) = matrixSumMatrixDef_20 (g * h) F := by
  rw [matrixSumMatrixDef_20, matrixSumMatrixDef_20, matrixSumMatrixDef_20, comp_aeval_apply]
  refine congrArg (aeval · F) (funext fun i => ?_)
  simp only [map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem sum_iff_lem (a : A) : matrixSumMatrixDef_20 g (C a * F) = C a * matrixSumMatrixDef_20 g F := by rw [matrixSumMatrixDef_20, matrixSumMatrixDef_20, map_mul, algHom_C, algebraMap_eq]
theorem sum_iff_lem_82 {α : ConvexMeasureNs106 s N →₀ ℕ} : α ∈ IsMatrixSumEqPred s N d ↔ ∀ l, ∑ i, α (l, i) = d := by
  rw [IsMatrixSumEqPred, Finset.mem_filter, Finset.mem_finsuppAntidiag]
  refine and_iff_right_of_imp fun e => ⟨?_, Finset.subset_univ _⟩
  rw [Fintype.sum_prod_type]
  simp [e]
def wt (l : Fin (s + 1)) (q : ConvexMeasureNs106 s N) : ℕ := if q.1 = l then 1 else 0
theorem weighted_homog_sum_iff_lem (l : Fin (s + 1)) (α : ConvexMeasureNs106 s N →₀ ℕ) : Finsupp.weight (wt l) α = ∑ i, α (l, i) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype α (fun i c => c • wt l i) fun _ => zero_smul _ _, Fintype.sum_prod_type, Finset.sum_comm]
  simp [wt]
variable {F} in
theorem weighted_homog_supp_iff_lem : IsSuppSubsetPred d F ↔ ∀ l, F.IsWeightedHomogeneous (wt l) d :=
  ⟨fun H l α n => (weighted_homog_sum_iff_lem l α).trans (sum_iff_lem_82.1 (H (mem_support_iff.2 n)) l), fun H α n => sum_iff_lem_82.2 fun l => (weighted_homog_sum_iff_lem l α).symm.trans (H l (mem_support_iff.1 n))⟩
variable {F} in
theorem witt_subspace_eq_lem_40 (H : IsSuppSubsetPred d F) : F.IsHomogeneous ((s + 1) * d) := fun α n => by
  have := (Finset.mem_finsuppAntidiag.1 (Finset.mem_filter.1 (H (mem_support_iff.2 n))).1).1
  exact (DFunLike.congr_fun Finsupp.degree_eq_weight_one α).symm.trans ((Finsupp.degree_eq_sum α).trans this)
theorem hom (H : IsSuppSubsetPred d F) : IsSuppSubsetPred d (matrixSumMatrixDef_20 g F) := weighted_homog_supp_iff_lem.2 fun l => by
  rw [matrixSumMatrixDef_20, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun α n => ?_
  rw [← weighted_homog_supp_iff_lem.1 H l (mem_support_iff.1 n), Finsupp.weight_apply]
  exact IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun q _ => IsWeightedHomogeneous.pow
    (IsWeightedHomogeneous.sum _ _ (wt l q) fun j _ => IsWeightedHomogeneous.C_mul (isWeightedHomogeneous_X A (wt l) (q.1, j)) _) _) _
theorem submodule_eq_lem_242 (a : A) (H : F.IsHomogeneous d) : matrixSumMatrixDef_20 (a • g) F = C (a ^ d) * matrixSumMatrixDef_20 g F := by
  have e : ∀ q : ConvexMeasureNs106 s N, ∑ j, C ((a • g) q.2 j) * X (q.1, j) = C a * ∑ j, C (g q.2 j) * (X (q.1, j) : PolynomialRingsNs1434 s N A) := fun i => by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  rw [matrixSumMatrixDef_20, matrixSumMatrixDef_20, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  simp only [e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← H.degree_eq_sum_deg_support q, map_pow]
  ring
theorem coeff_eq_lem_692 (H : F.IsHomogeneous d) : derivSumMatrixDef 1 F = C (d : A) * F := by
  have := H.sum_X_mul_pderiv
  rw [Fintype.sum_prod_type, nsmul_eq_mul] at this
  rw [map_natCast, ← this, derivSumMatrixDef]
  simp [Matrix.one_apply, apply_ite C]
theorem coeff_eq_lem_6 (x : IsMatrixSumEqPred s N d → A) (α : IsMatrixSumEqPred s N d) : (sumDef_518 x).coeff α.1 = x α := by
  rw [sumDef_518, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right fun e => o (Subtype.ext e)]) (by simp), coeff_monomial, ite_eq_left rfl]
theorem supp_coeff_eq_lem_2 (x : IsMatrixSumEqPred s N d → A) : IsSuppSubsetPred d (sumDef_518 x) := fun α n => by_contra fun o => mem_support_iff.1 n (by
  rw [sumDef_518, coeff_sum]
  exact Finset.sum_eq_zero fun β _ => by rw [coeff_monomial, ite_eq_right fun e : β.1 = α => o (e ▸ β.2)])
theorem polynomial_rings_iff_lem_218 (H : IsSuppSubsetPred d F) : sumDef_518 (fun α : IsMatrixSumEqPred s N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun α => by
  by_cases o : α ∈ IsMatrixSumEqPred s N d
  · exact coeff_eq_lem_6 _ ⟨α, o⟩
  · have p : α ∉ (sumDef_518 fun α : IsMatrixSumEqPred s N d => F.coeff α.1).support := Finset.notMem_mono (supp_coeff_eq_lem_2 fun α : IsMatrixSumEqPred s N d => F.coeff α.1) o
    have q : α ∉ F.support := Finset.notMem_mono H o
    rw [notMem_support_iff.1 p, notMem_support_iff.1 q]
theorem log_card_sum_le_lem {δ δ₀ : PolynomialRingsNs1434 s N A → PolynomialRingsNs1434 s N A} (y : ConvexMeasureNs106 s N → PolynomialRingsNs1434 s N A) (a : ∀ p q, δ (p + q) = δ p + δ q)
    (m : ∀ p q, δ (p * q) = δ p * q + p * δ q) (a₀ : ∀ p q, δ₀ (p + q) = δ₀ p + δ₀ q) (m₀ : ∀ p i, δ₀ (p * X i) = δ₀ p * X i) (c : ∀ r, δ (C r) = aeval y (δ₀ (C r))) :
    δ (aeval y F) = aeval y (δ₀ F) + ∑ i, δ (y i) * aeval y (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [c]
  | add p q u v =>
    simp only [map_add, a, a₀, u, v, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i u =>
    have e : ∑ l, δ (y l) * (aeval y p * aeval y (pderiv l (X i : PolynomialRingsNs1434 s N A))) = δ (y i) * aeval y p := by
      rw [Finset.sum_eq_single i (fun l _ o => by rw [pderiv_X_of_ne o.symm, map_zero, mul_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
    simp only [map_mul, map_add, aeval_X, m, m₀, u, pderiv_mul, mul_add, Finset.sum_add_distrib, e, add_mul, Finset.sum_mul, mul_assoc]
    ring
theorem deriv_sum_eq_lem_42 (l : Fin (s + 1)) (j : Fin N) : pderiv (l, j) (matrixSumMatrixDef_20 g F) = ∑ i, C (g i j) * matrixSumMatrixDef_20 g (pderiv (l, i) F) := by
  refine (log_card_sum_le_lem F (δ := pderiv (l, j)) (δ₀ := fun _ => 0) _ (map_add _) (fun _ _ => pderiv_mul) (by simp) (by simp) (by simp)).trans ?_
  rw [map_zero, zero_add, Fintype.sum_prod_type, Finset.sum_eq_single l (fun l' _ o => Finset.sum_eq_zero fun i _ => ?_) (by simp)]
  · refine Finset.sum_congr rfl fun i _ => congrArg (· * matrixSumMatrixDef_20 g (pderiv (l, i) F)) (show pderiv (l, j) (∑ b, C (g i b) * X (l, b) : PolynomialRingsNs1434 s N A) = C (g i j) from ?_)
    rw [map_sum, Finset.sum_eq_single j (fun l _ o => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.snd e), mul_zero]) (by simp), pderiv_C_mul, pderiv_X_self, mul_one]
  · rw [map_sum, Finset.sum_eq_zero fun b _ => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.fst e), mul_zero], zero_mul]
theorem witt_subspace_eq_lem_6 (f : A →+* B) : map f (matrixSumMatrixDef_20 g F) = matrixSumMatrixDef_20 (g.map f) (map f F) := by
  rw [matrixSumMatrixDef_20, matrixSumMatrixDef_20, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  exact congrArg (bind₁ · (map f F)) (funext fun i => by simp)
theorem matrix_deriv_eq_lem_10 (f : A →+* B) : map f (derivSumMatrixDef Y F) = derivSumMatrixDef (Y.map f) (map f F) := by
  simp only [derivSumMatrixDef, map_sum, map_mul, map_C, map_X, pderiv_map, Matrix.map_apply]
theorem mvpoly_poly_matrix_eq_lem_62 (f : A →+* B) (I : Fin N × Fin N → ConvexMeasureNs106 s N →₀ ℕ) : matrixDerivCoeffDef_2 I (map f F) = (matrixDerivCoeffDef_2 I F).map f := Matrix.ext fun q r => by
  simp only [matrixDerivCoeffDef_2, Matrix.map_apply, Matrix.of_apply, ← coeff_map, map_sum, map_mul, map_X, pderiv_map]
theorem coeff_sum_eq_of_mvpoly_poly_lem_6 (f : A →+* B) (φ : MvPolynomial (ConvexMeasureNs106 s N →₀ ℕ) ℤ) : mvpolyPolyMatrixDef_16 (map f F) φ = f (mvpolyPolyMatrixDef_16 F φ) := by
  rw [mvpolyPolyMatrixDef_16, mvpolyPolyMatrixDef_16, map_eval₂Hom, RingHom.ext_int (f.comp _) (Int.castRingHom B)]
  simp only [coeff_map]
theorem co (I : Fin N × Fin N → ConvexMeasureNs106 s N →₀ ℕ) (q : Fin N × Fin N) : (derivSumMatrixDef Y F).coeff (I q) = ∑ r, matrixDerivCoeffDef_2 I F q r * Y r.1 r.2 := by
  simp only [derivSumMatrixDef, matrixDerivCoeffDef_2, Matrix.of_apply, Fintype.sum_prod_type, coeff_sum, coeff_C_mul, mul_comm (Y _ _), Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
theorem core_arithmetic_prop_lem_12 (S : Subring A) (a : ∀ α, F.coeff α ∈ S) (b : ∀ i j, g i j ∈ S) (α : ConvexMeasureNs106 s N →₀ ℕ) : (matrixSumMatrixDef_20 g F).coeff α ∈ S := by
  obtain ⟨F₀, rfl⟩ : F ∈ Set.range (map S.subtype) := mem_range_map_iff_coeffs_subset.2 fun x m => by
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 m
    exact ⟨⟨_, a β⟩, rfl⟩
  have := witt_subspace_eq_lem_6 (Matrix.of fun i j => (⟨g i j, b i j⟩ : S)) F₀ S.subtype
  rw [show matrixSumMatrixDef_20 g (map S.subtype F₀) = _ from this.symm, coeff_map]
  exact Subtype.property _
theorem ac : derivSumMatrixDef Y (matrixSumMatrixDef_20 g F) = ∑ l, ∑ i, ∑ b, C ((g * Y) i b) * (X (l, b) * matrixSumMatrixDef_20 g (pderiv (l, i) F)) := Finset.sum_congr rfl fun l _ => by
  simp only [deriv_sum_eq_lem_42, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i b => ∑ a, C (g i a) * C (Y a b) * (X (l, b) * matrixSumMatrixDef_20 g (pderiv (l, i) F)))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_)
  ring
theorem matrix_deriv_coeff_eq_lem : matrixSumMatrixDef_20 g (derivSumMatrixDef Y F) = ∑ l, ∑ i, ∑ b, C ((Y * g) i b) * (X (l, b) * matrixSumMatrixDef_20 g (pderiv (l, i) F)) := by
  simp only [matrixSumMatrixDef_20, derivSumMatrixDef, map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
variable {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A)
theorem supp_coeff_eq_lem_16 (α : ConvexMeasureNs106 s N →₀ ℕ) : (mvpolyPolySuppDef_76 D F).coeff α = D (F.coeff α) := by
  rw [mvpolyPolySuppDef_76, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right o]) fun o => by rw [notMem_support_iff.1 o, map_zero, map_zero]; rfl,
    coeff_monomial, ite_eq_left rfl]
theorem mvpoly_poly_deriv_exists_lem_52 (p q : PolynomialRingsNs1434 s N A) (α : ConvexMeasureNs106 s N →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α := by simp
theorem deriv_sum_eq_of_coeff_lem {Δ : PolynomialRingsNs1434 s N A → PolynomialRingsNs1434 s N A} (H : ∀ p α, (Δ p).coeff α = D (p.coeff α)) :
    Δ (matrixSumMatrixDef_20 g F) = matrixSumMatrixDef_20 g (Δ F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * matrixSumMatrixDef_20 g (pderiv (l, i) F)) := by
  have a : ∀ p q, Δ (p + q) = Δ p + Δ q := fun p q => MvPolynomial.ext _ _ fun α => by rw [mvpoly_poly_deriv_exists_lem_52, H, H, H, mvpoly_poly_deriv_exists_lem_52, map_add]
  have m : ∀ p q, Δ (p * q) = Δ p * q + p * Δ q := fun p q => MvPolynomial.ext _ _ fun α => by
    simp only [mvpoly_poly_deriv_exists_lem_52, H, coeff_mul, map_sum, D.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have mvpolyPolyDef_182 : ∀ β r, Δ (monomial β r) = monomial β (D r) := fun β r => MvPolynomial.ext _ _ fun α => by
    rw [H, coeff_monomial, coeff_monomial, apply_ite D, map_zero]
  have x : ∀ i, Δ (X i) = 0 := fun i => (mvpolyPolyDef_182 _ 1).trans (by rw [D.map_one_eq_zero, map_zero])
  have c : ∀ r, Δ (C r) = C (D r) := mvpolyPolyDef_182 0
  refine (log_card_sum_le_lem F _ a m a (fun p i => by rw [m, x, mul_zero, add_zero]) fun r => by rw [c, algHom_C, algebraMap_eq]).trans (congrArg _ ((Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_)))
  rw [show Δ (∑ j, C (g i j) * X (l, j)) = _ from map_sum (AddMonoidHom.mk' Δ a) _ _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [AddMonoidHom.mk'_apply, m, x, c, mul_zero, add_zero, mul_assoc]
    rfl
theorem all : IsCoeffEqPred10 := fun _ _ _ _ F =>
  ⟨mvpoly_poly_eq_lem F, fun g h => mul g h F, fun a g => sum_iff_lem g F a, fun _ H => ⟨fun g => hom g F H, fun a g => submodule_eq_lem_242 g F a (witt_subspace_eq_lem_40 H), coeff_eq_lem_692 F (witt_subspace_eq_lem_40 H), polynomial_rings_iff_lem_218 F H⟩, fun _ x => ⟨supp_coeff_eq_lem_2 x, coeff_eq_lem_6 x⟩,
    fun _ _ f => ⟨fun g => witt_subspace_eq_lem_6 g F f, fun Y => matrix_deriv_eq_lem_10 Y F f, mvpoly_poly_matrix_eq_lem_62 F f, coeff_sum_eq_of_mvpoly_poly_lem_6 F f, fun _ H => (support_map_subset f F).trans H⟩, fun Y => co Y F,
    fun g Y => by rw [ac, matrix_deriv_coeff_eq_lem, Units.inv_mul_cancel_right], fun S g => core_arithmetic_prop_lem_12 g F S, fun _ _ _ D => ⟨supp_coeff_eq_lem_16 F D, fun _ H α n => H (mem_support_iff.2 fun e => mem_support_iff.1 n (by rw [supp_coeff_eq_lem_16, e, map_zero])),
      fun g => deriv_sum_eq_of_coeff_lem g F D fun p => supp_coeff_eq_lem_16 p D, fun g => by rw [deriv_sum_eq_of_coeff_lem g.val F D fun p => supp_coeff_eq_lem_16 p D, ac, Units.mul_inv_cancel_left]; rfl⟩⟩
end ProjectiveVarieties.SchemesCurvesNs650
