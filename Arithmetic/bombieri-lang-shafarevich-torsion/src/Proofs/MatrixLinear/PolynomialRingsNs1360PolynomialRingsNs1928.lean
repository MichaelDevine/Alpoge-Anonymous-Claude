import Proofs.CoreArithmetic.GCoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs1450MatrixLinearLe
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.MatrixLinear.LMatrixLinear406
import Proofs.MatrixLinear.MatrixLinearNs1796MvpolyPolyTot

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44.PolynomialRingsNs1360
open Matrix PureShimura.L
open scoped ComplexOrder
open PureShimura.MatrixLinearNs806.MatrixLinearNs1450 hiding CutOutInWeight
open MatrixLinearNs790 (matrixMatrixDef_106)
open MatrixLinearNs826.MatrixLinearNs1796 (matrix_linear_dvd_lem_14)

section
variable {n X : ℕ} {U : MatrixLinearNs1520 n} {μ : ℂ}
def PolynomialRingsNs1928 (B : CoreArithmeticNs1920 n ℂ) (μ : ℂ) : Prop := ∃ v ≠ 0, B *ᵥ v = μ • v
theorem poly_iff_lem_26 {B : CoreArithmeticNs1920 n ℂ} : PolynomialRingsNs1928 B μ ↔ B.charpoly.eval μ = 0 := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
theorem poly_norm_abs_iff_lem {B : CoreArithmeticNs1920 n ℤ} : PolynomialRingsNs1928 (B.map (algebraMap ℤ ℂ)) μ ↔ Polynomial.aeval μ B.charpoly = 0 := by
  rw [poly_iff_lem_26, charpoly_map, Polynomial.eval_map_algebraMap]
theorem card_norm_le_of_coeff_lem {B : CoreArithmeticNs1920 n ℤ} (b : ∀ i j, |B i j| ≤ X) (h : PolynomialRingsNs1928 (B.map (algebraMap ℤ ℂ)) μ) : ‖μ‖ ≤ (n * X : ℕ) := by
  obtain ⟨v, v0, e⟩ := h
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
  rw [← norm_smul, ← e]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * ‖v‖) fun j _ =>
    (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) X.cast_nonneg)).trans_eq (by simp [mul_assoc]))
  exact (Complex.norm_intCast _).trans_le (by exact_mod_cast b i j)
theorem submodule_abs_mem_lem_20 {e B : CoreArithmeticNs1920 n ℂ} (i : e * e = e) (c : e * B = B * e) : ∃ τ : Fin n → ℂ, (e * B).trace = ∑ k, τ k ∧ ∀ k, τ k = 0 ∨ PolynomialRingsNs1928 B (τ k) := by
  classical
  let ε := (Fintype.equivFinOfCardEq ((Multiset.card_coe _).trans (IsAlgClosed.card_roots_eq_natDegree.trans
    ((charpoly_natDegree_eq_dim (e * B)).trans (Fintype.card_fin n))))).symm
  refine ⟨fun k => ε k, by rw [trace_eq_sum_roots_charpoly, Multiset.sum_eq_sum_coe]; exact (ε.sum_comp _).symm, fun k => or_iff_not_imp_left.2 fun z => ?_⟩
  obtain ⟨v, v0, h⟩ := poly_iff_lem_26.2 (Polynomial.isRoot_of_mem_roots (Multiset.coe_mem (x := ε k)))
  have : e *ᵥ v = v := smul_right_injective _ z (by simp only [← mulVec_smul, ← h, mulVec_mulVec, ← mul_assoc, i])
  exact ⟨v, v0, by rw [← h, c, ← mulVec_mulVec, this]⟩
theorem matrix_linear_eq_zero_lem_700 {Q B : CoreArithmeticNs1920 n ℝ} (h : Q.PosDef) (s : Bᵀ * Q = -(Q * B)) (e : PolynomialRingsNs1928 (B.map Complex.ofReal) μ) : μ.re = 0 := by
  obtain ⟨v, v0, e⟩ := e
  have k := congrArg (fun A => star v ⬝ᵥ Complex.ofRealHom.mapMatrix A *ᵥ v) s
  simp only [map_mul, map_neg, neg_mulVec, ← mulVec_mulVec, RingHom.mapMatrix_apply] at k
  rw [dotProduct_mulVec, show Bᵀ.map Complex.ofRealHom = (B.map Complex.ofReal)ᴴ from Matrix.ext fun _ _ => (Complex.conj_ofReal _).symm,
    ← star_mulVec, show B.map Complex.ofRealHom *ᵥ v = _ from e, e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_neg, dotProduct_smul,
    ← neg_smul] at k
  have := congrArg Complex.re (smul_left_injective ℂ ((artin_galois_lt_lem_414 h).dotProduct_mulVec_pos v0).ne' k)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith
open Polynomial IntermediateField in
theorem rel {ι : Type} [Fintype ι] {N Y : ℕ} (q : Fin n → ℤ[X]) (m : ∀ j, (q j).Monic ∧ (q j).natDegree ≤ N)
    (r : ∀ j (μ : ℂ), aeval μ (q j) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ Y) (τ : Fin n × ι → ℂ) (z : ∀ p, aeval (τ p) (q p.1) = 0) : ∃ G : CoreArithmeticNs1920 n ℤ,
      (∀ i j, |G i j| ≤ (N ^ (n * Fintype.card ι) * (Fintype.card ι * Y) ^ 2 : ℕ)) ∧ ∀ s : IsPolynomialRingsEqPred490 n ℚ, ∑ j, s j • ∑ k, τ (j, k) = 0 ↔ s ᵥ* matrixMatrixDef_106 G = 0 := by
  classical
  have it : ∀ p, IsIntegral ℤ (τ p) := fun p => ⟨_, (m _).1, z p⟩
  have := finiteDimensional_adjoin (K := ℚ) (S := Set.range τ) (Set.forall_mem_range.2 fun p => (it p).tower_top)
  let t := fun p => (⟨τ p, subset_adjoin ℚ _ ⟨p, rfl⟩⟩ : adjoin ℚ (Set.range τ))
  have IsMvpolyPolyCoeffNeZeroPred : ∀ (σ : _ →ₐ[ℚ] ℂ) p, aeval (σ (t p)) (q p.1) = 0 := fun σ p => (aeval_algHom_apply (σ.restrictScalars ℤ) _ _).trans (by
    rw [show aeval (t p) (q p.1) = 0 from Subtype.ext ((aeval_algHom_apply ((val _).restrictScalars ℤ) _ _).symm.trans (z p)), map_zero])
  have ia : ∀ j, IsIntegral ℤ (∑ k, t (j, k)) := fun j => .sum _ fun k _ => (isIntegral_algebraMap_iff (B := ℂ)).1 (it _)
  choose G g using fun j l => IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) ((ia j).mul (ia l)))
  have nb : ∀ (σ : _ →ₐ[ℚ] ℂ) j, ‖σ (∑ k, t (j, k))‖ ≤ Fintype.card ι * Y := fun σ j => by
    rw [map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (r _ _ (IsMvpolyPolyCoeffNeZeroPred σ _)).2).trans_eq (nsmul_eq_mul ..))
  have cd : Fintype.card (adjoin ℚ (Set.range τ) →ₐ[ℚ] ℂ) ≤ N ^ (n * Fintype.card ι) :=
    (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun p : Fin n × ι => ((q p.1).aroots ℂ).toFinset) (fun σ p => σ (t p))
      (fun σ _ => Fintype.mem_piFinset.2 fun p => Multiset.mem_toFinset.2 (mem_aroots.2 ⟨(m _).1.ne_zero, IsMvpolyPolyCoeffNeZeroPred σ p⟩))
      fun σ _ σ' _ e => adjoin_algHom_ext ℚ (by rintro _ ⟨p, rfl⟩; exact congrFun e p)).trans ((Fintype.card_piFinset _).trans_le
        ((Finset.prod_le_pow_card _ _ N fun p _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (natDegree_map_le.trans (m _).2))).trans_eq (by simp)))
  have v : ∀ (s : IsPolynomialRingsEqPred490 n ℚ) l, (s ᵥ* matrixMatrixDef_106 (of G)) l = Algebra.trace ℚ _ ((∑ j, s j • ∑ k, t (j, k)) * ∑ k, t (l, k)) := fun s l => by
    rw [Finset.sum_mul, map_sum, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, map_smul, ← g]; rfl
  refine ⟨of G, fun j l => ?_, fun s => ?_⟩
  · have e := trace_eq_sum_embeddings ℂ (K := ℚ) (x := (∑ k, t (j, k)) * ∑ k, t (l, k))
    have := ((congrArg norm e).trans_le (norm_sum_le _ _)).trans ((Finset.sum_le_card_nsmul _ _ _ fun σ _ => by
      rw [map_mul, norm_mul]; exact mul_le_mul (nb σ j) (nb σ l) (norm_nonneg _) (by positivity)).trans (nsmul_le_nsmul_left (by positivity) cd))
    rw [← g, eq_intCast, map_intCast, Complex.norm_intCast, nsmul_eq_mul, ← pow_two] at this
    exact_mod_cast this
  obtain ⟨x, e⟩ : ∃ x, x = ∑ j, s j • ∑ k, t (j, k) := ⟨_, rfl⟩
  rw [show ∑ j, s j • ∑ k, τ (j, k) = val _ x by simp only [e, map_sum, Rat.smul_def, map_mul, map_ratCast]; rfl]
  refine ⟨fun h => funext fun l => by rw [v, ← e, show x = 0 from Subtype.ext h, zero_mul, map_zero]; rfl, fun h => ?_⟩
  have a : ∀ σ : _ →ₐ[ℚ] ℂ, (σ x).re = 0 := fun σ => by simp [e, Rat.smul_def, fun j k => (r _ _ (IsMvpolyPolyCoeffNeZeroPred σ (j, k))).1]
  have b := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x * x))
  rw [congrArg (x * ·) e, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun l _ => by
    rw [mul_smul_comm, map_smul, e, ← v, h]; exact smul_zero _, ← Finset.mul_sum, ← e] at b
  simp only [map_zero, Complex.zero_re, Complex.re_sum, map_mul, Complex.mul_re, a, mul_zero, zero_sub, Finset.sum_neg_distrib, zero_eq_neg] at b
  exact Complex.ext (a _) (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 b _ (Finset.mem_univ _)))
theorem polynomial_rings_eq_lem_7108 (s : IsPolynomialRingsEqPred490 n ℚ) (A : CoreArithmeticNs1920 n ℤ) : s ᵥ* matrixMatrixDef_106 A = ∑ j, s j • submoduleDef_248 (A j) := funext fun _ => by rw [Finset.sum_apply]; rfl
theorem abs_sum_iff_lem (s : IsPolynomialRingsEqPred490 n ℚ) (A : CoreArithmeticNs1920 n ℤ) : matrix_linear_prop_of_prime_lem_26 (s ᵥ* matrixMatrixDef_106 A) = ∑ j, (s j : ℝ) • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (A j)) := funext fun _ => by simp [polynomial_rings_eq_lem_7108, matrix_linear_prop_of_prime_lem_26]
theorem lin_indep_exists_lem (h : MatrixLinearNs806.MatrixLinearNs1724 U X) : ∃ A : CoreArithmeticNs1920 n ℤ, (∀ i j, |A i j| ≤ X) ∧ (∀ i, submoduleDef_248 (A i) ∈ U) ∧ ∀ x, x ∈ U ↔ ∃ s, s ᵥ* matrixMatrixDef_106 A = x := by
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ {x ∈ U | ∃ a, x = submoduleDef_248 a ∧ ∀ i, |a i| ≤ X}
  have := i.finite
  have := Fintype.ofFinite b
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (β := Fin n) (i.fintype_card_le_finrank.trans_eq (by simp))
  choose A a1 a2 a3 using fun j : Fin n => show ∃ a : IsPolynomialRingsEqPred490 n ℤ, (∀ i, |a i| ≤ X) ∧ submoduleDef_248 a ∈ U ∧ ∀ x, ε x = j → submoduleDef_248 a = x by
    by_cases o : ∃ x, ε x = j
    · obtain ⟨x, rfl⟩ := o
      obtain ⟨m, a, r, k⟩ := s x.2
      exact ⟨a, k, r ▸ m, fun y c => ε.injective c ▸ r.symm⟩
    · exact ⟨0, by simp, (show 0 = submoduleDef_248 0 from funext fun _ => Int.cast_zero.symm) ▸ zero_mem U, fun x c => absurd ⟨x, c⟩ o⟩
  refine ⟨of A, a1, a2, fun x => ⟨fun m => ?_, fun ⟨s, r⟩ => r ▸ polynomial_rings_eq_lem_7108 s _ ▸ sum_mem fun j _ => U.smul_mem _ (a2 j)⟩⟩
  simp only [polynomial_rings_eq_lem_7108]
  exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono (fun y k => (Set.mem_range (f := fun j => submoduleDef_248 (A j))).2 ⟨_, a3 _ ⟨y, k⟩ rfl⟩) (e.ge (h m)))
theorem core_arithmetic_prop_lem_12 {c : ℕ} (h : MatrixLinearNs650 n c) : ∀ (T : MatrixLinearNs1520 n) (A G : CoreArithmeticNs1920 n ℤ) (X Y : ℕ), (∀ i j, |A i j| ≤ X) → (∀ i j, |G i j| ≤ Y) → (∀ x ∈ T, ∃ s, s ᵥ* matrixMatrixDef_106 A = x) →
    (∀ s, s ᵥ* matrixMatrixDef_106 A ∈ T ↔ s ᵥ* matrixMatrixDef_106 G = 0) → MatrixLinearNs806.MatrixLinearNs1724 T (n * ((Y + 2) ^ c * X)) := fun T A G X Y a g t e x m => by
  obtain ⟨s, rfl⟩ := t x m
  refine Submodule.mem_comap (f := (matrixMatrixDef_106 A).vecMulLinear).1 (propIndicator (h (T.comap (matrixMatrixDef_106 A).vecMulLinear) Y ⟨.range Gᵀ, Set.forall_mem_range.2 fun j i => g i j,
    fun s => (e s).trans ⟨fun k => Set.forall_mem_range.2 (congrFun k), fun k => funext fun j => k _ ⟨j, rfl⟩⟩⟩) (fun b p q => ?_) m)
  exact Submodule.subset_span ⟨p, b ᵥ* A, funext fun i => ((Int.castRingHom ℚ).map_vecMul A b i).symm, fun i => IsMvpolyPolyCardExistsPred10 q fun j => a j i⟩
end

variable {D : PolynomialRingsNs280} {U M : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_iff_of_submodule_lem_24 (h : D.ArtinGaloisNs1668 M y) : ∃ e : CoreArithmeticNs1920 D.n ℚ, (∀ z, submoduleMatrixMatrixDef_2 e *ᵥ z ∈ matrixLinearDef_666 M ∧ ∀ x ∈ matrixLinearDef_666 M, (z - submoduleMatrixMatrixDef_2 e *ᵥ z) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0) ∧ submoduleMatrixMatrixDef_2 e * submoduleMatrixMatrixDef_2 e = submoduleMatrixMatrixDef_2 e ∧
    (∀ x ∈ matrixLinearDef_666 M, submoduleMatrixMatrixDef_2 e *ᵥ x = x) ∧ (submoduleMatrixMatrixDef_2 e)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ = matrix_linear_mem_lem_2370 D.L ℝ * submoduleMatrixMatrixDef_2 e ∧
      ∀ x, (∀ z ∈ matrixLinearDef_666 M, ad D.L ℝ x *ᵥ z ∈ matrixLinearDef_666 M) → submoduleMatrixMatrixDef_2 e * ad D.L ℝ x = ad D.L ℝ x * submoduleMatrixMatrixDef_2 e := by
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun i => complex_analytic_exists_of_submodule_lem M (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (complex_analytic_eq_zero_lem_56 h _ (submodule_iff_lem_144 a) (complex_analytic_eq_zero_lem_58 k)) j)) (Pi.single i 1)
  have k : ∀ z, submoduleMatrixMatrixDef_2 (of b)ᵀ *ᵥ z ∈ matrixLinearDef_666 M ∧ ∀ x ∈ matrixLinearDef_666 M, (z - submoduleMatrixMatrixDef_2 (of b)ᵀ *ᵥ z) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 := fun z => by
    rw [show submoduleMatrixMatrixDef_2 (of b)ᵀ *ᵥ z = ∑ i, z i • matrix_linear_prop_of_prime_lem_26 (b i) from funext fun j => by simp [submoduleMatrixMatrixDef_2, matrix_linear_prop_of_prime_lem_26, mulVec, dotProduct, mul_comm]]
    refine ⟨sum_mem fun i _ => (matrixLinearDef_666 M).smul_mem _ (submodule_iff_lem_144 (mvpoly_poly_eq_lem_1986 i)), fun x a => ?_⟩
    rw [congrArg (· - _) (pi_eq_sum_univ' z), ← Finset.sum_sub_distrib, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← smul_sub, smul_dotProduct, show Pi.single i 1 - matrix_linear_prop_of_prime_lem_26 (b i) = matrix_linear_prop_of_prime_lem_26 (Pi.single i 1 - b i) from funext fun j => by
      simp [matrix_linear_prop_of_prime_lem_26, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], complex_analytic_eq_zero_lem_58 (polynomial_rings_eq_lem_4406 i) x a, smul_zero]
  refine ⟨_, k, ?_⟩
  generalize submoduleMatrixMatrixDef_2 (of b)ᵀ = w at k
  have f : ∀ x ∈ matrixLinearDef_666 M, w *ᵥ x = x := fun x m => (sub_eq_zero.1 (complex_analytic_eq_zero_lem_56 h _ (sub_mem m (k x).1) (k x).2)).symm
  have s : ∀ u v, u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w *ᵥ v = (w *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w *ᵥ v := fun u v =>
    sub_eq_zero.1 ((sub_dotProduct ..).symm.trans ((k u).2 _ (k v).1))
  refine ⟨ext_iff_mulVec.2 fun z => (mulVec_mulVec ..).symm.trans (f _ (k z).1), f, mvpoly_poly_coeff_eq_lem_76 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, s u, matrix_linear_eq_lem_2948, s v, matrix_linear_eq_lem_2948], fun x c => ext_iff_mulVec.2 fun z => ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (complex_analytic_eq_zero_lem_56 h _ (sub_mem (k _).1 (c _ (k z).1)) fun u m => ?_)
  rw [← sub_sub_sub_cancel_left _ _ (ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_sub, matrix_eq_lem_1636, (k z).2 _ (c u m), neg_zero, sub_zero]
theorem mvpolyPolyIdealDef_2 (h : D.ConvexMeasureNs1540 U y) (l : D.finrankDef_12 U y ≤ D.sd y) : ∀ x ∈ U, ∀ z ∈ D.submoduleDef_14 y, ad D.L ℚ x *ᵥ z ∈ D.submoduleDef_14 y := by
  have m := matrix_linear_eq_lem_13516 h.1
  have le : D.submoduleDef_14 y ≤ U := sInf_le h.2
  have e : matrixLinearDef_666 (D.submoduleDef_14 y) ⊓ D.pp y = matrixLinearDef_666 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 le)) (by
    rw [finrank_eq_lem_152 (abelian_heights_eq_lem_404 h), finrank_eq_lem_152 (abelian_heights_eq_lem_404 m)]; exact Nat.mul_le_mul_left 2 l)
  have : D.submoduleDef_14 y ≤ D.submoduleDef_14 y ⊓ MatrixLinearNs806.matrixLinearDef_916 D U (D.submoduleDef_14 y) := sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, submodule_iff_lem_46.2 fun x u => by
      rw [matrix_linear_eq_lem_128]; exact add_mem (m.2.1 _ (submodule_iff_lem_46.1 p.2 x u) b q.1) (m.2.1 a p.1 _ (submodule_iff_lem_46.1 q.2 x u))⟩,
    matrix_linear_iff_lem_1258.2 fun φ => ⟨matrix_linear_iff_lem_1258.1 m.2.2 φ, submodule_iff_lem_46.2 fun x u => by
      rw [matrix_eq_lem_1910, ← submodule_mem_lem_92]; exact neg_mem (matrix_linear_iff_lem_1258.1 (e.ge ⟨(abelian_heights_eq_lem_404 h).2.2 x u, _, rfl⟩).1 φ)⟩⟩
  exact fun x u z k => submodule_iff_lem_46.1 (this k).2 x u
theorem matrix_linear_eq_lem_6312 (a b : IsPolynomialRingsEqPred490 D.n ℚ) : matrix_linear_prop_of_prime_lem_26 a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 b = (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b : ℚ) := by simp [matrix_linear_prop_of_prime_lem_26, matrix_linear_mem_lem_2370, mulVec, dotProduct]
theorem matrix_linear_le_lem_2474 (a : IsPolynomialRingsEqPred490 D.n ℤ) : (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a))).map Complex.ofReal = (ad D.L ℤ a).map (algebraMap ℤ ℂ) := by
  rw [matrix_eq_lem_2154, matrix_iff_lem_144]; ext; simp [submoduleMatrixMatrixDef_2, matrixMatrixDef_106]

open PureShimuraBounds.K in
set_option synthInstance.maxSize 9999 in
theorem abelian_heights_le_lem_14 {n c κ : ℕ} (b : PureShimuraBounds.ContainsSpecialLinear κ) (l : n ≤ κ) (lc : c ≤ PureShimuraBounds.A 1 κ) : ((2 + 2) ^ c + n * (n * (n * (κ * κ) * 1) *
    (n * (((1 + (n + n)) ^ (n * (n + n)) * ((n + n) * (n * (n * (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) * κ)))) ^ 2 + 2) ^ c *
      (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2))))) + 2) ^ c ≤ PureShimuraBounds.A 9 κ := by
  have k : CoreArithmeticNs1070 (sum_eq_lem_62 0 (matrix_linear_le_lem_2364 b)) κ 0 := ⟨(lt_ack_right 6 κ).le⟩
  have : CoreArithmeticNs1070 (sum_eq_lem_62 0 (matrix_linear_le_lem_2364 b)) n 0 := ⟨l.trans k.le⟩
  have : CoreArithmeticNs1070 (sum_eq_lem_62 0 (matrix_linear_le_lem_2364 b)) c 0 := ⟨lc⟩
  have : CoreArithmeticNs1070 (sum_eq_lem_62 0 (matrix_linear_le_lem_2364 b)) (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2)) 20 := ⟨absDef _ _ 20⟩
  generalize n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) = p at *
  exact (absDef _ _ 99).trans (matrix_linear_le_lem_2292 b)
open Polynomial in
theorem card_le_lem_176 : PureShimuraBounds.G.IsCoreArithmeticLePred84 := fun D κ abs_lt_lem_418 matrix_linear_le_lem_2338 => by
  obtain ⟨c, lc, hc⟩ := matrix_linear_exists_lem_272 abs_lt_lem_418 matrix_linear_le_lem_2338.1
  have ha := core_arithmetic_prop_lem_12 hc
  have hb := hc.core_arithmetic_prop_lem_2
  have hκ := matrix_abs_le_lem_36 matrix_linear_le_lem_2338
  have hk := abs_le_lem_1894 matrix_linear_le_lem_2338
  generalize hκ' : D.n * (D.n * (κ * κ) * 1) = κ' at hk
  let p₁ : ℕ[X] := C D.n * ((C D.n * (C D.n * (C D.n * (C D.n * (X * C κ) * (C D.n * (X * C κ))))) + C 2) ^ c * X)
  let p₂ : ℕ[X] := C D.n * ((C ((1 + (D.n + D.n)) ^ (D.n * (D.n + D.n))) * (C (D.n + D.n) * (C D.n * (C D.n * (p₁ * C κ)))) ^ 2 + C 2) ^ c * p₁)
  refine fun U y x h l sp => mono ?_ ((Nat.le_of_succ_le (poly_abs_le_lem_4 (((X + C 2) ^ c + C D.n * (C κ' * p₂) + C 2) ^ c) x)).trans
    (Nat.pow_le_pow_right (by omega) (by
      simp only [p₂, p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X, ← hκ']; exact abelian_heights_le_lem_14 abs_lt_lem_418 matrix_linear_le_lem_2338.1 lc)))
  have m := matrix_linear_eq_lem_13516 h.1
  have le : D.submoduleDef_14 y ≤ U := sInf_le h.2
  have id := mvpolyPolyIdealDef_2 h l
  have polynomial_rings_eq_of_mvpoly_poly_lem_1356 := matrix_linear_mem_lem_2604 h.1
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := matrix_linear_iff_of_submodule_lem_24 (abelian_heights_eq_lem_404 m)
  have core_arithmetic_eq_lem_18972 := fun x u => matrix_linear_eq_lem_8308 x (matrix_linear_mem_of_submodule_lem_100 (fun x u z k => submodule_iff_lem_144 (id x u z k)) x u)
  obtain ⟨A, a1, a2, a3⟩ := lin_indep_exists_lem sp
  choose G g1 g2 using fun j l => show ∃ g : ℤ, |g| ≤ (D.n * (D.n * (D.n * (D.n * (x * κ) * (D.n * (x * κ))))) : ℕ) ∧
      (g : ℝ) = (submoduleMatrixMatrixDef_2 e * (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (A j))) * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (A l))))).trace by
    obtain ⟨τ, t1, t2⟩ := submodule_abs_mem_lem_20 (e := Complex.ofRealHom.mapMatrix (submoduleMatrixMatrixDef_2 e)) (B := Complex.ofRealHom.mapMatrix (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (A j))) *
      ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (A l))))) (by rw [← map_mul, e2]) (Commute.map (Commute.mul_right (core_arithmetic_eq_lem_18972 _ (submodule_iff_lem_144 (a2 j))) (core_arithmetic_eq_lem_18972 _ (submodule_iff_lem_144 (a2 l)))) _)
    rw [map_mul, show Complex.ofRealHom.mapMatrix _ = _ from matrix_linear_le_lem_2474 (A j), show Complex.ofRealHom.mapMatrix _ = _ from matrix_linear_le_lem_2474 (A l), ← Matrix.map_mul] at t2
    rw [← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace] at t1
    rw [matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, show (submoduleMatrixMatrixDef_2 _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at t1 ⊢
    obtain ⟨g, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).1 (t1.symm ▸ IsIntegral.sum _ fun k _ =>
      (t2 k).elim (· ▸ isIntegral_zero) fun v => ⟨_, charpoly_monic _, poly_norm_abs_iff_lem.1 v⟩ : IsIntegral ℤ (Complex.ofRealHom (Rat.castHom ℝ _))))
    rw [← r, eq_intCast, map_intCast] at t1 ⊢
    have := ((congrArg norm t1).trans_le (norm_sum_le _ _)).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (t2 k).elim
      (fun z => by rw [z, norm_zero]; exact Nat.cast_nonneg _) (card_norm_le_of_coeff_lem fun i i' => IsMvpolyPolyCardExistsPred10 (hκ _ _ (a1 j) i) fun k => hκ _ _ (a1 l) k i'))
    rw [map_intCast, Complex.norm_intCast, Finset.card_fin, nsmul_eq_mul] at this
    exact ⟨g, by exact_mod_cast this, rfl⟩
  have s1 : MatrixLinearNs806.MatrixLinearNs1724 (U ⊓ D.cen (D.submoduleDef_14 y)) (p₁.eval x) := by
    simp only [p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X]
    refine ha _ A (of G) _ _ a1 g1 (fun z k => (a3 z).1 k.1) fun s => ?_
    have u := (a3 _).2 ⟨s, rfl⟩
    have v : ∀ l, (s ᵥ* matrixMatrixDef_106 (of G)) l = (submoduleMatrixMatrixDef_2 e * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (s ᵥ* matrixMatrixDef_106 A)) * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (A l)))).trace := fun l => by
      simp only [abs_sum_iff_lem, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, mul_assoc, ← g2]
      simp [polynomial_rings_eq_lem_7108, submoduleDef_248]
    generalize s ᵥ* matrixMatrixDef_106 A = z at *
    refine ⟨fun k => funext fun l => Rat.cast_eq_zero.1 ((v l).trans ?_), fun k => ⟨u, matrix_linear_iff_lem_854.1 (matrix_linear_iff_lem_1038.2 fun t w => ?_)⟩⟩
    · rw [core_arithmetic_eq_lem_18972 _ (submodule_iff_lem_144 u), show ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 z) * submoduleMatrixMatrixDef_2 e = 0 from ext_iff_mulVec.2 fun t => by
        rw [← mulVec_mulVec, matrix_eq_lem_1910, matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 k.2) _ (e1 t).1, neg_zero, zero_mulVec], zero_mul, trace_zero]
    have o : matrixDef_210 D.L y *ᵥ matrix_linear_prop_of_prime_lem_26 z ∈ matrixLinearDef_666 U := by
      rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem (submodule_iff_lem_144 u) ((matrixLinearDef_666 U).smul_mem _ (matrix_linear_iff_lem_510 h.2.1 _ h.2.2 _ (matrix_linear_iff_lem_510 h.2.1 _ h.2.2 _ (submodule_iff_lem_144 u))))
    have t0 : (submoduleMatrixMatrixDef_2 e * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 z) * ad D.L ℝ (matrixDef_210 D.L y *ᵥ matrix_linear_prop_of_prime_lem_26 z)).trace = 0 := (submodule_iff_lem_198 (W := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ
      LinearMap.mulLeft ℝ (submoduleMatrixMatrixDef_2 e * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 z)) ∘ₗ matrixDef_478 D.L ℝ))).2 (fun t w => by
        obtain ⟨s, rfl⟩ := (a3 t).1 w
        exact abs_sum_iff_lem s A ▸ sum_mem fun l _ => Submodule.smul_mem _ _ ((v l).symm.trans (Rat.cast_eq_zero.2 (congrFun k l)))) o
    have c1 : Commute (submoduleMatrixMatrixDef_2 e) (matrixDef_210 D.L y) := (Commute.one_right _).add_right ((Commute.pow_right (core_arithmetic_eq_lem_18972 y h.2.2) 2).smul_right _)
    have c2 := matrix_linear_eq_lem_8440 polynomial_rings_eq_of_mvpoly_poly_lem_1356.1 (matrixDef_210 D.L y *ᵥ matrix_linear_prop_of_prime_lem_26 z)
    rw [coeff_abs_eq_zero_lem polynomial_rings_eq_of_mvpoly_poly_lem_1356] at c2
    have := matrix_linear_dvd_lem_14 (m := submoduleMatrixMatrixDef_2 e * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 z)) (m' := -(ad D.L ℝ (matrixDef_210 D.L y *ᵥ matrix_linear_prop_of_prime_lem_26 z) * submoduleMatrixMatrixDef_2 e)) (matrix_linear_eq_lem_5762 polynomial_rings_eq_of_mvpoly_poly_lem_1356) (by
      rw [transpose_mul, matrixMatrixDef_250]
      linear_combination (norm := noncomm_ring) -((ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 z))ᵀ * matrix_linear_eq_lem_662 * matrixDef_210 D.L y) - matrix_linear_eq_lem_290 (L := D.L) (matrix_linear_prop_of_prime_lem_26 z) * submoduleMatrixMatrixDef_2 e * matrixDef_210 D.L y +
        matrix_linear_mem_lem_2370 D.L ℝ * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 z) * c1.eq - matrix_linear_mem_lem_2370 D.L ℝ * c2 * submoduleMatrixMatrixDef_2 e) (by
      rw [mul_neg, trace_neg, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, e2, t0, neg_zero])
    rw [matrix_eq_lem_1910, ← matrix_linear_eq_lem_9940 t w, mulVec_mulVec, ← core_arithmetic_eq_lem_18972 _ (submodule_iff_lem_144 u), this, zero_mulVec, neg_zero]
  clear g1 g2 a1 a2 a3
  obtain ⟨A, a1, a2, a3⟩ := lin_indep_exists_lem s1
  have cm : ∀ j, Commute (ad D.L ℝ y) (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (A j)))) := fun j => sub_eq_zero.1 (by
    rw [← matrix_linear_eq_lem_4996, matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 (a2 j).2) y m.2.2, sum_eq_zero_lem_176])
  have cc' : ∀ j, Commute (D.artinGaloisDef_152 y) ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) := fun j => by
    rw [← matrix_linear_le_lem_2474, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400]; exact (cm j).map Complex.ofRealHom.mapMatrix
  have matrix_linear_eq_lem_8260 : ∀ B : CoreArithmeticNs1920 D.n ℤ, (-B).map (algebraMap ℤ ℂ) = -B.map (algebraMap ℤ ℂ) := map_neg (algebraMap ℤ ℂ).mapMatrix
  choose τ t1 t2 using fun j => submodule_abs_mem_lem_20 (complex_analytic_iff_lem_64 h.1).1 ((((cc' j).smul_left Complex.I).sub_left ((cc' j).pow_left 2)).smul_left _)
  choose τ' u1 core_arithmetic_eq_lem_20322 using fun j => submodule_abs_mem_lem_20 (complex_analytic_iff_lem_64 h.1).2 ((((cc' j).smul_left Complex.I).add_left ((cc' j).pow_left 2)).smul_left _).neg_left.neg_right
  have r : ∀ j μ, PolynomialRingsNs1928 ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) μ → μ.re = 0 ∧ ‖μ‖ ≤ (D.n * (D.n * (p₁.eval x * κ)) : ℕ) := fun j μ v =>
    ⟨matrix_linear_eq_zero_lem_700 (matrix_linear_eq_lem_5762 polynomial_rings_eq_of_mvpoly_poly_lem_1356) (by
      have : Commute (matrixDef_210 D.L y) _ := (Commute.one_left _).add_left (((cm j).pow_left 2).smul_left _)
      rw [matrixMatrixDef_250]
      linear_combination (norm := noncomm_ring) -(matrix_linear_eq_lem_290 (L := D.L) (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (A j))) * matrixDef_210 D.L y) - matrix_linear_mem_lem_2370 D.L ℝ * this.eq) (matrix_linear_le_lem_2474 _ ▸ v),
      card_norm_le_of_coeff_lem (hκ _ _ (a1 j)) v⟩
  obtain ⟨G, g1, g2⟩ := rel (N := 1 + (D.n + D.n)) (Y := D.n * (D.n * (p₁.eval x * κ))) (fun j => X * ((ad D.L ℤ (A j)).charpoly * (-ad D.L ℤ (A j)).charpoly))
    (fun j => ⟨monic_X.mul ((charpoly_monic _).mul (charpoly_monic _)), natDegree_mul_le.trans (add_le_add natDegree_X_le
      (natDegree_mul_le.trans (by simp)))⟩) (fun j μ z => by
      simp only [map_mul, aeval_X, mul_eq_zero, ← poly_norm_abs_iff_lem, matrix_linear_eq_lem_8260] at z
      rcases z with rfl | z | ⟨v, v0, z⟩
      exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, r j μ z, by
        simpa only [Complex.neg_re, neg_eq_zero, norm_neg] using r j (-μ) ⟨v, v0, by rw [neg_smul, ← z, neg_mulVec, neg_neg]⟩])
    (fun p => Sum.elim (τ p.1) (τ' p.1) p.2) (by
      simp only [map_mul, aeval_X, mul_eq_zero, ← poly_norm_abs_iff_lem, matrix_linear_eq_lem_8260]
      rintro ⟨j, k | k⟩
      exacts [(t2 j k).imp_right .inl, (core_arithmetic_eq_lem_20322 j k).imp_right .inr])
  let I : MatrixLinearNs1520 D.n := U ⊓ ⨅ t ∈ D.submoduleDef_14 y, (sum_eq_lem_42 t).comap (matrix_linear_mem_lem_2370 D.L ℚ).mulVecLin
  have core_arithmetic_le_lem_4728 : ∀ z, z ∈ I ↔ z ∈ U ∧ ∀ t ∈ D.submoduleDef_14 y, t ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ z = 0 := fun z => by simp only [I, Submodule.mem_inf, Submodule.mem_iInf]; rfl
  have nd : ∀ {V}, D.ArtinGaloisNs1668 V y → ∀ w ∈ V, (∀ t ∈ V, t ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ w = 0) → w = 0 := fun n w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (complex_analytic_eq_zero_lem_56 n _ (submodule_iff_lem_144 a) (complex_analytic_eq_zero_lem_58 fun t b => (matrix_linear_eq_lem_2948 ..).trans (k t b))) j)
  have s2 : MatrixLinearNs806.MatrixLinearNs1724 I (p₂.eval x) := by
    simp only [p₂, eval_mul, eval_add, eval_pow, eval_C]
    rw [Fintype.card_sum, Fintype.card_fin] at g1
    refine ha _ A G _ _ a1 g1 (fun z k => (a3 z).1 ⟨k.1, matrix_linear_iff_lem_1120.2 fun t w => nd (abelian_heights_eq_lem_404 m) _ (matrix_eq_lem_1910 t z ▸ neg_mem (id z k.1 t w)) fun t' w' =>
      neg_eq_zero.1 ((matrix_eq_lem_1636 ..).symm.trans (((core_arithmetic_le_lem_4728 z).1 k).2 _ (m.2.1 t w t' w')))⟩) fun s => Iff.trans ?_ (g2 s)
    have u := (a3 _).2 ⟨s, rfl⟩
    rw [show ∑ j, s j • ∑ k, Sum.elim (τ j) (τ' j) k = Complex.I * (y ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 (s ᵥ* matrixMatrixDef_106 A) : ℝ) by
      simp only [abs_sum_iff_lem, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, Complex.ofReal_sum, Finset.mul_sum, matrix_linear_eq_lem_12614, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, ← t1, ← u1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← trace_add, mul_neg, ← sub_eq_add_neg, ← sub_mul, show D.pm y - D.mvpoly_poly_coeff_ne_zero_lem y = Complex.I • D.artinGaloisDef_152 y by rw [PolynomialRingsNs280.pm, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem]; module,
        smul_mul_assoc, trace_smul, ← matrix_linear_le_lem_2474, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400]
      simp [Rat.smul_def, trace, mul_apply, mul_left_comm], mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero, core_arithmetic_le_lem_4728, and_iff_right (show _ ∈ U from u.1)]
    generalize s ᵥ* matrixMatrixDef_106 A = z at *
    refine ⟨fun k => (matrix_linear_eq_lem_2948 ..).trans (complex_analytic_eq_zero_lem_58 (fun t w => (matrix_linear_eq_lem_2948 ..).trans (k t w)) y m.2.2), fun k t w => (dotProduct_comm ..).trans ?_⟩
    refine (show D.submoduleDef_14 y ≤ D.submoduleDef_14 y ⊓ sum_eq_lem_42 (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ z) from sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, (dotProduct_comm (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ z) _).trans ?_⟩,
      matrix_linear_iff_lem_1258.2 fun φ => ⟨matrix_linear_iff_lem_1258.1 m.2.2 φ, ?_⟩⟩) w |>.2
    · rw [matrix_eq_lem_1636, matrix_linear_iff_lem_1120.1 u.2 a p.1, mulVec_zero, dotProduct_zero, neg_zero]
    · have := congrArg φ k
      rw [show matrix_linear_mem_lem_2370 D.L ℝ = submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, matrix_eq_lem_1592, dotProduct, map_sum, map_zero] at this
      exact Eq.trans (a := ∑ i, (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ z) i • φ (y i)) (Finset.sum_congr rfl fun i _ => ((φ.map_smul _ _).symm.trans (congrArg φ ((Rat.smul_def ..).trans (mul_comm ..))))) this
  obtain ⟨S, c1, c2⟩ := hb U x sp
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
  have matrix_le_lem_204 : ∀ z, submoduleDef_248 (matrix_linear_mem_lem_2370 D.L ℤ *ᵥ z) = matrix_linear_mem_lem_2370 D.L ℚ *ᵥ submoduleDef_248 z := fun z => funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i
  refine hc _ _ ⟨S ∪ (matrix_linear_mem_lem_2370 D.L ℤ *ᵥ ·) '' {z | submoduleDef_248 z ∈ I ∧ ∀ i, |z i| ≤ (p₂.eval x : ℕ)}, ?_, fun t => ⟨fun w => ?_, fun k => ?_⟩⟩
  · rintro _ (w | ⟨z, w, rfl⟩) i
    · exact (c1 _ w i).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
    · exact (IsMvpolyPolyCardExistsPred10 (hk i) w.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
  · rintro _ (u | ⟨z, u, rfl⟩)
    exacts [(c2 t).1 (le w) _ u, matrix_le_lem_204 z ▸ ((core_arithmetic_le_lem_4728 _).1 u.1).2 t w]
  have supp_coeff_eq_lem_16 : ∀ t ∈ U, ∃ b ∈ D.submoduleDef_14 y, t - b ∈ I := fun t u => (complex_analytic_exists_of_submodule_lem _ (fun w a k => nd (abelian_heights_eq_lem_404 m) w a fun t b => (matrix_linear_eq_lem_2948 ..).trans (k t b)) t).imp
    fun b v => ⟨v.1, (core_arithmetic_le_lem_4728 _).2 ⟨sub_mem u (le v.1), fun t w => (matrix_linear_eq_lem_2948 ..).trans (v.2 t w)⟩⟩
  obtain ⟨b, w, v⟩ := supp_coeff_eq_lem_16 t ((c2 t).2 fun s w => k s (.inl w))
  have o := propIndicator (W := (sum_eq_lem_42 t).comap (matrix_linear_mem_lem_2370 D.L ℚ).mulVecLin) s2 fun z p q => (congrArg _ (matrix_le_lem_204 z)).symm.trans (k _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))
  refine sub_eq_zero.1 (nd (abelian_heights_eq_lem_404 h) _ v.1 fun s u => ?_) ▸ w
  obtain ⟨b', w', v'⟩ := supp_coeff_eq_lem_16 s u
  rw [← sub_add_cancel s b', add_dotProduct, ((core_arithmetic_le_lem_4728 _).1 v).2 b' w', add_zero, matrix_linear_eq_lem_2948, sub_dotProduct, ((core_arithmetic_le_lem_4728 _).1 v').2 b w, sub_zero]
  exact o v'

end PureShimura.MatrixLinearNs44.PolynomialRingsNs1360
