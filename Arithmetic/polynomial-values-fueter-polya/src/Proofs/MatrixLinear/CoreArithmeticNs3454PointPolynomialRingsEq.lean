module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisField

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Module Polynomial IntermediateField Corollaries.Curves Arithmetic2.V

namespace MatrixLinearPointNs2

section Point
variable {R S : Type} [Field R] [Field S] (w : CoreArithmeticNs62 R S)

theorem polynomial_rings_eq_lem_4206 {x : R} (hx : x ∈ w.A) : w.val x = w.φ ⟨x, hx⟩ := by
  simp [CoreArithmeticNs62.val, hx]

theorem artin_galois_mem_lem_22 {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x + y) = w.val x + w.val y := by
  rw [polynomial_rings_eq_lem_4206 w hx, polynomial_rings_eq_lem_4206 w hy, polynomial_rings_eq_lem_4206 w (w.A.add_mem hx hy), ← map_add]; rfl

theorem artin_galois_mem_lem_24 {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x * y) = w.val x * w.val y := by
  rw [polynomial_rings_eq_lem_4206 w hx, polynomial_rings_eq_lem_4206 w hy, polynomial_rings_eq_lem_4206 w (w.A.mul_mem hx hy), ← map_mul]; rfl

theorem tensor_liouville_eq_zero_lem_2 : w.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 w w.A.one_mem]; exact map_one w.φ

theorem artin_galois_eq_zero_lem_6 : w.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 w w.A.zero_mem]; exact map_zero w.φ

theorem artin_galois_eq_zero_lem_8 {x : R} (hx : x ∈ w.A) (n : ℕ) : w.val (x ^ n) = w.val x ^ n := by
  induction n with
  | zero => simp [tensor_liouville_eq_zero_lem_2]
  | succ n ih => rw [pow_succ, artin_galois_mem_lem_24 w (w.A.pow_mem hx n) hx, ih, pow_succ]

theorem sum_mem_lem_298 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ w.A) :
    ∑ i ∈ s, f i ∈ w.A ∧ w.val (∑ i ∈ s, f i) = ∑ i ∈ s, w.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [artin_galois_eq_zero_lem_6, w.A.zero_mem]
  | insert a s ha ih =>
    have ih := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have matrix_eq_lem_2288 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨w.A.add_mem matrix_eq_lem_2288 ih.1, by rw [artin_galois_mem_lem_22 w matrix_eq_lem_2288 ih.1, ih.2]⟩

theorem abs_ne_zero_lem {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x⁻¹ = (w.val x)⁻¹ := by
  have h := artin_galois_mem_lem_24 w hx hx'
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem polynomial_rings_ne_zero_lem_4 {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x ≠ 0 := by
  intro h
  have h1 := artin_galois_mem_lem_24 w hx hx'
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2, h, zero_mul] at h1
  exact one_ne_zero h1

end Point

section Spec
variable {k F : Type} [Field k] [Field F] (z : CoreArithmeticNs62 k F)

theorem supp_coeff_nat_deg_le_lem_2 (B : k[X]) (j : ℕ) : (suppCoeffSumDef_12 z B).coeff j = z.val (B.coeff j) := by
  classical
  simp only [suppCoeffSumDef_12, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, artin_galois_eq_zero_lem_6]

theorem coeff_nat_deg_eq_zero_lem_14 (B : k[X]) : (suppCoeffSumDef_12 z B).natDegree ≤ B.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [supp_coeff_nat_deg_le_lem_2, coeff_eq_zero_of_natDegree_lt hj, artin_galois_eq_zero_lem_6]

theorem matrix_linear_ne_zero_lem_634 : suppCoeffSumDef_12 z 0 = 0 := by simp [suppCoeffSumDef_12]

theorem schemes_curves_ne_zero_lem_176 {B : k[X]} (h : z.val B.leadingCoeff ≠ 0) : suppCoeffSumDef_12 z B ≠ 0 := fun h0 => h (by
  rw [Polynomial.leadingCoeff, ← supp_coeff_nat_deg_le_lem_2, h0, coeff_zero])

theorem supp_coeff_nat_deg_ne_zero_lem (G : k[X][X]) (i : ℕ) : (spec z G).coeff i = suppCoeffSumDef_12 z (G.coeff i) := by
  classical
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, matrix_linear_ne_zero_lem_634]

theorem nat_deg_eq_lem_26 (G : k[X][X]) (h : z.val G.leadingCoeff.leadingCoeff ≠ 0) :
    (spec z G).natDegree = G.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [supp_coeff_nat_deg_ne_zero_lem, coeff_eq_zero_of_natDegree_lt hj, matrix_linear_ne_zero_lem_634])
    (by rw [supp_coeff_nat_deg_ne_zero_lem]; exact schemes_curves_ne_zero_lem_176 z h)

variable {K K' : Type} [Field K] [Algebra k K] [Field K'] [Algebra F K'] (w : CoreArithmeticNs62 K K')

theorem polynomial_rings_mem_of_mvpoly_poly_lem_264
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {B : k[X]} (hB : ∀ j, B.coeff j ∈ z.A) :
    aeval t B ∈ w.A ∧ w.val (aeval t B) = aeval (w.val t) (suppCoeffSumDef_12 z B) := by
  have h_abs_hyp_36 : ∀ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j ∈ w.A := fun j _ =>
    w.A.mul_mem (hz _ (hB j)).1 (w.A.pow_mem ht j)
  have hs := sum_mem_lem_298 w B.support _ h_abs_hyp_36
  have heq : aeval t B = ∑ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine ⟨heq ▸ hs.1, ?_⟩
  rw [heq, hs.2, suppCoeffSumDef_12, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [artin_galois_mem_lem_24 w (hz _ (hB j)).1 (w.A.pow_mem ht j), (hz _ (hB j)).2, artin_galois_eq_zero_lem_8 w ht, aeval_monomial]

end Spec

section Basis
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

variable (F) in
def Specialises (w : CoreArithmeticNs62 K K') (t' : K') (x : K) : Prop := x ∈ w.A ∧ w.val x ∈ F⟮t'⟯

variable (F) in
def MatrixLinearPointNs {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K) (w : CoreArithmeticNs62 K K') (t' : K') (x : K) : Prop :=
  ∀ a, Specialises F w t' (b.repr x a : K)

variable {w : CoreArithmeticNs62 K K'} {t' : K'}

theorem Specialises.add {x y : K} (hx : Specialises F w t' x) (hy : Specialises F w t' y) :
    Specialises F w t' (x + y) :=
  ⟨w.A.add_mem hx.1 hy.1, by rw [artin_galois_mem_lem_22 w hx.1 hy.1]; exact add_mem hx.2 hy.2⟩

theorem Specialises.mul {x y : K} (hx : Specialises F w t' x) (hy : Specialises F w t' y) :
    Specialises F w t' (x * y) :=
  ⟨w.A.mul_mem hx.1 hy.1, by rw [artin_galois_mem_lem_24 w hx.1 hy.1]; exact mul_mem hx.2 hy.2⟩

theorem matrix_linear_eq_lem_8858 : Specialises F w t' 0 := ⟨w.A.zero_mem, by rw [artin_galois_eq_zero_lem_6]; exact zero_mem _⟩

theorem sum_mem_lem_1398 : Specialises F w t' 1 := ⟨w.A.one_mem, by rw [tensor_liouville_eq_zero_lem_2]; exact one_mem _⟩

theorem sum_mem_lem_1498 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Specialises F w t' (f i)) :
    Specialises F w t' (∑ i ∈ s, f i) := by
  have hs := sum_mem_lem_298 w s f fun i hi => (h i hi).1
  exact ⟨hs.1, by rw [hs.2]; exact sum_mem fun i hi => (h i hi).2⟩

variable {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K)

theorem coeff_prop_of_sum_lem_16 [Fintype ι] (hb : ∀ a, b a ∈ w.A) {x : K} (hx : MatrixLinearPointNs F b w t' x) :
    x ∈ w.A ∧ w.val x = ∑ a, (⟨w.val (b.repr x a), (hx a).2⟩ : F⟮t'⟯) • w.val (b a) := by
  have h_abs_hyp_36 : ∀ a ∈ Finset.univ, ((b.repr x a : k⟮t⟯) : K) * b a ∈ w.A := fun a _ =>
    w.A.mul_mem (hx a).1 (hb a)
  have hs := sum_mem_lem_298 w Finset.univ _ h_abs_hyp_36
  have heq : x = ∑ a, ((b.repr x a : k⟮t⟯) : K) * b a := by
    conv_lhs => rw [← b.sum_repr x]
    rfl
  refine ⟨heq ▸ hs.1, ?_⟩
  calc w.val x = w.val (∑ a, ((b.repr x a : k⟮t⟯) : K) * b a) := congrArg w.val heq
    _ = _ := by
      rw [hs.2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [artin_galois_mem_lem_24 w (hx a).1 (hb a)]
      rfl

theorem matrix_linear_eq_lem_10024 [Fintype ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a)) {x : K}
    (hx : MatrixLinearPointNs F b w t' x) (a : ι) : (b'.repr (w.val x) a : K') = w.val (b.repr x a) := by
  rw [(coeff_prop_of_sum_lem_16 b hb hx).2]
  simp_rw [← hb']
  rw [b'.repr_sum_self]

theorem matrix_linear_eq_lem_9100 [DecidableEq ι] (l : ι) : MatrixLinearPointNs F b w t' (b l) := fun a => by
  rw [b.repr_self, Finsupp.single_apply]
  split_ifs
  · exact sum_mem_lem_1398
  · exact matrix_linear_eq_lem_8858

theorem MatrixLinearPointNs.add {x y : K} (hx : MatrixLinearPointNs F b w t' x) (hy : MatrixLinearPointNs F b w t' y) :
    MatrixLinearPointNs F b w t' (x + y) := fun a => by
  rw [map_add, Finsupp.add_apply, IntermediateField.coe_add]
  exact (hx a).add (hy a)

theorem MatrixLinearPointNs.smul {x : K} (hx : MatrixLinearPointNs F b w t' x) {s : k⟮t⟯}
    (hs : Specialises F w t' (s : K)) : MatrixLinearPointNs F b w t' (s • x) := fun a => by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
  exact hs.mul (hx a)

theorem sum_mem_lem_2200 {κ : Type} (s : Finset κ) (f : κ → K) (h : ∀ i ∈ s, MatrixLinearPointNs F b w t' (f i)) :
    MatrixLinearPointNs F b w t' (∑ i ∈ s, f i) := fun a => by
  rw [map_sum, Finsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  exact sum_mem_lem_1498 s _ fun i hi => h i hi a

theorem sum_prop_lem_50 [Fintype ι] (c : ι → K) (hc : ∀ a, c a ∈ k⟮t⟯) (hs : ∀ a, Specialises F w t' (c a)) :
    MatrixLinearPointNs F b w t' (∑ a, c a * b a) := by
  classical
  refine sum_mem_lem_2200 b _ _ fun a _ => ?_
  have h := (matrix_linear_eq_lem_9100 (w := w) (t' := t') (F := F) b a).smul b (s := ⟨c a, hc a⟩) (hs a)
  exact h

theorem MatrixLinearPointNs.mul [Fintype ι] (h_exists_hyp_210 : ∀ l l', MatrixLinearPointNs F b w t' (b l * b l')) {x y : K}
    (hx : MatrixLinearPointNs F b w t' x) (hy : MatrixLinearPointNs F b w t' y) : MatrixLinearPointNs F b w t' (x * y) := by
  have hbx : ∀ l, MatrixLinearPointNs F b w t' (b l * y) := by
    intro l
    rw [← b.sum_repr y, Finset.mul_sum]
    refine sum_mem_lem_2200 b _ _ fun l' _ => ?_
    rw [mul_smul_comm]
    exact (h_exists_hyp_210 l l').smul b (hy l')
  rw [← b.sum_repr x, Finset.sum_mul]
  refine sum_mem_lem_2200 b _ _ fun l _ => ?_
  rw [smul_mul_assoc]
  exact (hbx l).smul b (hx l)

end Basis

section Trace
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']
  {w : CoreArithmeticNs62 K K'} {t' : K'} {t : K} {ι : Type} [Fintype ι] (b : Basis ι k⟮t⟯ K)

theorem matrix_linear_eq_lem_4112 [DecidableEq ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a))
    (h_exists_hyp_210 : ∀ l l', MatrixLinearPointNs F b w t' (b l * b l')) {x : K} (hx : MatrixLinearPointNs F b w t' x) :
    w.val (Algebra.trace k⟮t⟯ K x : K) = (Algebra.trace F⟮t'⟯ K' (w.val x) : K') := by
  have hxa : ∀ a, MatrixLinearPointNs F b w t' (x * b a) := fun a => hx.mul b h_exists_hyp_210 (matrix_linear_eq_lem_9100 b a)
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum,
    (sum_mem_lem_298 w _ _ fun a _ => (hxa a a).1).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hb' a, ← artin_galois_mem_lem_24 w (coeff_prop_of_sum_lem_16 b hb hx).1 (hb a), matrix_linear_eq_lem_10024 b hb b' hb' (hxa a)]

theorem submodule_le_lem_202 (hb : ∀ a, b a ∈ w.A) (h_exists_hyp_210 : ∀ l l', MatrixLinearPointNs F b w t' (b l * b l'))
    (h1 : MatrixLinearPointNs F b w t' 1) {y : K} (hy : MatrixLinearPointNs F b w t' y) {y' : K'} (hyv : w.val y = y')
    (hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤) :
    ⊤ ≤ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, MatrixLinearPointNs F b w t' (y ^ n) := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact ih.mul b h_exists_hyp_210 hy
  have hmem : ∀ n : ℕ, y' ^ n ∈ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
    intro n
    rw [← hyv, ← artin_galois_eq_zero_lem_8 w (coeff_prop_of_sum_lem_16 b hb hy).1, (coeff_prop_of_sum_lem_16 b hb (deriv_coeff_nat_deg_le_lem_6 n)).2]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  intro v _
  have core_arithmetic_eq_lem_15176 : v ∈ Algebra.adjoin F⟮t'⟯ {y'} := hadj ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at core_arithmetic_eq_lem_15176
  obtain ⟨p, rfl⟩ := core_arithmetic_eq_lem_15176
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)

end Trace

section Rational
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

theorem schemes_curves_exists_of_ideal_lem_22 {t : K} (s : k⟮t⟯) :
    ∃ p q : k[X], aeval t q ≠ 0 ∧ (s : K) = aeval t p * (aeval t q)⁻¹ := by
  obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (s : K)).mp s.2
  by_cases hq : aeval t q = 0
  · exact ⟨0, 1, by simp, by rw [h, hq, div_zero]; simp⟩
  · exact ⟨p, q, hq, by rw [h, div_eq_mul_inv]⟩

theorem matrix_linear_prop_of_coeff_lem_12 (z : CoreArithmeticNs62 k F) (w : CoreArithmeticNs62 K K')
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {t' : K'} (htv : w.val t = t') {p q : k[X]}
    (hp : ∀ j, p.coeff j ∈ z.A) (hq : ∀ j, q.coeff j ∈ z.A) (polynomial_rings_eq_lem_1442 : aeval t q ≠ 0) (hinv : (aeval t q)⁻¹ ∈ w.A) :
    Specialises F w t' (aeval t p * (aeval t q)⁻¹) := by
  have hP := polynomial_rings_mem_of_mvpoly_poly_lem_264 z w hz ht hp
  have hQ := polynomial_rings_mem_of_mvpoly_poly_lem_264 z w hz ht hq
  refine ⟨w.A.mul_mem hP.1 hinv, ?_⟩
  rw [artin_galois_mem_lem_24 w hP.1 hinv, abs_ne_zero_lem w hQ.1 hinv polynomial_rings_eq_lem_1442, hP.2, hQ.2, htv]
  exact mul_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _))
    (inv_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)))

end Rational

section Derivation
open TrivSqZeroExt

theorem artin_galois_eq_lem_6786 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {t : K}
    (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] : ∃ D : Derivation F K K, D t = 1 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hx : AlgebraicIndependent F (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
  let h_step_hyp_7516 : MvPolynomial Unit F →ₐ[F] TrivSqZeroExt K K := MvPolynomial.aeval fun _ => inl t + inr 1
  have h0 : (fstHom F K K).comp h_step_hyp_7516 = MvPolynomial.aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun i => by simp [h_step_hyp_7516]
  have h_deriv_hyp_28 : ∀ p, (h_step_hyp_7516 p).fst = MvPolynomial.aeval (fun _ : Unit => t) p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial Unit F), IsUnit (h_step_hyp_7516 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h_deriv_hyp_28, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx (by rw [h, map_zero]))
  let σ1 : FractionRing (MvPolynomial Unit F) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial Unit F)) (g := h_step_hyp_7516.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) = h_step_hyp_7516 p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra F (FractionRing (MvPolynomial Unit F)) := OreLocalization.instAlgebra
  let L := IntermediateField.adjoin F (Set.range fun _ : Unit => t)
  let e : FractionRing (MvPolynomial Unit F) ≃+* L := hx.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) : K) =
      MvPolynomial.aeval (fun _ : Unit => t) p := hx.aevalEquivField_algebraMap_apply_coe
  let h_step_hyp_41754 : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (h_step_hyp_41754 l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom F K K).toRingHom.comp σ1 = L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial Unit F)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, h_deriv_hyp_28, he]
    show (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have zmodDef_48 : ∀ (p : MvPolynomial Unit F) (y : K) (hy : y ∈ L), MvPolynomial.aeval (fun _ : Unit => t) p = y →
      h_step_hyp_41754 ⟨y, hy⟩ = h_step_hyp_7516 p := by
    intro p y hy hpy
    have : e.symm ⟨y, hy⟩ = algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext ((he p).trans hpy).symm
    show σ1 (e.symm _) = _
    rw [this, hσ1]
  have hL : L = F⟮t⟯ := by simp only [L, Set.range_const]
  have : FiniteDimensional L K := by rw [hL]; infer_instance
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := h_step_hyp_41754.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom F K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have det_exists_lem_30 : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha c hc
    rw [RingHom.mem_ker] at ha hc
    change a.fst = 0 at ha
    change c.fst = 0 at hc
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hc]
  let σ : K →ₐ[L] TrivSqZeroExt K K := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ det_exists_lem_30
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ det_exists_lem_30 y
  have h_step_hyp_33240 : ∀ (y : K) (hy : y ∈ L), σ y = h_step_hyp_41754 ⟨y, hy⟩ := fun y hy => σ.commutes ⟨y, hy⟩
  have hC : ∀ c : F, σ (algebraMap F K c) = inl (algebraMap F K c) := by
    intro c
    have prop_fld_2202 : algebraMap F K c ∈ L := L.algebraMap_mem c
    rw [h_step_hyp_33240 _ prop_fld_2202, zmodDef_48 (MvPolynomial.C c) _ prop_fld_2202 (MvPolynomial.aeval_C _ _)]
    simp only [h_step_hyp_7516, MvPolynomial.aeval_C]
    rfl
  let f : K →ₗ[F] K :=
    { toFun := fun y => (σ y).snd
      map_add' := fun a c => by simp
      map_smul' := fun c y => by
        simp only [Algebra.smul_def, map_mul, hC, snd_mul, fst_inl, snd_inl, smul_zero, add_zero,
          RingHom.id_apply]
        rfl }
  refine ⟨Derivation.mk' f fun a c => ?_, ?_⟩
  · simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, hσ, smul_eq_mul, op_smul_eq_mul]
    ring
  · have h_step_hyp_16722 : t ∈ L := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
    show (σ t).snd = 1
    rw [h_step_hyp_33240 t h_step_hyp_16722, zmodDef_48 (MvPolynomial.X ()) t h_step_hyp_16722 (MvPolynomial.aeval_X _ _)]
    simp only [h_step_hyp_7516, MvPolynomial.aeval_X, snd_add, snd_inl, snd_inr, zero_add]

end Derivation

end MatrixLinearPointNs2

open MatrixLinearPointNs2 in
theorem matrix_linear_eq_lem_3190 : MatrixLinearPointNs2 := by
  intro k K _ _ _ _ G t y 𝓑 hM h_step_hyp_8702
  subst h_step_hyp_8702
  classical
  let target : Option (Fin (𝓑.m + 1)) → K := fun o => o.elim y 𝓑.dual
  have hquot : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), ∃ p q : k[X], aeval 𝓑.t q ≠ 0 ∧
      ((𝓑.ω.repr (target r.1) r.2 : k⟮𝓑.t⟯) : K) = aeval 𝓑.t p * (aeval 𝓑.t q)⁻¹ := fun r => schemes_curves_exists_of_ideal_lem_22 _
  choose num den hden hnd using hquot
  let c₀ := G.leadingCoeff.leadingCoeff
  let tensor_liouville_prop_lem_72 : Finset k := Finset.univ.biUnion fun l => Finset.univ.biUnion fun l' =>
    Finset.univ.biUnion fun a => (𝓑.table l l' a).coeffs
  let artinGaloisDef_70 : Finset k := Finset.univ.biUnion fun r => (num r).coeffs ∪ (den r).coeffs
  refine ⟨insert c₀ (insert c₀⁻¹ (tensor_liouville_prop_lem_72 ∪ artinGaloisDef_70)),
    insert 𝓑.t (Finset.univ.image 𝓑.ω ∪ Finset.univ.image fun r => (aeval 𝓑.t (den r))⁻¹), ?_⟩
  intro F _ _ z h_mem_hyp_1094 K' _ _ t' y' hM' w h_step_hyp_41476 hz htv hyv
  have h_step_hyp_40776 : ∀ B : k[X], B.coeffs ⊆ tensor_liouville_prop_lem_72 ∪ artinGaloisDef_70 → ∀ j, B.coeff j ∈ z.A := by
    intro B hB j
    by_cases hj : B.coeff j = 0
    · rw [hj]; exact z.A.zero_mem
    · exact h_mem_hyp_1094.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB (coeff_mem_coeffs hj))))
  have h_step_hyp_16396 : ∀ l l' a j, (𝓑.table l l' a).coeff j ∈ z.A := fun l l' a =>
    h_step_hyp_40776 _ fun x hx => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l', Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩⟩⟩)
  have h_step_hyp_25186 : ∀ r j, (num r).coeff j ∈ z.A := fun r => h_step_hyp_40776 _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_left _ hx⟩)
  have h_step_hyp_22342 : ∀ r j, (den r).coeff j ∈ z.A := fun r => h_step_hyp_40776 _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_right _ hx⟩)
  have ht : 𝓑.t ∈ w.A := h_step_hyp_41476.1 _ (Finset.mem_insert_self _ _)
  have hb : ∀ a, 𝓑.ω a ∈ w.A := fun a => h_step_hyp_41476.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  have hinv : ∀ r, (aeval 𝓑.t (den r))⁻¹ ∈ w.A := fun r => h_step_hyp_41476.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
  have hspec : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), Specialises F w t' (𝓑.ω.repr (target r.1) r.2 : K) := fun r => by
    rw [hnd r]
    exact matrix_linear_prop_of_coeff_lem_12 z w hz ht htv (h_step_hyp_25186 r) (h_step_hyp_22342 r) (hden r) (hinv r)
  have h_step_hyp_7022 : ∀ l l' a, Specialises F w t' (aeval 𝓑.t (𝓑.table l l' a)) := fun l l' a => by
    have h := polynomial_rings_mem_of_mvpoly_poly_lem_264 z w hz ht (h_step_hyp_16396 l l' a)
    exact ⟨h.1, by rw [h.2, htv]; exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)⟩
  have h_exists_hyp_210 : ∀ l l', MatrixLinearPointNs F 𝓑.ω w t' (𝓑.ω l * 𝓑.ω l') := fun l l' => by
    rw [𝓑.mul_eq]
    exact sum_prop_lem_50 _ _ (fun a => algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k _))
      (h_step_hyp_7022 l l')
  have hy : MatrixLinearPointNs F 𝓑.ω w t' y := fun a => hspec (none, a)
  have h_sum_hyp_218 : ∀ l, MatrixLinearPointNs F 𝓑.ω w t' (𝓑.dual l) := fun l a => hspec (some l, a)
  have h1 : MatrixLinearPointNs F 𝓑.ω w t' 1 := 𝓑.prop_fld_1652 ▸ matrix_linear_eq_lem_9100 _ 0
  have h_ne_zero_hyp_1506 : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have hc₀ : c₀ ≠ 0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h_ne_zero_hyp_1506)
  have h_ne_zero_hyp_1168 : z.val c₀ ≠ 0 := polynomial_rings_ne_zero_lem_4 z (h_mem_hyp_1094.1 _ (Finset.mem_insert_self _ _))
    (h_mem_hyp_1094.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hc₀
  have hrank : finrank F⟮t'⟯ K' = 𝓑.m + 1 := by
    rw [← hM'.natDegree_eq, nat_deg_eq_lem_26 z G h_ne_zero_hyp_1168, hM.natDegree_eq, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin]
  have : FiniteDimensional F⟮t'⟯ K' := Module.finite_of_finrank_pos (by rw [hrank]; omega)
  have hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤ := by
    have htop : IntermediateField.adjoin F⟮t'⟯ {y'} = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [adjoin_simple_adjoin_simple, restrictScalars_top]
      exact hM'.adjoin_eq
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ _).isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have mvpoly_poly_submodule_exists_lem_6 := submodule_le_lem_202 𝓑.ω hb h_exists_hyp_210 h1 hy hyv hadj
  have hli : LinearIndependent F⟮t'⟯ (fun a => w.val (𝓑.ω a)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank mvpoly_poly_submodule_exists_lem_6 (by rw [hrank, Fintype.card_fin])
  let b' := Basis.mk hli mvpoly_poly_submodule_exists_lem_6
  have hb' : ∀ a, b' a = w.val (𝓑.ω a) := fun a => Basis.mk_apply hli mvpoly_poly_submodule_exists_lem_6 a
  obtain ⟨D, hD⟩ := artin_galois_eq_lem_6786 hM'.transcendental
  refine ⟨{
      t := t'
      transcendental := hM'.transcendental
      m := 𝓑.m
      ω := b'
      d := 𝓑.d
      prop_fld_1652 := by rw [hb', 𝓑.prop_fld_1652, tensor_liouville_eq_zero_lem_2]
      d_zero := 𝓑.d_zero
      d_pos := 𝓑.d_pos
      prod_mem_lem_156 := fun l hl => ?_
      table := fun l l' a => suppCoeffSumDef_12 z (𝓑.table l l' a)
      mul_eq := fun l l' => ?_
      nat_deg_ne_zero_fld := fun l l' a h => ?_
      dual := fun l => w.val (𝓑.dual l)
      artin_galois_eq_lem_924 := fun l l' => ?_
      D := D
      prop_fld_716 := hD }, Equiv.refl _, rfl, fun a => ?_⟩
  · apply Subtype.ext
    rw [hb', ← matrix_linear_eq_lem_4112 𝓑.ω hb b' hb' h_exists_hyp_210 (matrix_linear_eq_lem_9100 _ l), 𝓑.prod_mem_lem_156 l hl]
    simp [artin_galois_eq_zero_lem_6]
  · rw [hb', hb', ← artin_galois_mem_lem_24 w (hb l) (hb l'), 𝓑.mul_eq,
      (sum_mem_lem_298 w _ _ fun a _ => w.A.mul_mem (h_step_hyp_7022 l l' a).1 (hb a)).2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [artin_galois_mem_lem_24 w (h_step_hyp_7022 l l' a).1 (hb a), (polynomial_rings_mem_of_mvpoly_poly_lem_264 z w hz ht (h_step_hyp_16396 l l' a)).2, htv, hb']
  · have hT : 𝓑.table l l' a ≠ 0 := fun h0 => h (by rw [h0, matrix_linear_ne_zero_lem_634])
    exact (Nat.add_le_add_right (coeff_nat_deg_eq_zero_lem_14 z _) _).trans (𝓑.nat_deg_ne_zero_fld l l' a hT)
  · apply Subtype.ext
    rw [hb', ← artin_galois_mem_lem_24 w (hb l) (coeff_prop_of_sum_lem_16 𝓑.ω hb (h_sum_hyp_218 l')).1,
      ← matrix_linear_eq_lem_4112 𝓑.ω hb b' hb' h_exists_hyp_210 ((matrix_linear_eq_lem_9100 _ l).mul _ h_exists_hyp_210 (h_sum_hyp_218 l')), 𝓑.artin_galois_eq_lem_924]
    split_ifs <;> simp [tensor_liouville_eq_zero_lem_2, artin_galois_eq_zero_lem_6]
  · show w.val (𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1) = t' ^ (a.2 : ℕ) * w.val (𝓑.dual a.1)
    rw [artin_galois_mem_lem_24 w (w.A.pow_mem ht _) (coeff_prop_of_sum_lem_16 𝓑.ω hb (h_sum_hyp_218 a.1)).1, artin_galois_eq_zero_lem_8 w ht, htv]

end Arithmetic2.CoreArithmeticNs3454
