module
public import Proofs.PolynomialRings.PolynomialRingsSizedNsSizedPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Arithmetic2.V.SharpForm.PolynomialRingsSizedNs
open Fintype (card)

namespace WittSubspaceNs1070

section Norm
variable {σ : Type}

theorem mvpoly_poly_supp_le_lem_46 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P + Q) ≤ mvpolyPolySuppDef_48 P + mvpolyPolySuppDef_48 Q := by
  classical
  unfold mvpolyPolySuppDef_48
  calc ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs
      ≤ ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg support_add (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ m ∈ P.support ∪ Q.support, ((P.coeff m).natAbs + (Q.coeff m).natAbs) :=
        Finset.sum_le_sum fun m _ => by
          rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]; exact Int.natAbs_add_le _ _
    _ = ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset (s₁ := P.support) Finset.subset_union_left
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm
        · exact (Finset.sum_subset (s₁ := Q.support) Finset.subset_union_right
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm

theorem mvpoly_poly_supp_le_lem_90 (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (-P) = mvpolyPolySuppDef_48 P := by
  simp [mvpolyPolySuppDef_48, support_neg]

theorem mvpoly_poly_matrix_le_lem_12 (i : σ) : mvpolyPolySuppDef_48 (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [mvpolyPolySuppDef_48, support_X, coeff_X]

theorem mvpoly_poly_supp_le_lem_158 (i j : σ) : mvpolyPolySuppDef_48 (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  rw [MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, mul_one]
  simp [mvpolyPolySuppDef_48, support_monomial, coeff_monomial]

theorem mvpoly_poly_sum_le_lem_4 {κ : Type} [Fintype κ] :
    mvpolyPolySuppDef_48 (∑ i : κ, X i : MvPolynomial κ ℤ) ≤ card κ := by
  classical
  rw [Finset.card_univ.symm]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_48]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (mvpoly_poly_supp_le_lem_46 _ _).trans (by rw [mvpoly_poly_matrix_le_lem_12]; omega)

theorem artin_galois_prop_of_matrix_det_lem_2 {X M a : ℕ} (hX : 2 ≤ X) (haM : a ≤ M) (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ 2)
    (hn : mvpolyPolySuppDef_48 P ≤ a + 2) : ConvexMeasurePermNs X (size M) P := by
  refine ⟨hd.trans (polynomial_rings_le_lem_734 M), hn.trans ?_⟩
  have h1 : M < 2 ^ M := Nat.lt_two_pow_self
  have h2 : 2 ^ M < 2 ^ 2 ^ M := Nat.lt_two_pow_self
  have h3 : size M < X ^ size M := Nat.lt_pow_self (by omega)
  unfold size at h3 ⊢
  omega
end Norm

section MatrixLinearNs2330
variable {𝒢 : Germ ℚ} {a X M : ℕ}

theorem matrix_linear_prop_lem_1478 {M' k k' : ℕ} (h : 𝒢.SchemesCurvesNs180 a X M k) (ha : a ≤ M')
    (hle : M' + sumDef_256 a k' ≤ M + sumDef_256 a k) :
    𝒢.SchemesCurvesNs180 a X M' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, ha, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (polynomial_rings_le_lem_1326 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (polynomial_rings_le_lem_1326 hle))⟩⟩

variable (hR : MvpolyPolySumStruct8)
include hR

theorem matrix_linear_prop_lem_2382 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.MatrixLinearNs2330 X M f) (hg : 𝒢.MatrixLinearNs2330 X M g) : 𝒢.MatrixLinearNs2330 X (M + sumDef_256 a 1) (f * g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (artin_galois_prop_of_matrix_det_lem_2 hX haM _ ((totalDegree_mul _ _).trans (by simp))
      (by rw [mvpoly_poly_supp_le_lem_158]; omega))
  simpa using h

theorem matrix_linear_prop_lem_1814 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.MatrixLinearNs2330 X M f) (hg : 𝒢.MatrixLinearNs2330 X M g) : 𝒢.MatrixLinearNs2330 X (M + sumDef_256 a 1) (f - g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 - MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (artin_galois_prop_of_matrix_det_lem_2 hX haM _ ((totalDegree_sub _ _).trans (by simp))
      (by rw [sub_eq_add_neg]
          refine (mvpoly_poly_supp_le_lem_46 _ _).trans ?_
          rw [mvpoly_poly_supp_le_lem_90, mvpoly_poly_matrix_le_lem_12, mvpoly_poly_matrix_le_lem_12]
          omega))
  simpa using h

theorem matrix_linear_le_of_mvpoly_poly_lem_52 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) {κ : Type} [Fintype κ] (hκ : card κ ≤ a)
    {t : κ → 𝒢.K} (ht : ∀ i, 𝒢.MatrixLinearNs2330 X M (t i)) : 𝒢.MatrixLinearNs2330 X (M + sumDef_256 a 1) (∑ i, t i) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 κ t (∑ i, MvPolynomial.X i) hs haM hX
    (hκ.trans Nat.lt_two_pow_self.le) ht
    (artin_galois_prop_of_matrix_det_lem_2 hX haM _ ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by simp))
      (mvpoly_poly_sum_le_lem_4.trans (by omega)))
  simpa using h

theorem witt_subspace_prop_lem_768 {f : 𝒢.K} {d : Derivation ℚ 𝒢.K 𝒢.K} (hr : 𝒢.SchemesCurvesNs180 a X M 2) (hf : 𝒢.MatrixLinearNs2330 X M f)
    (hd : ∀ i, 𝒢.MatrixLinearNs2330 X M (d (𝒢.T i))) : 𝒢.MatrixLinearNs2330 X (M + sumDef_256 a 2) (d f) :=
  (hR ℚ 𝒢 a X M).2.2.2.2.2.1 f d hr hf hd

theorem matrix_linear_ne_zero_lem_680 {f : 𝒢.K} (hr : 𝒢.SchemesCurvesNs180 a X M 0) (hf : 𝒢.MatrixLinearNs2330 X M f) : 𝒢.MatrixLinearNs2330 X (M + 1) f⁻¹ :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).2

theorem polynomial_rings_ne_zero_lem_4 {f : 𝒢.K} (hr : 𝒢.SchemesCurvesNs180 a X M 0) (hf : 𝒢.MatrixLinearNs2330 X M f) (h : f ≠ 0) :
    𝒢.z.val f ≠ 0 :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).1 h

end MatrixLinearNs2330


section Values
variable {𝒢 : Germ ℚ}

theorem polynomial_rings_eq_lem_4206 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

theorem artin_galois_mem_lem_22 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y + y') = 𝒢.z.val y + 𝒢.z.val y' := by
  rw [polynomial_rings_eq_lem_4206 h, polynomial_rings_eq_lem_4206 h', polynomial_rings_eq_lem_4206 (add_mem h h'), ← map_add]; rfl

theorem artin_galois_mem_lem_24 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y * y') = 𝒢.z.val y * 𝒢.z.val y' := by
  rw [polynomial_rings_eq_lem_4206 h, polynomial_rings_eq_lem_4206 h', polynomial_rings_eq_lem_4206 (mul_mem h h'), ← map_mul]; rfl

theorem artin_galois_mem_lem_14 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y - y') = 𝒢.z.val y - 𝒢.z.val y' := by
  rw [polynomial_rings_eq_lem_4206 h, polynomial_rings_eq_lem_4206 h', polynomial_rings_eq_lem_4206 (sub_mem h h'), ← map_sub]; rfl

theorem artin_galois_eq_zero_lem_6 : 𝒢.z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 (zero_mem _), ← map_zero 𝒢.z.φ]; rfl

theorem tensor_liouville_eq_zero_lem_2 : 𝒢.z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 (one_mem _), ← map_one 𝒢.z.φ]; rfl

theorem sum_mem_lem_4 {β : Type} (s : Finset β) {t : β → 𝒢.K} (h : ∀ j, t j ∈ 𝒢.z.A) :
    (∑ j ∈ s, t j) ∈ 𝒢.z.A ∧ 𝒢.z.val (∑ j ∈ s, t j) = ∑ j ∈ s, 𝒢.z.val (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [artin_galois_eq_zero_lem_6]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem (h i) ih.1, by rw [artin_galois_mem_lem_22 (h i) ih.1, ih.2]⟩

theorem abs_ne_zero_lem {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y⁻¹ ∈ 𝒢.z.A) : 𝒢.z.val y⁻¹ = (𝒢.z.val y)⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, artin_galois_eq_zero_lem_6]
  · refine (eq_inv_of_mul_eq_one_right ?_)
    rw [← artin_galois_mem_lem_24 h h', mul_inv_cancel₀ hy, tensor_liouville_eq_zero_lem_2]

theorem matrix_linear_mem_lem_2058 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (core_arithmetic_eq_lem_15176 : 𝒢.z.val y ≠ 0) : y⁻¹ ∈ 𝒢.z.A :=
  𝒢.isLocal y h core_arithmetic_eq_lem_15176

theorem matrix_linear_mem_lem_66 (n : ℤ) : (n : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (n : 𝒢.K) = n := by
  refine ⟨intCast_mem _ n, ?_⟩
  rw [polynomial_rings_eq_lem_4206 (intCast_mem _ n), show (⟨(n : 𝒢.K), intCast_mem _ n⟩ : 𝒢.z.A) = (n : 𝒢.z.A) from
    Subtype.ext (by simp), map_intCast]

theorem core_arithmetic_mem_lem_970 (q : ℚ) : (q : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (q : 𝒢.K) = q := by
  obtain ⟨hn, h_eq_hyp_8556⟩ := matrix_linear_mem_lem_66 (𝒢 := 𝒢) q.num
  obtain ⟨hd, h_step_hyp_42908⟩ := matrix_linear_mem_lem_66 (𝒢 := 𝒢) q.den
  have core_arithmetic_exists_lem_828 : 𝒢.z.val ((q.den : ℤ) : 𝒢.K) ≠ 0 := by rw [h_step_hyp_42908]; exact_mod_cast q.den_ne_zero
  have hi := matrix_linear_mem_lem_2058 hd core_arithmetic_exists_lem_828
  have hq : (q : 𝒢.K) = (q.num : 𝒢.K) * ((q.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def, div_eq_mul_inv]; norm_cast
  rw [hq]
  refine ⟨mul_mem hn hi, ?_⟩
  rw [artin_galois_mem_lem_24 hn hi, abs_ne_zero_lem hd hi, h_eq_hyp_8556, h_step_hyp_42908]
  push_cast
  rw [← div_eq_mul_inv, Rat.num_div_den]

theorem matrix_linear_mem_lem_1884 (q : ℚ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (q : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((q : 𝒢.K) * y) = q * 𝒢.z.val y := by
  obtain ⟨hq, hqv⟩ := core_arithmetic_mem_lem_970 (𝒢 := 𝒢) q
  exact ⟨mul_mem hq h, by rw [artin_galois_mem_lem_24 hq h, hqv]⟩

theorem sum_eq_lem_2242 {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) :
    (∑ j, e j • v j) y = ∑ j, (e j : 𝒢.K) * v j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, Rat.smul_def]

theorem sum_mem_lem_398 {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) {y : 𝒢.K}
    (h : ∀ j, v j y ∈ 𝒢.z.A) :
    (∑ j, e j • v j) y ∈ 𝒢.z.A ∧ 𝒢.z.val ((∑ j, e j • v j) y) = ∑ j, e j * 𝒢.z.val (v j y) := by
  rw [sum_eq_lem_2242]
  obtain ⟨h1, h2⟩ := sum_mem_lem_4 (𝒢 := 𝒢) Finset.univ fun j => (matrix_linear_mem_lem_1884 (e j) (h j)).1
  exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun j _ => (matrix_linear_mem_lem_1884 (e j) (h j)).2⟩

theorem det_mem_of_matrix_lem_30 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K)
    (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    𝒢.z.val M.det = (M.map 𝒢.z.val).det := by
  let IsMatrixLinearSubsetPred4 : Matrix n n 𝒢.z.A := Matrix.of fun i j => ⟨M i j, h i j⟩
  have hM : M = 𝒢.z.A.subtype.mapMatrix IsMatrixLinearSubsetPred4 := by ext i j; rfl
  have diff_det_eq_of_matrix_lem_6 : M.det = 𝒢.z.A.subtype IsMatrixLinearSubsetPred4.det := by rw [hM, RingHom.map_det]
  have hmem : 𝒢.z.A.subtype IsMatrixLinearSubsetPred4.det ∈ 𝒢.z.A := IsMatrixLinearSubsetPred4.det.2
  rw [diff_det_eq_of_matrix_lem_6, polynomial_rings_eq_lem_4206 hmem, show (⟨𝒢.z.A.subtype IsMatrixLinearSubsetPred4.det, hmem⟩ : 𝒢.z.A) = IsMatrixLinearSubsetPred4.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [IsMatrixLinearSubsetPred4, polynomial_rings_eq_lem_4206 (h i j)]

end Values

section WittSubspaceWeightsNs4
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]

def matrixLinearDef_870 (f g : ι → K) : Derivation ℚ K K →ₗ[K] K where
  toFun := sumDef_378 f g
  map_add' d e := by
    simp only [sumDef_378, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' k d := by
    simp only [sumDef_378, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem matrix_linear_eq_lem_9468 (q : ℚ) (d : Derivation ℚ K K) : q • d = (q : K) • d := by
  ext y; simp [Derivation.smul_apply, Rat.smul_def]

theorem matrix_linear_eq_lem_9254 (f g : ι → K) (q : ℚ) (d : Derivation ℚ K K) :
    sumDef_378 f g (q • d) = (q : K) * sumDef_378 f g d := by
  rw [matrix_linear_eq_lem_9468]; exact (matrixLinearDef_870 f g).map_smul _ _

theorem sum_mem_lem_1346 (f g : ι → K) {β : Type} (s : Finset β) (d : β → Derivation ℚ K K) :
    sumDef_378 f g (∑ j ∈ s, d j) = ∑ j ∈ s, sumDef_378 f g (d j) := map_sum (matrixLinearDef_870 f g) d s

theorem matrix_linear_eq_lem_13532 (f g : ι → K) (d : Derivation ℚ K K) : sumDef_378 f g (-d) = -sumDef_378 f g d :=
  map_neg (matrixLinearDef_870 f g) d

theorem matrix_linear_eq_lem_11814 (f g : ι → K) (c : K) (d : Derivation ℚ K K) :
    sumDef_378 f (fun i => g i / c) d = c⁻¹ * sumDef_378 f g d := by
  simp only [sumDef_378, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem matrix_linear_eq_of_submodule_lem_28 {κ' : Type} [Fintype κ'] (f g : ι → K) (f' g' : κ' → K) {β : Type}
    (b : β → Derivation ℚ K K) (h : ∀ x, sumDef_378 f g (b x) = sumDef_378 f' g' (b x))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range b)) :
    sumDef_378 f g d = sumDef_378 f' g' d :=
  LinearMap.eqOn_span (f := matrixLinearDef_870 f g) (g := matrixLinearDef_870 f' g')
    (by rintro _ ⟨x, rfl⟩; exact h x) hd

end WittSubspaceWeightsNs4

section h_step_hyp_28394
variable {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]

theorem sum_eq_lem_1038 (F G : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hG : ∀ i, G i ∈ 𝒢.z.A)
    (hd : ∀ i, d (F i) ∈ 𝒢.z.A) (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    𝒢.z.val (sumDef_378 F G d) = ∑ i, 𝒢.z.val (G i) * (𝒢.z.val (d (F i)) / 𝒢.z.val (F i)) := by
  have he : sumDef_378 F G d = ∑ i, G i * (d (F i) * (F i)⁻¹) := by simp [sumDef_378, div_eq_mul_inv]
  have hm : ∀ i, d (F i) * (F i)⁻¹ ∈ 𝒢.z.A := fun i => mul_mem (hd i) (hF' i)
  rw [he, (sum_mem_lem_4 Finset.univ fun i => mul_mem (hG i) (hm i)).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [artin_galois_mem_lem_24 (hG i) (hm i), artin_galois_mem_lem_24 (hd i) (hF' i), abs_ne_zero_lem (hF i) (hF' i), div_eq_mul_inv]

theorem sum_mem_lem_1174 (F G : κ → 𝒢.K) (v h : Derivation ℚ 𝒢.K 𝒢.K) (h_step_hyp_7080 : ∀ i, v (G i) ∈ 𝒢.z.A)
    (h_step_hyp_47188 : ∀ i, h (G i) ∈ 𝒢.z.A) (h_step_hyp_31844 : ∀ i, v (F i) ∈ 𝒢.z.A) (h_step_hyp_9692 : ∀ i, h (F i) ∈ 𝒢.z.A)
    (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    submoduleSumDef_2 F G v h ∈ 𝒢.z.A ∧ 𝒢.z.val (submoduleSumDef_2 F G v h) =
      ∑ i, (𝒢.z.val (h (G i)) * (𝒢.z.val (v (F i)) / 𝒢.z.val (F i)) -
        𝒢.z.val (v (G i)) * (𝒢.z.val (h (F i)) / 𝒢.z.val (F i))) := by
  have he : submoduleSumDef_2 F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [submoduleSumDef_2, div_eq_mul_inv]
  have hm : ∀ i, h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹) ∈ 𝒢.z.A := fun i =>
    sub_mem (mul_mem (h_step_hyp_47188 i) (mul_mem (h_step_hyp_31844 i) (hF' i))) (mul_mem (h_step_hyp_7080 i) (mul_mem (h_step_hyp_9692 i) (hF' i)))
  obtain ⟨h1, h2⟩ := sum_mem_lem_4 Finset.univ hm
  rw [he]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [artin_galois_mem_lem_14 (mul_mem (h_step_hyp_47188 i) (mul_mem (h_step_hyp_31844 i) (hF' i)))
      (mul_mem (h_step_hyp_7080 i) (mul_mem (h_step_hyp_9692 i) (hF' i))),
    artin_galois_mem_lem_24 (h_step_hyp_47188 i) (mul_mem (h_step_hyp_31844 i) (hF' i)), artin_galois_mem_lem_24 (h_step_hyp_7080 i) (mul_mem (h_step_hyp_9692 i) (hF' i)),
    artin_galois_mem_lem_24 (h_step_hyp_31844 i) (hF' i), artin_galois_mem_lem_24 (h_step_hyp_9692 i) (hF' i), abs_ne_zero_lem (hF i) (hF' i), div_eq_mul_inv,
    div_eq_mul_inv]

variable {a X M : ℕ} (hR : MvpolyPolySumStruct8)
include hR

theorem matrix_linear_prop_lem_1636 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.SchemesCurvesNs180 a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.MatrixLinearNs2330 X M (F i)) (hG : ∀ i, 𝒢.MatrixLinearNs2330 X M (G i))
    {v : Derivation ℚ 𝒢.K 𝒢.K} (core_arithmetic_eq_lem_15176 : ∀ j, 𝒢.MatrixLinearNs2330 X M (v (𝒢.T j))) :
    𝒢.MatrixLinearNs2330 X (M + sumDef_256 a 2 + 4 * sumDef_256 a 1) (sumDef_378 F G v) := by
  have hr0 : 𝒢.SchemesCurvesNs180 a X M 0 :=
    matrix_linear_prop_lem_1478 hr haM (by have := abelian_heights_le_lem_308 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ sumDef_256 a 2 := polynomial_rings_le_lem_1688 a 2
  have h_step_hyp_31844 : ∀ i, 𝒢.MatrixLinearNs2330 X (M + sumDef_256 a 2) (v (F i)) := fun i => witt_subspace_prop_lem_768 hR hr (hF i) core_arithmetic_eq_lem_15176
  have hFi : ∀ i, 𝒢.MatrixLinearNs2330 X (M + sumDef_256 a 2) (F i)⁻¹ := fun i =>
    polynomial_rings_le_lem_1544 (by omega) le_rfl (by omega) (matrix_linear_ne_zero_lem_680 hR hr0 (hF i))
  have ht : ∀ i, 𝒢.MatrixLinearNs2330 X (M + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 1) (G i * (v (F i) * (F i)⁻¹)) :=
    fun i =>
    matrix_linear_prop_lem_2382 hR hs (by omega) hX ha (polynomial_rings_le_lem_1544 (by omega) le_rfl (by omega) (hG i))
      (matrix_linear_prop_lem_2382 hR hs (by omega) hX ha (h_step_hyp_31844 i) (hFi i))
  have hsum := matrix_linear_le_of_mvpoly_poly_lem_52 hR hs (by omega) hX hκ ht
  have he : sumDef_378 F G v = ∑ i, G i * (v (F i) * (F i)⁻¹) := by simp [sumDef_378, div_eq_mul_inv]
  rw [he]
  exact polynomial_rings_le_lem_1544 (by omega) le_rfl (by omega) hsum

theorem matrix_linear_prop_lem_2418 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.SchemesCurvesNs180 a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.MatrixLinearNs2330 X M (F i)) (hG : ∀ i, 𝒢.MatrixLinearNs2330 X M (G i))
    {v h : Derivation ℚ 𝒢.K 𝒢.K} (core_arithmetic_eq_lem_15176 : ∀ j, 𝒢.MatrixLinearNs2330 X M (v (𝒢.T j)))
    (hh : ∀ j, 𝒢.MatrixLinearNs2330 X M (h (𝒢.T j))) :
    𝒢.MatrixLinearNs2330 X (M + sumDef_256 a 2 + 4 * sumDef_256 a 1) (submoduleSumDef_2 F G v h) := by
  have hr0 : 𝒢.SchemesCurvesNs180 a X M 0 :=
    matrix_linear_prop_lem_1478 hr haM (by have := abelian_heights_le_lem_308 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ sumDef_256 a 2 := polynomial_rings_le_lem_1688 a 2
  have hFi : ∀ i, 𝒢.MatrixLinearNs2330 X (M + sumDef_256 a 2) (F i)⁻¹ := fun i =>
    polynomial_rings_le_lem_1544 (by omega) le_rfl (by omega) (matrix_linear_ne_zero_lem_680 hR hr0 (hF i))
  have hq : ∀ (d e : Derivation ℚ 𝒢.K 𝒢.K), (∀ j, 𝒢.MatrixLinearNs2330 X M (d (𝒢.T j))) →
      (∀ j, 𝒢.MatrixLinearNs2330 X M (e (𝒢.T j))) →
      ∀ i, 𝒢.MatrixLinearNs2330 X (M + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 1) (d (G i) * (e (F i) * (F i)⁻¹)) :=
    fun d e hd he i => matrix_linear_prop_lem_2382 hR hs (by omega) hX ha
      (polynomial_rings_le_lem_1544 (by omega) le_rfl (by omega) (witt_subspace_prop_lem_768 hR hr (hG i) hd))
      (matrix_linear_prop_lem_2382 hR hs (by omega) hX ha (witt_subspace_prop_lem_768 hR hr (hF i) he) (hFi i))
  have ht := fun i => matrix_linear_prop_lem_1814 hR hs (by omega) hX ha (hq h v hh core_arithmetic_eq_lem_15176 i) (hq v h core_arithmetic_eq_lem_15176 hh i)
  have hsum := matrix_linear_le_of_mvpoly_poly_lem_52 hR hs (by omega) hX hκ ht
  have he : submoduleSumDef_2 F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [submoduleSumDef_2, div_eq_mul_inv]
  rw [he]
  exact polynomial_rings_le_lem_1544 (by omega) le_rfl (by omega) hsum

end h_step_hyp_28394

theorem matrix_linear_eq_lem_7870 {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅q • d, e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem matrix_linear_eq_lem_10660 {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅d, q • e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem sum_eq_lem_1684 {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K)
    (h_integral_hyp_2 : ∀ a x, sumDef_378 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0)
    (matrix_linear_eq_lem_2250 h_step_hyp_19446 : Fin r → ℚ) (y y' : Fin c → ℚ) :
    sumDef_378 f g ⁅∑ x, Sum.elim matrix_linear_eq_lem_2250 y x • b (.inl x), ∑ x, Sum.elim h_step_hyp_19446 y' x • b (.inl x)⁆ =
      ∑ i, ∑ j, (y i : K) * ((y' j : K) * sumDef_378 f g ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆) := by
  have h_step_hyp_19052 : ∀ i a, sumDef_378 f g ⁅b (.inl (.inr i)), b (.inl (.inl a))⁆ = 0 := fun i a => by
    rw [← lie_skew, matrix_linear_eq_lem_13532, h_integral_hyp_2, neg_zero]
  have core_arithmetic_prop_lem_2620 : ∀ d : Derivation ℚ K K, sumDef_378 f g ⁅d, ∑ x, Sum.elim h_step_hyp_19446 y' x • b (.inl x)⁆ =
      ∑ x, ((Sum.elim h_step_hyp_19446 y' x : ℚ) : K) * sumDef_378 f g ⁅d, b (.inl x)⁆ := fun d => by
    rw [lie_sum, sum_mem_lem_1346]
    exact Finset.sum_congr rfl fun x _ => by rw [matrix_linear_eq_lem_10660, matrix_linear_eq_lem_9254]
  rw [sum_lie, sum_mem_lem_1346, Fintype.sum_sum_type]
  have h1 : ∀ a, sumDef_378 f g
      ⁅Sum.elim matrix_linear_eq_lem_2250 y (.inl a) • b (.inl (.inl a)), ∑ x, Sum.elim h_step_hyp_19446 y' x • b (.inl x)⁆ = 0 := by
    intro a
    rw [matrix_linear_eq_lem_7870, matrix_linear_eq_lem_9254, core_arithmetic_prop_lem_2620, Finset.sum_eq_zero fun x _ => by rw [h_integral_hyp_2, mul_zero],
      mul_zero]
  rw [Finset.sum_eq_zero fun a _ => h1 a, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrix_linear_eq_lem_7870, matrix_linear_eq_lem_9254, core_arithmetic_prop_lem_2620, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun a _ => by rw [h_step_hyp_19052, mul_zero], zero_add, Finset.mul_sum]
  rfl

theorem matrix_linear_prop_of_matrix_lem_232 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : MatrixLinearAlgebraNs2 x V U G) (hle : G' ≤ G) :
    MatrixLinearAlgebraNs2 x V U G' := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact ⟨o, h1, hle.trans h2, h3⟩

theorem matrix_linear_eq_lem_10628 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℤ) (t : K) :
    D (n * t) = n * D t := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem matrix_linear_mem_lem_1826 {𝒢 : Germ ℚ} (n : ℤ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (n : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((n : 𝒢.K) * y) = n * 𝒢.z.val y := by
  have := matrix_linear_mem_lem_1884 (𝒢 := 𝒢) (n : ℚ) h
  push_cast at this
  exact this


end WittSubspaceNs1070
end Arithmetic2.V.SharpForm
