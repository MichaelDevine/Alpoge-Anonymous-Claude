import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq
import Proofs.MatrixLinear.BaseChangeMatrixLinear54
import Proofs.MatrixLinear.MatrixLinearNs46SuppCoeffAbs
import Proofs.PolynomialRings.PolynomialRingsConstructConstructionMvpolyPolySum
import Proofs.PolynomialRings.PolynomialRingsNs1432PolynomialRingsMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs3860CoreArithmeticLe

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
open HahnSeries (single)
open PolynomialRingsConstructionNs PolynomialRingsNs1432

variable {R : Type} [CommRing R]

private def polynomial_rings_mem_of_has_deriv_deriv_lem (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R) : CoreArithmeticNs2430 R g :=
  ⟨S, IsCoeffSumEqZeroPred2 g (ArtinGaloisStruct12 hF hP g S t x)⟩

private theorem polynomial_rings_prop_lem_1870 {R' : Type} [CommRing R'] {g : ℕ} {C : CoreArithmeticNs2430 R g} (hC : C.IsCoreArithmeticPropPred16) (ρ : R →+* R') :
    (C.map ρ).IsCoreArithmeticPropPred16 := by
  obtain ⟨⟨h0, val_fld_2332, h2g⟩, hchain, polynomial_rings_le_of_mvpoly_poly_lem_152, h_step_hyp_34514⟩ := hC
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · show (C.f 0).map ρ = 1
    rw [h0, ← BaseChange.matrix_linear_eq_lem_210, map_one]
  · show (C.f j).map ρ = 0
    rw [val_fld_2332 j hj, ← BaseChange.matrix_linear_eq_lem_210, map_zero]
  · show (C.f (2 * g)).map ρ = _
    rw [h2g, BaseChange.deriv_coeff_lt_lem_10, map_one]
  · obtain ⟨hm, F, hF⟩ := hchain j hj
    exact ⟨polynomial_rings_prop_lem_1792 ρ hm, _, mvpoly_poly_prop_lem_234 ρ hF⟩
  · obtain ⟨hm, F, hF⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 h hh
    have e : (C.map ρ).f (2 * g + 1) + (C.map ρ).f h = (C.f (2 * g + 1) + C.f h).map ρ := by
      rw [← BaseChange.matrix_linear_eq_lem_210, map_add]; rfl
    rw [e]
    exact ⟨polynomial_rings_prop_lem_1792 ρ hm, _, mvpoly_poly_prop_lem_234 ρ hF⟩
  · show (C.f j).map ρ = (C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ - ∑ l ∈ Finset.range j,
      ((C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ
    rw [h_step_hyp_34514 j hj]
    simp only [← BaseChange.matrix_linear_eq_lem_210, map_sub, map_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [BaseChange.matrix_linear_eq_lem_210, BaseChange.matrix_linear_eq_lem_216, ← map_mul, BaseChange.matrix_linear_eq_lem_210,
      HahnSeries.map_coeff]
    rfl


private theorem polynomial_rings_prop_lem_1186 (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) {g : ℕ} {S : Finset ℕ} {t : R} (x : ℕ × ℤ → R)
    (hg : 0 < g) (hS : IsCardLePred18 g S) (ht : small g * t = 1) : (polynomial_rings_mem_of_has_deriv_deriv_lem hF hP g S t x).IsCoreArithmeticPropPred16 := by
  have hf : ∀ j ≤ 4 * g + 1, (polynomial_rings_mem_of_has_deriv_deriv_lem hF hP g S t x).f j = ArtinGaloisStruct12 hF hP g S t x j :=
    fun j hj => coeff_sum_eq_zero_lem_12 _ hj
  have IsSumExistsPred28 : ∀ j, 2 * g ≤ j → j ≤ 4 * g + 1 → (polynomial_rings_mem_of_has_deriv_deriv_lem hF hP g S t x).f j = log_card_sum_le_lem hF hP g t x (j - 2 * g) := by
    intro j h1 h2
    have h_mem_hyp_3684 : j ∉ S := fun h => by have := (hS.2 j h).2; omega
    rw [hf j h2]
    simp [ArtinGaloisStruct12, h_mem_hyp_3684, show j ≠ 0 by omega, show ¬ j < 2 * g by omega]
  have hm0 : CoreArithmeticEchelonNs2 (2 * g) (log_card_sum_le_lem hF hP g t x 0) := by simpa using polynomial_rings_prop_lem_1274 hF hP x hg ht (k := 0) (by omega)
  have hm1 : CoreArithmeticEchelonNs2 (2 * g + 1) (log_card_sum_le_lem hF hP g t x 1) := polynomial_rings_prop_lem_1274 hF hP x hg ht (k := 1) (by omega)
  have hr0 := polynomial_rings_eq_lem_6420 hF hP x hg ht (k := 0) (by omega)
  simp only [add_zero, zero_add] at hr0
  have h2g : (polynomial_rings_mem_of_has_deriv_deriv_lem hF hP g S t x).f (2 * g) = log_card_sum_le_lem hF hP g t x 0 := by
    rw [IsSumExistsPred28 _ le_rfl (by omega), Nat.sub_self]
  have h_mem_hyp_1948 : (polynomial_rings_mem_of_has_deriv_deriv_lem hF hP g S t x).f (2 * g + 1) = log_card_sum_le_lem hF hP g t x 1 := by
    rw [IsSumExistsPred28 _ (by omega) (by omega)]; congr 1; omega
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · rw [hf 0 (by omega)]; simp [ArtinGaloisStruct12]
  · have hj' : j ∈ S := hj
    have := (hS.2 j hj').1
    rw [hf j (by have := (hS.2 j hj').2; omega)]
    simp [ArtinGaloisStruct12, hj', show j ≠ 0 by omega]
  · rw [h2g]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have hk : k ≤ 2 * g := by have := hj.2; omega
    rw [IsSumExistsPred28 (2 * g + k) (by omega) (by omega), IsSumExistsPred28 (2 * g + k + 1) (by omega) (by omega),
      show 2 * g + k - 2 * g = k by omega, show 2 * g + k + 1 - 2 * g = k + 1 by omega]
    exact ⟨polynomial_rings_prop_lem_1274 hF hP x hg ht (k := k + 1) (by omega), _, polynomial_rings_eq_lem_6420 hF hP x hg ht hk⟩
  · rw [h2g, h_mem_hyp_1948]
    by_cases h0 : h = 0
    · subst h0
      rw [hf 0 (by omega)]
      simp only [ArtinGaloisStruct12, ite_true]
      refine ⟨coprime_coeff_ne_zero_lem (by omega) hm1, bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] _, ?_, mvpoly_poly_supp_lt_lem_4 (by omega) (by omega) hr0.2⟩
      rw [aeval_bind₁]
      have e : (fun i => aeval ![log_card_sum_le_lem hF hP g t x 0, log_card_sum_le_lem hF hP g t x 1 + 1]
          (![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] i)) = ![log_card_sum_le_lem hF hP g t x 0, log_card_sum_le_lem hF hP g t x 1] := by
        funext i; fin_cases i <;> simp
      rw [e]; exact hr0.1
    by_cases h_le_hyp_5492 : h ∈ S
    · rw [hf h (by omega)]
      simp only [ArtinGaloisStruct12, h0, h_le_hyp_5492, ite_true, ite_false, add_zero]
      exact ⟨hm1, _, hr0⟩
    · rw [hf h (by omega)]
      simp only [ArtinGaloisStruct12, h0, h_le_hyp_5492, hh, ite_true, ite_false, add_sub_cancel]
      exact ⟨(polynomial_rings_prop_of_coprime_lem hF hP (by omega) (by omega) (coprime_lt_lem_12 _) (polynomial_rings_eq_lem_4670 ht (by omega) (by omega))
        hm0 (coeff_sum_eq_zero_lem_24 _ _ _)).1, _, (polynomial_rings_prop_of_coprime_lem hF hP (by omega) (by omega) (coprime_lt_lem_12 _)
        (polynomial_rings_eq_lem_4670 ht (by omega) (by omega)) hm0 (coeff_sum_eq_zero_lem_24 _ _ _)).2⟩
  · show IsCoeffSumEqZeroPred2 g (ArtinGaloisStruct12 hF hP g S t x) j = IsCoeffSumEqZeroPred2 g (ArtinGaloisStruct12 hF hP g S t x) (2 * g) *
      IsCoeffSumEqZeroPred2 g (ArtinGaloisStruct12 hF hP g S t x) (j - 2 * g) - ∑ l ∈ Finset.range j, (IsCoeffSumEqZeroPred2 g (ArtinGaloisStruct12 hF hP g S t x)
        (2 * g) * IsCoeffSumEqZeroPred2 g (ArtinGaloisStruct12 hF hP g S t x) (j - 2 * g)).coeff (-(l : ℤ)) •
          IsCoeffSumEqZeroPred2 g (ArtinGaloisStruct12 hF hP g S t x) l
    rw [coeff_sum_eq_zero_lem_12 (j := 2 * g) _ (by omega), coeff_sum_mem_lem_40 _ hg hj]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_296 (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) {R' : Type} [CommRing R'] (ρ : R →+* R')
    {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1)
    (hy : CoreArithmeticEchelonNs2 a y) (hu : CoreArithmeticEchelonNs2 b u) {z' : R'⸨X⸩} {F' : MvPolynomial (Fin 2) R'} (hz' : CoreArithmeticEchelonNs2 b z')
    (hF' : IsMvpolyPolySuppEqZeroPred a b (y.map ρ) z' F')
    (hc : ∀ w : ℕ, 1 ≤ w → w ≤ a * b → z'.coeff ((w : ℤ) - b) = ρ (u.coeff ((w : ℤ) - b))) :
    (IsPolynomialRingsLtPred130 hF hP a b ta y u).map ρ = z' := by
  obtain ⟨h_norm_sum_le_hyp_2, hzr⟩ := polynomial_rings_prop_of_coprime_lem hF hP ha hb hab ht hy hu
  have polynomial_rings_eq_lem_5492 := polynomial_rings_prop_of_coprime_lem_6 hF ha hb hab hy hu
  have h_step_hyp_32508 : CoreArithmeticEchelonNs2 a (y.map ρ) := polynomial_rings_prop_lem_1792 ρ hy
  have h1 : IsCoeffMvpolyPolyEqZeroPred a b (y.map ρ) z' (MvPolynomial.map ρ (IsMvpolyPolyCoprimeLtPred hF a b y u)) := by
    refine ((hF R a b y u ha hb hab hy hu).2 _ polynomial_rings_eq_lem_5492).1 R' ρ (y.map ρ) z' h_step_hyp_32508 hz' fun w hw => ⟨by simp, ?_⟩
    rcases Nat.eq_zero_or_pos w with rfl | hw1
    · simp [hz'.1, hu.1]
    · exact hc w hw1 hw
  have h2 : F' = MvPolynomial.map ρ (IsMvpolyPolyCoprimeLtPred hF a b y u) :=
    (hF R' a b (y.map ρ) z' ha hb hab h_step_hyp_32508 hz').1.unique (polynomial_rings_prop_of_mvpoly_poly_lem_684 hF') h1
  have ht' : (a : R') * ρ ta = 1 := by rw [← map_natCast ρ, ← map_mul, ht, map_one]
  exact (hP R' a b (ρ ta) (y.map ρ) _ ha hb ht' h_step_hyp_32508 h1.1).1.unique ⟨polynomial_rings_prop_lem_1792 ρ h_norm_sum_le_hyp_2, mvpoly_poly_prop_lem_234 ρ hzr⟩
    ⟨hz', h2 ▸ hF'⟩

private theorem coeff_sum_mem_lem_42 {R' : Type} [CommRing R'] {g : ℕ} (C' : CoreArithmeticNs2430 R' g) (core_arithmetic_eq_lem_15176 : C'.CoreArithmeticModelNs) {j : ℕ}
    (hj : 4 * g ≤ j) : C'.f j = C'.f (2 * g) * C'.f (j - 2 * g) - ∑ l ∈ Finset.range j,
      (C'.f (2 * g) * C'.f (j - 2 * g)).coeff (-(l : ℤ)) • C'.f l := by
  set P := C'.f (2 * g) * C'.f (j - 2 * g) with hP
  have hmem : P ∈ C'.ring := mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have h_step_hyp_18768 : CoreArithmeticEchelonNs2 j P := by
    have := PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs1716.MatrixLinearNs46.core_arithmetic_prop_lem_2280
      (PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs1716.MatrixLinearNs46.combinatorics_graph_eq_lem_5658 C' core_arithmetic_eq_lem_15176 (le_refl (2 * g)))
      (PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs1716.MatrixLinearNs46.combinatorics_graph_eq_lem_5658 C' core_arithmetic_eq_lem_15176 (show 2 * g ≤ j - 2 * g by omega))
    rwa [show 2 * g + (j - 2 * g) = j by omega] at this
  have matrix_linear_eq_lem_5150 := (PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs1716.MatrixLinearNs46.ideal_prime_iff_of_fin_place_lem_2 C' core_arithmetic_eq_lem_15176 P).1 hmem
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1)), Finset.sum_range_succ, h_step_hyp_18768.1, one_smul]
    at matrix_linear_eq_lem_5150
  · linear_combination -matrix_linear_eq_lem_5150 + hP
  · intro l hl
    simp only [Function.mem_support, ne_eq] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlj
    exact hl (by rw [h_step_hyp_18768.2 _ (by omega), zero_smul])

private theorem polynomial_rings_eq_lem_1492 (hs : PolynomialRingsNs50.WittSubspaceNs56) (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (C' : CoreArithmeticNs2430 R' g) (hd : IsDomain R') (core_arithmetic_eq_lem_15176 : C'.CoreArithmeticModelNs) (hn : C'.PolynomialRingsNs74) (h_step_hyp_30238 : C'.card_le_of_prime_lem_16 = S)
    (hc : ∀ p ∈ matrixLinearDef_1230 g, C'.c p.1 p.2 = ρ (x p)) : (polynomial_rings_mem_of_has_deriv_deriv_lem hF hP g S t x).map ρ = C' := by
  have h_step_hyp_18768 : ∀ j, 2 * g ≤ j → CoreArithmeticEchelonNs2 j (C'.f j) := fun j hj =>
    PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs1716.MatrixLinearNs46.combinatorics_graph_eq_lem_5658 C' core_arithmetic_eq_lem_15176 hj
  have h_eq_hyp_6194 : ∀ j, C'.f j ∈ C'.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hrel : ∀ a b (y z : R'⸨X⸩), 0 < a → 0 < b → a.Coprime b → CoreArithmeticEchelonNs2 a y → CoreArithmeticEchelonNs2 b z → y ∈ C'.ring →
      z ∈ C'.ring → ∃ F, IsMvpolyPolySuppEqZeroPred a b y z F := fun a b y z ha hb hab hy hz hy' hz' =>
    (hs.relation R' a b y z ha hb hab hy hz).2.2.2 g C' hd core_arithmetic_eq_lem_15176 hy' hz'
  have prod_prop_lem : ∀ (j : ℕ) (w : ℤ), j < 4 * g + 2 → -(2 * g : ℤ) ≤ w → w ≤ ((4 * g + 2) ^ 2 : ℕ) →
      C'.c j w = ρ (x (j, w)) := by
    intro j w hj hw1 core_arithmetic_exists_lem_718
    refine hc (j, w) ?_
    simp only [matrixLinearDef_1230, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    push_cast at core_arithmetic_exists_lem_718 ⊢
    exact ⟨hj, hw1, core_arithmetic_exists_lem_718⟩
  have hchain : ∀ k ≤ 2 * g + 1, (log_card_sum_le_lem hF hP g t x k).map ρ = C'.f (2 * g + k) := by
    intro k hk
    induction k with
    | zero => rw [Nat.add_zero, hn.1]; exact BaseChange.deriv_coeff_lt_lem_10 ρ _ 1 |>.trans (by rw [map_one])
    | succ k ih =>
      have ih := ih (by omega)
      have core_arithmetic_exists_lem_758 : 0 < 2 * g + k := by omega
      have hcop : (2 * g + k).Coprime (2 * g + k + 1) :=
        Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
      have hm1 : CoreArithmeticEchelonNs2 (2 * g + k) (C'.f (2 * g + k)) := h_step_hyp_18768 _ (by omega)
      have matrix_linear_eq_zero_lem_508 : CoreArithmeticEchelonNs2 (2 * g + k + 1) (C'.f (2 * g + k + 1)) := h_step_hyp_18768 _ (by omega)
      obtain ⟨F', hF'⟩ := hrel _ _ _ _ core_arithmetic_exists_lem_758 (by omega) hcop hm1 matrix_linear_eq_zero_lem_508 (h_eq_hyp_6194 _) (h_eq_hyp_6194 _)
      rw [← ih] at hF'
      rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
      show (IsPolynomialRingsLtPred130 hF hP (2 * g + k) (2 * g + k + 1) (absDef_396 g t (2 * g + k)) (log_card_sum_le_lem hF hP g t x k)
        (mvpolyPolySumDef_94 (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))).map ρ = _
      refine polynomial_rings_eq_of_mvpoly_poly_lem_296 hF hP ρ core_arithmetic_exists_lem_758 (by omega) hcop (polynomial_rings_eq_lem_4670 ht core_arithmetic_exists_lem_758 (by omega))
        (polynomial_rings_prop_lem_1274 hF hP x hg ht (by omega)) (coeff_sum_eq_zero_lem_24 _ _ _) matrix_linear_eq_zero_lem_508 hF' ?_
      · intro w hw1 core_arithmetic_exists_lem_718
        have hwb : w ≤ (4 * g + 2) ^ 2 := core_arithmetic_exists_lem_718.trans (by nlinarith)
        rw [coeff_eq_lem_210 _ _ _ hw1 hwb]
        exact prod_prop_lem (2 * g + k + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ h, 0 < h → h < 2 * g → h ∉ S →
      (polynomialRingsDef_292 hF hP g t x h).map ρ = C'.f (2 * g + 1) + C'.f h := by
    intro h h0 h2 hS'
    have hh : h ∉ C'.card_le_of_prime_lem_16 := h_step_hyp_30238 ▸ hS'
    have hnot : ∀ i, 2 * g ≤ i → i ∉ C'.card_le_of_prime_lem_16 := fun i hi hi' => by
      have := (core_arithmetic_eq_lem_15176.range i hi').2; omega
    have hz : CoreArithmeticEchelonNs2 (2 * g + 1) (C'.f (2 * g + 1) + C'.f h) := by
      have hm := h_step_hyp_18768 (2 * g + 1) (by omega)
      refine ⟨?_, fun n hn => ?_⟩
      · rw [HahnSeries.coeff_add, hm.1, core_arithmetic_eq_lem_15176.mvpoly_poly_submodule_exists_lem_28 h hh (2 * g + 1) (hnot _ (by omega))]
        simp only [show 2 * g + 1 ≠ h by omega, ↓reduceIte, add_zero]
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
        rw [HahnSeries.coeff_add, hm.2 _ hn, core_arithmetic_eq_lem_15176.mvpoly_poly_submodule_exists_lem_28 h hh i (hnot _ (by omega))]
        simp only [show i ≠ h by omega, ↓reduceIte, add_zero]
    have h_deriv_hyp_28 : 0 < 2 * g := by omega
    have hcop : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    obtain ⟨F', hF'⟩ := hrel _ _ _ _ h_deriv_hyp_28 (by omega) hcop (h_step_hyp_18768 _ le_rfl) hz (h_eq_hyp_6194 _) (add_mem (h_eq_hyp_6194 _) (h_eq_hyp_6194 _))
    have h_step_hyp_49946 := hchain 0 (by omega)
    rw [Nat.add_zero] at h_step_hyp_49946
    rw [← h_step_hyp_49946] at hF'
    refine polynomial_rings_eq_of_mvpoly_poly_lem_296 hF hP ρ h_deriv_hyp_28 (by omega) hcop (polynomial_rings_eq_lem_4670 ht h_deriv_hyp_28 (by omega))
      (polynomial_rings_prop_lem_1274 hF hP x hg ht (k := 0) (by omega)) (coeff_sum_eq_zero_lem_24 _ _ _) hz hF' ?_
    · intro w hw1 core_arithmetic_exists_lem_718
      have hwb : w ≤ (4 * g + 2) ^ 2 := core_arithmetic_exists_lem_718.trans (by nlinarith)
      rw [coeff_eq_lem_210 _ _ _ hw1 hwb, map_add, HahnSeries.coeff_add]
      have e1 := prod_prop_lem (2 * g + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
      have e2 := prod_prop_lem h ((w : ℤ) + h - (2 * g + 1)) (by omega) (by omega)
        (by have : (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast hwb
            omega)
      simp only [CoreArithmeticNs2430.c] at e1 e2
      rw [show (w : ℤ) + h - (2 * g + 1) - (h : ℕ) = (w : ℤ) - ((2 * g + 1 : ℕ) : ℤ) by push_cast; ring] at e2
      rw [e1, e2]
  have core_arithmetic_eq_lem_7230 : ∀ j, (IsCoeffSumEqZeroPred2 g (ArtinGaloisStruct12 hF hP g S t x) j).map ρ = C'.f j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j ≤ 4 * g + 1
    · rw [coeff_sum_eq_zero_lem_12 _ hj]
      unfold ArtinGaloisStruct12
      by_cases h0 : j = 0
      · subst h0; simp only [↓reduceIte]; rw [core_arithmetic_eq_lem_15176.one]; ext n; simp [HahnSeries.coeff_one]
      simp only [h0, ↓reduceIte]
      by_cases h_mem_hyp_3684 : j ∈ S
      · simp only [h_mem_hyp_3684, ↓reduceIte]; rw [core_arithmetic_eq_lem_15176.zero j (h_step_hyp_30238 ▸ h_mem_hyp_3684)]; ext n; simp
      simp only [h_mem_hyp_3684, ↓reduceIte]
      by_cases hj2 : j < 2 * g
      · simp only [hj2, ↓reduceIte]
        rw [← BaseChange.matrix_linear_eq_lem_210, map_sub, BaseChange.matrix_linear_eq_lem_210,
          BaseChange.matrix_linear_eq_lem_210, polynomial_rings_le_of_mvpoly_poly_lem_152 j (by omega) hj2 h_mem_hyp_3684, hchain 1 (by omega)]
        ring
      · simp only [hj2, ↓reduceIte]
        rw [hchain _ (by omega)]
        congr 1; omega
    · replace hj : 4 * g + 1 < j := by omega
      rw [coeff_sum_mem_lem_40 _ hg hj, coeff_sum_mem_lem_42      C' core_arithmetic_eq_lem_15176 (show 4 * g ≤ j by omega), ← BaseChange.matrix_linear_eq_lem_210,
        map_sub, map_mul, map_sum]
      have e2 : BaseChange.matrixLinearDef_54 ρ    (ArtinGaloisStruct12 hF hP g S t x (2 * g)) = C'.f (2 * g) := by
        rw [BaseChange.matrix_linear_eq_lem_210,         ← coeff_sum_eq_zero_lem_12 (ArtinGaloisStruct12 hF hP g S t x) (show 2 * g ≤ 4 * g + 1 by omega)]
        exact ih _ (by omega)
      have matrix_linear_eq_lem_9940 : BaseChange.matrixLinearDef_54 ρ (IsCoeffSumEqZeroPred2 g (ArtinGaloisStruct12 hF hP g S t x) (j - 2 * g)) = C'.f (j - 2 * g) :=
        ih _ (by omega)
      rw [e2, matrix_linear_eq_lem_9940]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [BaseChange.matrix_linear_eq_lem_210, BaseChange.matrix_linear_eq_lem_216, ih l (Finset.mem_range.1 hl), ← HahnSeries.map_coeff,
        ← BaseChange.matrix_linear_eq_lem_210, map_mul,  matrix_linear_eq_lem_9940, BaseChange.matrix_linear_eq_lem_210,
        ← coeff_sum_eq_zero_lem_12 (ArtinGaloisStruct12 hF hP        g S t x) (show 2 * g ≤ 4 * g + 1 by omega), ih _ (by omega)]
  obtain ⟨h_eq_hyp_946, f'⟩ := C'
  simp only at h_step_hyp_30238 core_arithmetic_eq_lem_7230
  subst h_step_hyp_30238
  simp only [polynomial_rings_mem_of_has_deriv_deriv_lem, CoreArithmeticNs2430.map]
  congr 1
  funext j
  exact core_arithmetic_eq_lem_7230 j

section Bounds
open CoreArithmeticNs1008.CoreArithmeticNs3860

private theorem abs_le_lem_2322 (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) (n : ℕ) : ν (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : R) + 1) ≤ ν (n : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

private theorem polynomial_rings_le_lem_166 (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) {g : ℕ} {t : R} (h_le_hyp_4662 : ν t ≤ 2)
    (a : ℕ) : ν (absDef_396 g t a) ≤ 2 ^ ex^[5] g := by
  unfold absDef_396
  have hn : small g / a ≤ small g := Nat.div_le_self _ _
  have hs := core_arithmetic_le_lem_5440 g
  have h5 : 2 * ex^[4] g + 1 ≤ ex^[5] g := by
    rw [Function.iterate_succ_apply']
    exact core_arithmetic_le_lem_1502 _
  have hlt : ex^[5] g < 2 ^ ex^[5] g := Nat.lt_two_pow_self
  have key : ((small g / a : ℕ) : ℝ) * 2 ≤ 2 ^ ex^[5] g := by
    have : (small g / a) * 2 ≤ 2 ^ ex^[5] g := by omega
    exact_mod_cast this
  calc ν (((small g / a : ℕ) : R) * t) ≤ ν ((small g / a : ℕ) : R) * ν t := map_mul_le_mul ν _ _
    _ ≤ ((small g / a : ℕ) : ℝ) * 2 :=
      mul_le_mul (abs_le_lem_2322 ν h1 _) h_le_hyp_4662 (apply_nonneg ν _) (Nat.cast_nonneg _)
    _ ≤ 2 ^ ex^[5] g := key

private theorem artin_galois_le_lem_50 (hb : IsLogExpLePred10) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : AbelianHeightsNs314 ν s y)
    (hs : s ≤ s') : AbelianHeightsNs314 ν s' y :=
  ((hb R ν h1).2.1 s y h).1 s' hs

private theorem matrix_eq_lem_338 (hb : IsLogExpLePred10) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩} (hs : 1 ≤ s)
    (hy : AbelianHeightsNs314 ν s y) (hz : AbelianHeightsNs314 ν s z) : AbelianHeightsNs314 ν (2 * s) (y - z) := by
  have hz' : AbelianHeightsNs314 ν s (-z) := ((hb R ν h1).2.1 s z hz).2.1
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ 2 ^ s := by
    simp only [Finset.card_univ, Fintype.card_fin]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have := (hb R ν h1).2.2.1 (Fin 2) Finset.univ ![y, -z] s hcard (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using this

private theorem polynomial_rings_prop_lem_214 (hb : IsLogExpLePred10) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {b M s : ℕ} (c : ℕ → R)
    (hbs : b ≤ s) (hM : M + 1 ≤ 2 ^ s) (hc : ∀ w, ν (c w) ≤ 2 ^ s) : AbelianHeightsNs314 ν (2 * s) (mvpolyPolySumDef_94 b M c) := by
  unfold mvpolyPolySumDef_94
  refine (hb R ν h1).2.2.1 ℕ (Finset.range (M + 1)) _ s (by simpa using hM) fun w _ => ?_
  refine (hb R ν h1).1 s _ _ (by omega) ?_
  split_ifs
  · exact h1.trans (one_le_pow₀ (by norm_num))
  · exact hc w

private theorem polynomial_rings_prop_of_coprime_lem_8 (hb : IsLogExpLePred10) (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) {a b : ℕ} {ta : R} {y u : R⸨X⸩}
    (ha : 0 < a) (hb' : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : CoreArithmeticEchelonNs2 a y) (hu : CoreArithmeticEchelonNs2 b u)
    {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} (habs : a * b ≤ s) (primeSpectrumIdealPrimeDef : ν ta ≤ 2 ^ s) (core_arithmetic_eq_lem_9086 : AbelianHeightsNs314 ν s y)
    (hus : AbelianHeightsNs314 ν s u) : AbelianHeightsNs314 ν (ex^[6] s) (IsPolynomialRingsLtPred130 hF hP a b ta y u) := by
  have sumDef_264 := polynomial_rings_prop_of_coprime_lem_6 hF ha hb' hab hy hu
  have hcoeff := ((hF R a b y u ha hb' hab hy hu).2 _ sumDef_264).2.2 ν s h1 core_arithmetic_eq_lem_9086 hus habs
  have hspec := polynomial_rings_prop_of_coprime_lem hF hP ha hb' hab ht hy hu
  have hle : s ≤ ex^[3] s := le_trans (Nat.le_add_left s 3) (abs_le_lem_604 3 s)
  have := (hP R a b ta y (IsMvpolyPolyCoprimeLtPred hF a b y u) ha hb' ht hy sumDef_264.1).2 _ ν (ex^[3] s) hspec.1 hspec.2 h1
    (primeSpectrumIdealPrimeDef.trans (pow_le_pow_right₀ (by norm_num) hle)) (artin_galois_le_lem_50 hb h1 core_arithmetic_eq_lem_9086 hle) (habs.trans hle) hcoeff
  rwa [show 6 = 3 + 3 from rfl, Function.iterate_add_apply]

private theorem polynomial_rings_prop_lem_652 (hb : IsLogExpLePred10) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {g b : ℕ} (c : ℕ → R)
    (hbg : b ≤ 4 * g + 2) (hc : ∀ w, ν (c w) ≤ 4) : AbelianHeightsNs314 ν (ex^[3] g) (mvpolyPolySumDef_94 b ((4 * g + 2) ^ 2) c) := by
  have hsq := core_arithmetic_le_lem_5834 g
  have ideal_mem_lem_130 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have IsSumExistsPred28 : 2 ≤ ex^[2] g := le_trans (by omega) (abs_le_lem_604 2 g)
  have deriv_coeff_nat_deg_le_lem_6 : ex^[2] g < 2 ^ ex^[2] g := Nat.lt_two_pow_self
  refine artin_galois_le_lem_50 hb h1 (polynomial_rings_prop_lem_214 hb h1 (s := ex^[2] g) c (by omega) (by omega) fun w => ?_) ?_
  · calc ν (c w) ≤ 4 := hc w
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ex^[2] g := pow_le_pow_right₀ (by norm_num) IsSumExistsPred28
  · rw [Function.iterate_succ_apply' ex 2 g]
    have := core_arithmetic_le_lem_1502 (ex^[2] g)
    omega

private theorem polynomial_rings_prop_lem_408 (hb : IsLogExpLePred10) (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) {g : ℕ} {t : R} {x : ℕ × ℤ → R} (hg : 0 < g)
    (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (h_le_hyp_4662 : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) {k : ℕ}
    (hk : k ≤ 2 * g + 1) : AbelianHeightsNs314 ν (ex^[6 * k + 7] g) (log_card_sum_le_lem hF hP g t x k) := by
  induction k with
  | zero =>
    have : 2 * g + 1 ≤ ex^[7] g := (core_arithmetic_le_lem_1502 g).trans (core_arithmetic_le_lem_6758 (by norm_num : 1 ≤ 7) g)
    refine (hb R ν h1).1 _ _ _ ?_ (h1.trans (one_le_pow₀ (by norm_num)))
    simp only [Nat.mul_zero, Nat.zero_add]
    push_cast
    omega
  | succ k ih =>
    have hsq := core_arithmetic_le_lem_5834 g
    have hA : ex^[3] g ≤ ex^[6 * k + 7] g := core_arithmetic_le_lem_6758 (by omega) g
    have h2 : ex^[2] g ≤ ex^[6 * k + 7] g := core_arithmetic_le_lem_6758 (by omega) g
    have h5 : ex^[5] g ≤ ex^[6 * k + 7] g := core_arithmetic_le_lem_6758 (by omega) g
    have matrix_linear_eq_of_mvpoly_poly_lem_444 := polynomial_rings_prop_lem_652 hb h1 (g := g) (b := 2 * g + k + 1) (fun w => x (2 * g + k + 1, w))
      (by omega) fun w => (hx _).trans (by norm_num)
    have hab : (2 * g + k) * (2 * g + k + 1) ≤ ex^[6 * k + 7] g :=
      calc (2 * g + k) * (2 * g + k + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
        _ = (4 * g + 2) ^ 2 := (pow_two _).symm
        _ ≤ ex^[6 * k + 7] g := hsq.trans h2
    have witt_subspace_prop_of_mvpoly_poly_lem_138 := polynomial_rings_prop_of_coprime_lem_8 hb hF hP (a := 2 * g + k) (b := 2 * g + k + 1) (by omega) (by omega)
      (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (polynomial_rings_eq_lem_4670 ht (by omega) (by omega))
      (polynomial_rings_prop_lem_1274 hF hP x hg ht (by omega)) (coeff_sum_eq_zero_lem_24 _ _ _) h1 hab
      ((polynomial_rings_le_lem_166 ν h1 h_le_hyp_4662 _).trans (pow_le_pow_right₀ (by norm_num) h5)) (ih (by omega))
      (artin_galois_le_lem_50 hb h1 matrix_linear_eq_of_mvpoly_poly_lem_444 hA)
    rw [show 6 * (k + 1) + 7 = 6 + (6 * k + 7) by ring, Function.iterate_add_apply]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138

private theorem polynomial_rings_prop_lem_522 (hb : IsLogExpLePred10) (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) {g : ℕ} {t : R} {x : ℕ × ℤ → R}
    (hg : 0 < g) (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (h_le_hyp_4662 : ν t ≤ 2)
    (hx : ∀ p, ν (x p) ≤ 2) (h : ℕ) :
    AbelianHeightsNs314 ν (ex^[14] g) (polynomialRingsDef_292 hF hP g t x h - log_card_sum_le_lem hF hP g t x 1) := by
  have hsq := core_arithmetic_le_lem_5834 g
  have h0 := polynomial_rings_prop_lem_408 hb hF hP hg ht h1 h_le_hyp_4662 hx (k := 0) (by omega)
  have h_eq_hyp_8490 := polynomial_rings_prop_lem_408 hb hF hP hg ht h1 h_le_hyp_4662 hx (k := 1) (by omega)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := polynomial_rings_prop_lem_652 hb h1 (g := g) (b := 2 * g + 1)
    (fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1))) (by omega) fun w =>
      (map_add_le_add ν _ _).trans (by linarith [hx (2 * g + 1, w), hx (h, (w : ℤ) + h - (2 * g + 1))])
  have hab : 2 * g * (2 * g + 1) ≤ ex^[7] g :=
    calc 2 * g * (2 * g + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (4 * g + 2) ^ 2 := (pow_two _).symm
      _ ≤ ex^[7] g := hsq.trans (core_arithmetic_le_lem_6758 (by norm_num) g)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := polynomial_rings_prop_of_coprime_lem_8 hb hF hP (a := 2 * g) (b := 2 * g + 1) (by omega) (by omega)
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (polynomial_rings_eq_lem_4670 ht (by omega) (by omega))
    (polynomial_rings_prop_lem_1274 hF hP x hg ht (k := 0) (by omega)) (coeff_sum_eq_zero_lem_24 _ _ _) h1 hab
    ((polynomial_rings_le_lem_166 ν h1 h_le_hyp_4662 _).trans (pow_le_pow_right₀ (by norm_num) (core_arithmetic_le_lem_6758 (by omega) g)))
    h0 (artin_galois_le_lem_50 hb h1 matrix_linear_eq_of_mvpoly_poly_lem_444 (core_arithmetic_le_lem_6758 (by omega) g))
  have h_coeff_eq_hyp_52 : AbelianHeightsNs314 ν (ex^[13] g) (polynomialRingsDef_292 hF hP g t x h) := by
    rw [show 13 = 6 + 7 from rfl, Function.iterate_add_apply]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138
  have hs : 1 ≤ ex^[13] g := le_trans (by omega) (abs_le_lem_604 13 g)
  refine artin_galois_le_lem_50 hb h1 (matrix_eq_lem_338 hb h1 hs h_coeff_eq_hyp_52 h_eq_hyp_8490) ?_
  rw [Function.iterate_succ_apply' ex 13 g]
  have := core_arithmetic_le_lem_1502 (ex^[13] g)
  omega

private theorem polynomial_rings_prop_lem_1282 (hb : IsLogExpLePred10) (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) (ν : RingSeminorm R) (h1 : ν 1 ≤ 1)
    (h_le_hyp_4662 : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) (j : ℕ) :
    AbelianHeightsNs314 ν (ex^[20 * (g + j + 1)] g) ((polynomial_rings_mem_of_has_deriv_deriv_lem hF hP g S t x).f j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  show AbelianHeightsNs314 ν _ (IsCoeffSumEqZeroPred2 g (ArtinGaloisStruct12 hF hP g S t x) j)
  by_cases hj : j ≤ 4 * g + 1
  · rw [coeff_sum_eq_zero_lem_12 _ hj]
    unfold ArtinGaloisStruct12
    split_ifs with h0 h_mem_hyp_3684 polynomial_rings_le_of_mvpoly_poly_lem_152
    · rw [← HahnSeries.single_zero_one]
      exact (hb R ν h1).1 _ _ _ (by simp) (h1.trans (one_le_pow₀ (by norm_num)))
    · refine ⟨fun n _ => by simp, fun w => ?_⟩
      simp only [HahnSeries.coeff_zero, map_zero]
      positivity
    · exact artin_galois_le_lem_50 hb h1 (polynomial_rings_prop_lem_522 hb hF hP hg ht h1 h_le_hyp_4662 hx j) (core_arithmetic_le_lem_6758 (by omega) g)
    · exact artin_galois_le_lem_50 hb h1 (polynomial_rings_prop_lem_408 hb hF hP hg ht h1 h_le_hyp_4662 hx (k := j - 2 * g) (by omega))
        (core_arithmetic_le_lem_6758 (by omega) g)
  · rw [coeff_sum_mem_lem_40 _ hg (by omega)]
    set B := ArtinGaloisStruct12 hF hP g S t x
    set S' := ex^[20 * (g + j)] g with hS'
    have hT : ∀ l < j, AbelianHeightsNs314 ν S' (IsCoeffSumEqZeroPred2 g B l) := fun l hl =>
      artin_galois_le_lem_50 hb h1 (ih l hl) (core_arithmetic_le_lem_6758 (by omega) g)
    have val_fld_2436 : AbelianHeightsNs314 ν S' (B (2 * g)) := by
      rw [← coeff_sum_eq_zero_lem_12 B (by omega : 2 * g ≤ 4 * g + 1)]
      exact hT _ (by omega)
    have hP' : AbelianHeightsNs314 ν (2 * S' + 1) (B (2 * g) * IsCoeffSumEqZeroPred2 g B (j - 2 * g)) :=
      ((hb R ν h1).2.1 S' _ val_fld_2436).2.2.2.2.1 _ (hT _ (by omega))
    set CoreArithmeticNs2740 := ex (2 * S' + 1) with hS2
    have h_step_hyp_40776 : ∀ l : ℕ, ν ((B (2 * g) * IsCoeffSumEqZeroPred2 g B (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ CoreArithmeticNs2740 := fun l =>
      ((hb R ν h1).2.1 _ _ hP').2.2.2.2.2 _ (by omega)
    have hlt := core_arithmetic_lt_lem_710 (2 * S' + 1)
    have h_le_hyp_12002 : S' ≤ CoreArithmeticNs2740 := by omega
    have h_abs_hyp_36 : ∀ l ∈ Finset.range j, AbelianHeightsNs314 ν (2 * CoreArithmeticNs2740)
        ((B (2 * g) * IsCoeffSumEqZeroPred2 g B (j - 2 * g)).coeff (-(l : ℤ)) • IsCoeffSumEqZeroPred2 g B l) := fun l hl =>
      ((hb R ν h1).2.1 CoreArithmeticNs2740 _ (artin_galois_le_lem_50 hb h1 (hT l (Finset.mem_range.1 hl)) h_le_hyp_12002)).2.2.2.1 _ (h_step_hyp_40776 l)
    have h_le_hyp_9264 : j ≤ S' := le_trans (by omega) (abs_le_lem_604 (20 * (g + j)) g)
    have deriv_coeff_nat_deg_le_lem_6 : 2 * CoreArithmeticNs2740 < 2 ^ (2 * CoreArithmeticNs2740) := Nat.lt_two_pow_self
    have hsum := (hb R ν h1).2.2.1 ℕ (Finset.range j) _ (2 * CoreArithmeticNs2740) (by simp; omega) h_abs_hyp_36
    have hdiff := matrix_eq_lem_338 hb h1 (s := 2 * (2 * CoreArithmeticNs2740)) (by omega) (artin_galois_le_lem_50 hb h1 hP' (by omega)) hsum
    refine artin_galois_le_lem_50 hb h1 hdiff ?_
    have e1 : 8 * CoreArithmeticNs2740 ≤ ex CoreArithmeticNs2740 := core_arithmetic_le_lem_1964 CoreArithmeticNs2740
    have e2 : ex CoreArithmeticNs2740 ≤ ex^[3] S' :=
      mono_eq_lem_26 (mono_eq_lem_26 (core_arithmetic_le_lem_1502 S'))
    have matrix_linear_eq_lem_9940 : ex^[3] S' ≤ ex^[20 * (g + j + 1)] g := by
      rw [show 20 * (g + j + 1) = 20 + 20 * (g + j) by ring, Function.iterate_add_apply]
      exact core_arithmetic_le_lem_6758 (by norm_num) S'
    omega

end Bounds

theorem polynomial_rings_eq_lem_7070 : IsCoreArithmeticEqPred768 := by
  intro hs hb hF hP R _ g S t x hg hS ht
  exact ⟨polynomial_rings_mem_of_has_deriv_deriv_lem hF hP g S t x, rfl, fun R' _ ρ => ⟨polynomial_rings_prop_lem_1870 (polynomial_rings_prop_lem_1186 hF hP x hg hS ht) ρ,
    fun C' hd core_arithmetic_eq_lem_15176 hn h_step_hyp_30238 hc => polynomial_rings_eq_lem_1492 hs hF hP hg ht ρ C' hd core_arithmetic_eq_lem_15176 hn h_step_hyp_30238 hc⟩,
    fun ν h1 h_le_hyp_4662 hx j => polynomial_rings_prop_lem_1282 hb hF hP hg ht ν h1 h_le_hyp_4662 hx j⟩

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
