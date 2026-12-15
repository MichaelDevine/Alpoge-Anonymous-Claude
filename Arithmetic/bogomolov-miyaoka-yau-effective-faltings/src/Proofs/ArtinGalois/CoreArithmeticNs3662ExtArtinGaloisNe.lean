import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical
open Polynomial IntermediateField

section CoreArithmeticNs2430

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem artin_galois_ne_zero_lem_712 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (P : Place k F) {n : ℤ} {a b : F}
    (h : P.suppSumProdDef n (a - b)) (hb : b ≠ 0) (core_arithmetic_prop_lem_3428 : P.nat_deg_exists_lem b < n) : a ≠ 0 ∧ P.nat_deg_exists_lem a = P.nat_deg_exists_lem b := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact hb (neg_eq_zero.mp h)
    · rw [P.artin_galois_eq_lem_102 hM] at h
      omega
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : P.suppSumProdDef (P.nat_deg_exists_lem b + 1) a := Or.inr (by omega)
    have h2 : P.suppSumProdDef (P.nat_deg_exists_lem b + 1) (a - b) := P.sum_mem_lem_1812 (by omega) h
    have h3 := P.matrix_linear_eq_lem_4472 hM hA h1 h2
    rw [sub_sub_cancel] at h3
    rcases h3 with h3 | h3
    · exact hb h3
    · omega
  · have h1 : P.suppSumProdDef (P.nat_deg_exists_lem b) (a - b) := P.sum_mem_lem_1812 core_arithmetic_prop_lem_3428.le h
    have h2 := hA k F P (P.nat_deg_exists_lem b) _ _ h1 (Or.inr le_rfl)
    rw [sub_add_cancel] at h2
    exact (P.matrix_linear_iff_lem_570 ha).mp h2

private theorem sum_prod_mem_lem_162 (hM : ArtinGaloisStruct316) (P : Place k F) {ι : Type} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, x i ≠ 0) : P.nat_deg_exists_lem (∏ i ∈ s, x i) = ∑ i ∈ s, P.nat_deg_exists_lem (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.artin_galois_eq_zero_lem_10 hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k F P _ _ (hx j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

private theorem artin_galois_ne_zero_lem_802 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hP : ArtinGaloisStruct334)
    (hW : ArtinGaloisStruct22) (S : Finset (Place k F)) (Q : Place k F) :
    ∃ π : F, π ≠ 0 ∧ Q.nat_deg_exists_lem π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.nat_deg_exists_lem π = 0 := by
  obtain ⟨π, hπ⟩ := hW k F (insert Q S) (fun R => if R = Q then R.polynomial_rings_exists_lem_18 else 1)
    (fun R => if R = Q then 2 else 1)
  have hQ := hπ Q (Finset.mem_insert_self Q S)
  simp only [↓reduceIte] at hQ
  have coreArithmeticDef_1500 := Q.matrix_linear_exists_lem_1188 hP
  obtain ⟨nat_deg_lt_fld_2, h_mem_hyp_3928⟩ := artin_galois_ne_zero_lem_712 hM hA Q hQ (Q.matrix_linear_ne_zero_lem_230 hP) (by omega)
  refine ⟨π, nat_deg_lt_fld_2, h_mem_hyp_3928.trans coreArithmeticDef_1500, fun Q' hQ' coeff_ne_zero_of_val_lem => ?_⟩
  have h := hπ Q' (Finset.mem_insert_of_mem hQ')
  simp only [coeff_ne_zero_of_val_lem, ↓reduceIte] at h
  have h1 := Q'.artin_galois_eq_zero_lem_10 hM
  rw [(artin_galois_ne_zero_lem_712 hM hA Q' h one_ne_zero (by omega)).2, h1]

private theorem artin_galois_eq_lem_628 (hM : ArtinGaloisStruct316) (hR : ArtinGaloisStruct296) (hP : ArtinGaloisStruct334)
    (P : Place k F) (W : ValuationSubring F) (hle : P.R ≤ W) (hW : W ≠ ⊤) : W = P.R := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨a, h_step_hyp_27878, h_supp_mem_hyp_66⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle (Ne.symm coeff_ne_zero_of_val_lem))
  have ha0 : a ≠ 0 := fun h => h_supp_mem_hyp_66 (h ▸ P.R.zero_mem)
  have h_abs_le_hyp_136 : P.nat_deg_exists_lem a < 0 := by
    have h := (hR k F P a).not.mp h_supp_mem_hyp_66
    simp only [Place.suppSumProdDef, not_or, not_le] at h
    exact h.2
  have core_arithmetic_eq_lem_1284 : P.nat_deg_exists_lem P.polynomial_rings_exists_lem_18 = 1 := P.matrix_linear_exists_lem_1188 hP
  have matrix_linear_exists_lem_1318 : P.polynomial_rings_exists_lem_18 ≠ 0 := P.matrix_linear_ne_zero_lem_230 hP
  have hmem : ∀ x : F, x ≠ 0 → 0 ≤ P.nat_deg_exists_lem x → x ∈ P.R :=
    fun x _ h => (hR k F P x).mpr (Or.inr h)
  have h_step_hyp_4044 : ∀ n : ℕ, P.polynomial_rings_exists_lem_18 ^ n ∈ P.R := fun n =>
    hmem _ (pow_ne_zero _ matrix_linear_exists_lem_1318) (by rw [P.artin_galois_eq_lem_18 hM matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284]; positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -P.nat_deg_exists_lem a := ⟨(-P.nat_deg_exists_lem a).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hu0 : a * P.polynomial_rings_exists_lem_18 ^ (m + 1) ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ matrix_linear_exists_lem_1318)
  have finrank_le_lem_38 : P.nat_deg_exists_lem (a * P.polynomial_rings_exists_lem_18 ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ ha0 (pow_ne_zero _ matrix_linear_exists_lem_1318), P.artin_galois_eq_lem_18 hM matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284]
    omega
  have h_step_hyp_29152 : (a * P.polynomial_rings_exists_lem_18 ^ (m + 1))⁻¹ ∈ P.R :=
    hmem _ (inv_ne_zero hu0) (by rw [P.artin_galois_eq_lem_9850 hM hu0, finrank_le_lem_38]; simp)
  have h_step_hyp_8450 : P.polynomial_rings_exists_lem_18⁻¹ ∈ W := by
    have h : P.polynomial_rings_exists_lem_18⁻¹ = a * P.polynomial_rings_exists_lem_18 ^ m * (a * P.polynomial_rings_exists_lem_18 ^ (m + 1))⁻¹ := by
      field_simp
      ring
    rw [h]
    exact mul_mem (mul_mem h_step_hyp_27878 (hle (h_step_hyp_4044 _))) (hle h_step_hyp_29152)
  apply hW
  rw [eq_top_iff]
  intro b _
  by_cases polynomial_rings_eq_lem_496 : b = 0
  · rw [polynomial_rings_eq_lem_496]
    exact W.zero_mem
  by_cases h_eq_hyp_9796 : 0 ≤ P.nat_deg_exists_lem b
  · exact hle (hmem b polynomial_rings_eq_lem_496 h_eq_hyp_9796)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -P.nat_deg_exists_lem b := ⟨(-P.nat_deg_exists_lem b).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hbt : b * P.polynomial_rings_exists_lem_18 ^ j ∈ P.R :=
    hmem _ (mul_ne_zero polynomial_rings_eq_lem_496 (pow_ne_zero _ matrix_linear_exists_lem_1318))
      (by rw [hM k F P _ _ polynomial_rings_eq_lem_496 (pow_ne_zero _ matrix_linear_exists_lem_1318), P.artin_galois_eq_lem_18 hM matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284]; omega)
  have h : b = b * P.polynomial_rings_exists_lem_18 ^ j * P.polynomial_rings_exists_lem_18⁻¹ ^ j := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ matrix_linear_exists_lem_1318, one_pow, mul_one]
  rw [h]
  exact mul_mem (hle hbt) (pow_mem h_step_hyp_8450 j)

end CoreArithmeticNs2430

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F] [MatrixLinearNs232 k E]

omit [MatrixLinearNs232 k F] [MatrixLinearNs232 k E] in
private theorem artin_galois_iff_lem_684 {P : Place k F} {Q : Place k E} (hQ : Q.IsPolynomialRingsLePred F = P) (a : F) :
    a ∈ P.R ↔ algebraMap F E a ∈ Q.R := by
  subst hQ
  exact ValuationSubring.mem_comap

omit [MatrixLinearNs232 k E] in
private theorem matrix_linear_prop_lem_2582 (hM : ArtinGaloisStruct316) (hR : ArtinGaloisStruct296) (hP : ArtinGaloisStruct334)
    (P : Place k F) [Algebra P.R E] [IsScalarTower P.R F E] (f : E)
    (hf : ∀ Q : Place k E, Q.IsPolynomialRingsLePred F = P → f ∈ Q.R) : IsIntegral P.R f := by
  by_contra hfi
  have h_prime_spectrum_val_lt_hyp : f ∉ (integralClosure P.R E).toSubring := fun h => hfi h
  obtain ⟨V, h_step_hyp_27640, h_cont_hyp_40⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h_prime_spectrum_val_lt_hyp
  have h_step_hyp_6472 : ∀ a : F, a ∈ P.R → algebraMap F E a ∈ V := by
    intro a ha
    apply h_step_hyp_27640
    have h : algebraMap F E a = algebraMap P.R E ⟨a, ha⟩ := by
      rw [IsScalarTower.algebraMap_apply P.R F E]
      rfl
    rw [h]
    exact isIntegral_algebraMap
  let Q : Place k E :=
    { R := V
      prop_fld_770 := fun c => by
        rw [IsScalarTower.algebraMap_apply k F E]
        exact h_step_hyp_6472 _ (P.prop_fld_770 c)
      ne_top := fun h => h_cont_hyp_40 (h ▸ ValuationSubring.mem_top f) }
  have hQ : Q.IsPolynomialRingsLePred F = P := by
    apply Place.matrix_linear_eq_lem_12806
    exact artin_galois_eq_lem_628 hM hR hP P _
      (fun a ha => ValuationSubring.mem_comap.mpr (h_step_hyp_6472 a ha)) (polynomial_rings_ne_lem Q)
  exact h_cont_hyp_40 (hf Q hQ)

private theorem artin_galois_lt_lem_258 (hM : ArtinGaloisStruct316) (hR : ArtinGaloisStruct296) (hP : ArtinGaloisStruct334)
    (h_step_hyp_18912 : ArtinGaloisStruct600) (P : Place k F) {f : E} (core_arithmetic_eq_zero_lem_46 : f ≠ 0)
    (hf : ∀ Q : Place k E, Q.IsPolynomialRingsLePred F = P → f ∈ Q.R) :
    0 ≤ P.nat_deg_exists_lem (Algebra.norm F f) ∧
      ∀ Q : Place k E, Q.IsPolynomialRingsLePred F = P → 0 < Q.nat_deg_exists_lem f → 0 < P.nat_deg_exists_lem (Algebra.norm F f) := by
  let : Algebra P.R E := ((algebraMap F E).comp (algebraMap P.R F)).toAlgebra
  have : IsScalarTower P.R F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : IsIntegral P.R f := matrix_linear_prop_lem_2582 hM hR hP P f hf
  have hxF : IsIntegral F f := hx.tower_top
  have artin_galois_exists_of_submodule_matrix_lem : minpoly F f = (minpoly P.R f).map (algebraMap P.R F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hx
  have hcoeff : (minpoly F f).coeff 0 = algebraMap P.R F ((minpoly P.R f).coeff 0) := by
    rw [artin_galois_exists_of_submodule_matrix_lem, Polynomial.coeff_map]
  set c : F := algebraMap P.R F ((minpoly P.R f).coeff 0) with hc
  have hc0 : c ≠ 0 := by rw [← hcoeff]; exact minpoly.coeff_zero_ne_zero hxF core_arithmetic_eq_zero_lem_46
  have hnorm : Algebra.norm F f =
      ((-1) ^ (minpoly F f).natDegree * c) ^ Module.finrank F⟮f⟯ E := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hxF,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hxF, minpoly_gen,
      adjoin.powerBasis_dim, hcoeff]
  have hm : 0 < Module.finrank F⟮f⟯ E := Module.finrank_pos
  have h_step_hyp_63322 : ((-1 : F) ^ (minpoly F f).natDegree) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have h_step_hyp_30152 : P.nat_deg_exists_lem (Algebra.norm F f) = (Module.finrank F⟮f⟯ E : ℤ) * P.nat_deg_exists_lem c := by
    rw [hnorm, P.artin_galois_eq_lem_18 hM (mul_ne_zero h_step_hyp_63322 hc0), hM k F P _ _ h_step_hyp_63322 hc0,
      P.artin_galois_eq_lem_18 hM (neg_ne_zero.mpr one_ne_zero), P.matrix_linear_eq_zero_lem_22 hM]
    ring
  have hcR : c ∈ P.R := ((minpoly P.R f).coeff 0).2
  have h_le_hyp_3854 : 0 ≤ P.nat_deg_exists_lem c := ((hR k F P c).mp hcR).resolve_left hc0
  refine ⟨by rw [h_step_hyp_30152]; positivity, fun Q hQ hpos => ?_⟩
  set g : E := aeval f (minpoly P.R f).divX with hg
  have heq : f * g + algebraMap F E c = 0 := by
    have h := minpoly.aeval P.R f
    rw [← X_mul_divX_add (minpoly P.R f), map_add, map_mul, aeval_X, aeval_C,
      IsScalarTower.algebraMap_apply P.R F E] at h
    exact h
  have h_eq_hyp_9244 : g ∈ Q.R := by
    rw [hg, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply P.R F E]
    refine mul_mem ?_ (pow_mem ?_ _)
    · exact (artin_galois_iff_lem_684 hQ _).mp ((minpoly P.R f).divX.coeff i).2
    · exact hf Q hQ
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add, map_eq_zero_iff _ (algebraMap F E).injective] at heq
    exact hc0 heq
  have h_le_hyp_2878 : 0 ≤ Q.nat_deg_exists_lem g := ((hR k E Q g).mp h_eq_hyp_9244).resolve_left hg0
  have h_step_hyp_39136 : algebraMap F E c = -(f * g) := by linear_combination heq
  have h1 : Q.nat_deg_exists_lem (algebraMap F E c) = Q.nat_deg_exists_lem f + Q.nat_deg_exists_lem g := by
    rw [h_step_hyp_39136, Q.artin_galois_eq_lem_102 hM, hM k E Q f g core_arithmetic_eq_zero_lem_46 hg0]
  have h2 : Q.nat_deg_exists_lem (algebraMap F E c) = (Q.matrix_linear_ne_zero_lem_412 F : ℤ) * P.nat_deg_exists_lem c := by
    rw [h_step_hyp_18912 k F E Q c hc0, hQ]
  have hcpos : 0 < P.nat_deg_exists_lem c := by
    rcases h_le_hyp_3854.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at h2
      omega
  rw [h_step_hyp_30152]
  positivity

end Ext

theorem artin_galois_eq_lem_4522 : IsArtinGaloisEqPred1758 := by
  intro hSR h_step_hyp_18912 _ hM hA _ hR hP _ hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  refine ⟨S, hS, ?_⟩
  have h_step_hyp_47224 : ∀ x y : E, x ≠ 0 → y ≠ 0 → P.nat_deg_exists_lem (Algebra.norm F (x * y)) =
      P.nat_deg_exists_lem (Algebra.norm F x) + P.nat_deg_exists_lem (Algebra.norm F y) := fun x y hx hy => by
    rw [map_mul]
    exact hM k F P _ _ (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy)
  have h_norm_hyp_80 : ∀ x : E, Algebra.norm F x⁻¹ = (Algebra.norm F x)⁻¹ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  have h_step_hyp_48744 : ∀ (x : E) (n : ℤ), x ≠ 0 → P.nat_deg_exists_lem (Algebra.norm F (x ^ n)) =
      n * P.nat_deg_exists_lem (Algebra.norm F x) := fun x n hx => by
    rw [map_zpow' (Algebra.norm F) h_norm_hyp_80, P.artin_galois_eq_zero_lem_668 hM (Algebra.norm_ne_zero_iff.mpr hx)]
  have hreg : ∀ g : E, (∀ Q ∈ S, 0 ≤ Q.nat_deg_exists_lem g) → ∀ Q : Place k E, Q.IsPolynomialRingsLePred F = P → g ∈ Q.R :=
    fun g h Q hQ => (hR k E Q g).2 (Or.inr (h Q ((hS Q).1 hQ)))
  have hunit : ∀ u : E, u ≠ 0 → (∀ Q ∈ S, Q.nat_deg_exists_lem u = 0) → P.nat_deg_exists_lem (Algebra.norm F u) = 0 := by
    intro u hu h
    have h1 := (artin_galois_lt_lem_258 hM hR hP h_step_hyp_18912 P hu
      (hreg u fun Q hQ => (h Q hQ).ge)).1
    have h2 := (artin_galois_lt_lem_258 hM hR hP h_step_hyp_18912 P (inv_ne_zero hu)
      (hreg u⁻¹ fun Q hQ => by rw [Q.artin_galois_eq_lem_9850 hM hu, h Q hQ]; rfl)).1
    rw [h_norm_hyp_80, P.artin_galois_eq_lem_9850 hM (Algebra.norm_ne_zero_iff.mpr hu)] at h2
    omega
  have hπ : ∀ Q ∈ S, ∃ π : E, π ≠ 0 ∧ Q.nat_deg_exists_lem π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.nat_deg_exists_lem π = 0 :=
    fun Q _ => artin_galois_ne_zero_lem_802 hM hA hP hW S Q
  choose! π nat_deg_lt_fld_2 h_step_hyp_15080 h_sum_hyp_280 using hπ
  have h_mem_hyp_2274 : ∀ Q ∈ S, ∀ Q' ∈ S, Q'.nat_deg_exists_lem (π Q) = if Q' = Q then 1 else 0 := by
    intro Q hQ Q' hQ'
    split_ifs with h
    · rw [h, h_step_hyp_15080 Q hQ]
    · exact h_sum_hyp_280 Q hQ Q' hQ' h
  have hc1 : ∀ Q ∈ S, 1 ≤ P.nat_deg_exists_lem (Algebra.norm F (π Q)) := by
    intro Q hQ
    have := (artin_galois_lt_lem_258 hM hR hP h_step_hyp_18912 P (nat_deg_lt_fld_2 Q hQ)
      (hreg _ fun Q' hQ' => by rw [h_mem_hyp_2274 Q hQ Q' hQ']; split_ifs <;> norm_num)).2 Q
      ((hS Q).2 hQ) (by rw [h_step_hyp_15080 Q hQ]; norm_num)
    omega
  have h_eq_hyp_322 : ∀ g : E, g ≠ 0 → P.nat_deg_exists_lem (Algebra.norm F g) =
      ∑ Q ∈ S, Q.nat_deg_exists_lem g * P.nat_deg_exists_lem (Algebra.norm F (π Q)) := by
    intro g hg
    set w : E := ∏ Q ∈ S, π Q ^ Q.nat_deg_exists_lem g with hw
    have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q hQ => zpow_ne_zero _ (nat_deg_lt_fld_2 Q hQ)
    have h_step_hyp_52394 : ∀ Q' ∈ S, Q'.nat_deg_exists_lem w = Q'.nat_deg_exists_lem g := by
      intro Q' hQ'
      rw [hw, sum_prod_mem_lem_162 hM Q' S _ fun Q hQ => zpow_ne_zero _ (nat_deg_lt_fld_2 Q hQ)]
      rw [Finset.sum_eq_single Q']
      · rw [Q'.artin_galois_eq_zero_lem_668 hM (nat_deg_lt_fld_2 Q' hQ'), h_step_hyp_15080 Q' hQ', mul_one]
      · intro Q hQ coeff_ne_zero_of_val_lem
        rw [Q'.artin_galois_eq_zero_lem_668 hM (nat_deg_lt_fld_2 Q hQ), h_sum_hyp_280 Q hQ Q' hQ' (Ne.symm coeff_ne_zero_of_val_lem), mul_zero]
      · intro h; exact absurd hQ' h
    have hu0 : g * w⁻¹ ≠ 0 := mul_ne_zero hg (inv_ne_zero hw0)
    have hu : P.nat_deg_exists_lem (Algebra.norm F (g * w⁻¹)) = 0 := by
      refine hunit _ hu0 fun Q' hQ' => ?_
      rw [hM k E Q' _ _ hg (inv_ne_zero hw0), Q'.artin_galois_eq_lem_9850 hM hw0, h_step_hyp_52394 Q' hQ']
      ring
    have h_step_hyp_46626 : P.nat_deg_exists_lem (Algebra.norm F g) = P.nat_deg_exists_lem (Algebra.norm F (g * w⁻¹ * w)) := by
      rw [inv_mul_cancel_right₀ hw0]
    rw [h_step_hyp_46626, h_step_hyp_47224 _ _ hu0 hw0, hu, zero_add, hw, map_prod,
      sum_prod_mem_lem_162 hM P S _ fun Q hQ => Algebra.norm_ne_zero_iff.mpr (zpow_ne_zero _ (nat_deg_lt_fld_2 Q hQ))]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    exact h_step_hyp_48744 _ _ (nat_deg_lt_fld_2 Q hQ)
  set t : F := P.polynomial_rings_exists_lem_18 with ht
  have core_arithmetic_eq_lem_1284 : P.nat_deg_exists_lem t = 1 := P.matrix_linear_exists_lem_1188 hP
  have matrix_linear_exists_lem_1318 : t ≠ 0 := P.matrix_linear_ne_zero_lem_230 hP
  have h_step_hyp_22374 : ∀ Q ∈ S, Q.nat_deg_exists_lem (algebraMap F E t) = Q.matrix_linear_ne_zero_lem_412 F := by
    intro Q hQ
    rw [h_step_hyp_18912 k F E Q t matrix_linear_exists_lem_1318, (hS Q).2 hQ, core_arithmetic_eq_lem_1284, mul_one]
  have h_sum_eq_zero_hyp : ∀ Q ∈ S, 0 < Q.matrix_linear_ne_zero_lem_412 F := by
    intro Q hQ
    by_contra h0
    have h_deriv_hyp_28 : Q.matrix_linear_ne_zero_lem_412 F = 0 := by omega
    have h_step_hyp_30152 : Q.nat_deg_exists_lem (algebraMap F E t) = 0 := by rw [h_step_hyp_22374 Q hQ, h_deriv_hyp_28]; rfl
    have hmem : algebraMap F E t⁻¹ ∈ Q.R := by
      rw [map_inv₀]
      refine (hR k E Q _).2 (Or.inr ?_)
      rw [Q.artin_galois_eq_lem_9850 hM ((_root_.map_ne_zero _).mpr matrix_linear_exists_lem_1318), h_step_hyp_30152]; rfl
    have hP' := (hR k F P t⁻¹).1 ((artin_galois_iff_lem_684 ((hS Q).2 hQ) t⁻¹).2 hmem)
    rcases hP' with h | h
    · exact inv_ne_zero matrix_linear_exists_lem_1318 h
    · rw [P.artin_galois_eq_lem_9850 hM matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284] at h; omega
  have IsPolyCoeffNatDegLePred6 := h_eq_hyp_322 (algebraMap F E t) ((_root_.map_ne_zero _).mpr matrix_linear_exists_lem_1318)
  rw [Algebra.norm_algebraMap, P.artin_galois_eq_lem_18 hM matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, mul_one] at IsPolyCoeffNatDegLePred6
  have hsum' : ∑ Q ∈ S, (Q.matrix_linear_ne_zero_lem_412 F : ℤ) * (P.nat_deg_exists_lem (Algebra.norm F (π Q)) - 1) = 0 := by
    have h1 : ((∑ Q ∈ S, Q.matrix_linear_ne_zero_lem_412 F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by rw [hsum]
    push_cast at h1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h1, IsPolyCoeffNatDegLePred6]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun Q hQ => by rw [h_step_hyp_22374 Q hQ]
  have hc : ∀ Q ∈ S, P.nat_deg_exists_lem (Algebra.norm F (π Q)) = 1 := by
    intro Q hQ
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ =>
      mul_nonneg (by positivity) (sub_nonneg.mpr (hc1 Q hQ))).1 hsum' Q hQ
    rcases mul_eq_zero.1 h with h | h
    · have := h_sum_eq_zero_hyp Q hQ; omega
    · omega
  rw [h_eq_hyp_322 f hf]
  exact Finset.sum_congr rfl fun Q hQ => by rw [hc Q hQ, mul_one]

end Arithmetic2.CoreArithmeticNs3662
