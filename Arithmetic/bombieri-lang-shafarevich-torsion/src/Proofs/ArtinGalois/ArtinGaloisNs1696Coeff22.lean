import Mathlib
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.SchemesCurves.AbelianHeightsNs60SchemesCurvesEq
import Proofs.ArtinGalois.SMatrixLinearLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.S.ArtinGaloisNs1696

open Polynomial

noncomputable def coeffDef_22 {A : Type} [CommRing A] (D : A → A) (p : A[X]) : A[X] :=
  p.sum fun n a => C (D a) * X ^ n

theorem coeff_eq_lem_884 {A : Type} [CommRing A] (D : A → A) (hD : D 0 = 0) (p : A[X]) (m : ℕ) :
    (coeffDef_22 D p).coeff m = D (p.coeff m) := by
  classical
  simp only [coeffDef_22, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Polynomial.mem_support_iff, not_not] at h
    rw [h, hD]

theorem deriv_eq_lem_334 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra A B] [Algebra R B]
    (D' : Derivation R B B) (D : A → A)
    (schemes_curves_eq_lem_3492 : ∀ a, D' (algebraMap A B a) = algebraMap A B (D a)) (p : A[X]) (z : B) :
    D' (aeval z p) = aeval z (coeffDef_22 D p) + aeval z (derivative p) * D' z := by
  have h1 : aeval z p = ∑ n ∈ p.support, algebraMap A B (p.coeff n) * z ^ n := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have h2 : aeval z (coeffDef_22 D p) = ∑ n ∈ p.support, algebraMap A B (D (p.coeff n)) * z ^ n := by
    simp only [coeffDef_22, Polynomial.sum_def, map_sum, map_mul, aeval_C, map_pow, aeval_X]
  have h3 : aeval z (derivative p) =
      ∑ n ∈ p.support, algebraMap A B (p.coeff n) * (n : B) * z ^ (n - 1) := by
    rw [derivative_apply, Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul, aeval_C, map_pow, aeval_X, map_natCast]
  rw [h1, h2, h3, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, schemes_curves_eq_lem_3492]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

def artinGaloisDef_406 {K F : Type} [Field K] [Field F] [Algebra K F] (δ : Derivation K F F) :
    IntermediateField K F where
  carrier := {f | δ f = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  algebraMap_mem' c := by simp
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def artinGaloisDef_818 {C F : Type} [Field C] [Field F] [Algebra C F] (δ : Derivation C F F)
    (E : IntermediateField C F) : IntermediateField C F where
  carrier := {f | f ∈ E ∧ δ f ∈ E}
  mul_mem' {a b} ha hb := by
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨mul_mem polynomial_rings_lt_lem_106 hb1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem polynomial_rings_lt_lem_106 hb2) (mul_mem hb1 matrix_linear_eq_lem_2406)
  one_mem' := ⟨one_mem E, by rw [Derivation.map_one_eq_zero]; exact zero_mem E⟩
  add_mem' {a b} ha hb := by
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact ⟨add_mem polynomial_rings_lt_lem_106 hb1, by rw [map_add]; exact add_mem matrix_linear_eq_lem_2406 hb2⟩
  zero_mem' := ⟨zero_mem E, by rw [map_zero]; exact zero_mem E⟩
  algebraMap_mem' c := ⟨E.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact zero_mem E⟩
  inv_mem' a ha := by
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := ha
    refine ⟨inv_mem polynomial_rings_lt_lem_106, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem polynomial_rings_lt_lem_106) 2)) matrix_linear_eq_lem_2406

def wittSubspaceDef_24 {C F : Type} [Field C] [Field F] [Algebra C F] (δ : Derivation C F F)
    (E : IntermediateField C F) (hE : ∀ f ∈ E, δ f ∈ E) : Derivation C E E where
  toFun f := ⟨δ f, hE f f.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz])

def artinGaloisDef_1010 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (D : Derivation R A A) : Derivation R B B where
  toFun b := e (D (e.symm b))
  map_add' x y := by simp
  map_smul' r x := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

theorem matrix_linear_eq_zero_of_det_lem {K F : Type} [Field K] [Field F] [CharZero K] [Algebra K F]
    (E : IntermediateField K F) (δ : Derivation K F F) (hE : ∀ e ∈ E, δ e = 0) (a : F)
    (ha : IsAlgebraic E a) : δ a = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hint : IsIntegral E a := ha.isIntegral
  have hsep : (minpoly E a).Separable := (minpoly.irreducible hint).separable
  have h := deriv_eq_lem_334 δ (fun _ : E => (0 : E)) (fun e => by rw [map_zero]; exact hE e e.2)
    (minpoly E a) a
  have h0 : coeffDef_22 (fun _ : E => (0 : E)) (minpoly E a) = 0 := by
    simp [coeffDef_22, Polynomial.sum_def]
  simp only [h0, minpoly.aeval, map_zero, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval E a))

theorem artin_galois_prop_lem_1692 {K F : Type} [Field K] [Field F] [Algebra K F] (B : Set F) (a : F)
    (h : IsAlgebraic (Algebra.adjoin K B) a) : IsAlgebraic (IntermediateField.adjoin K B) a :=
  h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin K B)

end TensorLiouvilleNs66.S.ArtinGaloisNs1696

namespace TensorLiouvilleNs66.S

open Polynomial TensorLiouvilleNs66.S.ArtinGaloisNs1696

theorem artin_galois_eq_lem_2342 : TensorLiouvilleNs66.S.ArtinGaloisStruct612 := by
  intro K F _ _ _ _ δ y hy
  have hint : IsIntegral K y := hy.isIntegral
  have hsep : (minpoly K y).Separable := (minpoly.irreducible hint).separable
  have h := δ.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval K y))

theorem artin_galois_le_lem_1334 : TensorLiouvilleNs66.S.ArtinGaloisStruct246 := by
  intro C F _ _ _ δ S hS
  have hle : IntermediateField.adjoin C S ≤ artinGaloisDef_818 δ (IntermediateField.adjoin C S) :=
    IntermediateField.adjoin_le_iff.mpr fun y hy =>
      ⟨IntermediateField.subset_adjoin C S hy, hS y hy⟩
  have hE : ∀ f ∈ IntermediateField.adjoin C S, δ f ∈ IntermediateField.adjoin C S :=
    fun f hf => (hle hf).2
  exact ⟨wittSubspaceDef_24 δ _ hE, fun f => rfl⟩

theorem artin_galois_eq_lem_1232 : TensorLiouvilleNs66.S.ArtinGaloisStruct88 := by
  intro C F _ _ _ _ δ L hL y hy
  have : CharZero L := ⟨fun m n h => by simpa using congrArg (algebraMap L F) h⟩
  have hint : IsIntegral L y := hy.isIntegral
  have hsep : (minpoly L y).Separable := (minpoly.irreducible hint).separable
  have h := deriv_eq_lem_334 δ (wittSubspaceDef_24 δ L hL) (fun a => rfl) (minpoly L y) y
  rw [minpoly.aeval, map_zero] at h
  have coeff_ne_zero_of_val_lem := hsep.aeval_derivative_ne_zero (minpoly.aeval L y)
  have hmem : ∀ q : L[X], aeval y q ∈ IntermediateField.adjoin L {y} := fun q =>
    IntermediateField.algebra_adjoin_le_adjoin L {y} (Polynomial.aeval_mem_adjoin_singleton L y)
  have key : δ y = -(aeval y (coeffDef_22 (wittSubspaceDef_24 δ L hL) (minpoly L y))) /
      aeval y (derivative (minpoly L y)) := by
    rw [eq_div_iff coeff_ne_zero_of_val_lem]
    linear_combination (-1 : F) * h
  rw [key]
  exact div_mem (neg_mem (hmem _)) (hmem _)

theorem artin_galois_eq_lem_1182 (hG : AbelianHeightsNs446.G.IsWittSubspaceExistsPred158) : TensorLiouvilleNs66.S.IsArtinGaloisExistsPred298 := by
  intro C F F' _ _ _ _ _ _ _ _ _ _ D hD
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨D', hD', -⟩ := hG C F F' D
  refine ⟨D', hD', fun f' hf' => ?_⟩
  have hint : IsIntegral F f' := Algebra.IsIntegral.isIntegral f'
  have h := deriv_eq_lem_334 D' D hD' (minpoly F f') f'
  rw [hf', mul_zero, add_zero, minpoly.aeval, map_zero] at h
  have h_nat_deg_hyp : coeffDef_22 D (minpoly F f') = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have h1 := minpoly.degree_le_of_ne_zero F f' coeff_ne_zero_of_val_lem h.symm
    have h2 : (coeffDef_22 D (minpoly F f')).degree < (minpoly F f').degree := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint),
        Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_eq_lem_884 D (map_zero D)]
      rcases hm.lt_or_eq with hlt | heq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
      · rw [← heq, (minpoly.monic hint).coeff_natDegree, Derivation.map_one_eq_zero]
    exact absurd h1 (not_le.mpr h2)
  have hc : ∀ n, (minpoly F f').coeff n ∈ Set.range (algebraMap C F) := fun n => by
    have := congrArg (fun q => q.coeff n) h_nat_deg_hyp
    simp only [coeff_eq_lem_884 D (map_zero D), Polynomial.coeff_zero] at this
    obtain ⟨c, hc⟩ := hD _ this
    exact ⟨c, hc⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts (f := algebraMap C F) (minpoly F f')).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap C F) (minpoly F f')).mpr hc)
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact minpoly.ne_zero hint hq.symm
  have hqa : aeval f' q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]
  have h_step_hyp_14538 : IsIntegral C f' := IsAlgebraic.isIntegral (show IsAlgebraic C f' from ⟨q, polynomial_rings_eq_lem_1442, hqa⟩)
  have IsPolyCoeffNatDegLePred6 := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible h_step_hyp_14538)
  obtain ⟨c, hc⟩ := RingHom.mem_range.mp ((minpoly.degree_eq_one_iff).mp IsPolyCoeffNatDegLePred6)
  exact ⟨c, hc⟩

theorem artin_galois_eq_lem_5686 : TensorLiouvilleNs66.S.IsArtinGaloisExistsPred298 := artin_galois_eq_lem_1182 AbelianHeightsNs446.G.separable_eq_lem_18

theorem artin_galois_eq_lem_1772 : TensorLiouvilleNs66.S.FinrankStruct8 := by
  classical
  intro K F _ _ _ _ hfg
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid K F).exists_isBasis (↑S : Set F) (by simp)
  obtain ⟨h_step_hyp_14088, hBS, h_step_hyp_33780⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have h_supp_finite_hyp_4 : B.Finite := S.finite_toSet.subset hBS
  have : Fintype B := h_supp_finite_hyp_4.fintype
  let φ : Derivation K F F →ₗ[F] (B → F) :=
    { toFun := fun δ b => δ b
      map_add' := fun δ₁ δ₂ => by ext b; simp
      map_smul' := fun c δ => by ext b; simp }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro δ hδ
    have hB0 : ∀ b ∈ B, δ b = 0 := fun b hb => by
      simpa [φ] using congrFun hδ ⟨b, hb⟩
    have hle : IntermediateField.adjoin K B ≤ artinGaloisDef_406 δ := IntermediateField.adjoin_le_iff.mpr hB0
    have hS0 : ∀ a ∈ (↑S : Set F), δ a = 0 := fun a ha =>
      matrix_linear_eq_zero_of_det_lem (IntermediateField.adjoin K B) δ (fun e he => hle he) a (artin_galois_prop_lem_1692 B a (h_step_hyp_33780 a ha))
    have htop : (⊤ : IntermediateField K F) ≤ artinGaloisDef_406 δ := by
      rw [← hS]
      exact IntermediateField.adjoin_le_iff.mpr hS0
    ext f
    rw [Derivation.zero_apply]
    exact htop IntermediateField.mem_top
  have : Module.Finite F (Derivation K F F) := Module.Finite.of_injective φ hinj
  refine ⟨inferInstance, ?_⟩
  have h1 : Module.finrank F (Derivation K F F) ≤ Fintype.card B := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have h2 : (Fintype.card B : ℕ∞) = artinGaloisDef_56 K B := by
    unfold TensorLiouvilleNs66.artinGaloisDef_56
    rw [(AlgebraicIndependent.matroid_indep_iff.mpr h_step_hyp_14088).eRk_eq_encard,
      Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have h3 : artinGaloisDef_56 K B ≤ artinGaloisDef_56 K (Set.univ : Set F) :=
    (AlgebraicIndependent.matroid K F).eRk_mono (Set.subset_univ B)
  calc (Module.finrank F (Derivation K F F) : ℕ∞) ≤ Fintype.card B := by exact_mod_cast h1
    _ = artinGaloisDef_56 K B := h2
    _ ≤ artinGaloisDef_56 K (Set.univ : Set F) := h3

theorem artin_galois_eq_lem_6758 (val_fld_2938 : AbelianHeightsNs446.G.IsWittSubspaceExistsPred164) (val_fld_4718 : AbelianHeightsNs446.G.IsWittSubspaceExistsPred158) : TensorLiouvilleNs66.S.ArtinGaloisStruct136 := by
  classical
  intro K F _ _ _ _ hfg y hy
  obtain ⟨S, hS⟩ := hfg
  have h_eq_hyp_3784 : (AlgebraicIndependent.matroid K F).Indep {y} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_singleton_iff (⟨y, Set.mem_singleton y⟩ : ({y} : Set F))).mpr hy
  obtain ⟨B, hB, h_mem_hyp_1420⟩ := h_eq_hyp_3784.subset_isBasis_of_subset
    (Set.singleton_subset_iff.mpr (Set.mem_insert y (↑S : Set F))) (by simp)
  obtain ⟨h_step_hyp_14088, hBX, h_step_hyp_33780⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have h_mem_hyp_2998 : y ∈ B := h_mem_hyp_1420 (Set.mem_singleton y)
  let x : B → F := fun b => (b : F)
  have hx : AlgebraicIndependent K x := h_step_hyp_14088
  have hrange : Set.range x = B := Subtype.range_coe
  have h_mem_hyp_1498 : ∀ a ∈ insert y (↑S : Set F), IsAlgebraic (Algebra.adjoin K (Set.range x)) a := by
    rw [hrange]; exact h_step_hyp_33780
  let E := IntermediateField.adjoin K (Set.range x)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have h_step_hyp_9890 : ∀ a ∈ insert y (↑S : Set F), IsIntegral E a := fun a ha =>
    (artin_galois_prop_lem_1692 (Set.range x) a (h_mem_hyp_1498 a ha)).isIntegral
  have h_log_sum_mem_hyp_16 : IntermediateField.adjoin E (↑S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K (↑S : Set F) := by
      rw [hS]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin K (↑S : Set F) ≤
        (IntermediateField.adjoin E (↑S : Set F)).restrictScalars K :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E _ hs
    exact hle hz
  have : FiniteDimensional E (IntermediateField.adjoin E (↑S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun a ha => h_step_hyp_9890 a (Set.mem_insert_of_mem y ha)
  have : FiniteDimensional E F :=
    ((IntermediateField.equivOfEq h_log_sum_mem_hyp_16).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  let e := hx.aevalEquivField
  let CoreArithmeticNs646 : Derivation K (MvPolynomial B K) (MvPolynomial B K) := MvPolynomial.pderiv ⟨y, h_mem_hyp_2998⟩
  obtain ⟨D1, hD1, -⟩ := val_fld_2938 K (MvPolynomial B K) (FractionRing (MvPolynomial B K))
    (nonZeroDivisors _) CoreArithmeticNs646
  obtain ⟨MatrixLinearNs238, val_fld_3162, -⟩ := val_fld_4718 K E F (artinGaloisDef_1010 e D1)
  refine ⟨MatrixLinearNs238, ?_⟩
  have h_submodule_mem_hyp_62 : y ∈ E := IntermediateField.subset_adjoin K (Set.range x) (⟨⟨y, h_mem_hyp_2998⟩, rfl⟩ : y ∈ Set.range x)
  have he : e (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K))
      (MvPolynomial.X ⟨y, h_mem_hyp_2998⟩)) = (⟨y, h_submodule_mem_hyp_62⟩ : E) := by
    apply Subtype.ext
    rw [hx.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  have hsymm : e.symm (⟨y, h_submodule_mem_hyp_62⟩ : E) =
      algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K))
        (MvPolynomial.X ⟨y, h_mem_hyp_2998⟩) :=
    e.symm_apply_eq.mpr he.symm
  have zmodDef_48 : artinGaloisDef_1010 e D1 (⟨y, h_submodule_mem_hyp_62⟩ : E) = 1 := by
    show e (D1 (e.symm (⟨y, h_submodule_mem_hyp_62⟩ : E))) = 1
    rw [hsymm, hD1]
    simp [CoreArithmeticNs646]
  have h1 : MatrixLinearNs238 y = MatrixLinearNs238 (algebraMap E F (⟨y, h_submodule_mem_hyp_62⟩ : E)) := rfl
  rw [h1, val_fld_3162, zmodDef_48, map_one]

theorem artin_galois_eq_lem_1586 : TensorLiouvilleNs66.S.ArtinGaloisStruct136 := artin_galois_eq_lem_6758 AbelianHeightsNs446.G.schemes_curves_eq_lem_3456 AbelianHeightsNs446.G.separable_eq_lem_18

end TensorLiouvilleNs66.S
