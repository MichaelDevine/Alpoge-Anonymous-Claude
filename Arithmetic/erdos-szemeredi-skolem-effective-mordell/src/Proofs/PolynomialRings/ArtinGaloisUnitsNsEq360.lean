module
public import Proofs.ArtinGalois.ArtinGaloisUnitsNsUnitsIff2
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisUnitsNs
open IsLocalRing Polynomial
open scoped NNReal

section
variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0)
  (hc : ∀ c, v (algebraMap ArtinGaloisStruct462 F c) = s.v c)

include hc in
theorem val_eq_lem_360 : CharP (ResidueField v.valuationSubring) s.p := by
  refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
  rw [← map_natCast (residue v.valuationSubring), val_iff_lem_16]
  have : ((s.p : v.valuationSubring) : F) = algebraMap ArtinGaloisStruct462 F s.p := by simp
  rw [this, hc]
  exact s.lt

include hc in
theorem artin_galois_eq_of_val_lem_12 (L : Subfield (ResidueField v.valuationSubring)) : CharP L s.p := by
  haveI := val_eq_lem_360 s v hc
  refine (CharP.charP_iff_prime_eq_zero s.prime).2 ((algebraMap L (ResidueField v.valuationSubring)).injective ?_)
  rw [map_natCast, map_zero]
  exact CharP.cast_eq_zero _ _

theorem artin_galois_lt_of_val_lem_2 (hfix : ∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1)
    (y : ResidueField v.valuationSubring) (hy : y ∈ IsValIffPred12 s v hc) : ∃ n : ℕ, 0 < n ∧ y ^ s.p ^ n = y := by
  obtain ⟨c, rfl⟩ := (val_eq_lem_56 s v hc).1 hy
  obtain ⟨n, hn, hlt⟩ := hfix c c.2
  refine ⟨n, hn, ?_⟩
  have h0 : residue v.valuationSubring (IsValLePred s v hc (c ^ s.p ^ n - c)) = 0 := by
    rw [val_iff_lem_16, val_eq_lem_134, hc]
    push_cast
    exact hlt
  rw [map_sub, map_pow, map_sub, map_pow] at h0
  exact sub_eq_zero.1 h0

theorem artin_galois_prop_lem_1668 (hfix : ∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) :
    PerfectField (IsValIffPred12 s v hc) := by
  haveI := val_eq_lem_360 s v hc
  haveI : CharP (IsValIffPred12 s v hc) s.p := artin_galois_eq_of_val_lem_12 s v hc _
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : ExpChar (IsValIffPred12 s v hc) s.p := ExpChar.prime s.prime
  haveI : PerfectRing (IsValIffPred12 s v hc) s.p := PerfectRing.ofSurjective _ s.p fun y => by
    obtain ⟨n, hn, hy⟩ := artin_galois_lt_of_val_lem_2 s v hc hfix y y.2
    refine ⟨⟨(y : ResidueField v.valuationSubring) ^ s.p ^ (n - 1), pow_mem y.2 _⟩, Subtype.ext ?_⟩
    rw [frobenius_def]
    simp only [SubmonoidClass.coe_pow]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn, hy]
  exact PerfectRing.toPerfectField _ s.p

theorem separable_prop_lem_8 {L₁ L₂ K : Type} [Field L₁] [Field L₂] [Field K] [Algebra L₁ K]
    [Algebra L₂ K] (φ : L₁ →+* L₂) (hφ : ∀ a, algebraMap L₂ K (φ a) = algebraMap L₁ K a) {y : K}
    (hy : IsSeparable L₁ y) : IsSeparable L₂ y := by
  letI : Algebra L₁ L₂ := φ.toAlgebra
  haveI : IsScalarTower L₁ L₂ K := IsScalarTower.of_algebraMap_eq fun a => (hφ a).symm
  exact hy.tower_top L₂

theorem val_mem_lem_66 {g : ℕ} (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1) (a : ResidueField v.valuationSubring)
    (ha : a ∈ Subfield.closure (Set.range (IsMvpolyPolyValLePred2 v T hT))) :
    ∃ z : v.valuationSubring, (z : F) ∈ Subfield.closure (Set.range T) ∧ residue _ z = a := by
  induction ha using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨⟨T i, hT i⟩, Subfield.subset_closure ⟨i, rfl⟩, rfl⟩
  | one => exact ⟨1, by simpa using one_mem (Subfield.closure (Set.range T)), map_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, by simpa using add_mem ha hb, map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨-a, by simpa using neg_mem ha, map_neg _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, by simpa using mul_mem ha hb, map_mul _ _ _⟩
  | inv x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    by_cases h0 : residue v.valuationSubring a = 0
    · exact ⟨0, by simpa using zero_mem (Subfield.closure (Set.range T)), by rw [h0, inv_zero, map_zero]⟩
    · have hu : IsUnit a := (residue_ne_zero_iff_isUnit a).1 h0
      have hmul : ((↑hu.unit⁻¹ : v.valuationSubring) : F) * (a : F) = 1 := by
        have := congrArg (fun z : v.valuationSubring => (z : F)) hu.val_inv_mul
        simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using this
      refine ⟨↑hu.unit⁻¹, ?_, ?_⟩
      · rw [eq_inv_of_mul_eq_one_left hmul]
        exact inv_mem ha
      · refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, hu.val_inv_mul, map_one]

end

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisUnitsNs

namespace Arithmetic2.AbelianHeights.Dual
open IsLocalRing Polynomial ArtinGaloisUnitsNs
open scoped NNReal

public theorem polynomial_rings_eq_lem_3640 : IsCoreArithmeticEqPred730 := by
  intro h_step_hyp_48964 h_le_hyp_1434 F _ _ s v g T hB hG
  classical
  have hc : ∀ c, v (algebraMap ArtinGaloisStruct462 F c) = s.v c := fun c => by
    have := hG (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C] at this
    rw [this]
    by_cases h0 : c = 0
    · simp [h0]
    · refine le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.le_sup_of_le (b := 0) ?_ ?_)
      · rw [MvPolynomial.coeff_C]; split_ifs <;> simp
      · simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, h0]
      · simp [MvPolynomial.coeff_C]
  have hT : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X] at this
    rw [this]
    exact Finset.sup_le fun d _ => by rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  obtain ⟨-, hfix, -, -⟩ := h_le_hyp_1434 s
  haveI := artin_galois_prop_lem_1668 s v hc hfix
  haveI := val_eq_lem_360 s v hc
  have hind := polynomial_rings_prop_of_mvpoly_poly_lem_244 s v hc T hT hG
  haveI := val_finite_lem s v hc T hT hB hG
  have val_prod_le_lem_4 : IsTranscendenceBasis (IsValIffPred12 s v hc) (IsMvpolyPolyValLePred2 v T hT) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  haveI : Algebra.EssFiniteType (IsValIffPred12 s v hc) (ResidueField v.valuationSubring) := by
    haveI : Algebra.EssFiniteType (IsValIffPred12 s v hc)
        (IntermediateField.adjoin (IsValIffPred12 s v hc) (Set.range (IsMvpolyPolyValLePred2 v T hT))) :=
      IntermediateField.essFiniteType_iff.2 ⟨Finset.univ.image (IsMvpolyPolyValLePred2 v T hT), by simp⟩
    exact Algebra.EssFiniteType.comp (IsValIffPred12 s v hc)
      (IntermediateField.adjoin (IsValIffPred12 s v hc) (Set.range (IsMvpolyPolyValLePred2 v T hT))) _
  obtain ⟨S, hS, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (IsValIffPred12 s v hc)
    (ResidueField v.valuationSubring)
  have hcard : Fintype.card S = g := by
    have := hS.lift_cardinalMk_eq val_prod_le_lem_4
    simpa using this
  let e : Fin g ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  choose z hz using fun i : Fin g => residue_surjective ((e i : S) : ResidueField v.valuationSubring)
  let T' : Fin g → F := fun i => (z i : F)
  have hT' : ∀ i, v (T' i) ≤ 1 := fun i => (z i).2
  have hres : IsMvpolyPolyValLePred2 v T' hT' = fun i => ((e i : S) : ResidueField v.valuationSubring) := funext hz
  have h_inj_hyp_40 : AlgebraicIndependent (IsValIffPred12 s v hc) (IsMvpolyPolyValLePred2 v T' hT') := by
    rw [hres]
    exact hS.1.comp e e.injective
  have hG' := polynomial_rings_prop_lem_394 s v hc T' hT' h_inj_hyp_40
  have hAI : AlgebraicIndependent ArtinGaloisStruct462 T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 coeff_ne_zero_of_val_lem
    have h1 := hG' P
    rw [hP, map_zero] at h1
    have h2 := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1] at h2
    exact hd ((Valuation.zero_iff s.v).1 (nonpos_iff_eq_zero.1 h2))
  have hB' : LinearRecurrenceNs4 ArtinGaloisStruct462 T' := ((h_step_hyp_48964 ArtinGaloisStruct462 F g T).2.2 hB).2.1 T' hAI
  refine ⟨T', hB', hG', ?_⟩
  intro x hx
  obtain ⟨y, h_step_hyp_61354⟩ : ∃ y, residue v.valuationSubring (⟨x, hx⟩ : v.valuationSubring) = y := ⟨_, rfl⟩
  let A : Subfield (ResidueField v.valuationSubring) := Subfield.closure (Set.range (IsMvpolyPolyValLePred2 v T' hT'))
  haveI : CharP A s.p := artin_galois_eq_of_val_lem_12 s v hc A
  let B : IntermediateField A (ResidueField v.valuationSubring) :=
    IntermediateField.adjoin A (Set.range (algebraMap (IsValIffPred12 s v hc) (ResidueField v.valuationSubring)))
  haveI hAB : Algebra.IsSeparable A B := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨w, rfl⟩
    obtain ⟨n, hn, hw⟩ := artin_galois_lt_of_val_lem_2 s v hc hfix w w.2
    refine Polynomial.Separable.of_dvd (galois_poly_separable s.p (s.p ^ n) (dvd_pow_self _ hn.ne'))
      (minpoly.dvd A _ ?_)
    rw [map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
    exact hw
  have hle : ∀ a ∈ IntermediateField.adjoin (IsValIffPred12 s v hc) (S : Set (ResidueField v.valuationSubring)),
      a ∈ B := by
    intro a ha
    have ha' : a ∈ (IntermediateField.adjoin (IsValIffPred12 s v hc)
      (S : Set (ResidueField v.valuationSubring))).toSubfield := ha
    rw [IntermediateField.adjoin_toSubfield] at ha'
    refine (Subfield.closure_le (t := B.toSubfield)).2 ?_ ha'
    rintro w (⟨u, rfl⟩ | hw)
    · exact IntermediateField.subset_adjoin A _ ⟨u, rfl⟩
    · have hw' : w = IsMvpolyPolyValLePred2 v T' hT' (e.symm ⟨w, hw⟩) := by
        rw [hres]
        simp
      rw [hw']
      exact B.algebraMap_mem ⟨_, Subfield.subset_closure ⟨_, rfl⟩⟩
  haveI hBK : Algebra.IsSeparable B (ResidueField v.valuationSubring) := ⟨fun w =>
    separable_prop_lem_8 ((algebraMap (IntermediateField.adjoin (IsValIffPred12 s v hc)
      (S : Set (ResidueField v.valuationSubring))) (ResidueField v.valuationSubring)).codRestrict B
        fun a => hle a a.2) (fun _ => rfl) (Algebra.IsSeparable.isSeparable _ w)⟩
  haveI : Algebra.IsSeparable A (ResidueField v.valuationSubring) := Algebra.IsSeparable.trans A B _
  have hy : IsSeparable A y := Algebra.IsSeparable.isSeparable A y
  have hm0 : aeval y (minpoly A y) = 0 := minpoly.aeval A y
  have hm1 : aeval y (derivative (minpoly A y)) ≠ 0 := hy.aeval_derivative_ne_zero hm0
  choose ℓ h_le_hyp_7590 h_step_hyp_19148 using fun i : ℕ => val_mem_lem_66 v T' hT'
    ((minpoly A y).coeff i : ResidueField v.valuationSubring) ((minpoly A y).coeff i).2
  let val_exists_lem_44 : (v.valuationSubring)[X] := ∑ i ∈ (minpoly A y).support, monomial i (ℓ i)
  have h_coeff_hyp_64 : ∀ n, val_exists_lem_44.coeff n = if n ∈ (minpoly A y).support then ℓ n else 0 := by
    intro n
    simp [val_exists_lem_44, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  have h_step_hyp_9986 : val_exists_lem_44.map (residue v.valuationSubring) = (minpoly A y).map (algebraMap A _) := by
    ext n
    rw [coeff_map, coeff_map, h_coeff_hyp_64]
    split_ifs with h
    · exact h_step_hyp_19148 n
    · rw [map_zero, Polynomial.notMem_support_iff.1 h, map_zero]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ p : (v.valuationSubring)[X], residue v.valuationSubring (p.eval ⟨x, hx⟩) =
      (p.map (residue v.valuationSubring)).eval y := fun p => by
    rw [eval_map, ← h_step_hyp_61354, eval₂_at_apply]
  have hcoe : ∀ p : (v.valuationSubring)[X], (p.map v.valuationSubring.subtype).eval x =
      ((p.eval ⟨x, hx⟩ : v.valuationSubring) : F) := fun p => by
    rw [eval_map]
    exact eval₂_at_apply v.valuationSubring.subtype (⟨x, hx⟩ : v.valuationSubring)
  refine ⟨val_exists_lem_44.map v.valuationSubring.subtype, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coeff_map, h_coeff_hyp_64]
    split_ifs
    · exact h_le_hyp_7590 i
    · rw [map_zero]
      exact zero_mem _
  · rw [coeff_map]
    exact (val_exists_lem_44.coeff i).2
  · rw [hcoe, ← ArtinGaloisUnitsNs.val_iff_lem_16, matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_9986, eval_map_algebraMap]
    exact hm0
  · rw [derivative_map, hcoe]
    refine mvpoly_poly_exists_of_val_lem_2 v _ ?_
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← derivative_map, h_step_hyp_9986, derivative_map, eval_map_algebraMap]
    exact hm1

end Arithmetic2.AbelianHeights.Dual
