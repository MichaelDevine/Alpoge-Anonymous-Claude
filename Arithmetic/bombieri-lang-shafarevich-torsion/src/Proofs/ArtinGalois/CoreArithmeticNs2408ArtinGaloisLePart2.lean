module
public import Proofs.PolynomialRings.MatrixLinearNs726ValuedStruct22
public import Proofs.ArtinGalois.CoreArithmeticNs2408ArtinGaloisStruct306
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual IsLocalRing ArtinGaloisUnitsNs MatrixLinearNs726
open scoped NNReal

namespace ArtinGaloisNs626

theorem artin_galois_le_lem_2784 {X : Type} [Field X] [Algebra ArtinGaloisStruct462 X] {s : ArtinGaloisDefsNs6} {v : Valuation X ℝ≥0} {g : ℕ}
    {U : Fin g → X} (hG : ArtinGaloisNs1820 s.v v U) (i : Fin g) : v (U i) ≤ 1 := by
  have := hG (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X', if_pos rfl, map_one] at this
  exact this.le

theorem artin_galois_prop_lem_574 {X : Type} [Field X] [Algebra ArtinGaloisStruct462 X] (s : ArtinGaloisDefsNs6) (v : Valuation X ℝ≥0)
    (hc : ∀ c, v (algebraMap ArtinGaloisStruct462 X c) = s.v c) {g : ℕ} (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1)
    (hG : ArtinGaloisNs1820 s.v v U) :
    letI := IsMvpolyPolyValLePred s v hc
    AlgebraicIndependent (ValStruct22 s) (IsMvpolyPolyValLePred2 v U hU) := by
  letI := IsMvpolyPolyValLePred s v hc
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ residue_surjective Q
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 coeff_ne_zero_of_val_lem
  rw [MvPolynomial.coeff_map, Ne, ArtinGaloisUnitsNs.val_iff_lem_16, not_lt] at hd
  have core_arithmetic_eq_lem_15176 := mvpoly_poly_val_eq_lem_2 s v U hG P (le_antisymm (P.coeff d).2 hd)
  rw [← polynomial_rings_prop_of_mvpoly_poly_lem_744 s v hc U hU P core_arithmetic_eq_lem_15176.le, ArtinGaloisUnitsNs.val_iff_lem_16] at hQ
  exact absurd core_arithmetic_eq_lem_15176 (ne_of_lt hQ)

theorem artin_galois_prop_lem_748 {E Ω : Type} [Field E] [Field Ω] (w : Valuation Ω ℝ≥0) (f : E →+* Ω) {g : ℕ}
    (t : Fin g → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (h : letI := IsValLePred6 w f
      AlgebraicIndependent (ResidueField (w.comap f).valuationSubring) (IsMvpolyPolyValLePred2 w t ht)) :
    letI := f.toAlgebra; ArtinGaloisNs1820 (w.comap f) w t := by
  letI := IsValLePred6 w f
  letI := f.toAlgebra
  intro P
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨c, Q, hc0, hPQ, d, hd⟩ := PolynomialRingsTowerNs.mvpoly_poly_coeff_exists_lem_54 (w.comap f) P hP
  have hcoe : ((MvPolynomial.eval₂ (valDef_10 w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) Q :
      w.valuationSubring) : Ω) = MvPolynomial.aeval t (Q.map (w.comap f).valuationSubring.subtype) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype (valDef_10 w f) _ Q
  have hres : residue _ (MvPolynomial.eval₂ (valDef_10 w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) Q) =
      MvPolynomial.aeval (IsMvpolyPolyValLePred2 w t ht) (Q.map (residue _)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  have zmodDef_48 : w (MvPolynomial.aeval t (Q.map (w.comap f).valuationSubring.subtype)) = 1 := by
    rw [← hcoe]
    refine ArtinGaloisUnitsNs.mvpoly_poly_exists_of_val_lem_2 w _ fun h0 => ?_
    rw [hres] at h0
    have h1 := (algebraicIndependent_iff.1 h) _ h0
    have h2 := congrArg (fun p : MvPolynomial (Fin g) (ResidueField (w.comap f).valuationSubring) => p.coeff d) h1
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [ArtinGaloisUnitsNs.val_iff_lem_16, hd] at h2
    exact lt_irrefl _ h2
  have hcoeff : ∀ d', w.comap f (P.coeff d') = w.comap f c * w.comap f (Q.coeff d' : E) := fun d' => by
    rw [hPQ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, map_mul] <;> rfl
  conv_lhs => rw [hPQ, map_mul, MvPolynomial.aeval_C, map_mul, zmodDef_48, mul_one]
  show w.comap f c = P.support.sup fun d => w.comap f (P.coeff d)
  refine le_antisymm (Finset.le_sup_of_le (b := d) ?_ ?_) (Finset.sup_le fun d' _ => ?_)
  · rw [MvPolynomial.mem_support_iff]
    intro h0
    have := hcoeff d
    rw [hd, mul_one, h0, map_zero] at this
    exact hc0 ((Valuation.zero_iff _).1 this.symm)
  · rw [hcoeff, hd, mul_one]
  · rw [hcoeff]
    exact mul_le_of_le_one_right zero_le (Q.coeff d').2

end ArtinGaloisNs626

open ArtinGaloisNs626 in
public theorem artin_galois_eq_lem_5740 : ArtinGaloisNs626.IsArtinGaloisEqPred622 := by
  intro F E Ω _ _ _ _ _ _ a b s w hw g g' T T' hT' hG
  letI := IsMvpolyPolyValLePred s w hw.1
  letI := IsValLePred6 w (b : E →+* Ω)
  have hAB : ∀ i, w (Fin.append (a ∘ T) (b ∘ T') i) ≤ 1 := artin_galois_le_lem_2784 hG
  have hA : ∀ i, w ((a ∘ T) i) ≤ 1 := fun i => by simpa using hAB (Fin.castAdd g' i)
  have hB : ∀ i, w ((b ∘ T') i) ≤ 1 := fun i => hT'.frame.mem i
  have h_eq_hyp_696 : ArtinGaloisNs1820 s.v w (b ∘ T') := fun P => by
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval T' b) P
    rw [AlgHom.comp_apply] at this
    rw [show MvPolynomial.aeval (b ∘ T') P = b (MvPolynomial.aeval T' P) from this.symm]
    exact hT'.matrix_linear_dvd_of_ideal_prime_lem P
  have hsum : AlgebraicIndependent (ValStruct22 s)
      (Sum.elim (IsMvpolyPolyValLePred2 w (a ∘ T) hA) (IsMvpolyPolyValLePred2 w (b ∘ T') hB)) := by
    have := (artin_galois_prop_lem_574 s w hw.1 _ hAB hG).comp (Sum.elim (Fin.castAdd g') (Fin.natAdd g))
      finSumFinEquiv.injective
    convert this using 1
    ext (i | j)
    · dsimp only [IsMvpolyPolyValLePred2, Sum.elim_inl, Function.comp_apply]
      congr 1; exact Subtype.ext (by simp)
    · dsimp only [IsMvpolyPolyValLePred2, Sum.elim_inr, Function.comp_apply]
      congr 1; exact Subtype.ext (by simp)
  set L₀ := IntermediateField.adjoin (ValStruct22 s) (Set.range (IsMvpolyPolyValLePred2 w (b ∘ T') hB))
  have h_lt_hyp_1648 : AlgebraicIndependent L₀ (IsMvpolyPolyValLePred2 w (a ∘ T) hA) :=
    IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 hsum).2
  have sep : ∀ r : (w.comap (b : E →+* Ω)).valuationSubring,
      IsIntegral L₀ (algebraMap (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (ResidueField w.valuationSubring) (residue _ r)) := by
    intro r
    obtain ⟨q, hq, h0, h1⟩ := hT'.IsMvpolyPolyExistsPred114 r r.2
    have := polynomial_rings_prop_of_deriv_coeff_lem s w hw.1 (b ∘ T') hB h_eq_hyp_696 (x := (b : E →+* Ω) r) r.2 (q.map (b : E →+* Ω))
      (fun i => by
        rw [Polynomial.coeff_map]
        exact (Subfield.closure_le.2 (by
            rintro _ ⟨j, rfl⟩
            exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) :
          Subfield.closure (Set.range T') ≤
            (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (b ∘ T'))).toSubfield.comap (b : E →+* Ω)) (hq i).1)
      (fun i => by rw [Polynomial.coeff_map]; exact (hq i).2)
      (by rw [Polynomial.eval_map, Polynomial.eval₂_hom]; exact h0)
      (by rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]; exact h1)
    rw [show algebraMap (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring)
      (residue _ r) = residue _ (valDef_10 w (b : E →+* Ω) r) from ResidueField.map_residue _ _]
    exact this.isIntegral
  haveI : Algebra.IsAlgebraic L₀ (IntermediateField.adjoin L₀ (Set.range (algebraMap
      (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring)))) :=
    IntermediateField.isAlgebraic_adjoin (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨r, rfl⟩ := residue_surjective y
      exact sep r)
  have hS := h_lt_hyp_1648.extendScalars (IntermediateField.adjoin L₀ (Set.range (algebraMap
      (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring))))
  have hκ : AlgebraicIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (IsMvpolyPolyValLePred2 w (a ∘ T) hA) := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    let φ := (algebraMap (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
      (ResidueField w.valuationSubring)).codRestrict (IntermediateField.adjoin L₀ (Set.range (algebraMap
        (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring))))
      fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩
    have hφ : (algebraMap (IntermediateField.adjoin L₀ (Set.range (algebraMap
        (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring))))
        (ResidueField w.valuationSubring)).comp φ = algebraMap _ _ := RingHom.ext fun _ => rfl
    have h0 : MvPolynomial.aeval (IsMvpolyPolyValLePred2 w (a ∘ T) hA) (Q.map φ) = 0 := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hφ, ← MvPolynomial.aeval_def]; exact hQ
    exact MvPolynomial.map_injective φ φ.injective (by rw [(algebraicIndependent_iff.1 hS) _ h0, map_zero])
  exact artin_galois_prop_lem_748 w (b : E →+* Ω) (a ∘ T) hA hκ

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
