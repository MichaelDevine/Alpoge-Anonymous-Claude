module
public import Proofs.ArtinGalois.MatrixLinearNs846PrimeSpectrumStruct2
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.CharP.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.MatrixLinearNs846
open Polynomial IsLocalRing Module

public theorem linear_recurrence_eq_lem_206 : PolyFinrankDerivStruct := by
  intro k K _ _ _ F O δ l hl h_step_hyp_62400 h_mem_hyp_4050 hfin IsPolyCoeffNatDegLePred6 x hx
  classical
  let A : ValuationSubring F := O.comap (algebraMap F K)
  let φ : A →+* O := ((algebraMap F K).comp A.subtype).codRestrict O fun a => a.2
  letI : Algebra A O := φ.toAlgebra
  have hφ : ∀ a : A, ((algebraMap A O a : O) : K) = algebraMap F K a := fun _ => rfl
  haveI : IsLocalHom (algebraMap A O) := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 ha
    have hb' : algebraMap F K a * (b : K) = 1 := by
      have := congrArg Subtype.val hb
      simpa [hφ] using this
    have ha0 : (a : F) ≠ 0 := by
      rintro h0
      simp [h0] at hb'
    have hinv : (a : F)⁻¹ ∈ A := by
      show algebraMap F K (a : F)⁻¹ ∈ O
      rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hb']
      exact b.2
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
  have h_step_hyp_25724 : (l : A) ∈ maximalIdeal A := by
    by_contra hnot
    rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hnot
    have hu := hnot.map (algebraMap A O)
    rw [map_natCast, O.valuation_eq_one_iff] at hu
    have : O.valuation (l : K) = 1 := by simpa using hu
    exact (ne_of_lt h_mem_hyp_4050) this
  haveI : CharP (ResidueField A) l := (CharP.charP_iff_prime_eq_zero hl).2 (by
    rw [← map_natCast (residue A), residue_eq_zero_iff]
    exact h_step_hyp_25724)
  let x' : O := ⟨x, hx⟩
  have h_lin_indep_not_hyp : ∃ p : (ResidueField A)[X], p ≠ 0 ∧ p.natDegree ≤ δ ∧ aeval (residue O x') p = 0 := by
    by_contra hnot
    push_neg at hnot
    have hli : LinearIndependent F (fun i : Fin (δ + 1) => x ^ (i : ℕ)) := by
      refine Fintype.linearIndependent_iff.2 fun c hc => ?_
      by_contra coeff_ne_zero_of_val_lem
      push_neg at coeff_ne_zero_of_val_lem
      obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := coeff_ne_zero_of_val_lem
      obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
        (fun i => O.valuation (algebraMap F K (c i))) ⟨i0, Finset.mem_univ _⟩
      have hcj : c j ≠ 0 := by
        intro h0
        have := hj i0 (Finset.mem_univ _)
        rw [h0, map_zero, map_zero, le_zero_iff, map_eq_zero, map_eq_zero] at this
        exact matrix_linear_eq_zero_lem_1390 this
      have ha : ∀ i, c i / c j ∈ A := fun i => by
        show algebraMap F K (c i / c j) ∈ O
        rw [← O.valuation_le_one_iff, map_div₀, map_div₀]
        exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le'
      let a : Fin (δ + 1) → A := fun i => ⟨c i / c j, ha i⟩
      let p : (ResidueField A)[X] := ∑ i, C (residue A (a i)) * X ^ (i : ℕ)
      have hpj : p.coeff j = 1 := by
        simp only [p, finset_sum_coeff, coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single j]
        · rw [if_pos rfl]
          have : a j = 1 := Subtype.ext (div_self hcj)
          rw [this, map_one]
        · intro i _ hij
          rw [if_neg]
          exact fun h => hij (Fin.ext h.symm)
        · simp
      have hp0 : p ≠ 0 := fun h => by simp [h] at hpj
      have hpdeg : p.natDegree ≤ δ :=
        natDegree_sum_le_of_forall_le _ _ fun i _ =>
          (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.2)
      refine hnot p hp0 hpdeg ?_
      have hc' : ∑ i, algebraMap F K (c i) * x ^ (i : ℕ) = 0 := by simpa [Algebra.smul_def] using hc
      have hsum : (∑ i, algebraMap A O (a i) * x' ^ (i : ℕ)) = 0 := by
        apply Subtype.val_injective
        calc ((∑ i, algebraMap A O (a i) * x' ^ (i : ℕ) : O) : K)
            = (algebraMap F K (c j))⁻¹ * ∑ i, algebraMap F K (c i) * x ^ (i : ℕ) := by
              simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hφ]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              show algebraMap F K (c i / c j) * x ^ (i : ℕ) = _
              rw [map_div₀]
              ring
          _ = ((0 : O) : K) := by rw [hc', mul_zero]; rfl
      calc aeval (residue O x') p = residue O (∑ i, algebraMap A O (a i) * x' ^ (i : ℕ)) := by
            simp [p, map_sum, map_mul, map_pow, ResidueField.algebraMap_residue]
        _ = 0 := by rw [hsum, map_zero]
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨p, hp0, hpdeg, hpx⟩ := h_lin_indep_not_hyp
  set coreArithmeticDef_2134 := residue O x'
  have hint : IsIntegral (ResidueField A) coreArithmeticDef_2134 := (isAlgebraic_iff_isIntegral).1 ⟨p, hp0, hpx⟩
  have h_nat_deg_le_hyp_8 : (minpoly (ResidueField A) coreArithmeticDef_2134).natDegree ≤ δ :=
    (natDegree_le_of_dvd (minpoly.dvd _ coreArithmeticDef_2134 hpx) hp0).trans hpdeg
  have h_lt_hyp_1674 : 0 < (minpoly (ResidueField A) coreArithmeticDef_2134).natDegree := minpoly.natDegree_pos hint
  have hsep : (minpoly (ResidueField A) coreArithmeticDef_2134).Separable := by
    rw [separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h0
    have hc := congrArg (fun f => f.coeff ((minpoly (ResidueField A) coreArithmeticDef_2134).natDegree - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    rw [Nat.sub_add_cancel h_lt_hyp_1674, (minpoly.monic hint).coeff_natDegree, one_mul] at hc
    have hcast : (((minpoly (ResidueField A) coreArithmeticDef_2134).natDegree - 1 : ℕ) : ResidueField A) + 1 =
        ((minpoly (ResidueField A) coreArithmeticDef_2134).natDegree : ResidueField A) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel h_lt_hyp_1674]
    rw [hcast, CharP.cast_eq_zero_iff (ResidueField A) l] at hc
    have := Nat.le_of_dvd h_lt_hyp_1674 hc
    omega
  obtain ⟨Q, hQ⟩ := Polynomial.map_surjective (residue A) residue_surjective (minpoly (ResidueField A) coreArithmeticDef_2134)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : A[X], (P.map ((algebraMap F K).comp A.subtype)).eval x =
      (((P.map (algebraMap A O)).eval x' : O) : K) := by
    intro P
    have hcomp : (algebraMap F K).comp A.subtype = O.subtype.comp (algebraMap A O) := RingHom.ext fun _ => rfl
    rw [hcomp, ← Polynomial.map_map, eval_map, show x = O.subtype x' from rfl, eval₂_at_apply]
    rfl
  have hres : ∀ P : A[X], residue O ((P.map (algebraMap A O)).eval x') =
      aeval coreArithmeticDef_2134 (P.map (residue A)) := by
    intro P
    have h_eq_hyp_6194 : (residue O).comp (algebraMap A O) = (algebraMap (ResidueField A) (ResidueField O)).comp
        (residue A) := RingHom.ext fun a => (ResidueField.algebraMap_residue a).symm
    rw [← eval₂_at_apply (residue O), ← eval_map, Polynomial.map_map, h_eq_hyp_6194, ← Polynomial.map_map, eval_map_algebraMap]
  refine ⟨Q.map ((algebraMap F K).comp A.subtype), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coeff_map]
    exact (Q.coeff i).2
  · rw [coeff_map]
    exact SetLike.coe_mem ((Q.coeff i : A) : F)
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← O.valuation_lt_one_iff, ← residue_eq_zero_iff, hres, hQ]
    exact minpoly.aeval _ _
  · rw [derivative_map, matrix_linear_eq_of_mvpoly_poly_lem_12, ← O.valuation_eq_one_iff, ← residue_ne_zero_iff_isUnit, hres, ← derivative_map,
      hQ]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)

end Arithmetic2.AbelianHeights.Neron.MatrixLinearNs846
