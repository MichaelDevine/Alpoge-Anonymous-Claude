import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace PolynomialRingsNs494

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem val_eq_lem (O : ValuationSubring K) {z : K} (hz : z ≠ 0) (h1 : z ∈ O)
    (h2 : z⁻¹ ∈ O) :
    O.valuation z = 1 := by
  have hu : IsUnit (⟨z, h1⟩ : O) :=
    ⟨⟨⟨z, h1⟩, ⟨z⁻¹, h2⟩, Subtype.ext (by simp [hz]),
      Subtype.ext (by simp [hz])⟩, rfl⟩
  simpa using (O.valuation_eq_one_iff ⟨z, h1⟩).1 hu

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) {p : ℕ}
    (y : Fin p → K) (hy : ∀ i, y i ∈ O) (P : MvPolynomial (Fin p) L) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hL a
  | add P Q hP hQ => simpa using add_mem hP hQ
  | mul_X P i hP => simpa using mul_mem hP (hy i)

theorem witt_poly_coeff_eq_lem_2 (p : ℕ) (O : ValuationSubring K) (y : Fin p → K) (hT : HasTrdeg L K p)
    (hO : O ≠ ⊤) (hL : ∀ a : L, algebraMap L K a ∈ O) (hy : ∀ i, y i ∈ O) :
    ∃ P : MvPolynomial (Fin p) L, P ≠ 0 ∧ O.valuation (aeval y P) < 1 := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hind : AlgebraicIndependent L y := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra h0
    have := coeff_ne_zero_of_val_lem P h0
    rw [hP, map_zero] at this
    exact absurd this (by simp)
  obtain ⟨s, hs⟩ := hT
  have hb : IsTranscendenceBasis L y :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← hs.cardinalMk_eq_trdeg])
  have halg := hb.isAlgebraic
  set S := Algebra.adjoin L (Set.range y) with h_step_hyp_43226
  have hS : ∀ t ∈ S, t ∈ O ∧ (t ≠ 0 → O.valuation t = 1) := by
    intro t ht
    rw [h_step_hyp_43226, Algebra.adjoin_range_eq_range_aeval] at ht
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ht
    refine ⟨artin_galois_mem_of_mvpoly_poly_lem_90 O hL y hy P, fun h0 => le_antisymm
      ((O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O hL y hy P)) (coeff_ne_zero_of_val_lem P ?_)⟩
    rintro rfl
    simp at h0
  apply hO
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨r, hr0, hri⟩ := (halg.isAlgebraic x).exists_integral_multiple
  let f : S →+* O :=
    { toFun := fun t => ⟨t, (hS t t.2).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra S O := f.toAlgebra
  have : IsScalarTower S O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : IsIntegral O (r • x) := hri.tower_top
  obtain ⟨o, ho⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have hrx : (r : K) * x ∈ O := by
    have h := o.2
    change algebraMap O K o ∈ O at h
    rwa [ho, Subalgebra.smul_def, smul_eq_mul] at h
  have hr : (r : K) ≠ 0 := fun h => hr0 (Subtype.ext h)
  have core_arithmetic_eq_lem_15176 := (hS r r.2).2 hr
  have hinv : (r : K)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, core_arithmetic_eq_lem_15176, inv_one])
  have := mul_mem hinv hrx
  rwa [← mul_assoc, inv_mul_cancel₀ hr, one_mul] at this

end PolynomialRingsNs494

theorem PolynomialRingsNs494 : WittSubspaceStruct6 := by
  intro L K _ _ _ _ p O y hT hO hL hy
  classical
  have hex : ∃ d, ∃ P : MvPolynomial (Fin p) L, P ≠ 0 ∧ P.totalDegree = d ∧
      O.valuation (MvPolynomial.aeval y P) < 1 := by
    obtain ⟨P, hP, core_arithmetic_eq_lem_15176⟩ := PolynomialRingsNs494.witt_poly_coeff_eq_lem_2 p O y hT hO hL hy
    exact ⟨_, P, hP, rfl, core_arithmetic_eq_lem_15176⟩
  obtain ⟨P, hP0, h_eq_hyp_4996, h_step_hyp_25710⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ Q : MvPolynomial (Fin p) L, Q ≠ 0 → Q.totalDegree < Nat.find hex →
      ¬ O.valuation (MvPolynomial.aeval y Q) < 1 :=
    fun Q hQ hlt core_arithmetic_eq_lem_15176 => Nat.find_min hex hlt ⟨Q, hQ, rfl, core_arithmetic_eq_lem_15176⟩
  obtain ⟨i, hi⟩ : ∃ i, MvPolynomial.pderiv i P ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have hC : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      rw [MvPolynomial.coeff_C]
      split_ifs with hm
      · rw [hm]
      · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
          by_contra h
          push Not at h
          exact hm (Finsupp.ext fun j => by simp [h j])
        have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have h1 := MvPolynomial.coeff_pderiv (i := i) P (m - Finsupp.single i 1)
        rw [core_arithmetic_eq_lem_7230 i, AddMonoidAlgebra.coeff_zero, tsub_add_cancel_of_le hle] at h1
        rcases mul_eq_zero.1 h1.symm with h | h
        · exact h
        · exact absurd h (Nat.cast_add_one_ne_zero _)
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP0 (by rw [hC, h, map_zero])
    have := PolynomialRingsNs494.val_eq_lem O (z := algebraMap L K (P.coeff 0))
      ((map_ne_zero_iff _ (algebraMap L K).injective).2 hc0) (hL _)
      (by rw [← map_inv₀]; exact hL _)
    rw [hC, MvPolynomial.aeval_C, this] at h_step_hyp_25710
    exact lt_irrefl _ h_step_hyp_25710
  refine ⟨P, i, h_step_hyp_25710, ?_⟩
  have hlt : (MvPolynomial.pderiv i P).totalDegree < Nat.find hex := by
    rw [← h_eq_hyp_4996]
    obtain ⟨m0, hm0⟩ := MvPolynomial.ne_zero_iff.1 hi
    have key : ∀ m ∈ (MvPolynomial.pderiv i P).support,
        (m.sum fun _ e => e) + 1 ≤ P.totalDegree := by
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hm' : m + Finsupp.single i 1 ∈ P.support :=
        MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
      have := MvPolynomial.le_totalDegree hm'
      rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl] at this
    have hpos : 0 < P.totalDegree :=
      lt_of_lt_of_le (Nat.succ_pos _) (key m0 (MvPolynomial.mem_support_iff.2 hm0))
    rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hpos]
    exact fun m hm => key m hm
  exact le_antisymm ((O.valuation_le_one_iff _).2 (PolynomialRingsNs494.artin_galois_mem_of_mvpoly_poly_lem_90 O hL y hy _))
    (not_lt.1 (artin_galois_exists_of_submodule_matrix_lem _ hi hlt))

end Arithmetic2.ArtinGaloisNs2112
