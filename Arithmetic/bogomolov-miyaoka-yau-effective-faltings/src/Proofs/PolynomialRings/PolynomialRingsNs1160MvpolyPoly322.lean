import Mathlib

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.PolynomialRingsNs1160

open MvPolynomial

variable {ι k : Type*} [Field k]

open scoped Classical in
def mvpolyPolyDef_322 (p : ι → k) (S : Set ι) :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i => if i ∈ S then C (p i) else X i

theorem polynomial_rings_eq_lem_3928 (p : ι → k) {S T : Set ι}
    (h : S ⊆ T) : (mvpolyPolyDef_322 p T).comp (mvpolyPolyDef_322 p S) = mvpolyPolyDef_322 p T := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i ∈ S
  · simp [mvpolyPolyDef_322, hi, h hi, MvPolynomial.algebraMap_eq]
  · simp [mvpolyPolyDef_322, hi]

theorem polynomial_rings_le_lem_28 (p : ι → k) {S T : Set ι} (h : S ⊆ T) :
    RingHom.ker (mvpolyPolyDef_322 p S) ≤ RingHom.ker (mvpolyPolyDef_322 p T) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← polynomial_rings_eq_lem_3928 p h, AlgHom.comp_apply, hf, map_zero]

open scoped Classical in
theorem polynomial_rings_mem_lem_642 (p : ι → k) (S : Set ι) (i : ι) :
    mvpolyPolyDef_322 p S (X i - C (p i)) = if i ∈ S then 0 else X i - C (p i) := by
  by_cases hi : i ∈ S <;> simp [mvpolyPolyDef_322, hi, MvPolynomial.algebraMap_eq]

theorem mvpoly_poly_ne_zero_lem_4 (c : k) (i : ι) : (X i - C c : MvPolynomial ι k) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

theorem mvpoly_poly_eq_lem_954 (p : ι → k) (f : MvPolynomial ι k) :
    mvpolyPolyDef_322 p Set.univ f = C (MvPolynomial.eval p f) := by
  have : mvpolyPolyDef_322 p Set.univ = (Algebra.ofId k (MvPolynomial ι k)).comp (aeval p) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [mvpolyPolyDef_322, MvPolynomial.algebraMap_eq]
  rw [this, AlgHom.comp_apply]
  simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq]

theorem mvpoly_poly_card_le_lem_68 [Fintype ι] (p : ι → k) :
    (Fintype.card ι : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval p)).height := by
  classical
  set e := Fintype.equivFin ι
  let S : ℕ → Set ι := fun j => {i | (e i : ℕ) < j}
  let Q : ℕ → PrimeSpectrum (MvPolynomial ι k) := fun j =>
    ⟨RingHom.ker (mvpolyPolyDef_322 p (S j)), RingHom.ker_isPrime _⟩
  have hS : ∀ j, S j ⊆ S (j + 1) := fun j i hi => by
    simp only [S, Set.mem_ofPred_eq] at hi ⊢; omega
  have core_arithmetic_exists_lem_630 : ∀ j : Fin (Fintype.card ι), Q j < Q (j + 1) := by
    intro j
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_le_of_ne (polynomial_rings_le_lem_28 p (hS j)) fun heq => ?_
    have core_arithmetic_prop_lem_2620 : X (e.symm j) - C (p (e.symm j)) ∈ RingHom.ker (mvpolyPolyDef_322 p (S (j + 1))) := by
      rw [RingHom.mem_ker, polynomial_rings_mem_lem_642]
      simp [S]
    have hout : X (e.symm j) - C (p (e.symm j)) ∉ RingHom.ker (mvpolyPolyDef_322 p (S j)) := by
      rw [RingHom.mem_ker, polynomial_rings_mem_lem_642]
      simpa [S] using mvpoly_poly_ne_zero_lem_4 (p (e.symm j)) (e.symm j)
    exact hout (heq.ge core_arithmetic_prop_lem_2620)
  let c : LTSeries (PrimeSpectrum (MvPolynomial ι k)) :=
    LTSeries.mk (Fintype.card ι) (fun j => Q j) (Fin.strictMono_iff_lt_succ.2 fun j => by
      simpa using core_arithmetic_exists_lem_630 j)
  have hprime : (RingHom.ker (MvPolynomial.eval p)).IsPrime := RingHom.ker_isPrime _
  have hlast : c.last ≤ ⟨RingHom.ker (MvPolynomial.eval p), hprime⟩ := by
    rw [← PrimeSpectrum.asIdeal_le_asIdeal]
    intro f hf
    have h_mvpoly_poly_hyp_42 : S (Fintype.card ι) = Set.univ := Set.eq_univ_of_forall fun i => (e i).2
    have hf' : mvpolyPolyDef_322 p (S (Fintype.card ι)) f = 0 := hf
    rw [h_mvpoly_poly_hyp_42, mvpoly_poly_eq_lem_954] at hf'
    rw [RingHom.mem_ker]
    simpa using hf'
  have := Order.length_le_height hlast
  rw [← PrimeSpectrum.height_eq_orderHeight] at this
  simpa [c] using this

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.PolynomialRingsNs1160
