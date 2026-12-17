import Mathlib

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs3453

open MvPolynomial

variable {ι k : Type*} [Field k]

open scoped Classical in
def mvpolyAlgHomAevalDef_6 (p : ι → k) (S : Set ι) :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i => if i ∈ S then C (p i) else X i

theorem aux_eq_lem_8808 (p : ι → k) {S T : Set ι}
    (h : S ⊆ T) : (mvpolyAlgHomAevalDef_6 p T).comp (mvpolyAlgHomAevalDef_6 p S) = mvpolyAlgHomAevalDef_6 p T := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i ∈ S
  · simp [mvpolyAlgHomAevalDef_6, hi, h hi, MvPolynomial.algebraMap_eq]
  · simp [mvpolyAlgHomAevalDef_6, hi]

theorem ring_hom_le_lem (p : ι → k) {S T : Set ι} (h : S ⊆ T) :
    RingHom.ker (mvpolyAlgHomAevalDef_6 p S) ≤ RingHom.ker (mvpolyAlgHomAevalDef_6 p T) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← aux_eq_lem_8808 p h, AlgHom.comp_apply, hf, map_zero]

open scoped Classical in
theorem aux_eq_lem_16557 (p : ι → k) (S : Set ι) (i : ι) :
    mvpolyAlgHomAevalDef_6 p S (X i - C (p i)) = if i ∈ S then 0 else X i - C (p i) := by
  by_cases hi : i ∈ S <;> simp [mvpolyAlgHomAevalDef_6, hi, MvPolynomial.algebraMap_eq]

theorem mvpoly_ne_zero_lem_2 (c : k) (i : ι) : (X i - C c : MvPolynomial ι k) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

theorem mvpoly_eval_eq_lem_18 (p : ι → k) (f : MvPolynomial ι k) :
    mvpolyAlgHomAevalDef_6 p Set.univ f = C (MvPolynomial.eval p f) := by
  have : mvpolyAlgHomAevalDef_6 p Set.univ = (Algebra.ofId k (MvPolynomial ι k)).comp (aeval p) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [mvpolyAlgHomAevalDef_6, MvPolynomial.algebraMap_eq]
  rw [this, AlgHom.comp_apply]
  simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq]

theorem mvpoly_ring_hom_le_lem_3 [Fintype ι] (p : ι → k) :
    (Fintype.card ι : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval p)).height := by
  classical
  set e := Fintype.equivFin ι
  let S : ℕ → Set ι := fun j => {i | (e i : ℕ) < j}
  let Q : ℕ → PrimeSpectrum (MvPolynomial ι k) := fun j =>
    ⟨RingHom.ker (mvpolyAlgHomAevalDef_6 p (S j)), RingHom.ker_isPrime _⟩
  have hS : ∀ j, S j ⊆ S (j + 1) := fun j i hi => by
    simp only [S, Set.mem_ofPred_eq] at hi ⊢; omega
  have aux_sym_5024 : ∀ j : Fin (Fintype.card ι), Q j < Q (j + 1) := by
    intro j
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_le_of_ne (ring_hom_le_lem p (hS j)) fun heq => ?_
    have aux_sym_7472 : X (e.symm j) - C (p (e.symm j)) ∈ RingHom.ker (mvpolyAlgHomAevalDef_6 p (S (j + 1))) := by
      rw [RingHom.mem_ker, aux_eq_lem_16557]
      simp [S]
    have hout : X (e.symm j) - C (p (e.symm j)) ∉ RingHom.ker (mvpolyAlgHomAevalDef_6 p (S j)) := by
      rw [RingHom.mem_ker, aux_eq_lem_16557]
      simpa [S] using mvpoly_ne_zero_lem_2 (p (e.symm j)) (e.symm j)
    exact hout (heq.ge aux_sym_7472)
  let c : LTSeries (PrimeSpectrum (MvPolynomial ι k)) :=
    LTSeries.mk (Fintype.card ι) (fun j => Q j) (Fin.strictMono_iff_lt_succ.2 fun j => by
      simpa using aux_sym_5024 j)
  have hprime : (RingHom.ker (MvPolynomial.eval p)).IsPrime := RingHom.ker_isPrime _
  have hlast : c.last ≤ ⟨RingHom.ker (MvPolynomial.eval p), hprime⟩ := by
    rw [← PrimeSpectrum.asIdeal_le_asIdeal]
    intro f hf
    have h_step_13458 : S (Fintype.card ι) = Set.univ := Set.eq_univ_of_forall fun i => (e i).2
    have hf' : mvpolyAlgHomAevalDef_6 p (S (Fintype.card ι)) f = 0 := hf
    rw [h_step_13458, mvpoly_eval_eq_lem_18] at hf'
    rw [RingHom.mem_ker]
    simpa using hf'
  have := Order.length_le_height hlast
  rw [← PrimeSpectrum.height_eq_orderHeight] at this
  simpa [c] using this

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs3453
