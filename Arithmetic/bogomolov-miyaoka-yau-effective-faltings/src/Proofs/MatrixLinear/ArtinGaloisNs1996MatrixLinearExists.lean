module
public import Proofs.ArtinGalois.ArtinGaloisNs1996MvpolyPolyIdeal
public import Proofs.SchemesCurves.MatrixLinearNs2526MvpolyPolyEq
public import Proofs.ArtinGalois.MatrixLinearNs2526ArtinGalois394

@[expose] public section

noncomputable section

namespace Arithmetic2.AmpleCotangent.ArtinGaloisNs1996

open Module

variable {K : Type} [Field K] [CharZero K]

theorem matrix_linear_exists_lem_618 (hK : (⊤ : IntermediateField ℚ K).FG) :
    ∃ (n : ℕ) (T : Fin n → K), IsTranscendenceBasis ℚ T := by
  obtain ⟨s, hs⟩ := hK
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s : Set K)
  have : Finite t := (s.finite_toSet.subset primeSpectrumIdealPrimeDef).to_subtype
  exact ⟨Nat.card t, _, ht.comp_equiv (Finite.equivFin t).symm⟩

theorem matrix_linear_eq_zero_lem_1084 (d : Derivation ℚ K K) {x : K} (hx : x ∈ (⊥ : IntermediateField ℚ K)) :
    d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem sum_mem_lem_2000 {n : ℕ} (g : Fin n → K) (D : Fin n → Derivation ℚ K K) (x : K) :
    (∑ i, g i • D i) x = ∑ i, g i * D i x := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem matrix_linear_nonempty_lem_4 {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    Nonempty (Basis (Fin n) K (Derivation ℚ K K)) := by
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  obtain ⟨D, -, hD⟩ := Arithmetic2.V.MatrixLinearNs2526.mvpoly_poly_eq_lem_608 K ⊥ (Fin n) T hbot
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simpa [sum_mem_lem_2000, hD, Finset.sum_ite_eq'] using h
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have witt_subspace_eq_zero_lem_174 : d - ∑ i, d (T i) • D i = 0 := by
      refine Arithmetic2.V.MatrixLinearNs2526.artin_galois_eq_lem_1400 K ⊥ K (Fin n) T hbot _ (fun x hx => ?_) (fun j => ?_)
      · rw [Derivation.sub_apply, sum_mem_lem_2000, matrix_linear_eq_zero_lem_1084 d hx]
        simp [matrix_linear_eq_zero_lem_1084 _ hx]
      · rw [Derivation.sub_apply, sum_mem_lem_2000]
        simp [hD, Finset.sum_ite_eq']
    rw [sub_eq_zero.1 witt_subspace_eq_zero_lem_174]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli mvpoly_poly_submodule_exists_lem_6⟩

theorem schemesCurvesDef_206 : MatrixLinearNs1516 := by
  intro K _ _ hK
  obtain ⟨n, T, hT⟩ := matrix_linear_exists_lem_618 hK
  obtain ⟨b⟩ := matrix_linear_nonempty_lem_4 hT
  refine ⟨n, b, fun hn => ?_⟩
  subst hn
  exact hT.isEmpty_iff_isAlgebraic.1 inferInstance

end Arithmetic2.AmpleCotangent.ArtinGaloisNs1996
