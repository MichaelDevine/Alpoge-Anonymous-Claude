import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace CoreArithmeticNs2880

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem convex_measure_mem_lem_6 {P : ValuationSubring K} {x : K} (h : x ∉ P) : x⁻¹ ∈ P :=
  (P.mem_or_inv_mem x).resolve_left h

theorem polynomial_rings_subset_lem_14 {s : Set K} (P : ValuationSubring K) (hP : Over F P) (hs : s ⊆ P) :
    (Algebra.adjoin F s : Set K) ⊆ P := by
  let B : Subalgebra F K := { P.toSubring with algebraMap_mem' := hP }
  exact Algebra.adjoin_le (S := B) hs

theorem core_arithmetic_exists_lem_274 (h_step_hyp_27448 : ValAbsStruct8) (hPa : CoreArithmeticNs2976) (D : Subalgebra F K) (hD : ArtinGaloisStruct650 D)
    (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K) (hc : c ≠ 0)
    (hS : ∀ P ∈ S, (D : Set K) ⊆ P) (ha : ∀ P ∈ S, a P ∈ P) (hc' : ∀ P ∈ S, c⁻¹ ∈ P) :
    ∃ f ∈ D, ∀ P ∈ S, c * (f - a P) ∈ P := by
  have : IsDedekindDomain D.toSubring := hD.val_fld_3698
  have : IsFractionRing D.toSubring K := hD.fraction
  obtain ⟨f, hf₁, hf₂⟩ := hPa K D.toSubring inferInstance inferInstance S a c hS
  refine ⟨f, ?_, hf₁⟩
  have hmem := (h_step_hyp_27448 K D.toSubring inferInstance inferInstance).1 D.toSubring le_rfl f
    (fun W hW => by
      by_cases h : W ∈ S
      · have e : f = c⁻¹ * (c * (f - a W)) + a W := by field_simp; ring
        rw [e]
        exact add_mem (mul_mem (hc' W h) (hf₁ W h)) (ha W h)
      · exact hf₂ W h hW)
  exact hmem

end CoreArithmeticNs2880

theorem CoreArithmeticNs2880 : IsCoreArithmeticEqPred804 := by
  classical
  intro h_step_hyp_3012 hPl h_step_hyp_27448 hPa hCA M Γ Q A ψ hA hψ
  have h_step_hyp_31830 : IsArtinGaloisExistsPred16 M.F M.K := M.function.1
  have h_inj_hyp_124 : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.mp h)
  have h_ne_zero_hyp_1598 : ψ ≠ 0 := by
    rintro rfl
    exact hψ (isAlgebraic_zero)
  obtain ⟨hcov, hsub, -, -, -⟩ := h_step_hyp_3012 M.F M.K h_step_hyp_31830 ψ⁻¹ h_inj_hyp_124
  have hfin := (hPl M.F M.K h_step_hyp_31830).1 ψ
  constructor
  · intro b hb
    obtain ⟨ch, hch, hle, -⟩ := hA.artin_galois_eq_lem_7100
    obtain ⟨hD, -, h_step_hyp_49848⟩ := hCA M ch hch
    have h_prod_hyp_16 : {P : ValuationSubring M.K | Over M.F P ∧ (A : Set M.K) ⊆ P ∧ ψ ∉ P}.Finite :=
      hfin.subset fun P h => ⟨h.1, h.2.2⟩
    obtain ⟨f, h_nat_deg_hyp_6, hf⟩ := CoreArithmeticNs2880.core_arithmetic_exists_lem_274 h_step_hyp_27448 hPa _ hD h_prod_hyp_16.toFinset (fun _ => b) ψ h_ne_zero_hyp_1598
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact CoreArithmeticNs2880.polynomial_rings_subset_lem_14 P hP.1 fun x hx => hP.2.1 (hle hx))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (CoreArithmeticNs2880.convex_measure_mem_lem_6 hP.2.2) hb)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact CoreArithmeticNs2880.convex_measure_mem_lem_6 hP.2.2)
    obtain ⟨a', ha', matrix_eq_lem_2288⟩ := (h_step_hyp_49848 f).1 h_nat_deg_hyp_6
    refine ⟨a', ha', a' • f, hle matrix_eq_lem_2288, fun P hP h_eq_hyp_2550 h_mem_hyp_2264 => ?_⟩
    have h_step_hyp_36616 : P ∈ h_prod_hyp_16.toFinset := (Set.Finite.mem_toFinset _).2 ⟨hP, h_eq_hyp_2550, h_mem_hyp_2264⟩
    have hc : algebraMap M.O M.K a' ∈ P := by
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
      exact hP _
    have e : ψ * (a' • b - a' • f) = -(algebraMap M.O M.K a') * (ψ * (f - b)) := by
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [e]
    exact mul_mem (neg_mem hc) (hf P h_step_hyp_36616)
  · intro a c y hc hca
    let ap : ValuationSubring M.K → M.K := fun P =>
      if (A : Set M.K) ⊆ P then a else algebraMap M.F M.K y
    have hu0 : algebraMap M.F M.K (algebraMap M.O M.F c) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap M.F M.K).injective,
        map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)]
      exact hc
    obtain ⟨b, h_eq_hyp_6258, hb⟩ := CoreArithmeticNs2880.core_arithmetic_exists_lem_274 h_step_hyp_27448 hPa _ hcov.1 hfin.toFinset ap ψ h_ne_zero_hyp_1598
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (CoreArithmeticNs2880.convex_measure_mem_lem_6 hP.2))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        simp only [ap]
        split_ifs with h_eq_hyp_2550
        · have e : a = (algebraMap M.F M.K (algebraMap M.O M.F c))⁻¹ * (c • a) := by
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
              inv_mul_cancel₀ hu0, one_mul]
          rw [e, ← map_inv₀]
          exact mul_mem (hP.1 _) (h_eq_hyp_2550 hca)
        · exact hP.1 y)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact CoreArithmeticNs2880.convex_measure_mem_lem_6 hP.2)
    refine ⟨b, h_eq_hyp_6258, fun P hP h_eq_hyp_2550 h_mem_hyp_2264 => ?_, fun P hP h_eq_hyp_2550 h_mem_hyp_2264 => ?_⟩
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, h_mem_hyp_2264⟩)
      simpa [ap, h_eq_hyp_2550] using h
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, h_mem_hyp_2264⟩)
      simpa [ap, h_eq_hyp_2550] using h

end Arithmetic2.SmoothCurve
