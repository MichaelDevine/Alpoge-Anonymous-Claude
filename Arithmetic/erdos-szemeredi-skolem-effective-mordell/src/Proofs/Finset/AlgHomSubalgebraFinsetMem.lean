import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs4940

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem aux_lem_242 {P : ValuationSubring K} {x : K} (h : x ∉ P) : x⁻¹ ∈ P :=
  (P.mem_or_inv_mem x).resolve_left h

theorem aux_lem_3985 {s : Set K} (P : ValuationSubring K) (hP : Over F P) (hs : s ⊆ P) :
    (Algebra.adjoin F s : Set K) ⊆ P := by
  let B : Subalgebra F K := { P.toSubring with algebraMap_mem' := hP }
  exact Algebra.adjoin_le (S := B) hs

theorem mem_of_subalgebra_finset_lem (h_step_24275 : subringDef_28) (hPa : AuxNs5072) (D : Subalgebra F K) (hD : SubalgebraStruct2 D)
    (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K) (hc : c ≠ 0)
    (hS : ∀ P ∈ S, (D : Set K) ⊆ P) (ha : ∀ P ∈ S, a P ∈ P) (hc' : ∀ P ∈ S, c⁻¹ ∈ P) :
    ∃ f ∈ D, ∀ P ∈ S, c * (f - a P) ∈ P := by
  have : IsDedekindDomain D.toSubring := hD.fld_1644
  have : IsFractionRing D.toSubring K := hD.fraction
  obtain ⟨f, hf₁, hf₂⟩ := hPa K D.toSubring inferInstance inferInstance S a c hS
  refine ⟨f, ?_, hf₁⟩
  have hmem := (h_step_24275 K D.toSubring inferInstance inferInstance).1 D.toSubring le_rfl f
    (fun W hW => by
      by_cases h : W ∈ S
      · have e : f = c⁻¹ * (c * (f - a W)) + a W := by field_simp; ring
        rw [e]
        exact add_mem (mul_mem (hc' W h) (hf₁ W h)) (ha W h)
      · exact hf₂ W h hW)
  exact hmem

end AuxNs4940

theorem AuxNs4940 : auxDef_3866 := by
  classical
  intro h_step_2609 hPl h_step_24275 hPa hCA M Γ Q A ψ hA hψ
  have h_step_28077 : auxDef_145 M.F M.K := M.function.1
  have h_step_20690 : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.mp h)
  have h_step_43690 : ψ ≠ 0 := by
    rintro rfl
    exact hψ (isAlgebraic_zero)
  obtain ⟨hcov, hsub, -, -, -⟩ := h_step_2609 M.F M.K h_step_28077 ψ⁻¹ h_step_20690
  have hfin := (hPl M.F M.K h_step_28077).1 ψ
  constructor
  · intro b hb
    obtain ⟨ch, hch, hle, -⟩ := hA.aux_sym_7565
    obtain ⟨hD, -, h_step_44120⟩ := hCA M ch hch
    have h_step_30417 : {P : ValuationSubring M.K | Over M.F P ∧ (A : Set M.K) ⊆ P ∧ ψ ∉ P}.Finite :=
      hfin.subset fun P h => ⟨h.1, h.2.2⟩
    obtain ⟨f, h_step_9062, hf⟩ := AuxNs4940.mem_of_subalgebra_finset_lem h_step_24275 hPa _ hD h_step_30417.toFinset (fun _ => b) ψ h_step_43690
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact AuxNs4940.aux_lem_3985 P hP.1 fun x hx => hP.2.1 (hle hx))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (AuxNs4940.aux_lem_242 hP.2.2) hb)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact AuxNs4940.aux_lem_242 hP.2.2)
    obtain ⟨a', ha', aux_sym_8343⟩ := (h_step_44120 f).1 h_step_9062
    refine ⟨a', ha', a' • f, hle aux_sym_8343, fun P hP h_step_14678 h_step_29585 => ?_⟩
    have h_step_32314 : P ∈ h_step_30417.toFinset := (Set.Finite.mem_toFinset _).2 ⟨hP, h_step_14678, h_step_29585⟩
    have hc : algebraMap M.O M.K a' ∈ P := by
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
      exact hP _
    have e : ψ * (a' • b - a' • f) = -(algebraMap M.O M.K a') * (ψ * (f - b)) := by
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [e]
    exact mul_mem (neg_mem hc) (hf P h_step_32314)
  · intro a c y hc hca
    let ap : ValuationSubring M.K → M.K := fun P =>
      if (A : Set M.K) ⊆ P then a else algebraMap M.F M.K y
    have hu0 : algebraMap M.F M.K (algebraMap M.O M.F c) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap M.F M.K).injective,
        map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)]
      exact hc
    obtain ⟨b, h_step_36039, hb⟩ := AuxNs4940.mem_of_subalgebra_finset_lem h_step_24275 hPa _ hcov.1 hfin.toFinset ap ψ h_step_43690
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (AuxNs4940.aux_lem_242 hP.2))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        simp only [ap]
        split_ifs with h_step_14678
        · have e : a = (algebraMap M.F M.K (algebraMap M.O M.F c))⁻¹ * (c • a) := by
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
              inv_mul_cancel₀ hu0, one_mul]
          rw [e, ← map_inv₀]
          exact mul_mem (hP.1 _) (h_step_14678 hca)
        · exact hP.1 y)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact AuxNs4940.aux_lem_242 hP.2)
    refine ⟨b, h_step_36039, fun P hP h_step_14678 h_step_29585 => ?_, fun P hP h_step_14678 h_step_29585 => ?_⟩
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, h_step_29585⟩)
      simpa [ap, h_step_14678] using h
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, h_step_29585⟩)
      simpa [ap, h_step_14678] using h

end aux_sym_5167.AuxNs2369
