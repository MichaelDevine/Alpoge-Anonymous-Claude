module
public import Proofs.Measure.MeasureZmodPrime177

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs1555
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : aux_sym_1797 → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem aux_lem_26925 (n : ℕ) : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [Fact p.Prime] in
theorem nnreal_eq_zero_lem (θ : ℝ≥0) : (fun i μ => (0 : ℕ → ℝ → ℝ≥0) i μ - θ) = 0 := by
  funext i μ
  simp

include S in
theorem eq_zero_of_nnreal_lem_22 (θ : ℝ≥0) : aux_sym_1256.aux_sym_23 W θ (0 : W.M.F) = 0 := by
  have h := of_nnreal_lem_433 S (aux_lem_26925 1) (aux_lem_26925 1) θ (j := 0)
  rw [nnreal_eq_zero_lem, aux_eq_zero_lem_1251 S (AuxNs2796.aux_lem_10079 0).aux_sym_4795, aux_eq_zero_lem_1251 S (AuxNs2796.aux_lem_10079 1).aux_sym_4795, aux_sym_4274] at h
  exact h

theorem of_zmod_nnreal_lem_8 {j : ℕ} (ha : AuxNs5949 (j + 1) a) (hc : AuxNs5949 (j + 1) c) (θ : ℝ≥0)
    {E E' : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E E')) :
    aux_sym_1256.aux_sym_23 W θ (zmodPrimeNnrealDef_6 S (j + 1) a E ⊞₂ zmodPrimeNnrealDef_6 S (j + 1) c E') =
      zmodPrimeNnrealDef_6 S (j + 1) (fun i μ => a i μ - θ) E ⊞₂ zmodPrimeNnrealDef_6 S (j + 1) (fun i μ => c i μ - θ) E' := by
  have aux_sym_4026 : AuxNs2796.AuxStruct27 (AuxNs2796.aux_sym_1563 p j 0 1) (AuxNs2796.aux_sym_9334 p j 0 1) := AuxNs2796.aux_lem_31127 (by norm_num)
  have u0 : AuxNs2909 (AuxNs2796.aux_sym_7866 p j 0) := (AuxNs2796.aux_lem_10079 0).aux_sym_4795
  have u1 : AuxNs2909 (AuxNs2796.aux_sym_7866 p j 1) := (AuxNs2796.aux_lem_10079 1).aux_sym_4795
  have hu : aux_sym_34 (AuxNs2796.aux_sym_9334 p j 0 1)
      (zmodPrimeNnrealDef_6 S (j + 1) a (AuxNs2796.aux_sym_7866 p j 0) ⊞₂ zmodPrimeNnrealDef_6 S (j + 1) c (AuxNs2796.aux_sym_7866 p j 1)) :=
    aux_sym_459 (((aux_sym_460 S ha).eqv.aux_sym_35 u0).mono aux_sym_10186) (((aux_sym_460 S hc).eqv.aux_sym_35 u1).mono aux_sym_2975)
  obtain ⟨g, hg, hg'⟩ := AuxNs2909.aux_lem_2523 aux_sym_4026.aux_sym_4795 hE
  subst hg hg'
  rw [← (aux_sym_460 S ha).eqv g _ u0, ← (aux_sym_460 S hc).eqv g _ u1, ← aux_sym_5795, ← eq_of_nnreal_lem_503 g (hu.aux_lem_32935 aux_sym_4026.aux_sym_4795.1) θ,
    of_nnreal_lem_433 S ha hc θ, aux_sym_5795, (aux_sym_460 S (of_nnreal_lem_9 ha θ)).eqv g _ u0,
    (aux_sym_460 S (of_nnreal_lem_9 hc θ)).eqv g _ u1]

theorem eq_zero_of_zmod_nnreal_lem_10 (a : ℕ → ℝ → ℝ≥0) (E : aux_sym_1797 → ZMod (p ^ 0)) : zmodPrimeNnrealDef_6 S 0 a E = 0 := by
  simp [zmodPrimeNnrealDef_6, aux_sym_4518]

end aux_sym_9833.Cone.AuxNs1555
