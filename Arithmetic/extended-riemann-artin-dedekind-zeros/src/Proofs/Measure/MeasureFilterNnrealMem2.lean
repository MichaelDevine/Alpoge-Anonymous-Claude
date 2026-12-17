module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasurableMeasureIntegrable114

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs5632

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_mem_lem_78 {Γ : Type} [Fintype Γ] {Θ : Type} (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) (g : ℕ → Γ → Θ)
    (hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b) :
    ∃ 𝒦 : Set w.A.M.F, AuxNs938 𝒦 ∧ ∀ i, aux_sym_9505 w.A.toAuxStruct53 (fun o => g i (X o)) ∈ 𝒦 := by
  obtain ⟨I, hI⟩ := hX.1
  set Y : ℕ → aux_sym_384 aux_sym_247 := fun i => Setoid.ker fun o => g i (X o) with hY
  have hon : ∀ i, (Y i).aux_sym_7508 I := by
    intro i
    rw [aux_sym_384.aux_sym_7508, Setoid.le_def]
    intro ω ω' h
    show g i (X ω) = g i (X ω')
    congr 1
    exact hI fun m hm => congrFun h ⟨m, hm⟩
  have anti : Antitone Y := by
    intro i j hij
    rw [Setoid.le_def]
    intro ω ω' h
    exact hg i j hij _ _ h
  have : Finite (Setoid Γ) :=
    Finite.of_injective (fun s : Setoid Γ => s.r) fun a b h => by cases a; cases b; cases h; rfl
  have hfin : (Set.range Y).Finite := by
    refine (Set.finite_range fun s : Setoid Γ => Setoid.comap X s).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Setoid.ker (g i), Setoid.ext fun a b => Iff.rfl⟩
  obtain ⟨m, hm⟩ := hfin.exists_minimal (Set.range_nonempty Y)
  obtain ⟨n, hn⟩ := hm.prop
  have aux_sym_472 : ∀ i, n ≤ i → Y i = Y n := fun i hi =>
    le_antisymm (anti hi) (hn ▸ hm.2 ⟨i, rfl⟩ (hn ▸ anti hi))
  obtain ⟨𝒦, h_step_11735, hmem⟩ := aux_mem_lem_1257 w.A.toAuxStruct53 hon anti aux_sym_472
  exact ⟨𝒦, h_step_11735, fun i => hmem i⟩

end aux_sym_10207.aux_sym_86.AuxNs5632
