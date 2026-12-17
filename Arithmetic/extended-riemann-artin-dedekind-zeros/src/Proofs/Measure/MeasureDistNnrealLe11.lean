module

public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureFilterDist24
import Proofs.Finset.FinsetMod37

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureDistNs18

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem dist_finset_le_lem_12 {I A : Finset aux_sym_247} {y : w.A.M.F} (hy : AuxNs6681 I y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset aux_sym_247) (u : w.A.M.F), dist y u ≤ ε ∧ Disjoint J (A \ I) ∧
      ∀ t, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F J) Unit (u.step t) := by
  classical
  obtain ⟨aux_sym_9461, u0, aux_sym_6653, -, hw0⟩ := aux_sym_4249.aux_sym_1256.dist_finset_le_lem_9 y hε
  obtain ⟨σ, hσ1, -, h_step_13620, hfix⟩ := aux_sym_4249.aux_eq_lem_272 (aux_sym_9461 \ I) (A ∪ I)
  have aux_sym_2965 : ∀ n, AuxClass.size (σ n) = AuxClass.size n := by
    intro n
    have h1 := hσ1 n
    obtain ⟨a, b⟩ := n
    rcases hs : σ (a, b) with ⟨a', b'⟩
    rw [hs] at h1
    simp only at h1
    subst h1
    rfl
  have h_step_55918 : Renaming (AuxNs1985.auxDef_7825 σ aux_sym_2965) ((aux_sym_9461 \ I) ∪ (aux_sym_9461 \ I).image σ) :=
    AuxNs1985.of_finset_lem_139 aux_sym_2965 (fun n hn => hfix n hn)
  let g : aux_sym_1256.auxDef_4947 := ⟨AuxNs1985.auxDef_7825 σ aux_sym_2965, _, h_step_55918⟩
  have h_step_4738 : Disjoint I ((aux_sym_9461 \ I) ∪ (aux_sym_9461 \ I).image σ) :=
    Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff,
      (h_step_13620.mono_right (fun x hx => by simp [hx])).symm⟩
  have hgy : g • y = y := hy g _ h_step_55918 h_step_4738
  refine ⟨aux_sym_9461.image σ, g • u0, ?_, ?_, ?_⟩
  · calc dist y (g • u0) = dist (g • y) (g • u0) := by rw [hgy]
      _ = dist y u0 := dist_smul g y u0
      _ ≤ ε := aux_sym_6653
  · rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    rw [Finset.mem_sdiff] at hnA
    by_cases h_step_24723 : m ∈ I
    · have hm' : m ∉ (aux_sym_9461 \ I).image σ := fun h_step_28882 =>
        Finset.disjoint_left.1 h_step_13620 h_step_28882 (by simp [h_step_24723])
      have : σ m = m := hfix m (by simp [h_step_24723, hm'])
      exact hnA.2 (by rw [this]; exact h_step_24723)
    · exact Finset.disjoint_left.1 h_step_13620
        (Finset.mem_image_of_mem σ (Finset.mem_sdiff.2 ⟨hm, h_step_24723⟩)) (by simp [hnA.1])
  · intro t
    rw [aux_eq_lem_12783]
    exact AuxStruct26.Hom.aux_sym_133 _ (fun U hU => AuxStruct26.AuxNs457.gen (mem_of_finset_lem_21 (AuxNs1985.eq_of_finset_lem_416 aux_sym_2965 aux_sym_9461)
      (AuxNs1985.eq_of_finset_lem_197 aux_sym_2965 aux_sym_9461) hU)) (hw0 t)

end aux_sym_10207.MeasureDistNs18
