module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasureIntegrableGalois3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3481
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_sym_6958 {Γ Δ : Type} {W₀ : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} {I₀ J₀ : Finset aux_sym_247}
    (h_step_39144 : DependsOn W₀ (I₀ : Set aux_sym_247)) (h_step_44086 : DependsOn Z (J₀ : Set aux_sym_247)) (hIJ : Disjoint I₀ J₀)
    {y f S : h.W.M.F} (hy : auxDef_10762 y) (hf : auxDef_10762 f) (hS : auxDef_10762 S) :
    ∃ (g g' : auxDef_4947) (I J : Finset aux_sym_247), Disjoint I J ∧ aux_decl_574 g W₀ = W₀ ∧ aux_decl_574 g' Z = Z ∧
      AuxNs6681 I (g • y) ∧ AuxNs6681 I (g • f) ∧ AuxNs6681 J (g' • S) := by
  classical
  obtain ⟨aux_sym_6742, h_step_9499⟩ := hy
  obtain ⟨aux_sym_9700, hKf⟩ := hf
  obtain ⟨aux_sym_3673, h_step_46499⟩ := hS
  obtain ⟨g, I₁, hI₁, hg⟩ := finset_exists_lem_3 ((aux_sym_6742 ∪ aux_sym_9700) \ I₀) (I₀ ∪ J₀)
  obtain ⟨g', J₁, hJ₁, hg'⟩ := finset_exists_lem_3 (aux_sym_3673 \ J₀) (J₀ ∪ ((aux_sym_6742 ∪ aux_sym_9700) ∩ I₀ ∪ I₁))
  have hK : (aux_sym_6742 ∪ aux_sym_9700) ∩ I₀ ∪ (aux_sym_6742 ∪ aux_sym_9700) \ I₀ = aux_sym_6742 ∪ aux_sym_9700 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h_step_31354 : aux_sym_3673 ∩ J₀ ∪ aux_sym_3673 \ J₀ = aux_sym_3673 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((aux_sym_6742 ∪ aux_sym_9700) ∩ I₀) ((aux_sym_6742 ∪ aux_sym_9700) \ I₀ ∪ I₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  have hd' : Disjoint (aux_sym_3673 ∩ J₀) (aux_sym_3673 \ J₀ ∪ J₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  refine ⟨g, g', (aux_sym_6742 ∪ aux_sym_9700) ∩ I₀ ∪ I₁, aux_sym_3673 ∩ J₀ ∪ J₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    have h2 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    have h3 := fun (hm : x ∈ I₀) => Finset.disjoint_left.mp hIJ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1 h2
    tauto
  · refine aux_sym_1256.Renaming.eq_of_finset_lem_117 hg.renaming.1 ?_ h_step_39144
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · refine aux_sym_1256.Renaming.eq_of_finset_lem_117 hg'.renaming.1 ?_ h_step_44086
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · exact (h_step_9499.mono (by rw [hK]; exact Finset.subset_union_left)).aux_sym_8974 hg hd
  · exact (hKf.mono (by rw [hK]; exact Finset.subset_union_right)).aux_sym_8974 hg hd
  · exact (h_step_46499.mono h_step_31354.symm.le).aux_sym_8974 hg' hd'

theorem aux_lem_28318 {y : h.W.M.F} {R B : ℝ} (hy : h.IsRat y R B) (g : auxDef_4947) : h.IsRat (g • y) R B := by
  rw [AuxStruct53.aux_eq_lem_22]
  exact hy.aux_sym_192 g

theorem aux_eq_lem_14973 (ν : h.AuxNs3) (t : aux_sym_360 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.aux_sym_195 p).aux_sym_344 (t p))
    (g : auxDef_4947) (hg : ∀ p ∈ ν.supp, g • t p = t p) {y : h.W.M.F} (hy : h.AuxNs1526 y) :
    h.aux_sym_7532 ν (g • y) = h.aux_sym_7532 ν y := by
  have hs : ∑ p ∈ ν.supp, h.logCardDef_9 p * (h.aux_sym_195 p).b (g • y) (ν.n p) =
      ∑ p ∈ ν.supp, h.logCardDef_9 p * (h.aux_sym_195 p).b y (ν.n p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have key : (h.aux_sym_2198 p).aux_decl_812 g ((h.aux_sym_195 p).aux_sym_344 (t p)) = (h.aux_sym_195 p).aux_sym_344 (t p) := by
      rw [← AuxStruct6.aux_sym_3378, ← AuxStruct53.aux_eq_lem_22, hg p hp]
    have hb : (h.aux_sym_195 p).b (g • y) (ν.n p) = (h.aux_sym_195 p).b y (ν.n p) := by
      rw [ht p hp, AuxStruct53.aux_eq_lem_22]
      conv_lhs => rw [← key]
      exact AuxStruct6.aux_sym_1591 h p g y _
    rw [hb]
  have hh : h.aux_decl_136 (g • y) = h.aux_decl_136 y := by
    rw [AuxStruct53.aux_eq_lem_22]
    exact h.toExt.aux_eq_lem_13898 g hy
  unfold AuxStruct6.aux_sym_7532
  rw [hh, hs]

end aux_sym_9833.Field.AuxNs305.AuxNs3481
