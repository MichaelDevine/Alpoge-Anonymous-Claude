module

public import Proofs.Measure.MeasureMatrixFinrankDefs2
public import Proofs.Submodule.SubmoduleLinearMapTendstoIff2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4409
open aux_sym_3844 AuxStruct26

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type} (G : AuxNs3239 M ι)

theorem aux_sym_6965 : G.aux_sym_297 ∅ = 0 := by
  simp [AuxNs3239.aux_sym_297]

theorem aux_eq_lem_2013 {s : Set ι} {i : ι} (h : i ∈ s) : G.aux_sym_297 s * G.π i = G.π i := by
  rw [← G.aux_eq_lem_14439 i, G.aux_eq_lem_1168, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]

theorem aux_eq_zero_lem_1572 {s : Set ι} {i : ι} (h : i ∉ s) : G.aux_sym_297 s * G.π i = 0 := by
  rw [← G.aux_eq_lem_14439 i, G.aux_eq_lem_1168, Set.inter_singleton_eq_empty.2 h, aux_sym_6965]

theorem aux_eq_lem_10143 {f g : M.toAuxStruct26.subalgebraDef_25} {s : Set ι} (h : ∀ i ∈ s, f * G.π i = g * G.π i) :
    f * G.aux_sym_297 s = g * G.aux_sym_297 s := by
  simp only [AuxNs3239.aux_sym_297, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]

theorem aux_eq_zero_lem_2064 {f : M.toAuxStruct26.subalgebraDef_25} (h : ∀ i, f * G.π i = 0) : f = 0 := by
  have := aux_eq_lem_10143 G (g := 0) (s := Set.univ) fun i _ => by rw [h, zero_mul]
  rwa [G.aux_eq_lem_8234, mul_one, mul_one] at this

section shift
variable {f : M.toAuxStruct26.subalgebraDef_25} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

theorem aux_eq_lem_4240 (hs : ∀ i ∈ s, φ i ∈ s') : G.aux_sym_297 s' * f * G.aux_sym_297 s = f * G.aux_sym_297 s := by
  exact aux_eq_lem_10143 G fun i hi => by rw [mul_assoc, h, ← mul_assoc, aux_eq_lem_2013 G (hs i hi)]

theorem aux_eq_zero_lem_22 (hs : ∀ i ∈ s, φ i ∉ s') : G.aux_sym_297 s' * f * G.aux_sym_297 s = 0 := by
  refine (aux_eq_lem_10143 G (g := 0) fun i hi => ?_).trans (zero_mul _)
  rw [mul_assoc, h, ← mul_assoc, aux_eq_zero_lem_1572 G (hs i hi), zero_mul, zero_mul]

theorem aux_le_lem_8313 (hs : ∀ i ∈ s, φ i ∈ s') : (G.aux_sym_60 s).linearMapDef_4 f ≤ G.aux_sym_60 s' := by
  refine (G.aux_le_lem_7076 (fun i => by rw [← h, mul_assoc, G.idem]) s).trans
    (G.aux_le_lem_365 ?_)
  rintro _ ⟨i, hi, rfl⟩ _
  exact hs i hi

end shift

def submoduleDef_3 (A B : M.Sub Unit) : Submodule K M.toAuxStruct26.subalgebraDef_25 where
  carrier := {f | A.linearMapDef_4 f ≤ B}
  add_mem' {f g} hf hg := (Sub.aux_le_lem_6401 f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.aux_sym_7480 A).trans_le bot_le
  smul_mem' c f hf := (Sub.aux_le_lem_2718 c f A).trans hf

def aux_sym_2280 (e' e : M.toAuxStruct26.subalgebraDef_25) : Submodule K M.toAuxStruct26.subalgebraDef_25 where
  carrier := {f | e' * f * e = 0}
  add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem aux_iff_lem_894 {e' e f : M.toAuxStruct26.subalgebraDef_25} : f ∈ aux_sym_2280 e' e ↔ e' * f * e = 0 := by
  exact Iff.rfl

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4409
