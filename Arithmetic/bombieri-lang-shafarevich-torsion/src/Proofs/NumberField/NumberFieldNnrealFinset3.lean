import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E.AuxStruct286 (AuxNs163)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem aux_lem_12605 {ι : Type} {dep : ι → ℕ} :
    AuxNs163 (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem le_of_nnreal_lem_37 {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : aux_sym_788 dep → ℝ≥0)
    (ξ : ℝ≥0) (β : aux_sym_788 dep) (hst : s β ≤ t β) (l : ℕ) :
    aux_sym_5807 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      aux_sym_5807 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold aux_sym_5807
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem aux_lem_5865 : auxDef_836 := by
  intro h_step_26370 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : auxDef_5215 K dep z' = auxDef_653 (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.aux_sym_788.aux_sym_73 β)) - K.val (z (G.aux_sym_788.aux_sym_73 β)))
      (auxDef_5215 K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [auxDef_5215, G.aux_sym_53, auxDef_653]
      simp
      ring
    · simp [auxDef_5215, G.aux_sym_53, auxDef_653]
  rw [hfr]
  refine ((h_step_26370 K hK F (auxDef_5215 K dep z)).aux_sym_4519 (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep))
    (fun β => (β, true)) _ _ y e i m aux_lem_12605 fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (le_of_nnreal_lem_37 s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
