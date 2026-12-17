import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs1680

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y]

def aux_sym_113 (S : Finset Y) : (S → Ω) →ₗ[Ω] Y := Fintype.linearCombination Ω fun x : S => (x : Y)

def aux_sym_225 (b : Valuation Ω ℝ≥0) (S : Finset Y) (z : S → Ω) : ℝ≥0 := Finset.univ.sup fun j => b (z j)

def ext (S : Finset Y) (v : S → Ω) (y : Y) : Ω := if h : y ∈ S then v ⟨y, h⟩ else 0

omit [AddCommGroup Y] [Module Ω Y] in
theorem aux_eq_lem_16641 (S : Finset Y) (v : S → Ω) {s : Y} (hs : s ∈ S) : ext S v s = v ⟨s, hs⟩ := by
  simp [ext, hs]

theorem sum_ext (S : Finset Y) (v : S → Ω) : ∑ s ∈ S, ext S v s • s = aux_sym_113 S v := by
  rw [aux_sym_113, Fintype.linearCombination_apply, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun x _ => by rw [aux_eq_lem_16641 S v x.2]

omit [AddCommGroup Y] [Module Ω Y] in
theorem aux_le_lem_4264 (b : Valuation Ω ℝ≥0) (S : Finset Y) (v : S → Ω) (j : S) : b (v j) ≤ aux_sym_225 b S v :=
  Finset.le_sup (f := fun j => b (v j)) (Finset.mem_univ j)

theorem aux_eq_lem_10932 (S : Finset Y) : (⊤ : Submodule Ω (S → Ω)).map (aux_sym_113 S) = .span Ω (S : Set Y) := by
  rw [Submodule.map_top, aux_sym_113, Fintype.range_linearCombination]
  congr 1
  ext y
  simp

theorem le (b : Valuation Ω ℝ≥0) (S : Finset Y) (c : Y → Ω) (r : ℝ≥0) (h : ∀ s ∈ S, b (c s) ≤ r) :
    aux_sym_156 b (S : Set Y) (∑ s ∈ S, c s • s) ≤ r := by
  refine csInf_le (OrderBot.bddBelow _) ⟨S.card, fun i => c (S.equivFin.symm i),
    fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
    fun i => h _ (S.equivFin.symm i).2, ?_⟩
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp S.equivFin.symm]

theorem eq (b : Valuation Ω ℝ≥0) (S : Finset Y) (φ : Y) (v : S → Ω) (aux_sym_6589 : aux_sym_113 S v = φ)
    (hq : aux_sym_225 b S v = aux_decl_310 (aux_sym_225 b S) (aux_sym_113 S) ⊤ φ) :
    aux_sym_156 b (S : Set Y) φ = aux_decl_310 (aux_sym_225 b S) (aux_sym_113 S) ⊤ φ := by
  apply le_antisymm
  · rw [← hq, ← aux_sym_6589, ← sum_ext]
    exact le b S _ _ fun s hs => by rw [aux_eq_lem_16641 S v hs]; exact aux_le_lem_4264 b S v _
  · refine le_csInf ⟨aux_sym_225 b S v, S.card, fun i => v (S.equivFin.symm i),
      fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
      fun i => aux_le_lem_4264 b S v _, ?_⟩ ?_
    · rw [← aux_sym_6589, aux_sym_113, Fintype.linearCombination_apply, ← Equiv.sum_comp S.equivFin.symm]
    · rintro s ⟨n, c, q, h_step_32101, hc, hs⟩
      let g : Fin n → S := fun i => ⟨q i, h_step_32101 i⟩
      let w : S → Ω := fun x => ∑ i with g i = x, c i
      have hw : aux_sym_113 S w = φ := by
        rw [hs, aux_sym_113, Fintype.linearCombination_apply, ← Finset.sum_fiberwise Finset.univ g]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← (Finset.mem_filter.1 hi).2]
      have hmem : aux_sym_225 b S w ∈ {s | ∃ v ∈ (⊤ : Submodule Ω (S → Ω)), aux_sym_113 S v = φ ∧ aux_sym_225 b S v = s} :=
        ⟨w, Submodule.mem_top, hw, rfl⟩
      refine (csInf_le (OrderBot.bddBelow _) hmem).trans ?_
      exact Finset.sup_le fun x _ => b.map_sum_le fun i _ => hc i

end AuxNs1680

theorem AuxNs1680 : auxDef_3941 := by
  intro hB hD L Ω _ _ _ t ht Y _ _ S
  have aux_sym_2965 : ∀ j : S, AuxNs32 (fun _ : aux_sym_3292 L t => (1 : ℝ≥0)) := fun _ =>
    ⟨fun b => ⟨1, one_ne_zero, map_one b.1⟩, by
      convert (aux_lem_23833 : AuxNs46 (0 : aux_sym_3292 L t → ℝ)) using 1
      funext b
      simp [aux_sym_6360]⟩
  have hA := (hD L Ω t ht S (fun _ _ => 1) aux_sym_2965).1
  have hd : ∀ b : aux_sym_3292 L t, aux_decl_431 (fun (_ : S) _ => (1 : ℝ≥0)) b = AuxNs1680.aux_sym_225 b.1 S := by
    intro b
    funext z
    simp [aux_decl_431, AuxNs1680.aux_sym_225]
  have hA' : AuxNs1126 (fun b : aux_sym_3292 L t => AuxNs1680.aux_sym_225 b.1 S) ⊤ := hA.congr fun b z _ => by rw [hd]
  have h_step_2030 : ∀ b : aux_sym_3292 L t, ∀ φ ∈ Submodule.span Ω (S : Set Y),
      aux_sym_156 b.1 (S : Set Y) φ = aux_decl_310 (AuxNs1680.aux_sym_225 b.1 S) (AuxNs1680.aux_sym_113 S) ⊤ φ ∧
      ∃ v : S → Ω, AuxNs1680.aux_sym_113 S v = φ ∧
        AuxNs1680.aux_sym_225 b.1 S v = aux_decl_310 (AuxNs1680.aux_sym_225 b.1 S) (AuxNs1680.aux_sym_113 S) ⊤ φ := by
    intro b φ hφ
    rw [← AuxNs1680.aux_eq_lem_10932] at hφ
    obtain ⟨v, -, aux_sym_6589, hq⟩ := ((hB.2.norm Ω (S → Ω) Y b.1).linear_map_nnreal_fld_2 _ _ _ (hA'.1 b)).2 φ hφ
    exact ⟨AuxNs1680.eq b.1 S φ v aux_sym_6589 hq, v, aux_sym_6589, hq⟩
  refine ⟨?_, fun b φ hφ r => ⟨fun h => ?_, ?_⟩⟩
  · have hQ := ((hB.2.degree L Ω t ht (S → Ω) Y Y).aux_sym_8109 _ (AuxNs1680.aux_sym_113 S) ⊤ hA').1
    rw [AuxNs1680.aux_eq_lem_10932] at hQ
    exact hQ.congr fun b φ hφ => ((h_step_2030 b φ hφ).1).symm
  · obtain ⟨heq, v, aux_sym_6589, hq⟩ := h_step_2030 b φ hφ
    refine ⟨AuxNs1680.ext S v, fun s hs => ?_, by rw [AuxNs1680.sum_ext, aux_sym_6589]⟩
    rw [AuxNs1680.aux_eq_lem_16641 S v hs]
    exact (AuxNs1680.aux_le_lem_4264 b.1 S v _).trans (hq.trans heq.symm ▸ h)
  · rintro ⟨c, hc, rfl⟩
    exact AuxNs1680.le b.1 S c r hc

end aux_sym_5167.AuxNs6225.AuxNs4727
