module
public import Proofs.Measure.MeasureGaloisNumberField336
public import Proofs.Measure.MeasureZmodFinset6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6740
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_8773 {D : Type} [Fintype D] {a b : ℕ} (hab : a = b) (h : (aux_sym_1797 → aux_sym_8728 D a) = (aux_sym_1797 → aux_sym_8728 D b))
    (f : aux_sym_1797 → aux_sym_8728 D a) (o : aux_sym_1797) : cast h f o = cast (congrArg (aux_sym_8728 D) hab) (f o) := by
  subst hab; rfl

def finsetDef_349 {D : Type} {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) :
    (∀ α, aux_sym_8728 D (finsetDef_419 S N N' α)) ≃ ((a : {α // α ∈ S}) → aux_sym_8728 D (N' a)) × ((a : {α // α ∉ S}) → aux_sym_8728 D (N a)) where
  toFun f := (fun a => cast (by simp [finsetDef_419, a.2]) (f a), fun a => cast (by simp [finsetDef_419, a.2]) (f a))
  invFun p α := if h : α ∈ S then cast (by simp [finsetDef_419, h]) (p.1 ⟨α, h⟩) else cast (by simp [finsetDef_419, h]) (p.2 ⟨α, h⟩)
  left_inv f := by
    funext α
    by_cases h : α ∈ S <;> simp [h, cast_cast]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext ?_ ?_
    · funext a; simp [a.2, cast_cast]
    · funext a; simp [a.2, cast_cast]

theorem mem_of_finset_lem_31 (w : AuxNs1686 L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (Y' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N' α)) :
    (fun o α => finsetDef_300 w S Y Y' α o) =
      fun o => (finsetDef_349 S N N').symm ((fun (a : {α // α ∈ S}) => Y' a o), fun (a : {α // α ∉ S}) => Y a o) := by
  funext o α
  by_cases h : α ∈ S
  · simp only [finsetDef_300, h, dif_pos, finsetDef_349, Equiv.coe_fn_symm_mk]
    exact aux_eq_lem_8773 (by simp [finsetDef_419, h]) _ _ _
  · simp only [finsetDef_300, h, dif_neg, not_false_eq_true, finsetDef_349, Equiv.coe_fn_symm_mk]
    exact aux_eq_lem_8773 (by simp [finsetDef_419, h]) _ _ _

theorem of_finset_lem_333 (w : AuxNs1686 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (Y' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N' α))
    {Θ : Type} [Fintype Θ] (V : aux_sym_1797 → Θ)
    (h : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o)) V)) :
    AuxNs2909 (aux_sym_352 (fun o α => finsetDef_300 w S Y Y' α o) V) := by
  have h' := aux_sym_1069.aux_lem_17925 h ((finsetDef_349 S N N').symm.prodCongr (Equiv.refl Θ))
  rw [mem_of_finset_lem_31 w S Y Y']
  exact h'

theorem of_finset_lem_43 (w : AuxNs1686 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (Y' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N' α))
    (h : AuxNs2909 (aux_sym_352 (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o))) :
    AuxNs2909 (fun o α => finsetDef_300 w S Y Y' α o) := by
  have h' := aux_sym_1069.aux_lem_17925 h (finsetDef_349 S N N').symm
  rw [mem_of_finset_lem_31 w S Y Y']
  exact h'

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6740
