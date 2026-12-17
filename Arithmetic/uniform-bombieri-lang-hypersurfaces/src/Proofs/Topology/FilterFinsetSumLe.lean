module

public import Proofs.Topology.FilterFinsetSum
import Proofs.Finset.ExpFinsetNeZero

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F : AuxStruct18 P} {O : AuxNs5159} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

theorem AuxStruct18.AuxNs462.sum_le_lem_138 (hF : F.AuxNs462 O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.AuxNs462 O ∧ G.aux_sym_254 Sum.inl = F ∧
      ∀ x : AuxNs835 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.aux_sym_254 (Sum.elim id (σ ω))).val x := by
  inhabit P
  exact AuxNs3216.AuxStruct10.aux_le_lem_3282 ⟨O, F, w, σ, hF, hw, hw1⟩
end

theorem AuxStruct18.sum_le_lem_187 {P Z Ω : Type} [Fintype Ω] (F : AuxStruct18 P) (O : AuxNs5159) (hF : F.AuxNs462 O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.AuxNs462 O ∧ G.aux_sym_254 Sum.inl = F ∧
      ∀ x : AuxNs835 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.aux_sym_254 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact (AuxNs289.le_of_sum_lem_7 F σ hw1).imp fun _ h => ⟨h.1 O hF, h.2⟩
  have fin : AuxNs289.AuxNs5177 w fun G => G.AuxNs462 O :=
    ⟨fun f h => AuxStruct18.AuxNs462.aux_sym_254 h f, fun F σ h => AuxStruct18.AuxNs462.sum_le_lem_138 h hw hw1 σ⟩
  exact (fin.aux_lem_12 F σ hF).imp fun _ h => ⟨h.1 O fun _ hH => hH, h.2⟩

end aux_sym_4249
