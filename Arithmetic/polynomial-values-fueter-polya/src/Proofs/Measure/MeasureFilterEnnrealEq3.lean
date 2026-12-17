module

public import Proofs.General.AuxModule27

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs5377
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem eval_eq_of_finset_lem_6 {J : Type} (s : Finset J) (w : J → AuxNs5377 R A ι) :
    ∃ w' : AuxNs5377 R A ι, ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨(AuxNs5377.bot ι).comap 0, fun M U => by simp [eval]⟩
  | cons j s _ ih =>
    obtain ⟨v, e⟩ := ih
    exact ⟨(w j).inf v, fun M U => by simp only [eval, e, Finset.inf_cons]⟩

theorem aux_lem_9604 (w : AuxNs5377 R A ι) (κ : Type) [Fintype κ] : ∃ w' : AuxNs5377 R A (ι × κ),
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), w'.eval U = AuxStruct26.Sub.aux_decl_151 fun _ : κ => w.eval U := by
  obtain ⟨v, e⟩ := eval_eq_of_finset_lem_6.{u} Finset.univ fun j : κ => w.comap (aux_sym_10991 R fun i => (i, j))
  exact ⟨v, fun M U => by rw [e, AuxStruct26.Sub.aux_eq_lem_78]; rfl⟩

theorem aux_eq_lem_6824 (w : AuxNs5377 R A ι) (w' : AuxNs5377 R A κ) : ∃ v : AuxNs5377 R A (ι × κ),
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).aux_decl_828 (w'.eval U) := by
  obtain ⟨p, e⟩ := w.aux_lem_9604.{u} κ
  obtain ⟨p', e'⟩ := w'.aux_lem_9604.{u} ι
  classical
  exact ⟨p.inf (p'.comap fun (a : κ × ι) (b : ι × κ) => if a = b.swap then 1 else 0), fun M U => by
    rw [AuxStruct26.Sub.aux_decl_828, ← e, ← e']
    rfl⟩
end AuxNs5377

variable {N : Type} [AuxClass N] {K : Type} [Field K] {Q : aux_sym_1917 N → Prop}

theorem eval_eq_of_finset_lem_5 {M : aux_sym_3844.{u} K} {F : aux_sym_1917 N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : AuxStruct26.AuxNs457 (finsetDef_67 Q F A) ι S) : ∃ w : AuxNs5377 K ({x // Q x} × ℝ) ι, w.eval (auxDef_9356 Q F) = S ∧
      ∀ (M' : aux_sym_3844.{u} K) (F' : aux_sym_1917 N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.AuxNs6217 A → (F' x).step a ∈ 𝒰) → AuxStruct26.AuxNs457 𝒰 ι (w.eval (auxDef_9356 Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, on, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx on)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.inf w', rfl, fun _ _ _ h => (e _ _ _ h).inf (e' _ _ _ h)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.sup w', rfl, fun _ _ _ h => (e _ _ _ h).sup (e' _ _ _ h)⟩
  | map t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.map t, rfl, fun _ _ _ h => (e _ _ _ h).map t⟩
  | comap t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.comap t, rfl, fun _ _ _ h => (e _ _ _ h).comap t⟩

end aux_sym_4249
