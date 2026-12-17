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
  | empty => exact ⟨.comap 0 (.bot ι), fun M U => by simp [AuxNs5377.eval]⟩
  | cons j s hj ih =>
    obtain ⟨v, aux_sym_6589⟩ := ih
    exact ⟨.inf (w j) v, fun M U => by simp [AuxNs5377.eval, aux_sym_6589]⟩

theorem aux_lem_9604 (w : AuxNs5377 R A ι) (κ : Type) [Fintype κ] : ∃ w' : AuxNs5377 R A (ι × κ),
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), w'.eval U = AuxStruct26.Sub.aux_decl_151 fun _ : κ => w.eval U := by
  obtain ⟨v, aux_sym_6589⟩ :=
    eval_eq_of_finset_lem_6 Finset.univ fun j : κ => AuxNs5377.comap (aux_sym_10991 R fun i : ι => (i, j)) w
  exact ⟨v, fun M U => by rw [aux_sym_6589, AuxStruct26.Sub.aux_eq_lem_78]; rfl⟩

theorem aux_eq_lem_6824 (w : AuxNs5377 R A ι) (w' : AuxNs5377 R A κ) : ∃ v : AuxNs5377 R A (ι × κ),
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).aux_decl_828 (w'.eval U) := by
  obtain ⟨v₁, h₁⟩ := aux_lem_9604.{u} w κ
  obtain ⟨v₂, h₂⟩ := aux_lem_9604.{u} w' ι
  classical
  exact ⟨.inf v₁ (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v₂),
    fun M U => by
      simp only [AuxNs5377.eval, AuxStruct26.Sub.aux_decl_828]
      rw [h₁, h₂]⟩
end AuxNs5377

variable {N : Type} [AuxClass N] {K : Type} [Field K] {Q : aux_sym_1917 N → Prop}

theorem eval_eq_of_finset_lem_5 {M : aux_sym_3844.{u} K} {F : aux_sym_1917 N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : AuxStruct26.AuxNs457 (finsetDef_67 Q F A) ι S) : ∃ w : AuxNs5377 K ({x // Q x} × ℝ) ι, w.eval (auxDef_9356 Q F) = S ∧
      ∀ (M' : aux_sym_3844.{u} K) (F' : aux_sym_1917 N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.AuxNs6217 A → (F' x).step a ∈ 𝒰) → AuxStruct26.AuxNs457 𝒰 ι (w.eval (auxDef_9356 Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hA, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx hA)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.inf w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).inf (hw' M' F' 𝒰 h)⟩
  | sup _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.sup w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).sup (hw' M' F' 𝒰 h)⟩
  | map t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.map t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).map t⟩
  | comap t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.comap t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).comap t⟩

end aux_sym_4249
