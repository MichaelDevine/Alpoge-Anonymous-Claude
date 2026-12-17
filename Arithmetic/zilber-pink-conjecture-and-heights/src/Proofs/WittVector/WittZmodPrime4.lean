module

public import Proofs.WittVector.MeasureWittSubmodule3

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section Over
variable {Z Z' : Type} {L : Z → AuxNs5727 M} {L' : Z' → AuxNs5727 M} {φ φ' : aux_sym_340 M}

def Over (L : Z → AuxNs5727 M) (φ : aux_sym_340 M) : Prop := ∀ ψ, (∀ z, (L z).AuxNs4985 ψ) → Commute ψ φ

theorem Over.aux_sym_262 (z : Z) (f : ℝ → K) : Over L ((L z).aux_sym_262 f) := fun _ hψ => (hψ z f).symm
theorem Over.mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ =>
  (h ψ hψ).mul_right (h' ψ hψ)
theorem Over.aux_decl_130 {u : (aux_sym_340 M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ =>
  (h ψ hψ).units_inv_right
theorem Over.aux_sym_306 (keep : ∀ z z', (L z).AuxNs5301 (L' z').up ∧ (L z).AuxNs5301 (L' z').aux_sym_9054)
    (h : Over L φ) (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => AuxNs5727.aux_lem_32259 (keep z z').1 (keep z z').2 f
end Over

section AuxStruct247
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → AuxNs5727 M} {c c' : ℝ}

theorem _root_.aux_sym_4249.AuxNs4096.AuxNs6210.over (u : AuxNs6210 L D c) (ξ : WittVector p K) :
    Over L (u.U ξ).1 := fun ψ hψ => (u.aux_sym_1126 ψ hψ).1 ξ
theorem _root_.aux_sym_4249.AuxNs4096.AuxNs6210.of_witt_lem_50 (u : AuxNs6210 L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).AuxNs6352 T) : Stab (u.U ξ).1 T := ((u.aux_sym_472 T h).1 ξ).1
theorem _root_.aux_sym_4249.AuxNs4096.AuxNs6210.aux_lem_29574 (u : AuxNs6210 L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).AuxNs6352 T) : Stab (u.U ξ)⁻¹.1 T := ((u.aux_sym_472 T h).1 ξ).2
def _root_.aux_sym_4249.AuxNs4096.AuxNs6210.mono (u : AuxNs6210 L D c) (h : c ≤ c') : AuxNs6210 L D c' :=
  { u with
    aux_sym_7843 := fun ξ ε => (u.aux_sym_7843 ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end AuxStruct247

theorem aux_lem_28205 {φ e : aux_sym_340 M} (he : e * e = e) (h : Stab φ (aux_decl_375 e))
    (h' : Stab φ (aux_decl_375 (1 - e))) :
    Commute φ e := by
  have aux_sym_7719 : (1 - e) * (1 - e) = 1 - e := by noncomm_ring; rw [he]; abel
  have h1 := (aux_iff_lem_514 he).1 ((aux_eq_lem_10447 φ e).trans_le h)
  have h2 := (aux_iff_lem_514 aux_sym_7719).1 ((aux_eq_lem_10447 φ _).trans_le h')
  have key : e * φ - e * (φ * e) = 0 := by
    rw [← neg_eq_zero, ← sub_eq_zero.2 h2]; noncomm_ring
  exact ((sub_eq_zero.1 key).trans h1).symm
section Prod
variable {σ : Type}

theorem prod_eq_of_list_lem_13 {A : Type} [Monoid A] {f g : σ → A}
    (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) :
    (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have hc : Commute (g b) (l.map f).prod :=
      Commute.list_prod_right _ _ (List.forall_mem_map.2 fun β hβ => h b β fun e => hb (e ▸ hβ))
    simp only [List.map_cons, List.prod_cons, ih hl, mul_assoc, hc.left_comm]
theorem prod_of_list_lem_6 {f : σ → aux_sym_340 M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact Stab.aux_sym_62 S
  | cons b l ih => simpa only [List.map_cons, List.prod_cons] using (h b).mul ih
theorem prod_of_list_lem_8 {f : σ → aux_sym_340 M} {x : M.F} {c : ℝ} (h : ∀ β, AuxNs4561 (f β) x x c)
    (l : List σ) :
    AuxNs4561 (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using AuxNs4561.aux_lem_16479 fun a => Stab.aux_sym_62 (x.step a)
  | cons b l ih =>
    simpa [add_mul, add_comm] using (h b).mul ih
variable [Fintype σ]

def finsetProdDef_26 {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem aux_eq_lem_4355 {A : Type} [Monoid A] : finsetProdDef_26 (fun _ : σ => (1 : A)) = 1 := by
  simp [finsetProdDef_26]
variable {Z : σ → Type} {L : ∀ β, Z β → AuxNs5727 M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).AuxNs5301 (L β' z').up ∧ (L β z).AuxNs5301 (L β' z').aux_sym_9054)
include keep

theorem aux_eq_lem_572 {f g : σ → aux_sym_340 M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    finsetProdDef_26 f * finsetProdDef_26 g = finsetProdDef_26 fun β => f β * g β :=
  (prod_eq_of_list_lem_13 (fun β β' aux_sym_8036 => Over.aux_sym_306 (keep β β' aux_sym_8036) (hg β) (hf β'))
    (Finset.nodup_toList _)).symm
def auxDef_10978 (u : σ → (aux_sym_340 M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (aux_sym_340 M)ˣ where
  val := finsetProdDef_26 fun β => (u β).1
  inv := finsetProdDef_26 fun β => (u β)⁻¹.1
  val_inv := by simp only [aux_eq_lem_572 keep hu fun β => (hu β).aux_decl_130, Units.mul_inv, aux_eq_lem_4355]
  inv_val := by simp only [aux_eq_lem_572 keep (fun β => (hu β).aux_decl_130) hu, Units.inv_mul, aux_eq_lem_4355]
end Prod

end aux_sym_4249.AuxNs4096.AuxNs5507
