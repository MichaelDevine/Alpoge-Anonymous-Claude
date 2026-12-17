module

public import Proofs.Convex.ConvexMatrixEuclidean2
import Proofs.Measure.MeasureEuclideanTendsto2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs559
variable {A B : Type}

structure AuxNs5165 (e : aux_sym_340 A) (φ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (φ ω) = 1
  zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt : ∀ l x, e.wt l x = 0

namespace AuxNs5165
variable {e e' : aux_sym_340 A} {f : aux_sym_340 B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l}
  {ψ : B → ∀ l, f.X l}

private theorem aux_sym_6077 (h : AuxNs5165 e φ) : AuxNs5422.AuxNs5165 e φ := ⟨h.one, h.zero, h.wt⟩

theorem aux_eq_lem_3492 (h : AuxNs5165 e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem aux_sym_4418 (h : AuxNs5165 e φ) (h' : AuxNs5165 e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hw : e.aux_sym_6643 ≤ e'.aux_sym_6643)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) :
    e.aux_sym_7606 e' :=
  AuxNs5422.aux_lem_20382 h.aux_sym_6077 h'.aux_sym_6077 hd hφ hw

theorem aux_sym_254 (h : AuxNs5165 e φ) (g : B → A) : AuxNs5165 (e.aux_sym_254 g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : AuxNs5165 e φ) (h' : AuxNs5165 f ψ) :
    AuxNs5165 (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) :=
  let H := h.aux_sym_6077.mul h'.aux_sym_6077
  ⟨H.one, H.zero, H.wt⟩

theorem aux_decl_346 [Fintype A] (h : AuxNs5165 e φ) {Q : Type} [Fintype Q] (M : Q → Type)
    [∀ p, Fintype (M p)] (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) :
    AuxNs5165 (e.aux_decl_346 M aux_sym_5829 q) fun ω => Sum.rec (φ ω) fun p => aux_sym_5829 p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_cases hp : ∀ p, z (.inr p) = aux_sym_5829 p ω
    · exact (ite_eq_left hp).trans <| h.zero ω _ fun H =>
        hz <| funext fun | .inl l => congrFun H l | .inr p => hp p
    · exact ite_eq_right hp
  wt | .inl l, x => h.wt l x | .inr _, _ => rfl

end AuxNs5165

theorem option_of_finset_lem (I : Finset auxDef_9505) (j : ℕ) (x : aux_sym_1917 auxDef_9505) (E : Finset ℝ) :
    AuxNs5165 (aux_sym_10393 I j x E) fun ω => Option.rec ω fun e => ω.aux_sym_5829 (x e) :=
  let H := AuxNs5422.option_of_finset_lem I j x E
  ⟨H.one, H.zero, H.wt⟩

theorem option_lem_7 {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    AuxNs5165 (aux_sym_9899 n j ξ) fun ω => Option.rec ω ω where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ hz := by
    classical exact ite_eq_right fun H => hz <| funext fun | none => H.1 | some i => H.2 i
  wt _ _ := rfl

def aux_sym_7859 [Fintype A] (e e' : aux_sym_340 A) : Prop := e.AuxNs1515 e' ∧ e'.AuxNs1515 e

theorem aux_sym_7859.up [Fintype A] {e e' : aux_sym_340 A} (h : aux_sym_7859 e e') (c : ℝ) :
    aux_sym_7859 (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem aux_sym_7859.mul [Fintype A] [Fintype B] {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : aux_sym_7859 e e')
    (h' : aux_sym_7859 f f') : aux_sym_7859 (e.mul f) (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem eq_of_matrix_lem_496 [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ}
    (hG : 0 < G) {b b' : κ → aux_sym_340 A} {a a' : ι → aux_sym_340 A} (hb : ∀ k, aux_sym_7859 (b k) (b' k))
    (ha : ∀ i, aux_sym_7859 (a i) (a' i)) (m : Matrix κ ι ℚ) :
    (aux_sym_5631 s b a m).ex F G = (aux_sym_5631 s b' a' m).ex F G :=
  le_antisymm (le_of_matrix_lem_90 F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (le_of_matrix_lem_90 F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end aux_sym_4249.AuxNs65.AuxNs559
