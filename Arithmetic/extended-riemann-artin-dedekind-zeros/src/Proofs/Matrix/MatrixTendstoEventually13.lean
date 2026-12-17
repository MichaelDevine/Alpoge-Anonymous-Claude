module

public import Proofs.Polynomial.PolyMatrixTendstoDefs2
public import Proofs.Integration.IntegralFilterLog2
public import Proofs.Matrix.MatrixFilterExp3

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

open Classical in
def aux_sym_2134 (x : aux_sym_1917 auxDef_9505) : Finset ℝ :=
  if h : ∃ E, AuxNs6574 x E then h.choose.filter fun e => ∀ E, AuxNs6574 x E → e ∈ E else ∅

open Classical in
def aux_sym_10393 (I : Finset auxDef_9505) (j : ℕ) (x : aux_sym_1917 auxDef_9505) (E : Finset ℝ) : aux_sym_340 (aux_sym_8238 I j) where
  L := Option E
  X := Option.rec (aux_sym_8238 I j) fun _ => AuxNs1832 I j
  h_step_24426 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ e : E, z (some e) = ω.aux_sym_5829 (x e) then 1 else 0
  d o := o.elim 0 fun e => !₂[e * aux_sym_197 j, 0]
  wt _ _ := 0
  aux_sym_6643 := -integralFinsetDef_2 x I j

def aux_sym_10296 (I : Finset auxDef_9505) (j : ℕ) (x : aux_sym_1917 auxDef_9505) : aux_sym_340 (aux_sym_8238 I j) := aux_sym_10393 I j x (aux_sym_2134 x)

abbrev aux_sym_265 : Ultrafilter ℕ := hyperfilter ℕ

def AuxNs2945 (F : Flat) (r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)) : Prop :=
  ∀ (I : Finset auxDef_9505) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (aux_sym_1917 auxDef_9505))
    (a : ι → Tag (aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ), (∀ k, AuxNs2717 I (b k).c) → (∀ i, AuxNs2717 I (a i).c) →
    Tendsto (fun j => (aux_sym_5631 1 (fun k => (aux_sym_10296 I j (b k).c).up (-(b k).h))
      (fun i => (aux_sym_10296 I j (a i).c).up (a i).h) m).ex F 1) aux_sym_265 (𝓝 (r.N b a m))

open Classical in
def aux_sym_9899 {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) : aux_sym_340 (∀ i, Fin (n i)) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  h_step_24426 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim 0 fun i => !₂[ξ i * aux_sym_197 j, 0]
  wt _ _ := 0
  aux_sym_6643 := -(aux_sym_197 j / 2 * ∑ i, ξ i * Real.log (n i))

open Classical in
def prodDef_48 {A : Type} [Fintype A] (c : aux_sym_340 A) (n : ℕ) (δ h : ℝ) : aux_sym_340 A where
  L := Bool ⊕ Fin n × c.L
  X := Sum.rec (fun b => Bool.rec (Fin (n + 1)) (Fin (n + 1) → A) b) fun p => c.X p.2
  h_step_24426 := Sum.rec (fun b => Bool.rec inferInstance inferInstance b) fun _ => inferInstance
  T ω z :=
    let i : Fin (n + 1) := z (.inl false)
    let top : Fin (n + 1) → A := z (.inl true)
    if top i = ω then ∏ p : Fin n, c.T (top (i.succAbove p)) fun l => z (.inr (p, l)) else 0
  d := Sum.elim (fun b => if b then !₂[0, h] else 0) fun p => c.d p.2 - !₂[0, δ]
  wt := Sum.rec (fun _ _ => 0) fun p => c.wt p.2
  aux_sym_6643 := n * c.aux_sym_6643

def aux_decl_769 (F : Flat) (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) (b ε : ℝ) (Ξ j : ℕ) : aux_sym_340 (aux_sym_8238 I j) :=
  let τ := prodDef_48 ((aux_sym_10296 I j x).aux_sym_226 (Ξ * (1 + ε)))
    ⌊Real.exp (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2 - Ξ * b) / Ξ⌋₊ 1 ε
  τ.up (-τ.aux_sym_5421 F)

structure TendstoNhdsExpStruct (F : Flat) (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : Prop where
  one : ∀ y ≥ (0 : ℝ),
    Tendsto (fun j => (aux_sym_352 1 (aux_sym_340.aux_decl_189 _) (aux_sym_10296 I j (aux_decl_870 x y))).ex F 1) aux_sym_265
      (𝓝 (Real.exp (y ^ 2 * aux_sym_9948 I x ^ 2 / 2)))
  two : ∀ y ≥ (0 : ℝ), ∀ β,
    Tendsto (fun j => (aux_sym_5631 1 (fun _ : Unit => aux_sym_340.aux_decl_189 _)
      (fun o : Bool => if o then (aux_sym_10296 I j (aux_decl_870 x y)).up β else aux_sym_340.aux_decl_189 _)
      fun _ _ => 1).ex F 1) aux_sym_265
    (𝓝 (auxDef_10958 (y * aux_sym_9948 I x) β 0))

def aux_decl_214 {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) : Ultrafilter (D × S) :=
  𝒟.bind fun m => 𝒱.map (Prod.mk m)

theorem eventually_filter_iff_lem_3 {D S : Type} {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S}
    {p : D × S → Prop} :
    (∀ᶠ z in (aux_decl_214 𝒟 𝒱 : Filter (D × S)), p z) ↔
      ∀ᶠ m in (𝒟 : Filter D), ∀ᶠ σ in (𝒱 : Filter S), p (m, σ) :=
  Iff.rfl

end aux_sym_4249.AuxNs65
