module

public import Proofs.Measure.MeasureMatrixEuclidean
public import Proofs.Measure.MeasureIntegralMatrix4

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

def aux_decl_870 (x : aux_sym_1917 auxDef_9505) (y : ℝ) : aux_sym_1917 auxDef_9505 := if y ≤ 0 then aux_sym_1917.aux_sym_256 else x.aux_sym_226 y

def AuxNs2717 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : Prop := x.AuxNs423 ∧ x.AuxNs6217 I

def aux_sym_9948 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : ℝ := √(aux_sym_1917.aux_sym_4755 I x x)

structure AuxNs2687 (r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)) : Prop where
  aux_sym_595 : r.AuxNs4561
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (auxDef_77 auxDef_9505)), (∀ k, (b k).c.AuxNs423) → (∀ i, (a i).c.AuxNs423) →
      AuxNs4763 g →
    r.N (Tag.map (aux_sym_1917.move g) ∘ b) (Tag.map (aux_sym_1917.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset auxDef_9505) (x : Bool → aux_sym_1917 auxDef_9505), (∀ j, (x j).AuxNs423) → aux_sym_1917.AuxNs6159 I (x false)
    (x true) →
    AuxNs1711 r (fun j => aux_decl_870 (x j)) (fun j => aux_decl_870 (x j)) fun j j' => aux_sym_1917.aux_sym_4755 I (x j) (x j')
  add : ∀ (I I' : Finset auxDef_9505) (x x' : aux_sym_1917 auxDef_9505), AuxNs2717 I x → AuxNs2717 I' x' → Disjoint I I' →
    AuxNs1711 r (fun j => aux_decl_870 (![x, x', x.add x'] j)) (fun j => aux_decl_870 (![x, x', x.add x'] j))
      !![aux_sym_1917.aux_sym_4755 I x x, 0, aux_sym_1917.aux_sym_4755 I x x;
        0, aux_sym_1917.aux_sym_4755 I' x' x', aux_sym_1917.aux_sym_4755 I' x' x';
        aux_sym_1917.aux_sym_4755 I x x, aux_sym_1917.aux_sym_4755 I' x' x', aux_sym_1917.aux_sym_4755 I x x + aux_sym_1917.aux_sym_4755 I' x' x']

structure MatrixExpFinsetStruct (r₀ : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)) (I : Finset auxDef_9505) : Type 1 where
  C : Type
  R : Type
  r : aux_sym_9784 C R
  pc : aux_sym_1917 auxDef_9505 → C
  pr : aux_sym_1917 auxDef_9505 → R
  aux_sym_6786 : aux_sym_1917 auxDef_9505 → ℝ → C
  sτ : aux_sym_1917 auxDef_9505 → ℝ → R
  aux_sym_595 : r.AuxNs4561
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505))
    (m : Matrix κ ι ℚ), (∀ k, AuxNs2717 I (b k).c) → (∀ i, AuxNs2717 I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, AuxNs2717 I x → 0 < aux_sym_9948 I x →
    ExpStruct r (pc aux_sym_1917.aux_sym_256) (fun y => pr (aux_decl_870 x y)) (aux_sym_9948 I x) b (aux_sym_6786 x b)
  target : ∀ x b, AuxNs2717 I x → 0 < aux_sym_9948 I x →
    ExpStruct3 r (pr aux_sym_1917.aux_sym_256) (fun y => pc (aux_decl_870 x y)) (aux_sym_9948 I x) b (sτ x b)
  aux_sym_1332 : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ i, a i = pc aux_sym_1917.aux_sym_256 ∨ ∃ x b, AuxNs2717 I x ∧ 0 < aux_sym_9948 I x ∧ a i = aux_sym_6786 x b) →
    (r.N (fun _ : ρ => ⟨pr aux_sym_1917.aux_sym_256, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc
      aux_sym_1917.aux_sym_256, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr aux_sym_1917.aux_sym_256, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card
        ρ
  aux_sym_2391 : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ k, b k = pr aux_sym_1917.aux_sym_256 ∨ ∃ x β, AuxNs2717 I x ∧ 0 < aux_sym_9948 I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr aux_sym_1917.aux_sym_256, 0⟩) (fun _ : ρ => ⟨pc
      aux_sym_1917.aux_sym_256, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc aux_sym_1917.aux_sym_256, 0⟩) v + Fintype.card
        ρ

structure MatrixFinsetStruct (r₀ : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)) (I I' : Finset auxDef_9505) : Type 1 where
  A : MatrixExpFinsetStruct r₀ I
  B : MatrixExpFinsetStruct r₀ I'
  r : aux_sym_9784 (A.C × B.C) (A.R × B.R)
  aux_sym_595 : r.AuxNs4561
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a
    : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505))
    (a : ι → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ), (∀ k, AuxNs2717 I (b k).c.1 ∧ AuxNs2717 I' (b
      k).c.2) →
    (∀ i, AuxNs2717 I (a i).c.1 ∧ AuxNs2717 I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  aux_sym_3814 : ∀ x b u', AuxNs2717 I x → 0 < aux_sym_9948 I x → r.matrixOptionDef_3 (A.aux_sym_6786 x b, u') (A.pc aux_sym_1917.aux_sym_256, u')
  aux_sym_6785 : ∀ x b u, AuxNs2717 I' x → 0 < aux_sym_9948 I' x → r.matrixOptionDef_3 (u, B.aux_sym_6786 x b) (u, B.pc aux_sym_1917.aux_sym_256)
  aux_sym_5770 : ∀ x b τ', AuxNs2717 I x → 0 < aux_sym_9948 I x → r.AuxNs1667 (A.sτ x b, τ') (A.pr aux_sym_1917.aux_sym_256, τ')
  aux_sym_9144 : ∀ x b τ, AuxNs2717 I' x → 0 < aux_sym_9948 I' x → r.AuxNs1667 (τ, B.sτ x b) (τ, B.pr aux_sym_1917.aux_sym_256)

abbrev auxDef_4415 {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (ρ : AuxNs2179 r) (x : aux_sym_1917 auxDef_9505) (c b : ℝ) : ρ.Sub Unit
  :=
  ρ.aux_sym_23 ⟨aux_sym_1917.aux_sym_256, 0⟩ (aux_decl_870 x) c b

structure AuxStruct305 {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (ρ : AuxNs2179 r) where
  W : AuxNs218 ρ.M (ρ.U ⟨aux_sym_1917.aux_sym_256, 0⟩ ⊔ ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩) (ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩)
  F : aux_sym_1917 auxDef_9505 → W.N.F
  step : ∀ x, x.AuxNs423 → ∀ b, (F x).step b = W.read Unit (auxDef_4415 ρ x 0 b)

def auxDef_1352 (r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ)
    (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨aux_sym_1917.aux_sym_256, 0⟩) (fun i => ⟨aux_decl_870 (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end aux_sym_4249.AuxNs65
