module

public import Proofs.Convex.ConvexMeasureIntegralEq2
public import Proofs.Topology.FilterExpLog6
import Proofs.Polynomial.PolyFilterLog4
import Proofs.Topology.FilterLogFinset6

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace AuxStruct302

theorem prod_lem_89 [Fintype B] [DecidableEq B] [Fintype Z] (T : AuxStruct302 B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.aux_sym_9569 (m * ν)).aux_decl_17 u' θ' x =
        ∏ s, (T.aux_sym_9569 ν).aux_decl_17 (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  AuxNs6390.prod_lem_89 T m ν u θ hθ

end AuxStruct302

def aux_sym_278 (node : A → B) (pos : A → AuxNs119) (b : B) : Set AuxNs119 := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace AuxNs5882
variable (ψ : AuxNs5882 P B G)

theorem aux_sym_189 (T : AuxStruct302 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  AuxNs6390.aux_sym_189 ψ T y
theorem pow (T : AuxStruct302 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.aux_sym_9569 n) y = n * ψ.val T y :=
  AuxNs6390.pow ψ T y n
theorem aux_le_lem_2032 (T : AuxStruct302 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (AuxStruct302.auxDef_12120 B (T.aux_decl_17 u θ)) y ≤ ψ.val T y :=
  AuxNs6390.aux_le_lem_2032 ψ T y u θ
theorem aux_lem_32147 (hG : 0 < G) : ∃ F : AuxStruct18 P, ψ.AuxNs652 F id id :=
  AuxNs6390.aux_lem_32147 ψ hG
set_option linter.unusedVariables false in
theorem log_card_eq_of_finset_lem_5 (hG : 0 < G) {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (aux_sym_8984 : B → Finset M) (hM : ∀ b, (aux_sym_8984 b).Nonempty) :
    ψ.val (T.finsetDef_10 node aux_sym_8984) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (aux_sym_8984 b).card :=
  AuxNs6390.log_card_eq_of_finset_lem_5 ψ h0 y node pos aux_sym_8984 hM
theorem aux_le_lem_9922 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  AuxNs6390.aux_le_lem_9922 ψ b pos f
theorem aux_le_lem_6114 {F : AuxStruct18 P} (hF : ψ.AuxNs652 F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  AuxNs6390.aux_le_lem_6114 ψ hF b pos
theorem option_le_lem (hG : 0 < G) {F : AuxStruct18 P} (hF : ψ.AuxNs652 F id id) [Nonempty A] (b : B)
    (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  AuxNs6390.option_le_lem ψ hG hF b pos q
set_option linter.unusedVariables false in
theorem sum_le_lem_262 (hG : 0 < G) {F : AuxStruct18 P} (hF : ψ.AuxNs652 F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  AuxNs6390.sum_le_lem_262 ψ hF b pos pos'

theorem aux_lem_21994 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → AuxNs5882 P B G) :
    ∃ ψ : AuxNs5882 P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : AuxStruct302 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  AuxNs6390.aux_lem_21994 hG 𝒰 Ψ
end AuxNs5882

section ext
variable {Q P₀ : Type} (F : AuxStruct18 Q) (ι : P₀ → Q) (h_step_41509 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include h_step_41509 hG

theorem aux_le_lem_4574 [Nonempty V] {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B)
    (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, auxDef_13636 F (T.aux_sym_9569 n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : AuxNs5882 P₀ B G, ψ.AuxNs652 F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  AuxNs6390.aux_le_lem_4574 h_step_41509 (F := F.aux_sym_254 ι) hG h0 y node pos s r fun n M _ aux_sym_8984 u θ aux_sym_8036 => by
    rw [AuxStruct18.aux_eq_lem_12958, Sum.comp_elim]; exact h n M aux_sym_8984 u θ aux_sym_8036

theorem aux_le_lem_8235 {J : Type} [Fintype J] (p₀ : P₀) {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → auxDef_4831 y φ → sumProdDef_15 y φ ((T.aux_sym_9569 n).aux_decl_17 u θ) ≠ 0 →
      F.val (aux_sym_2072 (sumProdDef_15 y φ ((T.aux_sym_9569 n).aux_decl_17 u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤
        n * s) :
    ∃ ψ : AuxNs5882 (P₀ ⊕ J) B G, ψ.AuxNs652 F ι Sum.inl ∧ ψ.val T y ≤ s :=
  AuxNs6390.aux_le_lem_8235 h_step_41509 (F := F.aux_sym_254 ι) hG p₀ h0 y s h
end ext

end aux_sym_4249.AuxNs65
