module

public import Proofs.General.AuxModule56

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020

def aux_sym_740 {L : Type*} [aux_sym_7861 L] (z : aux_sym_6440 L) (R : ℝ) : Prop :=
  z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

def auxDef_4865 {L : Type*} [aux_sym_7861 L] (z : aux_sym_6440 L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ aux_sym_740 z R

variable {K : Type} [Field K] [Infinite K]

structure AuxNs2646 (M : aux_sym_3844.{0} K) (hM : M.aux_sym_127 = 1) where
  S : Type
  [rk : aux_sym_7861 S]
  fld_826 : aux_sym_127 S = 1
  ev : K → S →o M.Sub Unit
  aux_sym_4922 : ∀ s x, val (ev s x) = val x
  aux_sym_5272 : ∀ s, ev s ⊤ = ⊤
  aux_sym_2745 : BoundedLatticeHom (M.Sub Unit) S
  fld_2068 : ∀ s U, ev s (aux_sym_2745 U) = U
  dg : S → ℝ≥0∞
  aux_sym_6204 : ∀ U, dg (aux_sym_2745 U) = 0
  aux_sym_10317 : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞),
    Tendsto (fun i => AuxStruct315.aux_decl_247 (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤
      dg x + dg y
  push : ∀ φ : M.toAuxStruct26.Hom M.toAuxStruct26,
    (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧
      (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k), ∃ h : aux_sym_6440 S,
    (∀ s a, ev s (h.step a) = ((D.h hM).aux_sym_347 (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).aux_sym_92 ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = aux_sym_6440.aux_sym_294 (U v)) →
      (∀ v, D.g v = aux_sym_10033.aux_sym_439 (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 x) h
attribute [instance] AuxNs2646.rk

namespace AuxNs2646
variable {M : aux_sym_3844.{0} K} {hM : M.aux_sym_127 = 1} (L : AuxNs2646 M hM)
def aux_sym_7362 (s : K) (ξ : aux_sym_6440 L.S) : M.F := aux_sym_6440.aux_decl_211 (L.ev s) (L.aux_sym_4922 s) (L.aux_sym_5272 s) ξ
def integralEnnrealNnrealDef (ξ : aux_sym_6440 L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
theorem aux_eq_lem_691 (U : M.Sub Unit) : val (L.aux_sym_2745 U) = val U := by
  rw [← L.aux_sym_4922 0, L.fld_2068]
def aux_decl_623 (x : M.F) : aux_sym_6440 L.S :=
  aux_sym_6440.aux_decl_211 (⟨L.aux_sym_2745, OrderHomClass.mono L.aux_sym_2745⟩ : M.Sub Unit →o L.S) L.aux_eq_lem_691 L.aux_sym_2745.map_top' x
variable {ι : Type} [Fintype ι]
def aux_decl_845 (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : aux_sym_6440 L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.aux_sym_7362 (ν i) ξ) ^ 2) / 2 + ϑ * (L.integralEnnrealNnrealDef ξ).toReal
def auxDef_5392 (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : aux_sym_6440 L.S) : ℝ :=
  (𝔼 i, aux_sym_6129 (z i) (L.aux_sym_7362 (ν i) ξ)) - ϑ * (L.integralEnnrealNnrealDef ξ).toReal
def AuxNs83 (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : aux_sym_6440 L.S) : Prop :=
  L.integralEnnrealNnrealDef ξ ≠ ∞ ∧ ∀ ζ, L.integralEnnrealNnrealDef ζ ≠ ∞ → L.aux_decl_845 ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.aux_decl_845 ν ϑ z ζ
end AuxNs2646

open Classical in
def AuxNs96 {ι K : Type} [Fintype ι] (ν : ι → K) (π : ℝ) : Prop :=
  ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι

end aux_sym_4249.aux_sym_1256
