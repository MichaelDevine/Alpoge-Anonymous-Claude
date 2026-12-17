module

public import Proofs.Galois.GaloisNumberFieldDistEq5
public import Proofs.Galois.GaloisNumberFieldDistEq10
public import Proofs.Galois.GaloisNumberFieldDist2
public import Proofs.Integration.IntegralGaloisNumberFieldEq
public import Proofs.Galois.GaloisNumberFieldDistLe14
public import Proofs.Galois.GaloisNumberFieldDistLe9

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem aux_mem_lem_328 (hℓ : ∀ i, aux_sym_2804 (ℓ i).1 ≤ ρ / 2 ∧ aux_sym_2804 (ℓ i).2 ≤ ρ / 2) (ho : o ≤ ρ / 2) :
    ∀ y u : h.W.M.F, (y, u) ∈ aux_decl_482 h.toExt ℓ o → aux_sym_270 h.toExt ρ y ∧ aux_sym_270 h.toExt ρ u := by
  intro y u hq
  obtain ⟨hy0, hu0, i, g, hy, hu⟩ := hq
  have key : ∀ x z : h.W.M.F, dist x (g • z) ≤ o → aux_sym_2804 z ≤ ρ / 2 → aux_sym_2804 x ≤ ρ := by
    intro x z hd hz
    have hg : dist (g • z) 0 = aux_sym_2804 z := by
      unfold aux_sym_2804
      conv_lhs => rw [← aux_sym_9332 (X := h.W.M.F) g]
      exact _root_.dist_smul g z 0
    have ht : aux_sym_2804 x ≤ dist x (g • z) + dist (g • z) 0 := dist_triangle x (g • z) 0
    linarith
  exact ⟨⟨hy0, key y _ hy (hℓ i).1⟩, hu0, key u _ hu (hℓ i).2⟩

namespace AuxStruct10

structure AuxNs377 (U : AuxStruct10 h p ℓ A ρ o) (γ : ℝ) : Prop where
  sup : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ
  aux_sym_4038 : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  drop : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
    A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  sub : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ
  aux_sym_8686 : 2 * ρ * (U.e + 2 * U.θ) ≤ γ
  strip : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ

theorem aux_lem_150 (U : AuxStruct10 h p ℓ A ρ o) (hρ : 1 ≤ ρ) (hℓ : ∀ i, aux_sym_2804 (ℓ i).1 ≤ ρ / 2 ∧ aux_sym_2804 (ℓ i).2 ≤ ρ / 2)
    (ho : o ≤ ρ / 2) {γ : ℝ} (hb : U.AuxNs377 γ) : Indep U.s.auxDef_274 (aux_decl_482 h.toExt ℓ o) A ρ γ :=
  ⟨aux_mem_lem_328 hℓ ho, U.aux_decl_213 hb.sup, U.aux_sym_8686 hb.aux_sym_8686, U.aux_sym_4038 hb.aux_sym_4038, U.drop hb.drop, U.aux_sym_60 hb.sub,
    U.aux_sym_314 hρ hb.strip⟩

end AuxStruct10

end aux_sym_10207.AuxNs1824
