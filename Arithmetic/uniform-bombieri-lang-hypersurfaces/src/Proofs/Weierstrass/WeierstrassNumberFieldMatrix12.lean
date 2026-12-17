module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero9

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

def AuxNs1099 {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ)) (κ : aux_sym_540 p →+* L) (x : Ω) (g : SL(2, ℤ)) (Λ : ℝ) :
    Prop :=
  ∀ (k : Fin 3) (a : Fin 2 → ZMod p) (β : ℕ → aux_sym_540 p), a ≠ 0 →
    AuxNs6266 p p (fun τ => aux_sym_3180 k p *
      zmodComplexDef_17 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) τ) (fun i => β i) →
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
      ν (algebraMap L Ω ((aux_sym_3180 k p : L) * weierstrassAlgHomZmodDef_6 e k a) * x ^ p -
        ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β i)) * x ^ i)

theorem AuxNs1099.mono {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {Ω : Type} [Field Ω] [Algebra L Ω]
    {ν : AddValuation Ω (WithTop ℝ)} {κ : aux_sym_540 p →+* L} {x : Ω} {g : SL(2, ℤ)}
    {Λ Λ' : ℝ} (h : AuxNs1099 e ν κ x g Λ) (hΛ : Λ' ≤ Λ) : AuxNs1099 e ν κ x g Λ' := by
  intro k a β ha hβ
  obtain ⟨D₀, hD⟩ := h k a β ha hβ
  exact ⟨D₀, fun D h_step_19176 => le_trans (WithTop.coe_le_coe.2 hΛ) (hD D h_step_19176)⟩

end AuxNs3019
