import Proofs.MatrixLinear.MatrixLinearNs1454ConvexMeasureNs860
import Proofs.ArtinGalois.ArtinGaloisNs1388NormEq444

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1454.CoreArithmeticNs626
open PureShimura.ComplexAnalyticNs108

theorem abelian_heights_lt_lem_46 : IsFinrankLePred58 := fun _ ν K b r hp sum_le_lem_288 lt hK iso hb r1 => ArtinGaloisNs1388.abelian_heights_lt_lem_46 ν K b r hp sum_le_lem_288 lt hK iso hb r1
theorem mvpoly_poly_val_lt_lem_4 {p : ℕ} [Fact p.Prime] (u : ArtinGaloisNs880.CoreArithmeticNs3786 p) : u.v.ν p < 1 :=
  u.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.v.hp.1.one_lt))
theorem galois_mem_lem_4 : CoreArithmeticNs4000 := fun p _ u => by
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := ArtinGaloisNs1388.galois_mem_lem_4 u.v.ν u.K u.W u.v.sum_le_lem_288 (mvpoly_poly_val_lt_lem_4 u) u.hW u.tendsto_eq_lem_400
    (fun a ha h => (u.polynomial_rings_eq_zero_of_inj_lem_4.1 a ha h).trans_eq u.v.hp.2.symm) u.den
  have g : ∀ σ : ArtinGaloisNs880.LinearRecurrenceNs94, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a := fun σ h =>
    (g1 σ h).imp fun τ t => ⟨⟨t.1, fun a ha => (t.2 a (isAlgebraic_algebraMap (⟨a, ha⟩ : u.K))).trans (h a ha),
      fun _ e => (Finset.notMem_empty _ e).elim⟩, t.2⟩
  refine ⟨g, fun z => ?_, coreArithmeticDef_2204⟩
  obtain ⟨σ, s1, s2⟩ := g2 z
  exact (g σ s1).imp fun τ t => ⟨t.1, fun i ζ e => (t.2 ζ (s2 i ζ e).1).trans (s2 i ζ e).2⟩

end PureShimura.MatrixLinearNs1454.CoreArithmeticNs626
