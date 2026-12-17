module

public import Proofs.Measure.MeasurePolyMatrix12
import Proofs.Measure.MeasureZmodPrime116

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem AuxNs1729.dist_le_lem_26 (hM : M.aux_sym_127 = 1) {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L)
    {ε : ℝ} (hε : 0 < ε) : ∃ (M' : aux_sym_3844.{0} K) (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (L' : OnePoint K → aux_sym_6424 M'),
      AuxNs1729 p L' ∧ auxDef_6940 p L' ∧ (∀ s, dist (L' (aux_sym_138 p s)) (aux_sym_3844.aux_decl_926 φ hφ (L (aux_sym_138 p s))) ≤ ε) ∧
      ∀ y, auxDef_1809 L y → auxDef_1809 L' (aux_sym_3844.aux_decl_926 φ hφ y) := by
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ ((Nat.one_lt_cast (α := ℝ)).2 (Fact.out : p.Prime).one_lt))
  have w := AuxNs5076.aux_lt_lem_452 (p := p) i₀
  have h0 : AuxNs5076.aux_sym_7837 p i₀ 0 < ε := by simpa [AuxNs5076.aux_sym_7837, inv_pow] using hi
  obtain ⟨M', φ, hφ, L', h⟩ := AuxNs5076.aux_lem_376 (𝒰 := hyperfilter ℕ) (ρ := ⟨ε, hε.le⟩)
    (fun n => (AuxNs5076.aux_nonempty_lem_107 hM hL i₀ n).some) (fun n => show _ ≤ ε by linarith [w n])
    (fun n => ⟨_, mul_pos two_pos (w n), Eventually.filter_mono hyperfilter_le_cofinite <|
      Nat.cofinite_eq_atTop ▸ (eventually_ge_atTop n).mono fun _ =>
        AuxNs5076.aux_lem_2197 (w · |>.le) (AuxNs5076.aux_le_lem_3371 i₀)⟩) hM
  exact ⟨M', φ, hφ, L', h.1, h.2.1, fun _ => h.2.2.1 _, h.2.2.2⟩
end aux_sym_4249.aux_sym_1256
