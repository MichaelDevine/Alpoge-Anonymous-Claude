module
public import Proofs.General.AuxDefs20

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ}

private theorem aux_lem_507 (K : AuxStruct299) {s : aux_sym_3292} {v : Valuation F ℝ≥0} {t : ℝ≥0} {ω : ⋀[F]^g Ω[F⁄aux_sym_7787]}
    (h : valuationNnrealDef_17 s v ω t) (r : AuxNs4886.RegularOnInternal aux_sym_7787 {y | v y ≤ 1} ω) : t ≤ 1 := by
  obtain ⟨aux_sym_6589, T, ψ, hT, e, rfl⟩ := h
  obtain ⟨n, a, f, ha, e'⟩ := r
  have B := ((K.aux_sym_7109 aux_sym_7787 F g T).2.2 hT.basis).1
  choose χ hχ _ using fun j => B (aux_sym_198 aux_sym_7787 (a j) (f j))
  have sum : ω = aux_sym_198 aux_sym_7787 (∑ j, χ j) T := by
    rw [e', aux_sym_198, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => hχ j
  rw [(B ω).unique e sum]
  exact v.map_sum_le fun j _ => (((K.aux_sym_2018 F s v g).2 _ _ ⟨aux_sym_6589, T, χ j, hT, hχ j, rfl⟩).2 _ _ (ha j).2 rfl).trans
    (ha j).1

public theorem aux_lem_5431 : auxDef_1601 := by
  intro K F _ _ s g φ x
  refine ⟨fun v t => aux_lem_507 K, fun ⟨c, 𝒮, c₀, cover, reg⟩ => ?_⟩
  have alg : IsAlgebraic ℤ c⁻¹ := (IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_7787).2 ((AlgebraicClosure.isAlgebraic ℚ).1 _)
  obtain ⟨n, n₀, hn⟩ := alg.exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_pos.2 n₀, fun s' => ?_⟩
  have le : s'.v n.natAbs ≤ s'.v c := by
    have : s'.v (n • c⁻¹) ≤ 1 := (Valuation.integer.integers s'.v).mem_of_integral hn.tower_top
    rw [zsmul_eq_mul, map_mul, map_inv₀, mul_inv_le_iff₀ (pos_iff_ne_zero.2 ((map_ne_zero s'.v).2 c₀)), one_mul] at this
    rcases Int.natAbs_eq n with e | e <;> rw [e] at this <;> simpa using this
  refine (mul_le_mul_left (ENNReal.coe_le_coe.2 le) _).trans ?_
  rw [← (K.aux_sym_3497 F F s' g φ x).1 c c₀]
  refine iSup₂_le fun v t => iSup_le fun h => ENNReal.coe_le_one_iff.2 (aux_lem_507 K h ?_)
  obtain ⟨S, hS, sub⟩ := cover v.valuationSubring
  obtain ⟨n, a, f, ha, e⟩ := reg S hS
  exact ⟨n, a, f, fun j => ⟨sub _ (ha j).1, fun i => sub _ ((ha j).2 i)⟩, e⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104
