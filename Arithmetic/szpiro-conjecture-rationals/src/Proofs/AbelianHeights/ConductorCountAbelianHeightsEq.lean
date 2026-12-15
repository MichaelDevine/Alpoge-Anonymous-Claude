module

public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 WeierstrassCurve

private theorem abelian_heights_eq_lem_2744 (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    abelianHeightsDef_618 (C • W) = abelianHeightsDef_618 W :=
  Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit W C))

private theorem abelian_heights_eq_lem_2202 (a b : ℚ) {d : ℚ} (hd : d ≠ 0) :
    abelianHeightsDef_618 ⟨0, 0, 0, d ^ 4 * a, d ^ 6 * b⟩ = abelianHeightsDef_618 ⟨0, 0, 0, a, b⟩ := by
  have h : (⟨Units.mk0 d hd, 0, 0, 0⟩ : VariableChange ℚ) •
      (⟨0, 0, 0, d ^ 4 * a, d ^ 6 * b⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, a, b⟩ := by
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆] <;> field_simp
  rw [← h, abelian_heights_eq_lem_2744]

private theorem witt_subspace_eq_lem_1068 (a b : ℚ) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

private theorem core_arithmetic_exists_lem_1136 (A B : ℤ) (h : wittSubspaceDef_222 A B ≠ 0) :
    ∃ A' B' : ℤ, IsPrimeDvdPred4 A' B' ∧ wittSubspaceDef_222 A' B' ≠ 0 ∧
      abelianHeightsDef_618 (abelianHeightsDef_798 A' B') = abelianHeightsDef_618 (abelianHeightsDef_798 A B) := by
  induction hn : (wittSubspaceDef_222 A B).natAbs using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
  by_cases hr : IsPrimeDvdPred4 A B
  · exact ⟨A, B, hr, h, rfl⟩
  simp only [IsPrimeDvdPred4, not_forall, not_not] at hr
  obtain ⟨p, hp, ⟨A', rfl⟩, ⟨B', rfl⟩⟩ := hr
  have hdisc : wittSubspaceDef_222 (p ^ 4 * A') (p ^ 6 * B') = p ^ 12 * wittSubspaceDef_222 A' B' := by
    simp only [wittSubspaceDef_222]
    ring
  have h' : wittSubspaceDef_222 A' B' ≠ 0 := fun h0 ↦ h (by rw [hdisc, h0, mul_zero])
  have hlt : (wittSubspaceDef_222 A' B').natAbs < n := by
    rw [← hn, hdisc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact lt_mul_left (Int.natAbs_pos.2 h') (Nat.one_lt_pow (by norm_num) hp.one_lt)
  obtain ⟨A'', B'', hr, hd, hc⟩ := ih _ hlt A' B' h' rfl
  refine ⟨A'', B'', hr, hd, hc.trans ?_⟩
  have nat_deg_eq_of_mvpoly_poly_lem_12 := abelian_heights_eq_lem_2202 (A' : ℚ) (B' : ℚ) (d := (p : ℚ)) (by exact_mod_cast hp.ne_zero)
  simpa [abelianHeightsDef_798] using nat_deg_eq_of_mvpoly_poly_lem_12.symm

theorem abelian_heights_eq_lem_460 : IsWittSubspaceExistsPred170 := by
  intro E hE
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : ℚ) := invertibleOfNonzero three_ne_zero
  obtain ⟨C, hC⟩ := E.exists_variableChange_isShortNF
  set a := (C • E).a₄
  set b := (C • E).a₆
  have hW : C • E = ⟨0, 0, 0, a, b⟩ := by
    ext
    exacts [hC.a₁, hC.a₂, hC.a₃, rfl, rfl]
  have hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hΔ := variableChange_Δ (W := E) (C := C)
    rw [hW, witt_subspace_eq_lem_1068] at hΔ
    intro h0
    rw [h0, mul_zero, eq_comm] at hΔ
    exact hE ((mul_eq_zero.1 hΔ).resolve_left (pow_ne_zero _ (Units.ne_zero _)))
  set d : ℚ := a.den * b.den with hd
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by positivity
  have hA : ((a.num * a.den ^ 3 * b.den ^ 4 : ℤ) : ℚ) = d ^ 4 * a := by
    have ha : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
    push_cast
    rw [ha, hd]
    ring
  have hB : ((b.num * b.den ^ 5 * a.den ^ 6 : ℤ) : ℚ) = d ^ 6 * b := by
    have hb : (b.num : ℚ) = b * b.den := (Rat.mul_den_eq_num b).symm
    push_cast
    rw [hb, hd]
    ring
  set A := a.num * a.den ^ 3 * b.den ^ 4
  set B := b.num * b.den ^ 5 * a.den ^ 6
  have hAB : wittSubspaceDef_222 A B ≠ 0 := by
    have : (wittSubspaceDef_222 A B : ℚ) = d ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by
      simp only [wittSubspaceDef_222]
      push_cast
      rw [hA, hB]
      ring
    exact_mod_cast this ▸ mul_ne_zero (pow_ne_zero _ core_arithmetic_exists_lem_828) hab
  obtain ⟨A', B', hr, hd', hc⟩ := core_arithmetic_exists_lem_1136 A B hAB
  refine ⟨A', B', hr, hd', hc.trans ?_⟩
  rw [← abelian_heights_eq_lem_2744 C E, hW, ← abelian_heights_eq_lem_2202 a b core_arithmetic_exists_lem_828, ← hA, ← hB]
  rfl

end Corollaries.ConductorCount
