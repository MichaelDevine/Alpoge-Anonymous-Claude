module

public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 WeierstrassCurve

private theorem eq_of_weierstrass_lem_82 (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    weierstrassDef_54 (C • W) = weierstrassDef_54 W :=
  Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit W C))

private theorem aux_eq_lem_11365 (a b : ℚ) {d : ℚ} (hd : d ≠ 0) :
    weierstrassDef_54 ⟨0, 0, 0, d ^ 4 * a, d ^ 6 * b⟩ = weierstrassDef_54 ⟨0, 0, 0, a, b⟩ := by
  have h : (⟨Units.mk0 d hd, 0, 0, 0⟩ : VariableChange ℚ) •
      (⟨0, 0, 0, d ^ 4 * a, d ^ 6 * b⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, a, b⟩ := by
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆] <;> field_simp
  rw [← h, eq_of_weierstrass_lem_82]

private theorem weierstrass_eq_lem_2 (a b : ℚ) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

private theorem aux_lem_27341 (A B : ℤ) (h : aux_sym_2112 A B ≠ 0) :
    ∃ A' B' : ℤ, aux_sym_1463 A' B' ∧ aux_sym_2112 A' B' ≠ 0 ∧
      weierstrassDef_54 (weierstrassDef_71 A' B') = weierstrassDef_54 (weierstrassDef_71 A B) := by
  induction hn : (aux_sym_2112 A B).natAbs using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
  by_cases hr : aux_sym_1463 A B
  · exact ⟨A, B, hr, h, rfl⟩
  simp only [aux_sym_1463, not_forall, not_not] at hr
  obtain ⟨p, hp, ⟨A', rfl⟩, ⟨B', rfl⟩⟩ := hr
  have hdisc : aux_sym_2112 (p ^ 4 * A') (p ^ 6 * B') = p ^ 12 * aux_sym_2112 A' B' := by
    simp only [aux_sym_2112]
    ring
  have h' : aux_sym_2112 A' B' ≠ 0 := fun h0 ↦ h (by rw [hdisc, h0, mul_zero])
  have hlt : (aux_sym_2112 A' B').natAbs < n := by
    rw [← hn, hdisc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact lt_mul_left (Int.natAbs_pos.2 h') (Nat.one_lt_pow (by norm_num) hp.one_lt)
  obtain ⟨A'', B'', hr, hd, hc⟩ := ih _ hlt A' B' h' rfl
  refine ⟨A'', B'', hr, hd, hc.trans ?_⟩
  have aux_sym_3318 := aux_eq_lem_11365 (A' : ℚ) (B' : ℚ) (d := (p : ℚ)) (by exact_mod_cast hp.ne_zero)
  simpa [weierstrassDef_71] using aux_sym_3318.symm

theorem aux_lem_4937 : weierstrassDef_38 := by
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
    rw [hW, weierstrass_eq_lem_2] at hΔ
    intro h0
    rw [h0, mul_zero, eq_comm] at hΔ
    exact hE ((mul_eq_zero.1 hΔ).resolve_left (pow_ne_zero _ (Units.ne_zero _)))
  set d : ℚ := a.den * b.den with hd
  have aux_sym_6653 : d ≠ 0 := by positivity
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
  have hAB : aux_sym_2112 A B ≠ 0 := by
    have : (aux_sym_2112 A B : ℚ) = d ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by
      simp only [aux_sym_2112]
      push_cast
      rw [hA, hB]
      ring
    exact_mod_cast this ▸ mul_ne_zero (pow_ne_zero _ aux_sym_6653) hab
  obtain ⟨A', B', hr, hd', hc⟩ := aux_lem_27341 A B hAB
  refine ⟨A', B', hr, hd', hc.trans ?_⟩
  rw [← eq_of_weierstrass_lem_82 C E, hW, ← aux_eq_lem_11365 a b aux_sym_6653, ← hA, ← hB]
  rfl

end AuxNs3019.AuxNs531
