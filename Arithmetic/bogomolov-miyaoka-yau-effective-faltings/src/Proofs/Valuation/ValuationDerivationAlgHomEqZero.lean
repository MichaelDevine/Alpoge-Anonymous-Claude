import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2530
open aux_sym_6463.V

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [CharZero k] [aux_sym_6047 k F] in
theorem aux_lem_603 (P : aux_sym_360 k F) : P.aux_sym_61 (1 : F) = 0 := by simpa using P.alg_hom_eq_zero_lem_20 1

omit [IsAlgClosed k] [CharZero k] [aux_sym_6047 k F] in
theorem aux_sym_285 (P : aux_sym_360 k F) (z : F) : P.aux_sym_61 (-z) = P.aux_sym_61 z := by simp [aux_sym_360.aux_sym_61, Valuation.map_neg]

omit [IsAlgClosed k] [CharZero k] [aux_sym_6047 k F] in
theorem aux_lem_108 (P : aux_sym_360 k F) (z : F) (n : ℕ) : P.aux_sym_61 (z ^ n) = n * P.aux_sym_61 z := by
  rw [← zpow_natCast, P.aux_eq_lem_11419]

theorem eq_of_derivation_lem_680 {d : Derivation k F F} (hd : d ≠ 0) (P : aux_sym_360 k F) {y : F} (aux_sym_3129 : y ≠ 0) (hy : P.1 y < 1) :
    P.aux_sym_61 (d y) = P.aux_sym_61 y - 1 + P.aux_sym_61 (d P.u) := by
  obtain ⟨-, aux_sym_8753, u0⟩ := P.exp_ne_zero_lem_2
  have e1 : 0 < P.aux_sym_61 y := (P.aux_lem_281 aux_sym_3129).2 hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.aux_sym_61 y = n + 1 := ⟨(P.aux_sym_61 y - 1).toNat, by omega⟩
  have un : P.u ^ (n + 1) ≠ 0 := pow_ne_zero _ u0
  have ou : P.aux_sym_61 (P.u ^ (n + 1)) = n + 1 := by rw [aux_lem_108, aux_sym_8753]; push_cast; ring
  have aux_sym_6643 : y / P.u ^ (n + 1) ≠ 0 := div_ne_zero aux_sym_3129 un
  have aux_sym_6977 : P.aux_sym_61 (y / P.u ^ (n + 1)) = 0 := by
    have := P.aux_lem_136 aux_sym_6643 un
    rw [div_mul_cancel₀ y un, ou, hn] at this
    linarith
  have aux_sym_3055 : P.1 (y / P.u ^ (n + 1)) = 1 := by rw [P.aux_eq_lem_12141 aux_sym_6643, aux_sym_6977]; simp
  have h := eq_of_derivation_lem_737 hd P aux_sym_3055 (n := n)
  rw [div_mul_cancel₀ y un] at h
  have aux_sym_3462 : d P.u ≠ 0 := (ne_zero_of_derivation_lem_38 hd P aux_sym_8753).1
  have e : P.aux_sym_61 (d y) = P.aux_sym_61 (P.u ^ n * d P.u) := by
    simp only [aux_sym_360.aux_sym_61, map_mul, map_pow] at h ⊢
    rw [h]
  rw [e, P.aux_lem_136 (pow_ne_zero _ u0) aux_sym_3462, aux_lem_108, aux_sym_8753, hn]
  ring

def aux_sym_8995 (x : F) (P : aux_sym_360 k F) : ℤ := P.aux_sym_61 (x - algebraMap k F (P.ev x))

theorem eq_of_derivation_lem_622 {d : Derivation k F F} (hd : d ≠ 0) {x : F} (hx : d x = 1) (tr : Transcendental k x)
    {C : aux_sym_4569 k F} (hC : AuxNs5102 d C) (P : aux_sym_360 k F) : C P = aux_sym_8995 x P - 1 := by
  rw [hC P, aux_sym_8995]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have aux_sym_3129 : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
      tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
    have aux_sym_8322 : d (x - algebraMap k F (P.ev x)) = 1 := by simp [hx]
    have := eq_of_derivation_lem_680 hd P aux_sym_3129 (P.aux_lem_12156 h)
    rw [aux_sym_8322, aux_lem_603] at this
    linarith
  · rw [P.aux_eq_zero_lem_1553 h, map_zero, sub_zero]
    have x0 : x ≠ 0 := by rintro rfl; simp at h
    have aux_sym_3129 : x⁻¹ ≠ 0 := inv_ne_zero x0
    have h_step_55211 : P.aux_sym_61 x⁻¹ = - P.aux_sym_61 x := by rw [← zpow_neg_one, P.aux_eq_lem_11419]; ring
    have hy : P.1 x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have aux_sym_8322 : d x⁻¹ = -(x⁻¹ ^ 2) := by rw [Derivation.leibniz_inv, hx, smul_eq_mul, mul_one]
    have := eq_of_derivation_lem_680 hd P aux_sym_3129 hy
    rw [aux_sym_8322, aux_sym_285, aux_lem_108, h_step_55211] at this
    push_cast at this
    linarith

end aux_sym_5167.AuxNs99.AuxNs2530
