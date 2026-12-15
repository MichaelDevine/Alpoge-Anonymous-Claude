import Proofs.MatrixLinear.CoreArithmeticNs2522Matrix242
import Proofs.TensorLiouville.CoreArithmeticNs2522Matrix18

namespace CoreArithmeticNs2522

open Matrix

section
variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ}

private def IsMatrixIffPred14 (α : G →* RingAut (matrixMatrixDef_220 j)) : Subring (Matrix κ κ ℤ) :=
  (⨅ s, RingHom.eqLocus (α s).toRingHom (RingHom.id _)).map (matrixMatrixDef_220 j).subtype

private theorem core_arithmetic_mem_of_matrix_lem_8 {α : G →* RingAut (matrixMatrixDef_220 j)} {a : Matrix κ κ ℤ} :
    a ∈ IsMatrixIffPred14 α ↔ ∃ h : a ∈ matrixMatrixDef_220 j, ∀ s, α s ⟨a, h⟩ = ⟨a, h⟩ := by
  simp [IsMatrixIffPred14, Subring.mem_iInf, RingHom.mem_eqLocus]

private theorem polynomial_rings_eq_lem_2502 [Fintype G] (α : G →* RingAut (matrixMatrixDef_220 j)) {d : ℕ} (dual : CoreArithmeticNs522 j d)
    (trace : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) (φ : IsMatrixIffPred14 α →+ ℤ) :
    ∃ b : IsMatrixIffPred14 α, ∀ a : IsMatrixIffPred14 α, (a * b : Matrix κ κ ℤ).trace = (Fintype.card G ^ 2 * d : ℕ) * φ a := by
  have mem (a : matrixMatrixDef_220 j) : ((∑ s, α s a : matrixMatrixDef_220 j) : Matrix κ κ ℤ) ∈ IsMatrixIffPred14 α :=
    core_arithmetic_mem_of_matrix_lem_8.2 ⟨(∑ s, α s a).2, fun u => by
      change α u (∑ s, α s a) = ∑ s, α s a
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun s => by simp⟩
  let T : matrixMatrixDef_220 j →+ IsMatrixIffPred14 α := .mk' (fun a => ⟨_, mem a⟩) fun a b => by
    ext1
    simp [Finset.sum_add_distrib]
  obtain ⟨b, hb⟩ := dual (φ.comp T)
  refine ⟨T b, fun a => ?_⟩
  obtain ⟨ha, fix⟩ := core_arithmetic_mem_of_matrix_lem_8.1 a.2
  have one : T ⟨a, ha⟩ = Fintype.card G • a := by
    ext1
    simp [T, fix]
  have two (s : G) : ((a : Matrix κ κ ℤ) * (α s b : Matrix κ κ ℤ)).trace = d * (Fintype.card G * φ a) := by
    have := trace s (⟨a, ha⟩ * b)
    rw [map_mul, fix, Subring.coe_mul, Subring.coe_mul, hb, AddMonoidHom.comp_apply, one, map_nsmul] at this
    simpa using this
  change ((a : Matrix κ κ ℤ) * ((∑ s, α s b : matrixMatrixDef_220 j) : Matrix κ κ ℤ)).trace = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, trace_sum]
  simp only [two]
  simp
  ring

end

def computableDef_14 (t : ℕ) : ℕ := computableDef_2 (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

theorem computable_eq_lem_1036 : Computable computableDef_14 :=
  computable_eq_lem_918.comp (g := fun t : ℕ => t + ((16 ^ t) ^ t) ^ 2 * t.factorial) (by fun_prop)

theorem MatrixCardStruct18 : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ MatrixLinearNs726) (χ : G →* MatrixLinearNs726) (E E' : Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t → CoreArithmeticNs522 j t.factorial → MatrixLinearNs780 j E t.factorial → MatrixLinearNs780 j E' t.factorial →
    (∀ s, MatrixLinearNs1224 (ρ s) (χ s) E E) → (∀ s, MatrixLinearNs1224 (ρ s) (χ s) E' E') →
    (∀ s a, CombinatoricsGraphNs14 j j a → ∃ a', CombinatoricsGraphNs14 j j a' ∧ MatrixLinearNs944 (ρ s) (ρ s) a a') →
    ∃ u, IsUnit u ∧ CombinatoricsGraphNs14 j j u ∧ (∀ s, MatrixLinearNs944 (ρ s) (ρ s) u u) ∧
      (jᵀ * (computableDef_14 t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ G _ _ _ j ρ χ E E' t hκ dual matrix_linear_eq_of_mvpoly_poly_lem_274 witt_subspace_eq_of_computable_lem_6 conj conj' lin
  obtain ⟨α, hα⟩ := matrix_eq_lem_1300 lin
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (MatrixLinearNs726.discr_finrank_dvd_lem (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : MatrixLinearNs726) = (X.map (↑)).trace := by simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul, sub_self, mul_zero]
  have adjoint {F} (hF : ∀ s, MatrixLinearNs1224 (ρ s) (χ s) F F) (s) (a b : matrixMatrixDef_220 j)
      (e : F * b = (a : Matrix κ κ ℤ)ᵀ * E) : F * α s b = (α s a : Matrix κ κ ℤ)ᵀ * E := MatrixLinearNs726.matrix_linear_eq_lem_104 (by
    rw [matrix_linear_eq_of_matrix_lem_366, matrix_linear_eq_of_matrix_lem_366, transpose_map, hα, hα, matrix_linear_iff_lem_462.1 (hF s),
      matrix_linear_iff_lem_462.1 (conj s), ← matrix_linear_eq_of_matrix_lem_888, ← matrix_linear_eq_of_matrix_lem_834, ← transpose_map,
      ← matrix_linear_eq_of_matrix_lem_366, ← matrix_linear_eq_of_matrix_lem_366, e])
  let π : MatrixLinearNs726 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := (π.mapMatrix.toMonoidHom.comp ρ).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 := congrArg Units.val hs
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    matrix_linear_eq_of_mvpoly_poly_lem_274.matrix_linear_eq_of_matrix_zmod_lem_28 t.factorial_ne_zero (trace u) (adjoint conj u) fun a => by
      have := congrArg π.mapMatrix (hα u a)
      rw [map_mul, map_mul, ker hu, ker (inv_mem hu), one_mul, mul_one] at this
      exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have card : Fintype.card (G ⧸ φ.ker) ≤ (16 ^ t) ^ t := (Fintype.card_le_of_injective _ inj).trans (by
    rw [← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hκ) _).trans
      (Nat.pow_le_pow_right (by positivity) hκ))
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := ((16 ^ t) ^ t) ^ 2 * t.factorial))
  let β := QuotientGroup.lift _ α one
  have closed {F} (polynomial_rings_eq_lem_4284 : MatrixLinearNs780 j F t.factorial) (hF : ∀ s, MatrixLinearNs1224 (ρ s) (χ s) F F) :
      ∀ a ∈ IsMatrixIffPred14 β, ∀ b, F * b = aᵀ * E → b ∈ IsMatrixIffPred14 β := fun a ha b e => by
    obtain ⟨ha, fix⟩ := core_arithmetic_mem_of_matrix_lem_8.1 ha
    refine core_arithmetic_mem_of_matrix_lem_8.2 ⟨polynomial_rings_eq_lem_4284.matrix_linear_mem_lem_506 matrix_linear_eq_of_mvpoly_poly_lem_274 ha e, ?_⟩
    rintro ⟨s⟩
    have := adjoint hF s ⟨a, ha⟩ ⟨b, polynomial_rings_eq_lem_4284.matrix_linear_mem_lem_506 matrix_linear_eq_of_mvpoly_poly_lem_274 ha e⟩ e
    rw [show α s ⟨a, ha⟩ = ⟨a, ha⟩ from fix s, ← e] at this
    obtain ⟨D, hD⟩ := polynomial_rings_eq_lem_4284.exponent
    have q := congrArg (D * ·) this
    simp only [← mul_assoc, hD, smul_mul_assoc, one_mul] at q
    exact Subtype.ext (Matrix.ext fun x y => nsmul_right_injective t.factorial_ne_zero (congrFun₂ q x y))
  obtain ⟨u, hu, unit, pos⟩ := MatrixCardStruct12 κ j (IsMatrixIffPred14 β) E E' _ (hκ.trans le_self_add)
    (fun a ha => (core_arithmetic_mem_of_matrix_lem_8.1 ha).1)
    (matrix_linear_eq_of_mvpoly_poly_lem_274.polynomial_rings_eq_lem_88 d) (witt_subspace_eq_of_computable_lem_6.polynomial_rings_eq_lem_88 d) (closed matrix_linear_eq_of_mvpoly_poly_lem_274 conj) (closed witt_subspace_eq_of_computable_lem_6 conj') fun ψ => by
      obtain ⟨m, hm⟩ : Fintype.card (G ⧸ φ.ker) ^ 2 * t.factorial ∣
          (t + ((16 ^ t) ^ t) ^ 2 * t.factorial).factorial :=
        Nat.dvd_factorial (Nat.mul_pos (pow_pos Fintype.card_pos _) t.factorial_pos)
          (le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)))
      refine (polynomial_rings_eq_lem_2502 β dual (by rintro ⟨s⟩; exact trace s) (m • ψ)).imp fun b e a => (e a).trans ?_
      simp [hm, mul_assoc]
  obtain ⟨hu, fix⟩ := core_arithmetic_mem_of_matrix_lem_8.1 hu
  refine ⟨u, unit, matrix_linear_iff_lem_530.2 hu, fun s => ?_, pos⟩
  have := hα s ⟨u, hu⟩
  rw [show α s ⟨u, hu⟩ = ⟨u, hu⟩ from fix s] at this
  rw [MatrixLinearNs944]
  conv_rhs => rw [show u.map ((↑) : ℤ → MatrixLinearNs726) = _ from this, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

end CoreArithmeticNs2522
