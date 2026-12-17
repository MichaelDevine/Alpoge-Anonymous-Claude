import Proofs.Matrix.MatrixDetTrace8
import Proofs.Matrix.MatrixTraceFinrank6

namespace AuxNs4304

open Matrix

section
variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ}

private def matrixRingHomSubringDef (α : G →* RingAut (matrixSubringComapDef j)) : Subring (Matrix κ κ ℤ) :=
  (⨅ s, RingHom.eqLocus (α s).toRingHom (RingHom.id _)).map (matrixSubringComapDef j).subtype

private theorem iff_of_matrix_lem_5 {α : G →* RingAut (matrixSubringComapDef j)} {a : Matrix κ κ ℤ} :
    a ∈ matrixRingHomSubringDef α ↔ ∃ h : a ∈ matrixSubringComapDef j, ∀ s, α s ⟨a, h⟩ = ⟨a, h⟩ := by
  simp [matrixRingHomSubringDef, Subring.mem_iInf, RingHom.mem_eqLocus]

private theorem aux_lem_11435 [Fintype G] (α : G →* RingAut (matrixSubringComapDef j)) {d : ℕ} (dual : AuxNs1000 j d)
    (trace : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) (φ : matrixRingHomSubringDef α →+ ℤ) :
    ∃ b : matrixRingHomSubringDef α, ∀ a : matrixRingHomSubringDef α, (a * b : Matrix κ κ ℤ).trace = (Fintype.card G ^ 2 * d : ℕ) * φ a := by
  have mem (a : matrixSubringComapDef j) : ((∑ s, α s a : matrixSubringComapDef j) : Matrix κ κ ℤ) ∈ matrixRingHomSubringDef α :=
    iff_of_matrix_lem_5.2 ⟨(∑ s, α s a).2, fun u => by
      change α u (∑ s, α s a) = ∑ s, α s a
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun s => by simp⟩
  let T : matrixSubringComapDef j →+ matrixRingHomSubringDef α := .mk' (fun a => ⟨_, mem a⟩) fun a b => by
    ext1
    simp [Finset.sum_add_distrib]
  obtain ⟨b, hb⟩ := dual (φ.comp T)
  refine ⟨T b, fun a => ?_⟩
  obtain ⟨ha, fix⟩ := iff_of_matrix_lem_5.1 a.2
  have one : T ⟨a, ha⟩ = Fintype.card G • a := by
    ext1
    simp [T, fix]
  have two (s : G) : ((a : Matrix κ κ ℤ) * (α s b : Matrix κ κ ℤ)).trace = d * (Fintype.card G * φ a) := by
    have := trace s (⟨a, ha⟩ * b)
    rw [map_mul, fix, Subring.coe_mul, Subring.coe_mul, hb, AddMonoidHom.comp_apply, one, map_nsmul] at this
    simpa using this
  change ((a : Matrix κ κ ℤ) * ((∑ s, α s b : matrixSubringComapDef j) : Matrix κ κ ℤ)).trace = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, trace_sum]
  simp only [two]
  simp
  ring

end

def auxDef_3189 (t : ℕ) : ℕ := auxDef_905 (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

theorem computable_lem_670 : Computable auxDef_3189 :=
  computable_lem_586.comp (g := fun t : ℕ => t + ((16 ^ t) ^ t) ^ 2 * t.factorial) (by fun_prop)

theorem matrix_card_le_lem_13 : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ AuxNs1836) (χ : G →* AuxNs1836) (E E' : Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t → AuxNs1000 j t.factorial → AuxNs1974 j E t.factorial → AuxNs1974 j E' t.factorial →
    (∀ s, AuxNs3118 (ρ s) (χ s) E E) → (∀ s, AuxNs3118 (ρ s) (χ s) E' E') →
    (∀ s a, AuxNs246 j j a → ∃ a', AuxNs246 j j a' ∧ AuxNs2408 (ρ s) (ρ s) a a') →
    ∃ u, IsUnit u ∧ AuxNs246 j j u ∧ (∀ s, AuxNs2408 (ρ s) (ρ s) u u) ∧
      (jᵀ * (auxDef_3189 t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ G _ _ _ j ρ χ E E' t hκ dual aux_sym_5331 aux_sym_4158 conj conj' lin
  obtain ⟨α, hα⟩ := matrix_exists_lem_3 lin
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (AuxNs1836.aux_sym_148 (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : AuxNs1836) = (X.map (↑)).trace := by simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul, sub_self, mul_zero]
  have adjoint {F} (hF : ∀ s, AuxNs3118 (ρ s) (χ s) F F) (s) (a b : matrixSubringComapDef j)
      (e : F * b = (a : Matrix κ κ ℤ)ᵀ * E) : F * α s b = (α s a : Matrix κ κ ℤ)ᵀ * E := AuxNs1836.aux_lem_266 (by
    rw [eq_of_matrix_lem_218, eq_of_matrix_lem_218, transpose_map, hα, hα, aux_iff_lem_796.1 (hF s),
      aux_iff_lem_796.1 (conj s), ← eq_of_matrix_lem_590, ← eq_of_matrix_lem_550, ← transpose_map,
      ← eq_of_matrix_lem_218, ← eq_of_matrix_lem_218, e])
  let π : AuxNs1836 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := (π.mapMatrix.toMonoidHom.comp ρ).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 := congrArg Units.val hs
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    aux_sym_5331.eq_of_matrix_trace_lem_3 t.factorial_ne_zero (trace u) (adjoint conj u) fun a => by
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
  have closed {F} (aux_sym_6514 : AuxNs1974 j F t.factorial) (hF : ∀ s, AuxNs3118 (ρ s) (χ s) F F) :
      ∀ a ∈ matrixRingHomSubringDef β, ∀ b, F * b = aᵀ * E → b ∈ matrixRingHomSubringDef β := fun a ha b e => by
    obtain ⟨ha, fix⟩ := iff_of_matrix_lem_5.1 ha
    refine iff_of_matrix_lem_5.2 ⟨aux_sym_6514.aux_mem_lem_538 aux_sym_5331 ha e, ?_⟩
    rintro ⟨s⟩
    have := adjoint hF s ⟨a, ha⟩ ⟨b, aux_sym_6514.aux_mem_lem_538 aux_sym_5331 ha e⟩ e
    rw [show α s ⟨a, ha⟩ = ⟨a, ha⟩ from fix s, ← e] at this
    obtain ⟨D, hD⟩ := aux_sym_6514.exponent
    have q := congrArg (D * ·) this
    simp only [← mul_assoc, hD, smul_mul_assoc, one_mul] at q
    exact Subtype.ext (Matrix.ext fun x y => nsmul_right_injective t.factorial_ne_zero (congrFun₂ q x y))
  obtain ⟨u, hu, unit, pos⟩ := matrix_trace_le_lem_2 κ j (matrixRingHomSubringDef β) E E' _ (hκ.trans le_self_add)
    (fun a ha => (iff_of_matrix_lem_5.1 ha).1)
    (aux_sym_5331.aux_sym_339 d) (aux_sym_4158.aux_sym_339 d) (closed aux_sym_5331 conj) (closed aux_sym_4158 conj') fun ψ => by
      obtain ⟨m, hm⟩ : Fintype.card (G ⧸ φ.ker) ^ 2 * t.factorial ∣
          (t + ((16 ^ t) ^ t) ^ 2 * t.factorial).factorial :=
        Nat.dvd_factorial (Nat.mul_pos (pow_pos Fintype.card_pos _) t.factorial_pos)
          (le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)))
      refine (aux_lem_11435 β dual (by rintro ⟨s⟩; exact trace s) (m • ψ)).imp fun b e a => (e a).trans ?_
      simp [hm, mul_assoc]
  obtain ⟨hu, fix⟩ := iff_of_matrix_lem_5.1 hu
  refine ⟨u, unit, aux_iff_lem_891.2 hu, fun s => ?_, pos⟩
  have := hα s ⟨u, hu⟩
  rw [show α s ⟨u, hu⟩ = ⟨u, hu⟩ from fix s] at this
  rw [AuxNs2408]
  conv_rhs => rw [show u.map ((↑) : ℤ → AuxNs1836) = _ from this, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

end AuxNs4304
