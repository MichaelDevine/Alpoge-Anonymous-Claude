module

public import Proofs.Matrix.MatrixDetTrace19
public import Proofs.ZMod.ZmodPrimeFinsetIff
public import Proofs.Matrix.MatrixEq7
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped UpperHalfPlane

namespace AuxNs1262

private theorem zmod_ne_of_matrix_det_lem {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l) (hdisc : A.trace ^ 2 < 4 * l) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro h
  have e : ∀ i j, ((A i j : ℤ) : ZMod p) = (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) i j :=
    fun i j => by rw [← h, Matrix.map_apply]
  have aux_sym_6981 := e 0 0
  have h_step_39727 := e 0 1
  have aux_sym_10327 := e 1 0
  have h_step_19138 := e 1 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero] at aux_sym_6981 h_step_39727 aux_sym_10327 h_step_19138
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h_step_39727
  obtain ⟨u', hu'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp aux_sym_10327
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).mp
    (by push_cast; rw [aux_sym_6981, h_step_19138, sub_self])
  rw [Matrix.det_fin_two] at hA
  rw [Matrix.trace_fin_two] at hdisc
  have h_step_2030 : 4 * (l : ℤ) - (A 0 0 + A 1 1) ^ 2 = (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by
    rw [← hA]
    linear_combination (-(A 0 0 - A 1 1) - p * w) * hw - 4 * A 1 0 * hu - 4 * p * u * hu'
  have hl' : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hl
  have hpos : 0 < (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by rw [← h_step_2030]; linarith
  have hp2 : 0 < (p : ℤ) ^ 2 := by have := hp.pos; positivity
  have hm : 1 ≤ -(w ^ 2) - 4 * u * u' := by
    have := pos_of_mul_pos_right hpos hp2.le
    omega
  nlinarith [sq_nonneg (A 0 0 + A 1 1)]

theorem matrix_det_ne_zero_of_trace_lem {p : ℕ} (hp : p.Prime) {l : ℕ}
    (aux_sym_2101 : 16 * l ^ 2 < 3 * p) {A₁ A₂ Y : Matrix (Fin 2) (Fin 2) ℤ} (hA₁ : A₁.det = l)
    (hdisc : A₁.trace ^ 2 < 4 * l) {τ₁ τ₂ : ℍ} (hτ : aux_sym_9908 A₁ τ₁ τ₁) (hY : aux_sym_9908 Y τ₁ τ₂)
    (h_step_14067 : 3 * Y.det ≤ 4 * l)
    (h_step_20285 : Y * A₁ = A₂ * Y) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (h_step_51863 : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_9908 X₀ τ₁ τ₂ ∧
      (∃ c : ZMod p, c ≠ 0 ∧ X₀.map ((↑) : ℤ → ZMod p) = c • ψ) ∧
      3 * X₀.det ≤ 16 * l ^ 2 * p := by
  classical
  have := Fact.mk hp
  have hl : (1 : ℤ) ≤ l := by
    have : (0 : ℤ) < 4 * l := lt_of_le_of_lt (sq_nonneg _) hdisc
    omega
  have h_step_55512 : (16 * (l : ℤ) ^ 2) < 3 * p := by exact_mod_cast aux_sym_2101
  have h_step_48149 : 0 < Y.det := hY.1
  have h_step_10406 : Y.det < p := by nlinarith
  have hmul : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ,
      (M * N).map ((↑) : ℤ → ZMod p) = M.map (↑) * N.map (↑) := fun M N => by
    simpa using Matrix.map_mul (L := M) (M := N) (f := Int.castRingHom (ZMod p))
  have aux_sym_6395 : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      (M.map ((↑) : ℤ → ZMod p)).det = ((M.det : ℤ) : ZMod p) := fun M => by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp
  have h_step_2231 : 4 * l < p ^ 2 := by
    have h1 : 1 ≤ l := by exact_mod_cast hl
    have aux_sym_10106 : 6 ≤ p := by nlinarith
    nlinarith
  have hs : ∀ s : ZMod p, A₁.map ((↑) : ℤ → ZMod p) ≠ s • 1 :=
    zmod_ne_of_matrix_det_lem hp h_step_2231 hA₁ hdisc
  set aux_sym_5393 := Y.map ((↑) : ℤ → ZMod p) with h_step_5484
  set auxDef_5172 := A₁.map ((↑) : ℤ → ZMod p) with h_step_40275
  set sumDef_31 := A₂.map ((↑) : ℤ → ZMod p) with h_step_26906
  have h_step_29277 : IsUnit aux_sym_5393.det := by
    rw [isUnit_iff_ne_zero, h_step_5484, aux_sym_6395]
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    have := Int.le_of_dvd h_step_48149 hd
    omega
  have h_step_19357 : aux_sym_5393 * auxDef_5172 = sumDef_31 * aux_sym_5393 := by rw [h_step_5484, h_step_40275, h_step_26906, ← hmul, ← hmul, h_step_20285]
  obtain ⟨N, hN⟩ : ∃ N, N = aux_sym_5393⁻¹ * ψ := ⟨_, rfl⟩
  have h_step_11863 : aux_sym_5393 * N = ψ := by
    rw [hN, ← mul_assoc, Matrix.mul_nonsing_inv _ h_step_29277, one_mul]
  have hcomm : Commute N auxDef_5172 := by
    have e : aux_sym_5393 * (N * auxDef_5172) = aux_sym_5393 * (auxDef_5172 * N) := by
      calc aux_sym_5393 * (N * auxDef_5172) = (aux_sym_5393 * N) * auxDef_5172 := (mul_assoc _ _ _).symm
        _ = sumDef_31 * (aux_sym_5393 * N) := by rw [h_step_11863, h_step_51863]
        _ = (sumDef_31 * aux_sym_5393) * N := (mul_assoc _ _ _).symm
        _ = (aux_sym_5393 * auxDef_5172) * N := by rw [h_step_19357]
        _ = aux_sym_5393 * (auxDef_5172 * N) := mul_assoc _ _ _
    have e' := congrArg (aux_sym_5393⁻¹ * ·) e
    simp only [← mul_assoc, Matrix.nonsing_inv_mul _ h_step_29277, one_mul] at e'
    exact e'
  obtain ⟨a₀, b₀, hab⟩ := Matrix.eq_of_matrix_lem_765 hs hcomm
  have aux_sym_8036 : ¬(a₀ = 0 ∧ b₀ = 0) := by
    rintro ⟨h0, h1⟩
    apply hψ
    rw [← h_step_11863, hab, h0, h1]
    simp
  set v : Fin 2 → ℤ := ![(a₀.val : ℤ), (b₀.val : ℤ)] with h_step_50439
  have hcast : ∀ c : ZMod p, (((c.val : ℤ)) : ZMod p) = c := fun c => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have aux_sym_6589 : ¬((p : ℤ) ∣ v 0 ∧ (p : ℤ) ∣ v 1) := by
    rintro ⟨h0, h1⟩
    apply aux_sym_8036
    have e0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h0
    have e1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
    simp only [h_step_50439, Matrix.cons_val_zero, Matrix.cons_val_one, hcast] at e0 e1
    exact ⟨e0, e1⟩
  set s := Nat.sqrt p with h_step_18713
  have aux_sym_2720 : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have aux_sym_4074 : s * s ≤ p := Nat.sqrt_le p
  have hslt : s < p := Nat.sqrt_lt_self hp.one_lt
  have h_step_40890 := Int.ne_zero_of_prime_lem_6 hp v (fun _ => s)
  obtain ⟨x, hx⟩ : (Finset.filter (fun x : Fin 2 → ℤ => x ≠ 0 ∧ (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0)
      (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(s : ℤ)) s)).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    simp only [h0, zero_add, mul_one] at h_step_40890
    omega
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
  obtain ⟨aux_sym_903, hx0, hxv⟩ := hx
  obtain ⟨k, hk⟩ := (Int.iff_of_prime_lem_22 hp aux_sym_6589 x).mpr hxv
  have h_step_49685 : ∀ i, (x i : ZMod p) = (k : ZMod p) * ((v i : ℤ) : ZMod p) := fun i => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hk i)
    push_cast at this
    exact sub_eq_zero.mp this
  have aux_sym_6142 : (x 0 : ZMod p) = (k : ZMod p) * a₀ := by
    rw [h_step_49685 0]; simp [h_step_50439]
  have aux_sym_6640 : (x 1 : ZMod p) = (k : ZMod p) * b₀ := by
    rw [h_step_49685 1]; simp [h_step_50439]
  have habs : ∀ i, |x i| ≤ s := fun i => abs_le.mpr (Finset.mem_Icc.mp (aux_sym_903 i))
  have h_step_50454 : (k : ZMod p) ≠ 0 := by
    intro h0
    apply hx0
    ext i
    have hi : (x i : ZMod p) = 0 := by rw [h_step_49685 i, h0, zero_mul]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
    exact Int.eq_zero_of_abs_lt_dvd hd (lt_of_le_of_lt (habs i) (by exact_mod_cast hslt))
  set a := x 0 with h_step_6211
  set b := x 1 with h_step_42297
  have hsq : ∀ i, x i ^ 2 ≤ p := fun i => by
    have h1 := abs_le.mp (habs i)
    have h2 : ((s * s : ℕ) : ℤ) ≤ p := by exact_mod_cast aux_sym_4074
    push_cast at h2
    nlinarith [h1.1, h1.2]
  have aux_sym_2090 : a ^ 2 ≤ p := hsq 0
  have hb2 : b ^ 2 ≤ p := hsq 1
  have h_step_6154 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  set M : Matrix (Fin 2) (Fin 2) ℤ := a • 1 + b • A₁ with hM
  set t := A₁.trace with ht
  have h_step_14710 : ∀ i j, M i j = (if i = j then a else 0) + b * A₁ i j := fun i j => by
    rw [hM, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      smul_eq_mul]
    split_ifs <;> ring
  have h_step_28959 : M 0 0 = a + b * A₁ 0 0 := by rw [h_step_14710]; simp
  have h_step_17304 : M 0 1 = b * A₁ 0 1 := by rw [h_step_14710]; simp
  have h_step_41833 : M 1 0 = b * A₁ 1 0 := by rw [h_step_14710]; simp
  have h_step_53895 : M 1 1 = a + b * A₁ 1 1 := by rw [h_step_14710]; simp
  have h_step_32960 : M.det = a ^ 2 + a * b * t + b ^ 2 * l := by
    rw [← hA₁, ht, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, h_step_28959, h_step_17304,
      h_step_41833, h_step_53895]
    ring
  have aux_sym_8526 : 4 * (a ^ 2 + a * b * t + b ^ 2 * l) =
      (2 * a + b * t) ^ 2 + b ^ 2 * (4 * l - t ^ 2) := by
    ring
  have h_step_18664 : 0 < M.det := by
    rw [h_step_32960]
    by_cases aux_sym_989 : b = 0
    · have ha0 : a ≠ 0 := h_step_6154.resolve_right (not_not.mpr aux_sym_989)
      rw [aux_sym_989]
      have : 0 < a ^ 2 := by positivity
      linarith
    · have h1 : 0 < b ^ 2 * (4 * l - t ^ 2) := mul_pos (by positivity) (sub_pos.mpr hdisc)
      have h2 : 0 ≤ (2 * a + b * t) ^ 2 := sq_nonneg _
      linarith
  have h_step_12739 : M.det ≤ 4 * l * p := by
    rw [h_step_32960]
    have h0 : 4 * (a * b * t) ≤ 4 * a ^ 2 + b ^ 2 * t ^ 2 := by
      have e : (2 * a - b * t) ^ 2 = 4 * a ^ 2 - 4 * (a * b * t) + b ^ 2 * t ^ 2 := by ring
      linarith [sq_nonneg (2 * a - b * t)]
    have h1 : b ^ 2 * t ^ 2 ≤ b ^ 2 * (4 * l) := mul_le_mul_of_nonneg_left hdisc.le (sq_nonneg b)
    have h2 : b ^ 2 * (l : ℤ) ≤ p * l := mul_le_mul_of_nonneg_right hb2 (by positivity)
    have h3 : (p : ℤ) ≤ p * l := le_mul_of_one_le_right (by positivity) hl
    linarith
  refine ⟨Y * M, ⟨?_, ?_⟩, ⟨(k : ZMod p), h_step_50454, ?_⟩, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_pos h_step_48149 h_step_18664
  · obtain ⟨-, h_step_33477⟩ := hY
    obtain ⟨-, hτ2⟩ := hτ
    have hX : ∀ i j, (Y * M) i j = Y i 0 * M 0 j + Y i 1 * M 1 j := fun i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hX, hX, hX, hX, h_step_28959, h_step_17304, h_step_41833, h_step_53895]
    push_cast
    linear_combination ((b : ℂ) * A₁ 1 0 * τ₁ + (a + b * A₁ 1 1)) * h_step_33477 +
      (b : ℂ) * (Y 0 0 - Y 1 0 * τ₂) * hτ2
  · have hMb : M.map ((↑) : ℤ → ZMod p) = (k : ZMod p) • N := by
      rw [hab]
      ext i j
      rw [Matrix.map_apply, h_step_14710, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.one_apply, h_step_40275, Matrix.map_apply]
      push_cast
      rw [aux_sym_6142, aux_sym_6640]
      split_ifs <;> simp only [smul_eq_mul] <;> ring
    rw [hmul, hMb, Matrix.mul_smul, h_step_11863]
  · rw [Matrix.det_mul]
    calc 3 * (Y.det * M.det) = 3 * Y.det * M.det := by ring
      _ ≤ 4 * l * M.det := mul_le_mul_of_nonneg_right h_step_14067 h_step_18664.le
      _ ≤ 4 * l * (4 * l * p) := mul_le_mul_of_nonneg_left h_step_12739 (by positivity)
      _ = 16 * l ^ 2 * p := by ring

end AuxNs1262
