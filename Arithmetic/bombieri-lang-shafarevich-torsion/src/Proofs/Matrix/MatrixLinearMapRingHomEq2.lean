import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.Matrix.MatrixLinearMap
import Proofs.Matrix.MatrixLinearMapRingHomIff2
import Proofs.Matrix.MatrixLinearMapComplex2
import Proofs.NumberField.NumberFieldMvpolyMatrixEqZero

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K.aux_sym_2504

variable {g r : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

theorem eq_of_complex_lem_992 (t : ℂ) (k : ℤ) : ex t ^ k = ex (k * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem eq_of_complex_lem_312 {σ : RingAut ℂ} {n : ℕ} (z : n ≠ 0) {k k' : ℤ} (h : σ (ex (k / n)) = ex (k' / n))
    {t : ℚ} {s : ℤ} (e : n * t = s) : σ (ex (k * t : ℚ)) = ex (k' * t : ℚ) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have e' : (t : ℂ) = s / n := by
    rw [eq_div_iff n0, mul_comm]
    exact_mod_cast e
  have := congrArg (· ^ s) h
  simp only [← map_zpow₀, eq_of_complex_lem_992] at this
  push_cast
  rw [e', mul_div_left_comm, this, mul_div_left_comm]

theorem eq_of_complex_lem_323 (σ : RingAut ℂ) {n : ℕ} (z : n ≠ 0) : ∃ k : ℤ, σ (ex ((1 : ℤ) / n)) = ex (k / n) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have := NeZero.mk (mul_ne_zero two_ne_zero z)
  have p : IsPrimitiveRoot (ex ((1 : ℤ) / n)) (2 * n) := by
    convert Complex.isPrimitiveRoot_exp _ (mul_ne_zero two_ne_zero z) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  obtain ⟨i, -, e⟩ := p.eq_pow_of_pow_eq_one (ξ := σ (ex ((1 : ℤ) / n))) (by
    rw [← map_pow, p.pow_eq_one, map_one])
  refine ⟨i, ?_⟩
  rw [← e, ← zpow_natCast, eq_of_complex_lem_992]
  congr 1
  push_cast
  ring

theorem aux_eq_lem_8534 {n : ℕ} (z : n ≠ 0) {k : ℤ} (h : ex (k / n) = ex (1 / n)) :
    ∃ t : ℤ, k = 1 + (2 * n : ℕ) * t := by
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  have n1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  obtain ⟨t, e⟩ := eq_of_complex_lem_481 (r := (k - 1) / (2 * n)) (mul_right_cancel₀ (aux_sym_6445.aux_ne_zero_lem_866 (1 / n)) (by
    rw [← aux_sym_6445.aux_lem_32162, one_mul, ← h]
    congr 1
    push_cast
    field_simp
    ring))
  refine ⟨t, Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← e]
  field_simp
  ring

theorem eq_of_complex_lem_943 (z : r ≠ 0) (s : aux_sym_4990 Ω) (s' : aux_sym_4990 Ω') {σ : RingAut ℂ} {k : ℤ} {c c' : ℂ}
    (h : σ (ex (k / (r ^ 2 : ℕ))) = ex ((1 : ℤ) / (r ^ 2 : ℕ)))
    (e : ∀ b : aux_sym_6119 (Fin g) r, aux_sym_4578 Ω' (aux_sym_152 (aux_sym_9366 b)) = c' * σ (aux_sym_4578 Ω (aux_sym_152 (aux_sym_6987 k (aux_sym_9366 b))) / c))
    {a : aux_sym_9092 (Fin g)} (ha : r • a ∈ AuxStruct291 _) : aux_sym_4578 Ω' (aux_sym_152 a) = c' * σ (aux_sym_4578 Ω (aux_sym_152 (aux_sym_6987 k a)) / c) := by
  obtain ⟨b, hb⟩ := aux_mem_lem_1468 z ha
  obtain ⟨l, rfl⟩ : ∃ l, a = aux_sym_9366 b + l := ⟨a - aux_sym_9366 b, by abel⟩
  rw [add_sub_cancel_left] at hb
  have p := (aux_lem_20576 s one_ne_zero).aux_sym_5201 (aux_sym_6987 k (aux_sym_9366 b)) _ (aux_mem_lem_2445 k hb)
  have p' := (aux_lem_20576 s' one_ne_zero).aux_sym_5201 (aux_sym_9366 b) _ hb
  beta_reduce at p p'
  obtain ⟨x, hx⟩ := aux_eq_lem_6628 (n := r) (aux_mem_lem_1905 z b) (nsmul_mem hb r)
  obtain ⟨-, y, -, hy⟩ := AuxNs4764.aux_eq_lem_15078 hb hb
  have := eq_of_complex_lem_312 (pow_ne_zero 2 z) h (t := l.1 ⬝ᵥ l.2 + aux_sym_4960 (aux_sym_9366 b) l) (s := r ^ 2 * y + x) (by
    push_cast
    rw [← hx, hy]
    ring)
  rw [map_add, p, p', e, mul_div_assoc, map_mul, aux_eq_lem_1513, show (aux_sym_6987 k l).1 ⬝ᵥ (aux_sym_6987 k l).2 =
    k * l.1 ⬝ᵥ l.2 by simp [aux_sym_6987], ← mul_add, this, Int.cast_one, one_mul, mul_left_comm]

theorem matrix_complex_ne_zero_of_ring_hom_lem (H : ∃ D : ℕ → ℕ, ∀ (g r : ℕ) (e : ℂ →+* ℂ) (ζ : ℂ),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : aux_sym_6119 (Fin g) r → ℂ, aux_sym_3755 (y · ≠ 0) →
      AuxNs2290 ζ (D (g + r)) ⊤ y → AuxNs796 e y) :
    ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), aux_sym_4990 Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : aux_sym_6119 (Fin g) (R g), σ (aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b)) / c) = aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, aux_sym_2950.aux_decl_536 (fun t : ℚ => ex t) (fun a => aux_sym_4578 Ω (aux_sym_152 a) / c) σ N U ∧
        ∀ l ∈ aux_sym_1701.AuxStruct291 (Fin g), ∃ l' ∈ aux_sym_1701.AuxStruct291 (Fin g), U l = l + 32 • l' := by
  obtain ⟨D, H⟩ := H
  obtain ⟨Φ, ⟨c₁, -, c₃⟩, tor⟩ := aux_sym_4191.H.aux_lem_21714
  refine ⟨fun g => 32 * Φ g, Primrec.nat_mul.to_comp.comp (Computable.const 32) c₁, fun g => ?_⟩
  have aux_sym_7579 : 32 * Φ g ≠ 0 := by have := c₃ g; omega
  refine ⟨aux_sym_7579, ⟨4 * Φ g, by ring⟩, fun Ω c σ s c0 h₁ h₂ N aux_sym_3759 => ?_⟩
  replace tor := fun Ω' s' => tor g _ (Fin g) Ω' Ω (by simp) aux_sym_7579 (dvd_mul_left _ _) s' s
  beta_reduce at h₁ h₂
  generalize Φ g = f at *
  obtain ⟨R, hR⟩ : ∃ R, R = 32 * f := ⟨_, rfl⟩
  rw [← hR] at aux_sym_7579 h₁ h₂ tor
  have aux_sym_6612 : R * N ≠ 0 := mul_ne_zero aux_sym_7579 aux_sym_3759
  have up : ∀ {m n : ℕ} {a : aux_sym_9092 (Fin g)}, m ∣ n → m • a ∈ AuxStruct291 _ → n • a ∈ AuxStruct291 _ := fun ⟨x, hx⟩ ha => by
    rw [hx, mul_comm, mul_smul]
    exact nsmul_mem ha _
  obtain ⟨k, hk⟩ := eq_of_complex_lem_323 σ (pow_ne_zero 2 aux_sym_6612)
  obtain ⟨k', hk'⟩ := eq_of_complex_lem_323 σ.symm (pow_ne_zero 2 aux_sym_6612)
  rw [RingEquiv.symm_apply_eq, eq_comm] at hk'
  have q0 : (R : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_7579
  have aux_sym_1323 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759
  obtain ⟨t, ht⟩ := aux_eq_lem_8534 (pow_ne_zero 2 aux_sym_7579) (k := k) (by
    have := eq_of_complex_lem_312 (pow_ne_zero 2 aux_sym_6612) hk (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, h₁, mul_one_div] at this
    exact this.symm)
  obtain ⟨t', ht'⟩ := aux_eq_lem_8534 (pow_ne_zero 2 aux_sym_7579) (k := k') (by
    have := eq_of_complex_lem_312 (pow_ne_zero 2 aux_sym_6612) hk' (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, mul_one_div] at this
    exact σ.injective (this.trans h₁.symm))
  obtain ⟨t'', ht''⟩ := aux_eq_lem_8534 (pow_ne_zero 2 aux_sym_6612) (k := k' * k) (by
    have := eq_of_complex_lem_312 (pow_ne_zero 2 aux_sym_6612) hk (t := k' / (R * N) ^ 2) (s := k') (by push_cast; field_simp)
    push_cast at this hk' ⊢
    rw [one_mul, hk'] at this
    rw [this]
    congr 1
    ring)
  obtain ⟨c', Ω', h_step_5013, s', e⟩ := H g (R * N) σ (ex (k' / (R * N : ℕ) ^ 2)) (by simpa using hk')
    ⟨4 * f * N, by rw [hR]; ring⟩ aux_sym_6612 _ (fun b => (aux_ne_zero_lem_811 ⟨16 * f * N, by rw [hR]; ring⟩ aux_sym_6612 s (k := k')
      (t := R ^ 2 * t') (by rw [ht']; push_cast; ring) b).imp fun b' m => ⟨m.1, div_ne_zero m.2 c0⟩)
    (of_matrix_complex_lem_69 aux_sym_6612 s k' c _)
  replace e := fun a => eq_of_complex_lem_943 aux_sym_6612 s s' hk' e (a := a)
  have d1 : ∀ a : aux_sym_9092 (Fin g), aux_sym_6987 1 a = a := fun a => by simp [aux_sym_6987]
  have e₁ : ∀ a, R • a ∈ AuxStruct291 _ → aux_sym_4578 Ω' (aux_sym_152 a) = c' / c * aux_sym_4578 Ω (aux_sym_152 a) := fun a ha => by
    have := eq_of_complex_lem_943 aux_sym_7579 s s (σ := σ) (k := 1) (c := c) (c' := c) (by simpa using h₁)
      (fun b => by rw [d1, h₂, mul_div_cancel₀ _ c0]) ha
    rw [d1] at this
    rw [e a (up (dvd_mul_right _ _) ha), aux_sym_2950.T.eq_of_linear_map_lem_60 s aux_sym_7579 (fun _ => aux_mem_lem_784 ht') ha]
    nth_rw 2 [this]
    field_simp
  obtain ⟨T, u, aux_sym_4713, one⟩ := tor Ω' s' fun b => ⟨c' / c, funext fun b' => by
    have : ((2 : ℕ) : ℝ) • aux_sym_283 b + aux_sym_283 b' = aux_sym_152 (2 • aux_sym_9366 b + aux_sym_9366 b') := by
      ext i <;> simp [aux_sym_152, aux_sym_283, aux_sym_9366]
    simp only [AuxNs2092.K.aux_sym_317, aux_sym_79, this, Pi.smul_apply, smul_eq_mul]
    rw [e₁, mul_left_comm]
    rw [smul_add, smul_comm]
    exact add_mem (nsmul_mem (aux_mem_lem_1905 aux_sym_7579 b) 2) (up ⟨16 * f, by rw [hR]; ring⟩ (aux_mem_lem_1905 two_ne_zero b'))⟩
  obtain ⟨d, d0, hd, -⟩ := s'.aux_sym_4634 s T u aux_sym_4713.aux_sym_5201 aux_sym_4713.sym fun l => (one l).elim fun l' x =>
    ⟨(16 * f : ℤ) • l', by rw [x, aux_sym_6445.aux_eq_lem_10001, smul_smul, hR]; congr 2; push_cast; ring⟩
  obtain ⟨U, v₁, v₂⟩ := aux_sym_2950.T.linear_map_eq_lem_45 (U := T) fun x hx => by
    obtain ⟨l, rfl⟩ := aux_sym_2950.T.aux_iff_lem_303.1 hx
    exact aux_sym_2950.T.aux_iff_lem_303.2 (by simpa using aux_sym_4713.int l)
  have v₃ : ∀ l ∈ AuxStruct291 _, ∃ l' ∈ AuxStruct291 _, U l = l + 32 • l' := fun l hl => by
    obtain ⟨x, hx⟩ := AuxNs4764.aux_iff_lem_1106.1 hl
    obtain ⟨y, hy⟩ := one x
    refine ⟨_, AuxNs4764.aux_iff_lem_550.2 ⟨(f : ℤ) • y, rfl⟩, AuxNs4764.aux_injective_lem_41 ?_⟩
    rw [v₁, hx, hy, ← hx, hR]
    ext i <;> simp [aux_sym_152, aux_sym_5846] <;> ring
  obtain ⟨a₀, a₁, a₂⟩ := aux_ne_zero_lem_732 s 0
  rw [zero_add] at a₂
  have aux_sym_7769 : d * c' = c := by
    have := aux_sym_2950.T.eq_of_linear_map_lem_60 s two_ne_zero (U := U) (fun a ha => by
      obtain ⟨l, l₁, l₂⟩ := v₃ _ ha
      rw [map_nsmul] at l₂
      convert nsmul_mem l₁ 4 using 1
      linear_combination (norm := module) (8 : ℚ)⁻¹ • l₂) a₁
    rw [v₁, hd, e₁ _ (up ⟨16 * f, by rw [hR]; ring⟩ a₁), ← mul_assoc, mul_eq_right₀ a₂] at this
    field_simp at this
    exact this
  have h_step_4574 : ∀ a b : aux_sym_9092 (Fin g), sym (aux_sym_152 a) (aux_sym_152 b) = (aux_sym_4960 a b : ℚ) := fun a b => by
    simp [sym, aux_sym_4960, aux_sym_152, dotProduct]
  refine ⟨U ∘ₗ aux_sym_6987 k, ⟨fun l hl => v₂ _ (aux_mem_lem_2445 k hl), fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun l hl => ?_⟩
  · have ha' := up (dvd_mul_left N R) ha
    have := e (aux_sym_6987 k a) (by rw [← map_nsmul]; exact aux_mem_lem_2445 k ha')
    rw [show aux_sym_6987 k' (aux_sym_6987 k a) = aux_sym_6987 (k' * k) a by simp [aux_sym_6987, smul_smul, mul_comm],
      aux_sym_2950.T.eq_of_linear_map_lem_60 s aux_sym_6612 (fun _ => aux_mem_lem_784 ht'') ha'] at this
    beta_reduce
    rw [LinearMap.comp_apply, v₁, hd, this, ← mul_assoc, aux_sym_7769, mul_div_cancel_left₀ _ c0]
  · obtain ⟨x, hx⟩ := aux_eq_lem_6628 ha hb
    have := eq_of_complex_lem_312 (pow_ne_zero 2 aux_sym_6612) hk (t := aux_sym_4960 a b) (s := R ^ 2 * x) (by
      push_cast
      rw [← hx]
      ring)
    rw [Int.cast_one, one_mul, ← aux_eq_lem_1513] at this
    refine this.trans (congrArg (fun t : ℚ => ex t) (Rat.cast_injective (α := ℝ) ?_))
    rw [← h_step_4574, ← h_step_4574, LinearMap.comp_apply, LinearMap.comp_apply, v₁, v₁, aux_sym_4713.sym]
  · obtain ⟨x, x₁, x₂⟩ := v₃ _ (aux_mem_lem_2445 k hl)
    have := aux_mem_lem_784 (k := k) (n := 32) (t := 2 * R * f * t) (a := (32 : ℚ)⁻¹ • l)
      (by rw [ht, hR]; push_cast; ring) (by convert hl using 1; module)
    refine ⟨_, add_mem x₁ this, ?_⟩
    rw [LinearMap.comp_apply, x₂, map_smul]
    module

end aux_sym_4240.K.aux_sym_2504

end
