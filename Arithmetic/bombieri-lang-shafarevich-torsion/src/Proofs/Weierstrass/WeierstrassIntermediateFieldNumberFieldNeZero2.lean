import Mathlib
import Proofs.Weierstrass.WeierstrassIntermediateFieldMatrix
import Proofs.Complex.DetComplexEqZero
import Proofs.NumberField.NumberFieldPlaceRingHomLe
import Proofs.Weierstrass.WeierstrassIntermediateFieldPolyEq
import Proofs.Matrix.MatrixComplexAnalytic5
import Proofs.Matrix.MatrixDetSubmodule5
import Proofs.General.AuxLemmas41

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs4928

open WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U

noncomputable section

theorem aux_lem_17330 (τ : ℂ) (hτ : τ ∈ AuxNs14) (l : ℂ) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1)
    (hjl : (aux_sym_8266.aux_sym_7379 l).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l).Δ = aux_sym_5590 τ) :
    ∃ (s : ℂ) (hs : s ≠ 0), aux_sym_8266.aux_sym_6392.aux_sym_1134 (complexDef_244 (AuxStruct24 τ hτ) s hs) (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l := by
  obtain ⟨h_step_43083, -, h_step_20761⟩ := aux_sym_8266.aux_sym_6392.aux_lem_24018 l h_step_17229 aux_sym_2961
  obtain ⟨hJ1, hJ2, aux_sym_9446⟩ := aux_sym_1422.J.aux_lem_28178.2.1
  have h_step_11306 : aux_sym_1422.P.aux_sym_3518 (AuxStruct24 τ hτ) = aux_sym_1422.P.aux_sym_3518 h_step_43083 := by
    rw [hJ2 h_step_43083 l h_step_20761, hjl, hJ1 (AuxStruct24 τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show aux_sym_5590 (τ / 1) = aux_sym_5590 τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := aux_sym_9446 _ _ h_step_11306
  refine ⟨s, hs, ?_⟩
  have h_step_49476 : (complexDef_244 (AuxStruct24 τ hτ) s hs).lattice = h_step_43083.lattice := by
    ext z
    rw [iff_of_complex_lem_115]
    constructor
    · intro h
      have : z ∈ (h_step_43083.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (h_step_43083.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (AuxStruct24 τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  obtain ⟨e2, aux_sym_7858⟩ := aux_eq_lem_2826 _ h_step_43083 h_step_49476
  unfold aux_sym_8266.aux_sym_6392.aux_sym_1134
  rw [e2, aux_sym_7858]
  exact h_step_20761

theorem aux_lem_11305 (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : aux_sym_8266.numberFieldFinrankDef_51 A B)
    (aux_sym_849 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ aux_sym_849) (h_step_23458 : ℂ) (b c : ℤ) (h_step_31128 : h_step_23458 ∈ AuxNs14)
    (hq : h_step_23458 ^ 2 + (b : ℂ) * h_step_23458 + (c : ℂ) = 0) (hj0 : aux_sym_5590 h_step_23458 ∈ aux_sym_849) (r : ℂ) (h_step_30275 : r ∈ aux_sym_849)
    (aux_sym_4352 : r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ∃ d1 N : ℕ, d1 ≤ 6 * Module.finrank ℚ aux_sym_849 ∧ 1 ≤ N ∧ (N : ℤ) ≤ |b ^ 2 - 4 * c| ∧
      |b ^ 2 - 4 * c| ≤ 4 * (N : ℤ) ∧
      (N ≤ aux_sym_8266.aux_sym_2312 A B d1 ^ aux_sym_8266.aux_sym_5336 ∨
        Real.log ‖aux_sym_5590 h_step_23458‖ ≤ (d1 : ℝ) * ((aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 * Real.log (6 * N))) := by
  have h_step_26968 : h_step_23458 ∈ aux_sym_849 := by
    have h_step_11167 : r ^ 2 = (b : ℂ) ^ 2 - 4 * c := by rw [aux_sym_4352]; push_cast; ring
    have e : (2 * h_step_23458 + b - r) * (2 * h_step_23458 + b + r) = 0 := by linear_combination 4 * hq - h_step_11167
    have h2 : ((2 : ℤ) : ℂ)⁻¹ ∈ aux_sym_849 := inv_mem (intCast_mem aux_sym_849 2)
    rcases mul_eq_zero.mp e with e | e
    · have e' : h_step_23458 = (r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem h_step_30275 (intCast_mem aux_sym_849 b)) h2
    · have e' : h_step_23458 = (-r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem (neg_mem h_step_30275) (intCast_mem aux_sym_849 b)) h2
  obtain ⟨l, h_step_17229, aux_sym_2961, hjl, aux_sym_5369, h_step_44043, h_step_633, aux_sym_2568, h_step_40436⟩ := aux_lem_10538 aux_sym_849 hF0 (aux_sym_5590 h_step_23458) hj0
  obtain ⟨s, hs, h_step_6521⟩ := aux_lem_17330 h_step_23458 h_step_31128 l h_step_17229 aux_sym_2961 hjl
  set L := complexDef_244 (AuxStruct24 h_step_23458 h_step_31128) s hs with hL
  set κ : ℤ := (3 - b) / 2 with h_step_27772
  have hκ : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  have aux_sym_1386 : ((1 : ℤ) : ℂ) * h_step_23458 ^ 2 + (b : ℂ) * h_step_23458 + (c : ℂ) = 0 := by
    push_cast
    linear_combination hq
  have hp1 : ∀ e : ℤ, e ∣ 1 → e ∣ b → e ∣ c → IsUnit e := fun e h _ _ => isUnit_of_dvd_one h
  obtain ⟨-, -, hlo, hhi⟩ := aux_sym_1422.J.aux_lem_16899.2.2.2.1 h_step_23458 1 b c κ h_step_31128 one_ne_zero aux_sym_1386 hp1 hκ
  rw [aux_sym_1422.J.det_eq_lem_49] at hlo hhi
  set β : ℂ := h_step_23458 + ((κ + b : ℤ) : ℂ) with hβ
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![κ + b, 1; -c, κ] with hg
  have h_step_47234 : g.det = κ * (κ + b) + 1 * c := by
    rw [hg, Matrix.det_fin_two_of]
    ring
  have h_step_46972 : (2 : ℝ) ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := le_trans (le_max_left _ _) hlo
  have h_step_25605 : 0 < g.det := by
    rw [h_step_47234]
    have : (0 : ℝ) < ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have h_step_12339 : aux_sym_1422.J.AuxNs369 g := fun d hd => isUnit_of_dvd_one (by simpa [hg] using hd 0 1)
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (h_step_23458 + ((κ + b : ℤ) : ℂ)) * (s * 1) = ((κ + b : ℤ) : ℂ) * (s * 1) + ((1 : ℤ) : ℂ) * (s * h_step_23458)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (h_step_23458 + ((κ + b : ℤ) : ℂ)) * (s * h_step_23458) = ((-c : ℤ) : ℂ) * (s * 1) + (κ : ℂ) * (s * h_step_23458)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := aux_lem_6073 L β g h_step_12339 h_step_25605 hb1 hb2
  have h_step_13667 : β ∈ aux_sym_5369 := add_mem (h_step_44043 h_step_26968) (intCast_mem aux_sym_5369 _)
  have h_step_28769 : l ∈ aux_sym_5369 := h_step_633
  have h_step_45916 : β ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hβ] at this
    simp only [Complex.add_im, Complex.intCast_im, add_zero, Complex.zero_im] at this
    exact absurd this (ne_of_gt (show 0 < h_step_23458.im from h_step_31128))
  have h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have h_step_31464 : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := aux_lem_17008 aux_lem_6662 aux_sym_5369 l β h_step_28769 h_step_13667 h_step_45916 L h_step_6521 h_step_48468 w hw
  set L' := complexDef_244 L β⁻¹ (inv_ne_zero h_step_45916) with hL'
  have h_step_7455 : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L.lattice := fun z => by rw [iff_of_complex_lem_115, inv_inv]
  have h_step_5657 : aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_26 L L' (aux_sym_8266.aux_decl_67 l) (aux_sym_8266.aux_sym_7379 l) = AddSubgroup.zmultiples (complexDef_307 L l w) := by
    obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := complex_iff_lem_30 l L h_step_6521
    apply le_antisymm
    · rw [aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_26, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hw z).1 ((h_step_7455 z).1 hz)
      have e : z = (k : ℂ) * w + (z - (k : ℂ) * w) := by ring
      show complexDef_307 L l z ∈ AddSubgroup.zmultiples (complexDef_307 L l w)
      rw [e, aux_sym_1264, complex_eq_lem_12 l L h_step_6521, (aux_sym_5181 _).2 hk, add_zero]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
    · rw [AddSubgroup.zmultiples_le]
      apply AddSubgroup.subset_closure
      exact ⟨w, (h_step_7455 w).2 h_step_31464, rfl⟩
  have h_step_39489 : L.ω₁ = (g 0 0 : ℂ) * L'.ω₁ + (g 0 1 : ℂ) * L'.ω₂ := by
    show L.ω₁ = (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₁) by
      rw [hb1]; ring, inv_mul_cancel_left₀ h_step_45916]
  have h_step_17356 : L.ω₂ = (g 1 0 : ℂ) * L'.ω₁ + (g 1 1 : ℂ) * L'.ω₂ := by
    show L.ω₂ = (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₂) by
      rw [hb2]; ring, inv_mul_cancel_left₀ h_step_45916]
  have h_step_26621 := aux_sym_8266.aux_sym_6392.aux_lem_3737 l L L' g h_step_6521 h_step_39489 h_step_17356
  rw [h_step_5657] at h_step_26621
  have hao : addOrderOf (complexDef_307 L l w) = g.det.natAbs := by
    rw [← h_step_26621]
    unfold aux_sym_8266.aux_sym_61
    rw [Nat.card_zmultiples]
  set N := g.det.natAbs with hN
  have hN1 : 1 ≤ N := Int.natAbs_pos.mpr h_step_25605.ne'
  have h_step_49092 : (N : ℤ) = g.det := Int.natAbs_of_nonneg h_step_25605.le
  set lF : aux_sym_5369 := ⟨l, h_step_633⟩ with h_step_46597
  have hst : aux_sym_8266.weierstrassAlgHomDef_3 (aux_sym_8266.aux_sym_7379 lF) N :=
    aux_sym_1422.G.aux_lem_1498 aux_sym_5369 aux_sym_2568 lF h_step_17229 aux_sym_2961 (complexDef_307 L l w) N hN1 hao (fun σ hσ => hcyc σ hσ)
  have : NumberField aux_sym_5369 := {}
  have hΔ : (aux_sym_8266.aux_sym_7379 lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap aux_sym_5369 ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, aux_sym_1422.G.AuxNs2443.aux_lem_1843, (aux_sym_1422.G.AuxNs2443.eq_of_complex_lem_521 _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 aux_sym_2961
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h_step_17229)) (pow_ne_zero _ this) e
  have : (aux_sym_8266.aux_sym_7379 lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := aux_sym_8266.aux_sym_8946.aux_lem_27553 A B hA hU aux_sym_5369 (aux_sym_8266.aux_sym_7379 lF) N hst
  have h_step_12838 : b ^ 2 - 4 * 1 * c = b ^ 2 - 4 * c := by ring
  rw [h_step_12838] at hlo hhi
  refine ⟨Module.finrank ℚ aux_sym_5369, N, h_step_40436, hN1, ?_, ?_, ?_⟩
  · rw [h_step_49092, h_step_47234]
    exact hhi
  · rw [h_step_49092, h_step_47234]
    have h1 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) / 4 ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) :=
      le_trans (le_max_right _ _) hlo
    have h2 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤ 4 * ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast h2
  · rcases htop with h | h
    · exact Or.inl h
    · right
      have h_step_14214 : (aux_sym_8266.aux_sym_7379 lF).j = (aux_sym_8266.aux_sym_7379 lF).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 lF).Δ := by
        rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', inv_mul_eq_div]
      have h_step_34372 : (((aux_sym_8266.aux_sym_7379 lF).j : aux_sym_5369) : ℂ) = aux_sym_5590 h_step_23458 := by
        rw [h_step_14214, ← hjl]
        exact (aux_sym_1422.G.AuxNs2443.eq_of_ring_hom_lem_411 (algebraMap aux_sym_5369 ℂ) lF).symm
      have hli := aux_lem_14943 aux_sym_5369 aux_sym_2568 (aux_sym_8266.aux_sym_7379 lF).j
      rw [h_step_34372] at hli
      refine le_trans hli ?_
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem aux_le_lem_3595 (X y C1 P Z C : ℝ) (hy : 0 < y) (h_step_9984 : X = 4 * y ^ 2) (hX1 : 1 ≤ X)
    (hP : 0 ≤ P) (h_step_8033 : 8 * P + C ≤ Z) (hC : C1 + 1 ≤ C) (aux_sym_9197 : 1 ≤ C)
    (aux_sym_5417 : 2 * Real.pi * y - C1 ≤ 8 * P * X ^ ((1 : ℝ) / 4)) : X ≤ Z ^ 4 := by
  set t : ℝ := X ^ ((1 : ℝ) / 4) with ht
  have aux_sym_9449 : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have aux_sym_4785 : t ^ 4 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have aux_sym_4050 : t ^ 2 = 2 * y := by
    have e : (t ^ 2 - 2 * y) * (t ^ 2 + 2 * y) = 0 := by
      linear_combination aux_sym_4785 + h_step_9984
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · nlinarith [sq_nonneg t]
  have h_step_7688 : Real.pi * t ^ 2 - C1 ≤ 8 * P * t := by
    rw [aux_sym_4050]
    linarith
  have h_step_22590 : t ≤ Z := by
    by_contra h
    push Not at h
    have aux_sym_799 : 1 ≤ t := by linarith
    have hpi := Real.pi_gt_three
    have e1 : t * Z < t * t := mul_lt_mul_of_pos_left h (by linarith)
    have e2 : (8 * P + C) * t ≤ Z * t := mul_le_mul_of_nonneg_right h_step_8033 aux_sym_9449
    have aux_sym_7858 : C ≤ C * t := le_mul_of_one_le_right (by linarith) aux_sym_799
    have aux_sym_755 : t * t ≤ Real.pi * t ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) (sq_nonneg t)]
    linarith
  rw [← aux_sym_4785]
  exact pow_le_pow_left₀ aux_sym_9449 h_step_22590 4

theorem aux_lem_23242 : intermediateFieldFinrankComplexDef_8 := by
  obtain ⟨-, -, -, -, -, aux_sym_3415, C1, aux_sym_5952⟩ := aux_sym_1422.J.aux_lem_6848
  refine ⟨1 + 2 * |aux_sym_3415| + |C1|, by positivity, ?_⟩
  intro A B hA hU aux_sym_849 hF0 h_step_23458 b c h_step_31128 hq hj0 hsq
  obtain ⟨r, h_step_30275, aux_sym_4352⟩ := hsq
  have aux_sym_6653 : 1 ≤ Module.finrank ℚ aux_sym_849 := Module.finrank_pos
  have hKc : 1024 ≤ aux_sym_8266.aux_sym_2312 A B (6 * Module.finrank ℚ aux_sym_849) := aux_sym_8266.aux_le_lem_10062 hA B (by omega)
  have h_step_46971 : (1 : ℝ) ≤ (aux_sym_8266.aux_sym_2312 A B (6 * Module.finrank ℚ aux_sym_849) : ℝ) ^ aux_sym_8266.aux_sym_5336 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ aux_sym_8266.aux_sym_2312 A B (6 * Module.finrank ℚ aux_sym_849) by omega))
  set K' : ℝ := (aux_sym_8266.aux_sym_2312 A B (6 * Module.finrank ℚ aux_sym_849) : ℝ) ^ aux_sym_8266.aux_sym_5336 with hK'
  set d0 : ℝ := (Module.finrank ℚ aux_sym_849 : ℝ) with h_step_38676
  have h_step_20583 : (1 : ℝ) ≤ d0 := by rw [h_step_38676]; exact_mod_cast aux_sym_6653
  set C := 1 + 2 * |aux_sym_3415| + |C1| with hC
  have aux_sym_9197 : 1 + |C1| ≤ C := by linarith [abs_nonneg aux_sym_3415]
  have h_step_29497 : 1 + 2 * |aux_sym_3415| ≤ C := by linarith [abs_nonneg C1]
  set Z : ℝ := 8 * (6 * d0) * K' + C with aux_sym_5944
  have hZC : C ≤ Z := by nlinarith
  have hy : 0 < h_step_23458.im := h_step_31128
  have h_step_9984 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * h_step_23458.im ^ 2 := by
    have aux_sym_8919 := congrArg Complex.re hq
    have aux_sym_6739 := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at aux_sym_8919 aux_sym_6739
    have hb : (b : ℝ) = -2 * h_step_23458.re := by
      have e : ((b : ℝ) + 2 * h_step_23458.re) * h_step_23458.im = 0 := by linear_combination aux_sym_6739
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * h_step_23458.im ^ 2 := by
      push_cast
      rw [hb] at aux_sym_8919 ⊢
      linear_combination (-4) * aux_sym_8919
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : aux_sym_3415 ≤ h_step_23458.im
  · have aux_sym_5417 := (aux_sym_5952 h_step_23458 hY).2
    obtain ⟨d1, N, aux_sym_1538, hN1, hNX, h_step_34582, h_step_49023⟩ :=
      aux_lem_11305 A B hA hU aux_sym_849 hF0 h_step_23458 b c h_step_31128 hq hj0 r h_step_30275 aux_sym_4352
    have h_step_36385 : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have h_step_15394 : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast h_step_34582
    have h_step_35174 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans h_step_35174 h_step_36385
    have h_step_48209 : (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast aux_le_lem_7737 (by linarith) B aux_sym_1538) _
    have hK0 : (0 : ℝ) ≤ (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 := pow_nonneg (Nat.cast_nonneg _) _
    rcases h_step_49023 with hc1 | aux_sym_514
    · have h1 : (N : ℝ) ≤ (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 := by exact_mod_cast hc1
      have aux_sym_1266 : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ aux_sym_1266 (by norm_num)
    · have h_step_33088 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := aux_lem_11194 X hX1
      have h_step_26653 : 0 ≤ (d1 : ℝ) * (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 := mul_nonneg (Nat.cast_nonneg _) hK0
      have h_step_12493 : (d1 : ℝ) * (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [h_step_38676]; exact_mod_cast aux_sym_1538) h_step_48209 hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 * Real.log (6 * N)) ≤
          (d1 : ℝ) * (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans h_step_33088 hq4) h_step_26653
      have h_step_22923 : 2 * Real.pi * h_step_23458.im - C1 ≤
          8 * ((d1 : ℝ) * (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans aux_sym_5417 aux_sym_514) h2
        linarith
      have h_step_8033 : 8 * ((d1 : ℝ) * (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336) + C ≤ Z := by
        rw [aux_sym_5944]
        linarith
      exact aux_le_lem_3595 X h_step_23458.im C1 _ Z C hy h_step_9984 hX1 h_step_26653 h_step_8033 (by linarith [le_abs_self C1])
        (by linarith [abs_nonneg C1]) h_step_22923
  · push Not at hY
    have h1 : X ≤ C ^ 4 := by
      rw [h_step_9984]
      have : h_step_23458.im ≤ |aux_sym_3415| := le_trans hY.le (le_abs_self _)
      have h2 : 2 * h_step_23458.im ≤ C := by linarith
      have h3 : 4 * h_step_23458.im ^ 2 ≤ C ^ 2 := by nlinarith
      have h4 : C ^ 2 ≤ C ^ 4 := by
        have h_step_50827 : 1 ≤ C := by linarith [abs_nonneg C1, abs_nonneg aux_sym_3415]
        have h5 : C ^ 2 ≤ (C ^ 2) ^ 2 := le_self_pow₀ (one_le_pow₀ h_step_50827) (by norm_num)
        have e : (C ^ 2) ^ 2 = C ^ 4 := by ring
        linarith
      linarith
    calc X ≤ C ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by linarith) hZC 4

end

end aux_sym_1422.G.AuxNs4928

namespace aux_sym_1422.G

theorem aux_lem_29953 : intermediateFieldFinrankComplexDef_8 := AuxNs4928.aux_lem_23242

theorem aux_lem_8663 : aux_sym_2249 := aux_lem_13923 aux_lem_26083 aux_lem_29953

end aux_sym_1422.G

