import Mathlib
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField4
import Proofs.Weierstrass.WeierstrassPolyMatrix
import Proofs.Weierstrass.WeierstrassIntermediateFieldPolyEq
import Proofs.General.AuxLemmas183
import Proofs.Complex.LinIndepPrimeComplexMem
import Proofs.Weierstrass.WeierstrassIntermediateFieldPolyEq2
import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs2443

noncomputable section

theorem aux_le_lem_5272 {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    (aux_sym_8266.aux_sym_2312 A B m : ℝ) ≤ (aux_sym_8266.aux_sym_2312 A B n : ℝ) := by
  unfold aux_sym_8266.aux_sym_2312
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h1 : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem aux_lem_16937 : aux_sym_1422.G.aux_sym_8878 := by
  intro A B hA hU F hF x y N hx hy h_step_36138 hR
  obtain ⟨τ, τ', hτ', rfl, rfl⟩ := hR
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_step_16341 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, h_step_17229, aux_sym_2961, hlj, F', h_step_29833, h_step_26743, h_step_13967, h_step_25708⟩ := aux_sym_1422.G.aux_lem_10538 F hF (aux_sym_8934 τ) hx
  obtain ⟨L, -, hc⟩ := aux_sym_8266.aux_sym_6392.aux_lem_24018 l h_step_17229 aux_sym_2961
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : aux_sym_1422.P.aux_sym_3518 (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ hτ) = aux_sym_8934 τ := by
    rw [aux_sym_1422.G.AuxNs818.eq_of_complex_lem_715, div_one, aux_sym_1422.complex_eq_lem_22]
  have h_step_316 : aux_sym_1422.P.aux_sym_3518 L = aux_sym_8934 τ := (aux_sym_1422.J.aux_lem_24236.2.1 L l hc).trans hlj
  obtain ⟨s, hs, h_step_3799⟩ := aux_sym_1422.J.aux_lem_24236.2.2 _ L (hj0.trans h_step_316.symm)
  have aux_sym_6271 : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ hτ).lattice : Set ℂ) := by
      rw [h_step_3799]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s h_step_16341
  have h_step_12667 : (N : ℂ) * (s / N) ∈ L.lattice := (aux_sym_6271 _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have aux_sym_2099 : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk h_step_20801
    obtain ⟨m, n, e⟩ := (aux_sym_6271 _).1 h_step_20801
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have aux_sym_7858 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := aux_sym_1422.J.AuxNs2599.eq_zero_of_complex_lem_110 τ aux_sym_7858
    have hk' : (k : ℤ) = N * m := by linarith
    have h_step_55697 : (0 : ℤ) < N := by exact_mod_cast hN
    have h_step_49685 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := aux_sym_8266.aux_sym_6392.AuxNs4934.complex_iff_lem_79 L (s / N) N hN h_step_12667
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have h_step_52295 : (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (aux_sym_6271 _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (aux_sym_6271 _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have h_step_16498 : aux_sym_1422.P.aux_sym_3518 L' = aux_sym_8934 τ' := by
    rw [← aux_sym_1422.G.AuxNs818.aux_eq_lem_8270 _ _ h_step_52295, aux_sym_1422.G.AuxNs818.eq_of_complex_lem_715, hq, aux_sym_1422.complex_eq_lem_22]
  have h_step_25835 : ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra aux_sym_8036
    have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
      rintro ⟨n, rfl⟩; exact aux_sym_8036 ⟨n, rfl⟩
    exact h_step_36138 (h_step_316 ▸ (aux_sym_1422.J.aux_lem_12044 _).2 ⟨L, rfl, β, hβ', hβ⟩)
  have hstab := aux_sym_1422.G.AuxNs2443.aux_lem_26195 aux_sym_1422.G.aux_lem_6662 F' l h_step_26743 L hc h_step_25835 (s / N) N hN h_step_12667 L' hL'
    (by rw [h_step_16498]; exact h_step_29833 hy)
  have hao : addOrderOf (complexDef_307 L l (s / N)) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(aux_sym_1422.G.AuxNs818.aux_lem_13086 l L hc _ N).1 h_step_12667,
      fun m hm hm0 h => ?_⟩
    exact absurd (aux_sym_2099 m hm0 ((aux_sym_1422.G.AuxNs818.aux_lem_13086 l L hc _ m).2 h)) (not_le.2 hm)
  set lF : F' := ⟨l, h_step_26743⟩
  have hst : aux_sym_8266.weierstrassAlgHomDef_3 (aux_sym_8266.aux_sym_7379 lF) N :=
    aux_sym_1422.G.aux_lem_1498 F' h_step_13967 lF h_step_17229 aux_sym_2961 (complexDef_307 L l (s / N)) N hN hao (fun σ hσ => hstab σ hσ)
  have h_step_30343 : (aux_sym_8266.aux_sym_7379 (lF : ℂ)).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 (lF : ℂ)).Δ = aux_sym_8934 τ := hlj
  have hno : weierstrassRingHomComplexDef_6 (aux_sym_8266.aux_sym_7379 lF) := aux_sym_1422.G.aux_lem_33092 F' h_step_13967 lF (by rw [h_step_30343]; exact h_step_36138)
  have : NumberField F' := {}
  have hΔ : (aux_sym_8266.aux_sym_7379 lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap F' ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, aux_sym_1422.G.AuxNs2443.aux_lem_1843, (eq_of_complex_lem_521 _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 aux_sym_2961
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h_step_17229)) (pow_ne_zero _ this) e
  have : (aux_sym_8266.aux_sym_7379 lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := aux_sym_1422.G.aux_lem_26160 A B hA hU F' (aux_sym_8266.aux_sym_7379 lF) N hno hst
  refine htop.trans ?_
  unfold aux_sym_8729
  have hk := aux_le_lem_5272 (by linarith : (0 : ℝ) ≤ A) B h_step_25708
  have h0 : (0 : ℝ) ≤ (aux_sym_8266.aux_sym_2312 A B (Module.finrank ℚ F') : ℝ) := Nat.cast_nonneg _
  have h_step_18116 : (0 : ℝ) ≤ aux_sym_8266.auxDef_8749 := by unfold aux_sym_8266.auxDef_8749; norm_num
  have h1 := pow_le_pow_left₀ h0 hk (aux_sym_8266.aux_sym_5336 + 2)
  have h2 : 2 * aux_sym_8266.auxDef_8749 * (aux_sym_8266.aux_sym_2312 A B (Module.finrank ℚ F') : ℝ) ^ (aux_sym_8266.aux_sym_5336 + 2) ≤
      2 * aux_sym_8266.auxDef_8749 * (aux_sym_8266.aux_sym_2312 A B (6 * Module.finrank ℚ F) : ℝ) ^ (aux_sym_8266.aux_sym_5336 + 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 := Real.rpow_le_rpow (mul_nonneg (by linarith) (pow_nonneg h0 _)) h2
    (by linarith : (0 : ℝ) ≤ 2 * aux_sym_8266.auxDef_8749)
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (sq_nonneg _))

end

end aux_sym_1422.G.AuxNs2443

namespace aux_sym_1422.G

theorem aux_lem_28452 : aux_sym_8878 := AuxNs2443.aux_lem_16937

end aux_sym_1422.G
