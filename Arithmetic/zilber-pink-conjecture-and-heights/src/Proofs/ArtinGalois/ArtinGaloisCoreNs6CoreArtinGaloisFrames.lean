import Mathlib
import Proofs.MatrixLinear.ArtinGaloisCoreNs6SurjIff12
import Proofs.ArtinGalois.ArtinGaloisCoreNs6FinrankLogNorm
import Proofs.AbelianHeights.AbelianHeightsNs60CoeffEq124
import Proofs.ArtinGalois.AbelianHeightsNs60ArtinGaloisEq
import Proofs.ArtinGalois.AbelianHeightsNs202ArtinGaloisEq
import Proofs.MatrixLinear.AbelianHeightsNs220RiemannZetaNe
import Proofs.PolynomialRings.PolynomialRingsNs1476LogSqrtSum
import Proofs.ArtinGalois.GArtinGaloisEq
import Proofs.MatrixLinear.GMatrixLinearNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.ArtinGaloisCoreNs6

open WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U

noncomputable section

def ArtinGaloisFramesNs (τ : ℂ) (hτ : τ ∈ MatrixLinearNs4) : PeriodPair :=
  AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ (by simpa using (show 0 < τ.im from hτ))

theorem artin_galois_eq_lem_9518 (τ : ℂ) (hτ : τ ∈ MatrixLinearNs4) (z : ℂ) :
    z ∈ (ArtinGaloisFramesNs τ hτ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + (n : ℂ) * τ = z := by
  rw [PeriodPair.mem_lattice]
  show (∃ m n : ℤ, (m : ℂ) * 1 + (n : ℂ) * τ = z) ↔ _
  simp only [mul_one]

theorem artin_galois_eq_zero_lem_918 (τ : ℂ) (hτ : τ ∈ MatrixLinearNs4) (x y : ℤ) (h : (x : ℂ) + (y : ℂ) * τ = 0) :
    x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      zero_mul, zero_add, Complex.zero_im, add_zero] at core_arithmetic_eq_of_has_deriv_lem
    have hτ' : 0 < τ.im := hτ
    rcases mul_eq_zero.mp core_arithmetic_eq_of_has_deriv_lem with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ'.ne'
  subst hy
  refine ⟨?_, rfl⟩
  simpa using h

theorem artin_galois_mem_lem_1172 (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) : (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem artin_galois_mem_lem_1346 (l : ℂ) (L : PeriodPair) (h : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l) (a b : ℂ)
    (e : artinGaloisDef_824 L l a = artinGaloisDef_824 L l b) : a - b ∈ L.lattice := by
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := surj_iff_lem_12 l L h
  rw [← det_exists_lem_30]
  have := matrix_linear_le_lem_250 (a - b) b
  rw [sub_add_cancel, e] at this
  exact add_right_cancel (this.symm.trans (zero_add _).symm)

theorem artin_galois_eq_lem_886 {l m : ℂ} (h : m = l) (P : (AbelianHeightsNs446.CoreArithmeticNs2748 m).toAffine.Point) (k : ℤ) :
    cast (congrArg (fun m : ℂ => (AbelianHeightsNs446.CoreArithmeticNs2748 m).toAffine.Point) h) (k • P) =
      k • cast (congrArg (fun m : ℂ => (AbelianHeightsNs446.CoreArithmeticNs2748 m).toAffine.Point) h) P := by
  subst h
  rfl

theorem artin_galois_eq_lem_7204 (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point)
    (k : ℤ) : artinGaloisDef_396 σ l h (k • P) = k • artinGaloisDef_396 σ l h P := by
  unfold artinGaloisDef_396
  rw [map_zsmul]
  exact artin_galois_eq_lem_886 h _ k

theorem artin_galois_lt_lem_414 (τ : ℂ) (hτ : τ ∈ MatrixLinearNs4) (a b c : ℤ) (ha : 0 < a)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : 0 < c := by
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hq
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im hq
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  have hy : 0 < τ.im := hτ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (b : ℝ) = -2 * a * τ.re := by
    have e : ((b : ℝ) + 2 * a * τ.re) * τ.im = 0 := by linear_combination core_arithmetic_eq_of_has_deriv_lem
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · exact absurd e hy.ne'
  rw [hb] at core_arithmetic_eq_of_has_deriv_lem_2
  have hc : (c : ℝ) = a * τ.re ^ 2 + a * τ.im ^ 2 := by linear_combination core_arithmetic_eq_of_has_deriv_lem_2
  have : (0 : ℝ) < c := by
    rw [hc]
    nlinarith [mul_nonneg ha'.le (sq_nonneg τ.re), mul_pos ha' (mul_pos hy hy)]
  exact_mod_cast this

theorem artin_galois_dvd_lem_14 (a n b c : ℤ) (ha : a ≠ 0) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hb : a ∣ n * b) (hc : a ∣ n * c) : a ∣ n := by
  obtain ⟨g, a', n', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left n ha)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have matrix_linear_eq_lem_10524 : IsCoprime a' n' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hb' : a' ∣ n' * b := by
    have : a' * g ∣ (n' * b) * g := by rw [show n' * g * b = n' * b * g by ring] at hb; exact hb
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hc' : a' ∣ n' * c := by
    have : a' * g ∣ (n' * c) * g := by rw [show n' * g * c = n' * c * g by ring] at hc; exact hc
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hu := hp a' (dvd_mul_right a' g) (matrix_linear_eq_lem_10524.dvd_of_dvd_mul_left hb')
    (matrix_linear_eq_lem_10524.dvd_of_dvd_mul_left hc')
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · subst h1
    exact ⟨n', by ring⟩
  · subst h1
    exact ⟨-n', by ring⟩

section Core

variable (τ : ℂ) (hτ : τ ∈ MatrixLinearNs4) (s : ℂ) (hs : s ≠ 0) (a b c : ℤ)

theorem artin_galois_dvd_lem_18 (ha : 0 < a) (t : ℤ) (h : (t : ℂ) * (s / a) ∈ (matrixLinearDef_614 (ArtinGaloisFramesNs τ hτ) s hs).lattice) :
    a ∣ t := by
  rw [matrix_linear_iff_lem_1146, artin_galois_eq_lem_9518] at h
  obtain ⟨m, n, e⟩ := h
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e' : ((a * m - t : ℤ) : ℂ) + ((a * n : ℤ) : ℂ) * τ = 0 := by
    have : s⁻¹ * ((t : ℂ) * (s / a)) = (t : ℂ) / a := by field_simp
    rw [this] at e
    push_cast
    field_simp at e
    linear_combination e
  obtain ⟨h1, -⟩ := artin_galois_eq_zero_lem_918 τ hτ _ _ e'
  exact ⟨m, by linarith⟩

theorem artin_galois_mem_lem_2 (ha : 0 < a) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) (z : ℂ)
    (h1 : (a : ℂ) * z ∈ (matrixLinearDef_614 (ArtinGaloisFramesNs τ hτ) s hs).lattice)
    (h2 : ((a : ℂ) * τ) * z ∈ (matrixLinearDef_614 (ArtinGaloisFramesNs τ hτ) s hs).lattice) :
    ∃ k : ℤ, z - (k : ℂ) * (s / a) ∈ (matrixLinearDef_614 (ArtinGaloisFramesNs τ hτ) s hs).lattice := by
  rw [matrix_linear_iff_lem_1146, artin_galois_eq_lem_9518] at h1 h2
  obtain ⟨m, n, hmn⟩ := h1
  obtain ⟨log_sum_prod_exists_lem, polynomial_rings_not_lem_24, h_le_hyp_12844⟩ := h2
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : ((a * log_sum_prod_exists_lem + n * c : ℤ) : ℂ) + ((a * polynomial_rings_not_lem_24 - a * m + n * b : ℤ) : ℂ) * τ = 0 := by
    push_cast
    linear_combination (a : ℂ) * h_le_hyp_12844 - (a : ℂ) * τ * hmn + (n : ℂ) * hq
  obtain ⟨e1, e2⟩ := artin_galois_eq_zero_lem_918 τ hτ _ _ e
  have hd : a ∣ n := artin_galois_dvd_lem_14 a n b c ha.ne' hp ⟨m - polynomial_rings_not_lem_24, by linarith⟩ ⟨-log_sum_prod_exists_lem, by linarith⟩
  obtain ⟨n', rfl⟩ := hd
  refine ⟨m, ?_⟩
  rw [matrix_linear_iff_lem_1146, artin_galois_eq_lem_9518]
  refine ⟨0, n', ?_⟩
  push_cast at hmn ⊢
  have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  have prop_fld_1970 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
  rw [div_eq_mul_inv]
  linear_combination (a : ℂ)⁻¹ * hmn + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n' : ℂ) * τ) * prop_fld_1970

end Core

theorem artin_galois_eq_lem_8242 (L M M'' : PeriodPair) (u wittMvpolyPolyDef_84 : ℂ) (hM : IsArtinGaloisIffPred74 L M u) (h_step_hyp_24486 : IsArtinGaloisIffPred74 L M'' wittMvpolyPolyDef_84)
    (linear_recurrence_eq_lem_476 x0 : ℤ) (h1 : wittMvpolyPolyDef_84 - (linear_recurrence_eq_lem_476 : ℂ) * u ∈ L.lattice) (h2 : u - (x0 : ℂ) * wittMvpolyPolyDef_84 ∈ L.lattice) :
    M''.lattice = M.lattice := by
  ext z
  rw [h_step_hyp_24486 z, hM z]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k * linear_recurrence_eq_lem_476, ?_⟩
    have e : z - ((k * linear_recurrence_eq_lem_476 : ℤ) : ℂ) * u = (z - (k : ℂ) * wittMvpolyPolyDef_84) + (k : ℂ) * (wittMvpolyPolyDef_84 - (linear_recurrence_eq_lem_476 : ℂ) * u) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (artin_galois_mem_lem_1172 L k h1)
  · rintro ⟨k, hk⟩
    refine ⟨k * x0, ?_⟩
    have e : z - ((k * x0 : ℤ) : ℂ) * wittMvpolyPolyDef_84 = (z - (k : ℂ) * u) + (k : ℂ) * (u - (x0 : ℂ) * wittMvpolyPolyDef_84) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (artin_galois_mem_lem_1172 L k h2)

theorem artin_galois_mem_lem_812 (L : PeriodPair) (u wittMvpolyPolyDef_84 : ℂ) (a linear_recurrence_eq_lem_476 : ℤ) (ha : 0 < a)
    (core_arithmetic_exists_lem_758 : wittMvpolyPolyDef_84 - (linear_recurrence_eq_lem_476 : ℂ) * u ∈ L.lattice) (hau : (a : ℂ) * u ∈ L.lattice)
    (hinj : ∀ t : ℤ, (t : ℂ) * wittMvpolyPolyDef_84 ∈ L.lattice → (t : ℂ) * u ∈ L.lattice)
    (h_step_hyp_30152 : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t) :
    ∃ x0 : ℤ, u - (x0 : ℂ) * wittMvpolyPolyDef_84 ∈ L.lattice := by
  obtain ⟨g, k', a', hg, hcop, hk, ha'⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right linear_recurrence_eq_lem_476 ha.ne')
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have h_lt_hyp_2124 : a' ≠ 0 := by
    rintro rfl
    simp at ha'
    omega
  have h3 : (a' : ℂ) * wittMvpolyPolyDef_84 ∈ L.lattice := by
    have e : (a' : ℂ) * wittMvpolyPolyDef_84 = (a' : ℂ) * (wittMvpolyPolyDef_84 - (linear_recurrence_eq_lem_476 : ℂ) * u) + (k' : ℂ) * ((a : ℂ) * u) := by
      rw [hk, ha']
      push_cast
      ring
    rw [e]
    exact add_mem (artin_galois_mem_lem_1172 L a' core_arithmetic_exists_lem_758) (artin_galois_mem_lem_1172 L k' hau)
  have hd := h_step_hyp_30152 a' (hinj a' h3)
  have hg1 : (g : ℤ) = 1 := by
    rw [ha'] at hd
    have : a' * (g : ℤ) ∣ a' * 1 := by simpa using hd
    have h1 : (g : ℤ) ∣ 1 := (mul_dvd_mul_iff_left h_lt_hyp_2124).mp this
    have h2 : (0 : ℤ) < g := by exact_mod_cast hg
    exact Int.eq_one_of_dvd_one h2.le h1
  rw [hg1, mul_one] at hk ha'
  subst hk
  subst ha'
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  refine ⟨x, ?_⟩
  have e : u - (x : ℂ) * wittMvpolyPolyDef_84 = (-(x : ℂ)) * (wittMvpolyPolyDef_84 - (linear_recurrence_eq_lem_476 : ℂ) * u) + (y : ℂ) * ((a : ℂ) * u) := by
    have : (x : ℂ) * linear_recurrence_eq_lem_476 + (y : ℂ) * a = 1 := by exact_mod_cast hxy
    linear_combination (-u) * this
  rw [e]
  have := artin_galois_mem_lem_1172 L (-x) core_arithmetic_exists_lem_758
  push_cast at this
  exact add_mem this (artin_galois_mem_lem_1172 L y hau)

end

end PolynomialRingsNs360.G.ArtinGaloisCoreNs6

namespace PolynomialRingsNs360.G.ArtinGaloisCoreNs6

open WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U

noncomputable section

theorem artin_galois_eq_lem_5930 : IsFinrankExistsPred146 := by
  intro F hF τ a b c hτ ha hp hq h_step_hyp_7800
  obtain ⟨l, h_ne_zero_hyp_608, val_fld_1682, hjl, PolynomialRingsNs1186, h_step_hyp_26394, h_ne_hyp_6, val_fld_1424, h_nat_deg_hyp_56⟩ := artin_galois_eq_lem_3212 F hF (artinGaloisDef_834 τ) h_step_hyp_7800
  set r : ℂ := 2 * (a : ℂ) * τ + b with hr
  have norm_le_lem_480 : r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    rw [hr]
    push_cast
    linear_combination (4 * (a : ℂ)) * hq
  have h_mem_hyp_1242 : r ^ 2 ∈ PolynomialRingsNs1186 := by
    rw [norm_le_lem_480]
    exact intCast_mem PolynomialRingsNs1186 _
  obtain ⟨MatrixLinearNs1124, h_eq_hyp_8814, h_step_hyp_31670, val_fld_2760, h_le_hyp_6498⟩ := artin_galois_eq_lem_7048 PolynomialRingsNs1186 val_fld_1424 r h_mem_hyp_1242
  have h_mem_hyp_4120 : (a : ℂ) * τ ∈ MatrixLinearNs1124 := by
    have e : (a : ℂ) * τ = (r - (b : ℂ)) * ((2 : ℤ) : ℂ)⁻¹ := by
      rw [hr]
      push_cast
      ring
    rw [e]
    exact mul_mem (sub_mem h_step_hyp_31670 (intCast_mem MatrixLinearNs1124 b)) (inv_mem (intCast_mem MatrixLinearNs1124 2))
  have h_mem_hyp_2774 : l ∈ MatrixLinearNs1124 := h_eq_hyp_8814 h_ne_hyp_6
  obtain ⟨h_eq_hyp_7516, -, h_step_hyp_23454⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_10148 l h_ne_zero_hyp_608 val_fld_1682
  obtain ⟨hJ1, hJ2, val_fld_5744⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_11888.2.1
  have h_step_hyp_12792 : PolynomialRingsNs360.P.combinatoricsGraphDef_230 (ArtinGaloisFramesNs τ hτ) = PolynomialRingsNs360.P.combinatoricsGraphDef_230 h_eq_hyp_7516 := by
    rw [hJ2 h_eq_hyp_7516 l h_step_hyp_23454, hjl, hJ1 (ArtinGaloisFramesNs τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show artinGaloisDef_834 (τ / 1) = artinGaloisDef_834 τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := val_fld_5744 _ _ h_step_hyp_12792
  set L := matrixLinearDef_614 (ArtinGaloisFramesNs τ hτ) s hs with hL
  have h_step_hyp_55854 : L.lattice = h_eq_hyp_7516.lattice := by
    ext z
    rw [matrix_linear_iff_lem_1146]
    constructor
    · intro h
      have : z ∈ (h_eq_hyp_7516.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (h_eq_hyp_7516.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (ArtinGaloisFramesNs τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  have h_step_hyp_7434 : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l := by
    obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := tensor_liouville_eq_lem_158 L h_eq_hyp_7516 h_step_hyp_55854
    unfold AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8
    rw [e2, matrix_linear_eq_lem_9940]
    exact h_step_hyp_23454
  set β : ℂ := (a : ℂ) * τ with hβ
  have h_le_hyp_8702 : 0 < τ.im := hτ
  have h_mem_hyp_3904 : β ∈ MatrixLinearNs4 := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * τ).im = (a : ℝ) * τ.im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) h_le_hyp_8702
  have h_ne_zero_hyp_1696 : β ≠ 0 := by
    intro h0
    have : β.im = 0 := by rw [h0]; simp
    exact absurd this (ne_of_gt h_mem_hyp_3904)
  have hc := artin_galois_lt_lem_414 τ hτ a b c ha hq
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![0, a; -c, -b] with hg
  have h_step_hyp_13988 : PolynomialRingsNs360.J.MatrixLinearNs120 g := by
    intro d hd
    have matrix_linear_le_lem_662 := hd 0 1
    have h_step_hyp_48100 := hd 1 0
    have h_step_hyp_13094 := hd 1 1
    simp [hg] at matrix_linear_le_lem_662 h_step_hyp_48100 h_step_hyp_13094
    exact hp d matrix_linear_le_lem_662 h_step_hyp_13094 h_step_hyp_48100
  have h_det_lt_hyp_8 : 0 < g.det := by
    rw [hg, Matrix.det_fin_two_of]
    nlinarith
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * 1) = ((0 : ℤ) : ℂ) * (s * 1) + (a : ℂ) * (s * τ)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * τ) = ((-c : ℤ) : ℂ) * (s * 1) + ((-b : ℤ) : ℂ) * (s * τ)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := matrix_linear_eq_lem_2538 L β g h_step_hyp_13988 h_det_lt_hyp_8 hb1 hb2
  have h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have h_mem_hyp_2432 : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := matrix_linear_eq_lem_7256 matrix_linear_eq_lem_2762 MatrixLinearNs1124 l β h_mem_hyp_2774 h_mem_hyp_4120 h_ne_zero_hyp_1696 L h_step_hyp_7434 h_step_hyp_54732 w hw
  set u : ℂ := s / a with hu
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set N : ℕ := a.toNat with hN
  have h_step_hyp_62530 : (N : ℂ) = (a : ℂ) := by
    have : ((N : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
  have val_fld_4070 : 0 < N := by omega
  have hau : (a : ℂ) * u ∈ L.lattice := by
    have e : (a : ℂ) * u = L.ω₁ := by
      show (a : ℂ) * (s / a) = s * 1
      field_simp
    rw [e]
    exact L.ω₁_mem_lattice
  have h_le_hyp_1094 : (N : ℂ) * u ∈ L.lattice := by rw [h_step_hyp_62530]; exact hau
  have h_mem_hyp_2256 : β * u ∈ L.lattice := by
    have e : β * u = L.ω₂ := by
      show (a : ℂ) * τ * (s / a) = s * τ
      field_simp
    rw [e]
    exact L.ω₂_mem_lattice
  obtain ⟨M, hM⟩ := AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2.matrix_linear_mem_lem_2420 L u N val_fld_4070 h_le_hyp_1094
  have hfix : ∀ σ : ℂ →+* ℂ, (∀ z ∈ MatrixLinearNs1124, σ z = z) → σ (PolynomialRingsNs360.P.combinatoricsGraphDef_230 M) = PolynomialRingsNs360.P.combinatoricsGraphDef_230 M := by
    intro σ h_le_hyp_18
    have h_step_hyp_41104 : σ l = l := h_le_hyp_18 l h_mem_hyp_2774
    have h_step_hyp_19130 : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 (σ l)) = AbelianHeightsNs446.f (σ l) := by rw [h_step_hyp_41104]; exact h_step_hyp_7434
    obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := surj_iff_lem_12 l L h_step_hyp_7434
    obtain ⟨-, h_step_hyp_48420, h_surj_hyp_60⟩ := surj_iff_lem_12 (σ l) L h_step_hyp_19130
    obtain ⟨wittMvpolyPolyDef_84, hu3⟩ := h_surj_hyp_60 (artinGaloisDef_778 σ l (artinGaloisDef_824 L l u))
    have h_step_hyp_48848 : artinGaloisDef_396 σ l h_step_hyp_41104 (artinGaloisDef_824 L l u) = artinGaloisDef_824 L l wittMvpolyPolyDef_84 := matrix_linear_eq_lem_6624 σ l h_step_hyp_41104 L _ wittMvpolyPolyDef_84 hu3.symm
    obtain ⟨j, hj⟩ := (hw u).1 h_mem_hyp_2256
    have h_integrable_hyp_66 : artinGaloisDef_824 L l u = j • artinGaloisDef_824 L l w := by
      have e : u = (j : ℂ) * w + (u - (j : ℂ) * w) := by ring
      rw [e, matrix_linear_le_lem_250, matrix_linear_eq_lem_304 l L h_step_hyp_7434, (det_exists_lem_30 _).2 hj, add_zero]
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp (hcyc σ h_le_hyp_18)
    have h_step_hyp_9504 : artinGaloisDef_824 L l wittMvpolyPolyDef_84 = artinGaloisDef_824 L l (((j * i : ℤ) : ℂ) * w) := by
      rw [← h_step_hyp_48848, h_integrable_hyp_66, artin_galois_eq_lem_7204, ← hi, smul_smul]
      exact (matrix_linear_eq_lem_304 l L h_step_hyp_7434 (j * i) w).symm
    have h_eq_hyp_3250 := artin_galois_mem_lem_1346 l L h_step_hyp_7434 _ _ h_step_hyp_9504
    have h_mem_hyp_350 : β * wittMvpolyPolyDef_84 ∈ L.lattice := by
      have e : β * wittMvpolyPolyDef_84 = β * (wittMvpolyPolyDef_84 - ((j * i : ℤ) : ℂ) * w) + ((j * i : ℤ) : ℂ) * (β * w) := by ring
      rw [e]
      exact add_mem (h_step_hyp_54732 _ h_eq_hyp_3250) (artin_galois_mem_lem_1172 L _ h_mem_hyp_2432)
    have h_mem_hyp_2382 : (N : ℂ) * wittMvpolyPolyDef_84 ∈ L.lattice := by
      rw [← h_step_hyp_48420, matrix_linear_eq_lem_5508 (σ l) L h_step_hyp_19130 N wittMvpolyPolyDef_84, hu3, ← map_nsmul, ← matrix_linear_eq_lem_5508 l L h_step_hyp_7434 N u,
        (det_exists_lem_30 _).2 h_le_hyp_1094, map_zero]
    have h_mem_hyp_40 : (a : ℂ) * wittMvpolyPolyDef_84 ∈ L.lattice := by rw [← h_step_hyp_62530]; exact h_mem_hyp_2382
    obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := artin_galois_mem_lem_2 τ hτ s hs a b c ha hp hq wittMvpolyPolyDef_84 h_mem_hyp_40 h_mem_hyp_350
    have hinj : ∀ t : ℤ, (t : ℂ) * wittMvpolyPolyDef_84 ∈ L.lattice → (t : ℂ) * u ∈ L.lattice := by
      intro t ht
      rw [← det_exists_lem_30]
      apply inj_exists_lem_20 σ l
      rw [map_zero, matrix_linear_eq_lem_304 l L h_step_hyp_7434 t u, map_zsmul, ← hu3, ← matrix_linear_eq_lem_304 (σ l) L h_step_hyp_19130,
        (h_step_hyp_48420 _).2 ht]
    have h_step_hyp_30152 : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t := fun t ht => artin_galois_dvd_lem_18 τ hτ s hs a ha t ht
    obtain ⟨x0, hx0⟩ := artin_galois_mem_lem_812 L u wittMvpolyPolyDef_84 a linear_recurrence_eq_lem_476 ha core_arithmetic_exists_lem_758 hau hinj h_step_hyp_30152
    obtain ⟨M'', h_step_hyp_24486⟩ := AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2.matrix_linear_mem_lem_2420 L wittMvpolyPolyDef_84 N val_fld_4070 h_mem_hyp_2382
    obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_eq_lem_2762 σ l L L h_step_hyp_7434 h_step_hyp_19130 u N val_fld_4070 h_le_hyp_1094 M hM wittMvpolyPolyDef_84 hu3 M'' h_step_hyp_24486
    have h_step_hyp_7594 := artin_galois_eq_lem_8242 L M M'' u wittMvpolyPolyDef_84 hM h_step_hyp_24486 linear_recurrence_eq_lem_476 x0 core_arithmetic_exists_lem_758 hx0
    obtain ⟨f2, linear_recurrence_eq_lem_228⟩ := tensor_liouville_eq_lem_158 M'' M h_step_hyp_7594
    have h2' : σ M.g₂ = M.g₂ := by rw [← e2, f2]
    have h_eq_hyp_9622 : σ M.g₃ = M.g₃ := by rw [← matrix_linear_eq_lem_9940, linear_recurrence_eq_lem_228]
    unfold PolynomialRingsNs360.P.combinatoricsGraphDef_230
    simp [map_div₀, h2', h_eq_hyp_9622, map_ofNat]
  have h_step_hyp_31540 : PolynomialRingsNs360.P.combinatoricsGraphDef_230 M = artinGaloisDef_834 ((a : ℂ) * τ) := by
    have hsa : s / a ≠ 0 := div_ne_zero hs ha0
    set M0 := matrixLinearDef_614 (ArtinGaloisFramesNs β h_mem_hyp_3904) (s / a) hsa with prop_fld_1538
    have h_step_hyp_50436 : M.lattice = M0.lattice := by
      ext z
      rw [hM z, matrix_linear_iff_lem_1146, artin_galois_eq_lem_9518]
      constructor
      · rintro ⟨k, hk⟩
        rw [matrix_linear_iff_lem_1146, artin_galois_eq_lem_9518] at hk
        obtain ⟨m, n, e⟩ := hk
        refine ⟨k + a * m, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have prop_fld_1970 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [hu, div_eq_mul_inv] at e
        rw [inv_div, div_eq_mul_inv, hβ]
        push_cast
        linear_combination (a : ℂ) * e + (-(k : ℂ) * ((a : ℂ) * (a : ℂ)⁻¹)) * hss + (-(k : ℂ)) * prop_fld_1970
      · rintro ⟨m, n, e⟩
        refine ⟨m, ?_⟩
        rw [matrix_linear_iff_lem_1146, artin_galois_eq_lem_9518]
        refine ⟨0, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have prop_fld_1970 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [inv_div, div_eq_mul_inv, hβ] at e
        rw [hu, div_eq_mul_inv]
        push_cast
        linear_combination (a : ℂ)⁻¹ * e + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n : ℂ) * τ) * prop_fld_1970
    have log_height_finrank_le_lem_62 : M0.ω₂ / M0.ω₁ = (a : ℂ) * τ := by
      show s / a * β / (s / a * 1) = (a : ℂ) * τ
      rw [hβ]
      field_simp
    obtain ⟨f2, linear_recurrence_eq_lem_228⟩ := tensor_liouville_eq_lem_158 M M0 h_step_hyp_50436
    have : PolynomialRingsNs360.P.combinatoricsGraphDef_230 M = PolynomialRingsNs360.P.combinatoricsGraphDef_230 M0 := by
      unfold PolynomialRingsNs360.P.combinatoricsGraphDef_230
      rw [f2, linear_recurrence_eq_lem_228]
    rw [this, hJ1 M0 (by rw [log_height_finrank_le_lem_62]; exact h_mem_hyp_3904), log_height_finrank_le_lem_62]
  have h_step_hyp_25008 : IsAlgebraic ℚ l := by
    have h1 : IsAlgebraic ℚ (⟨l, h_ne_hyp_6⟩ : PolynomialRingsNs1186) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff).mp h1
  obtain ⟨mvpoly_poly_eq_lem_932, h_step_hyp_44414⟩ := matrix_linear_eq_lem_10956 l L h_step_hyp_25008 h_step_hyp_7434 u N val_fld_4070 h_le_hyp_1094 M hM
  have h_step_hyp_56234 : IsAlgebraic ℚ (PolynomialRingsNs360.P.combinatoricsGraphDef_230 M) := by
    rw [← mem_algebraicClosure_iff] at mvpoly_poly_eq_lem_932 h_step_hyp_44414 ⊢
    unfold PolynomialRingsNs360.P.combinatoricsGraphDef_230
    refine div_mem (mul_mem ?_ (pow_mem mvpoly_poly_eq_lem_932 3)) (sub_mem (pow_mem mvpoly_poly_eq_lem_932 3) (mul_mem ?_ (pow_mem h_step_hyp_44414 2)))
    · have := natCast_mem (algebraicClosure ℚ ℂ) 1728
      simp
    · have := natCast_mem (algebraicClosure ℚ ℂ) 27
      simp
  have h_step_hyp_35920 : IsAlgebraic MatrixLinearNs1124 (PolynomialRingsNs360.P.combinatoricsGraphDef_230 M) := h_step_hyp_56234.tower_top MatrixLinearNs1124
  obtain ⟨y, hy⟩ := PolynomialRingsNs360.C.polynomial_rings_eq_lem_4868.2 MatrixLinearNs1124 (PolynomialRingsNs360.P.combinatoricsGraphDef_230 M) h_step_hyp_35920
    (fun σ' => hfix σ'.toRingHom (fun z hz => σ'.commutes ⟨z, hz⟩))
  refine ⟨MatrixLinearNs1124, le_trans h_step_hyp_26394 h_eq_hyp_8814, val_fld_2760, by omega, ?_, r, h_step_hyp_31670, norm_le_lem_480⟩
  rw [← h_step_hyp_31540, ← hy]
  exact y.2

end

end PolynomialRingsNs360.G.ArtinGaloisCoreNs6

namespace PolynomialRingsNs360.G

theorem artin_galois_eq_lem_8230 : IsFinrankExistsPred146 := ArtinGaloisCoreNs6.artin_galois_eq_lem_5930

end PolynomialRingsNs360.G
