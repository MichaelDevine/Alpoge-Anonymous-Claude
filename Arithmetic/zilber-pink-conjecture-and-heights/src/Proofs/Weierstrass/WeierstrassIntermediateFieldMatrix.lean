import Mathlib
import Proofs.Weierstrass.WeierstrassSubmoduleLinIndepIff
import Proofs.IntermediateField.IntermediateFieldMatrixDet7
import Proofs.Weierstrass.WeierstrassPolyRingHomEq
import Proofs.Weierstrass.WeierstrassIntermediateFieldPoly
import Proofs.Weierstrass.WeierstrassIntermediateFieldPolyEq2
import Proofs.Weierstrass.WeierstrassMatrixSubmoduleNeZero
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly73
import Proofs.IntermediateField.IntermediateFieldPolyFinrank
import Proofs.Matrix.MatrixDetLinIndepNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs4928

open WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U

noncomputable section

def AuxStruct24 (τ : ℂ) (hτ : τ ∈ AuxNs14) : PeriodPair :=
  aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ (by simpa using (show 0 < τ.im from hτ))

theorem complex_iff_lem_86 (τ : ℂ) (hτ : τ ∈ AuxNs14) (z : ℂ) :
    z ∈ (AuxStruct24 τ hτ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + (n : ℂ) * τ = z := by
  rw [PeriodPair.mem_lattice]
  show (∃ m n : ℤ, (m : ℂ) * 1 + (n : ℂ) * τ = z) ↔ _
  simp only [mul_one]

theorem eq_zero_of_complex_lem_161 (τ : ℂ) (hτ : τ ∈ AuxNs14) (x y : ℤ) (h : (x : ℂ) + (y : ℂ) * τ = 0) :
    x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    have aux_sym_6739 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      zero_mul, zero_add, Complex.zero_im, add_zero] at aux_sym_6739
    have hτ' : 0 < τ.im := hτ
    rcases mul_eq_zero.mp aux_sym_6739 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ'.ne'
  subst hy
  refine ⟨?_, rfl⟩
  simpa using h

theorem complex_mem_lem_71 (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) : (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem of_complex_lem_922 (l : ℂ) (L : PeriodPair) (h : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l) (a b : ℂ)
    (e : complexDef_307 L l a = complexDef_307 L l b) : a - b ∈ L.lattice := by
  obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := complex_iff_lem_30 l L h
  rw [← aux_sym_5181]
  have := aux_sym_1264 (a - b) b
  rw [sub_add_cancel, e] at this
  exact add_right_cancel (this.symm.trans (zero_add _).symm)

theorem complex_lem_28 {l m : ℂ} (h : m = l) (P : (aux_sym_8266.aux_sym_7379 m).toAffine.Point) (k : ℤ) :
    cast (congrArg (fun m : ℂ => (aux_sym_8266.aux_sym_7379 m).toAffine.Point) h) (k • P) =
      k • cast (congrArg (fun m : ℂ => (aux_sym_8266.aux_sym_7379 m).toAffine.Point) h) P := by
  subst h
  rfl

theorem eq_of_ring_hom_complex_lem_76 (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (aux_sym_8266.aux_sym_7379 l).toAffine.Point)
    (k : ℤ) : ringHomComplexDef_13 σ l h (k • P) = k • ringHomComplexDef_13 σ l h P := by
  unfold ringHomComplexDef_13
  rw [map_zsmul]
  exact complex_lem_28 h _ k

theorem aux_sym_5219 (τ : ℂ) (hτ : τ ∈ AuxNs14) (a b c : ℤ) (ha : 0 < a)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : 0 < c := by
  have aux_sym_8919 := congrArg Complex.re hq
  have aux_sym_6739 := congrArg Complex.im hq
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at aux_sym_8919 aux_sym_6739
  have hy : 0 < τ.im := hτ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (b : ℝ) = -2 * a * τ.re := by
    have e : ((b : ℝ) + 2 * a * τ.re) * τ.im = 0 := by linear_combination aux_sym_6739
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · exact absurd e hy.ne'
  rw [hb] at aux_sym_8919
  have hc : (c : ℝ) = a * τ.re ^ 2 + a * τ.im ^ 2 := by linear_combination aux_sym_8919
  have : (0 : ℝ) < c := by
    rw [hc]
    nlinarith [mul_nonneg ha'.le (sq_nonneg τ.re), mul_pos ha' (mul_pos hy hy)]
  exact_mod_cast this

theorem aux_lem_28604 (a n b c : ℤ) (ha : a ≠ 0) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hb : a ∣ n * b) (hc : a ∣ n * c) : a ∣ n := by
  obtain ⟨g, a', n', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left n ha)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have aux_sym_8282 : IsCoprime a' n' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hb' : a' ∣ n' * b := by
    have : a' * g ∣ (n' * b) * g := by rw [show n' * g * b = n' * b * g by ring] at hb; exact hb
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hc' : a' ∣ n' * c := by
    have : a' * g ∣ (n' * c) * g := by rw [show n' * g * c = n' * c * g by ring] at hc; exact hc
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hu := hp a' (dvd_mul_right a' g) (aux_sym_8282.dvd_of_dvd_mul_left hb')
    (aux_sym_8282.dvd_of_dvd_mul_left hc')
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · subst h1
    exact ⟨n', by ring⟩
  · subst h1
    exact ⟨-n', by ring⟩

section Core

variable (τ : ℂ) (hτ : τ ∈ AuxNs14) (s : ℂ) (hs : s ≠ 0) (a b c : ℤ)

theorem of_complex_lem_896 (ha : 0 < a) (t : ℤ) (h : (t : ℂ) * (s / a) ∈ (complexDef_244 (AuxStruct24 τ hτ) s hs).lattice) :
    a ∣ t := by
  rw [iff_of_complex_lem_115, complex_iff_lem_86] at h
  obtain ⟨m, n, e⟩ := h
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e' : ((a * m - t : ℤ) : ℂ) + ((a * n : ℤ) : ℂ) * τ = 0 := by
    have : s⁻¹ * ((t : ℂ) * (s / a)) = (t : ℂ) / a := by field_simp
    rw [this] at e
    push_cast
    field_simp at e
    linear_combination e
  obtain ⟨h1, -⟩ := eq_zero_of_complex_lem_161 τ hτ _ _ e'
  exact ⟨m, by linarith⟩

theorem complex_mem_lem (ha : 0 < a) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) (z : ℂ)
    (h1 : (a : ℂ) * z ∈ (complexDef_244 (AuxStruct24 τ hτ) s hs).lattice)
    (h2 : ((a : ℂ) * τ) * z ∈ (complexDef_244 (AuxStruct24 τ hτ) s hs).lattice) :
    ∃ k : ℤ, z - (k : ℂ) * (s / a) ∈ (complexDef_244 (AuxStruct24 τ hτ) s hs).lattice := by
  rw [iff_of_complex_lem_115, complex_iff_lem_86] at h1 h2
  obtain ⟨m, n, hmn⟩ := h1
  obtain ⟨aux_sym_1112, aux_sym_6544, h_step_46135⟩ := h2
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : ((a * aux_sym_1112 + n * c : ℤ) : ℂ) + ((a * aux_sym_6544 - a * m + n * b : ℤ) : ℂ) * τ = 0 := by
    push_cast
    linear_combination (a : ℂ) * h_step_46135 - (a : ℂ) * τ * hmn + (n : ℂ) * hq
  obtain ⟨e1, e2⟩ := eq_zero_of_complex_lem_161 τ hτ _ _ e
  have hd : a ∣ n := aux_lem_28604 a n b c ha.ne' hp ⟨m - aux_sym_6544, by linarith⟩ ⟨-aux_sym_1112, by linarith⟩
  obtain ⟨n', rfl⟩ := hd
  refine ⟨m, ?_⟩
  rw [iff_of_complex_lem_115, complex_iff_lem_86]
  refine ⟨0, n', ?_⟩
  push_cast at hmn ⊢
  have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  have aux_sym_9233 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
  rw [div_eq_mul_inv]
  linear_combination (a : ℂ)⁻¹ * hmn + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n' : ℂ) * τ) * aux_sym_9233

end Core

theorem eq_of_complex_lem_871 (L M M'' : PeriodPair) (u aux_sym_10939 : ℂ) (hM : complexDef_321 L M u) (h_step_21684 : complexDef_321 L M'' aux_sym_10939)
    (aux_sym_5270 x0 : ℤ) (h1 : aux_sym_10939 - (aux_sym_5270 : ℂ) * u ∈ L.lattice) (h2 : u - (x0 : ℂ) * aux_sym_10939 ∈ L.lattice) :
    M''.lattice = M.lattice := by
  ext z
  rw [h_step_21684 z, hM z]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k * aux_sym_5270, ?_⟩
    have e : z - ((k * aux_sym_5270 : ℤ) : ℂ) * u = (z - (k : ℂ) * aux_sym_10939) + (k : ℂ) * (aux_sym_10939 - (aux_sym_5270 : ℂ) * u) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (complex_mem_lem_71 L k h1)
  · rintro ⟨k, hk⟩
    refine ⟨k * x0, ?_⟩
    have e : z - ((k * x0 : ℤ) : ℂ) * aux_sym_10939 = (z - (k : ℂ) * u) + (k : ℂ) * (u - (x0 : ℂ) * aux_sym_10939) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (complex_mem_lem_71 L k h2)

theorem complex_mem_lem_50 (L : PeriodPair) (u aux_sym_10939 : ℂ) (a aux_sym_5270 : ℤ) (ha : 0 < a)
    (aux_sym_6142 : aux_sym_10939 - (aux_sym_5270 : ℂ) * u ∈ L.lattice) (hau : (a : ℂ) * u ∈ L.lattice)
    (hinj : ∀ t : ℤ, (t : ℂ) * aux_sym_10939 ∈ L.lattice → (t : ℂ) * u ∈ L.lattice)
    (h_step_26621 : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t) :
    ∃ x0 : ℤ, u - (x0 : ℂ) * aux_sym_10939 ∈ L.lattice := by
  obtain ⟨g, k', a', hg, hcop, hk, ha'⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right aux_sym_5270 ha.ne')
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have h_step_51665 : a' ≠ 0 := by
    rintro rfl
    simp at ha'
    omega
  have h3 : (a' : ℂ) * aux_sym_10939 ∈ L.lattice := by
    have e : (a' : ℂ) * aux_sym_10939 = (a' : ℂ) * (aux_sym_10939 - (aux_sym_5270 : ℂ) * u) + (k' : ℂ) * ((a : ℂ) * u) := by
      rw [hk, ha']
      push_cast
      ring
    rw [e]
    exact add_mem (complex_mem_lem_71 L a' aux_sym_6142) (complex_mem_lem_71 L k' hau)
  have hd := h_step_26621 a' (hinj a' h3)
  have hg1 : (g : ℤ) = 1 := by
    rw [ha'] at hd
    have : a' * (g : ℤ) ∣ a' * 1 := by simpa using hd
    have h1 : (g : ℤ) ∣ 1 := (mul_dvd_mul_iff_left h_step_51665).mp this
    have h2 : (0 : ℤ) < g := by exact_mod_cast hg
    exact Int.eq_one_of_dvd_one h2.le h1
  rw [hg1, mul_one] at hk ha'
  subst hk
  subst ha'
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  refine ⟨x, ?_⟩
  have e : u - (x : ℂ) * aux_sym_10939 = (-(x : ℂ)) * (aux_sym_10939 - (aux_sym_5270 : ℂ) * u) + (y : ℂ) * ((a : ℂ) * u) := by
    have : (x : ℂ) * aux_sym_5270 + (y : ℂ) * a = 1 := by exact_mod_cast hxy
    linear_combination (-u) * this
  rw [e]
  have := complex_mem_lem_71 L (-x) aux_sym_6142
  push_cast at this
  exact add_mem this (complex_mem_lem_71 L y hau)

end

end aux_sym_1422.G.AuxNs4928

namespace aux_sym_1422.G.AuxNs4928

open WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U

noncomputable section

theorem aux_lem_18986 : intermediateFieldFinrankComplexDef_4 := by
  intro F hF τ a b c hτ ha hp hq h_step_6866
  obtain ⟨l, h_step_17229, aux_sym_2961, hjl, aux_sym_5369, h_step_23344, h_step_633, aux_sym_2568, h_step_40436⟩ := aux_lem_10538 F hF (aux_sym_5590 τ) h_step_6866
  set r : ℂ := 2 * (a : ℂ) * τ + b with hr
  have aux_sym_4352 : r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    rw [hr]
    push_cast
    linear_combination (4 * (a : ℂ)) * hq
  have h_step_15200 : r ^ 2 ∈ aux_sym_5369 := by
    rw [aux_sym_4352]
    exact intCast_mem aux_sym_5369 _
  obtain ⟨aux_sym_4354, h_step_50387, h_step_27930, aux_sym_4641, h_step_23302⟩ := aux_lem_22540 aux_sym_5369 aux_sym_2568 r h_step_15200
  have h_step_52972 : (a : ℂ) * τ ∈ aux_sym_4354 := by
    have e : (a : ℂ) * τ = (r - (b : ℂ)) * ((2 : ℤ) : ℂ)⁻¹ := by
      rw [hr]
      push_cast
      ring
    rw [e]
    exact mul_mem (sub_mem h_step_27930 (intCast_mem aux_sym_4354 b)) (inv_mem (intCast_mem aux_sym_4354 2))
  have h_step_36026 : l ∈ aux_sym_4354 := h_step_50387 h_step_633
  obtain ⟨h_step_43083, -, h_step_20761⟩ := aux_sym_8266.aux_sym_6392.aux_lem_24018 l h_step_17229 aux_sym_2961
  obtain ⟨hJ1, hJ2, aux_sym_9446⟩ := aux_sym_1422.J.aux_lem_28178.2.1
  have h_step_11306 : aux_sym_1422.P.aux_sym_3518 (AuxStruct24 τ hτ) = aux_sym_1422.P.aux_sym_3518 h_step_43083 := by
    rw [hJ2 h_step_43083 l h_step_20761, hjl, hJ1 (AuxStruct24 τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show aux_sym_5590 (τ / 1) = aux_sym_5590 τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := aux_sym_9446 _ _ h_step_11306
  set L := complexDef_244 (AuxStruct24 τ hτ) s hs with hL
  have h_step_49476 : L.lattice = h_step_43083.lattice := by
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
  have h_step_6521 : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l := by
    obtain ⟨e2, aux_sym_7858⟩ := aux_eq_lem_2826 L h_step_43083 h_step_49476
    unfold aux_sym_8266.aux_sym_6392.aux_sym_1134
    rw [e2, aux_sym_7858]
    exact h_step_20761
  set β : ℂ := (a : ℂ) * τ with hβ
  have h_step_31128 : 0 < τ.im := hτ
  have h_step_50325 : β ∈ AuxNs14 := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * τ).im = (a : ℝ) * τ.im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) h_step_31128
  have h_step_45916 : β ≠ 0 := by
    intro h0
    have : β.im = 0 := by rw [h0]; simp
    exact absurd this (ne_of_gt h_step_50325)
  have hc := aux_sym_5219 τ hτ a b c ha hq
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![0, a; -c, -b] with hg
  have h_step_12339 : aux_sym_1422.J.AuxNs369 g := by
    intro d hd
    have aux_sym_3145 := hd 0 1
    have h_step_42554 := hd 1 0
    have h_step_11541 := hd 1 1
    simp [hg] at aux_sym_3145 h_step_42554 h_step_11541
    exact hp d aux_sym_3145 h_step_11541 h_step_42554
  have h_step_47234 : 0 < g.det := by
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
  obtain ⟨w, hw⟩ := aux_lem_6073 L β g h_step_12339 h_step_47234 hb1 hb2
  have h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have h_step_31464 : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := aux_lem_17008 aux_lem_6662 aux_sym_4354 l β h_step_36026 h_step_52972 h_step_45916 L h_step_6521 h_step_48468 w hw
  set u : ℂ := s / a with hu
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set N : ℕ := a.toNat with hN
  have h_step_55367 : (N : ℂ) = (a : ℂ) := by
    have : ((N : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
  have aux_sym_6804 : 0 < N := by omega
  have hau : (a : ℂ) * u ∈ L.lattice := by
    have e : (a : ℂ) * u = L.ω₁ := by
      show (a : ℂ) * (s / a) = s * 1
      field_simp
    rw [e]
    exact L.ω₁_mem_lattice
  have h_step_3933 : (N : ℂ) * u ∈ L.lattice := by rw [h_step_55367]; exact hau
  have h_step_29485 : β * u ∈ L.lattice := by
    have e : β * u = L.ω₂ := by
      show (a : ℂ) * τ * (s / a) = s * τ
      field_simp
    rw [e]
    exact L.ω₂_mem_lattice
  obtain ⟨M, hM⟩ := aux_sym_8266.aux_sym_6392.AuxNs4934.complex_iff_lem_79 L u N aux_sym_6804 h_step_3933
  have hfix : ∀ σ : ℂ →+* ℂ, (∀ z ∈ aux_sym_4354, σ z = z) → σ (aux_sym_1422.P.aux_sym_3518 M) = aux_sym_1422.P.aux_sym_3518 M := by
    intro σ h_step_119
    have h_step_36291 : σ l = l := h_step_119 l h_step_36026
    have h_step_16919 : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 (σ l)) = aux_sym_8266.f (σ l) := by rw [h_step_36291]; exact h_step_6521
    obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := complex_iff_lem_30 l L h_step_6521
    obtain ⟨-, h_step_42838, h_step_43175⟩ := complex_iff_lem_30 (σ l) L h_step_16919
    obtain ⟨aux_sym_10939, hu3⟩ := h_step_43175 (aux_decl_699 σ l (complexDef_307 L l u))
    have h_step_43227 : ringHomComplexDef_13 σ l h_step_36291 (complexDef_307 L l u) = complexDef_307 L l aux_sym_10939 := eq_of_ring_hom_complex_lem_47 σ l h_step_36291 L _ aux_sym_10939 hu3.symm
    obtain ⟨j, hj⟩ := (hw u).1 h_step_29485
    have h_step_23711 : complexDef_307 L l u = j • complexDef_307 L l w := by
      have e : u = (j : ℂ) * w + (u - (j : ℂ) * w) := by ring
      rw [e, aux_sym_1264, complex_eq_lem_12 l L h_step_6521, (aux_sym_5181 _).2 hj, add_zero]
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp (hcyc σ h_step_119)
    have h_step_8351 : complexDef_307 L l aux_sym_10939 = complexDef_307 L l (((j * i : ℤ) : ℂ) * w) := by
      rw [← h_step_43227, h_step_23711, eq_of_ring_hom_complex_lem_76, ← hi, smul_smul]
      exact (complex_eq_lem_12 l L h_step_6521 (j * i) w).symm
    have h_step_18529 := of_complex_lem_922 l L h_step_6521 _ _ h_step_8351
    have h_step_4036 : β * aux_sym_10939 ∈ L.lattice := by
      have e : β * aux_sym_10939 = β * (aux_sym_10939 - ((j * i : ℤ) : ℂ) * w) + ((j * i : ℤ) : ℂ) * (β * w) := by ring
      rw [e]
      exact add_mem (h_step_48468 _ h_step_18529) (complex_mem_lem_71 L _ h_step_31464)
    have h_step_30815 : (N : ℂ) * aux_sym_10939 ∈ L.lattice := by
      rw [← h_step_42838, aux_lem_13086 (σ l) L h_step_16919 N aux_sym_10939, hu3, ← map_nsmul, ← aux_lem_13086 l L h_step_6521 N u,
        (aux_sym_5181 _).2 h_step_3933, map_zero]
    have h_step_410 : (a : ℂ) * aux_sym_10939 ∈ L.lattice := by rw [← h_step_55367]; exact h_step_30815
    obtain ⟨aux_sym_5270, aux_sym_6142⟩ := complex_mem_lem τ hτ s hs a b c ha hp hq aux_sym_10939 h_step_410 h_step_4036
    have hinj : ∀ t : ℤ, (t : ℂ) * aux_sym_10939 ∈ L.lattice → (t : ℂ) * u ∈ L.lattice := by
      intro t ht
      rw [← aux_sym_5181]
      apply injective_of_ring_hom_complex_lem σ l
      rw [map_zero, complex_eq_lem_12 l L h_step_6521 t u, map_zsmul, ← hu3, ← complex_eq_lem_12 (σ l) L h_step_16919,
        (h_step_42838 _).2 ht]
    have h_step_26621 : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t := fun t ht => of_complex_lem_896 τ hτ s hs a ha t ht
    obtain ⟨x0, hx0⟩ := complex_mem_lem_50 L u aux_sym_10939 a aux_sym_5270 ha aux_sym_6142 hau hinj h_step_26621
    obtain ⟨M'', h_step_21684⟩ := aux_sym_8266.aux_sym_6392.AuxNs4934.complex_iff_lem_79 L aux_sym_10939 N aux_sym_6804 h_step_30815
    obtain ⟨e2, aux_sym_7858⟩ := aux_lem_6662 σ l L L h_step_6521 h_step_16919 u N aux_sym_6804 h_step_3933 M hM aux_sym_10939 hu3 M'' h_step_21684
    have h_step_6662 := eq_of_complex_lem_871 L M M'' u aux_sym_10939 hM h_step_21684 aux_sym_5270 x0 aux_sym_6142 hx0
    obtain ⟨f2, aux_sym_2616⟩ := aux_eq_lem_2826 M'' M h_step_6662
    have h2' : σ M.g₂ = M.g₂ := by rw [← e2, f2]
    have h_step_54981 : σ M.g₃ = M.g₃ := by rw [← aux_sym_7858, aux_sym_2616]
    unfold aux_sym_1422.P.aux_sym_3518
    simp [map_div₀, h2', h_step_54981, map_ofNat]
  have h_step_27819 : aux_sym_1422.P.aux_sym_3518 M = aux_sym_5590 ((a : ℂ) * τ) := by
    have hsa : s / a ≠ 0 := div_ne_zero hs ha0
    set M0 := complexDef_244 (AuxStruct24 β h_step_50325) (s / a) hsa with aux_sym_7333
    have h_step_44632 : M.lattice = M0.lattice := by
      ext z
      rw [hM z, iff_of_complex_lem_115, complex_iff_lem_86]
      constructor
      · rintro ⟨k, hk⟩
        rw [iff_of_complex_lem_115, complex_iff_lem_86] at hk
        obtain ⟨m, n, e⟩ := hk
        refine ⟨k + a * m, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have aux_sym_9233 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [hu, div_eq_mul_inv] at e
        rw [inv_div, div_eq_mul_inv, hβ]
        push_cast
        linear_combination (a : ℂ) * e + (-(k : ℂ) * ((a : ℂ) * (a : ℂ)⁻¹)) * hss + (-(k : ℂ)) * aux_sym_9233
      · rintro ⟨m, n, e⟩
        refine ⟨m, ?_⟩
        rw [iff_of_complex_lem_115, complex_iff_lem_86]
        refine ⟨0, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have aux_sym_9233 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [inv_div, div_eq_mul_inv, hβ] at e
        rw [hu, div_eq_mul_inv]
        push_cast
        linear_combination (a : ℂ)⁻¹ * e + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n : ℂ) * τ) * aux_sym_9233
    have aux_sym_8683 : M0.ω₂ / M0.ω₁ = (a : ℂ) * τ := by
      show s / a * β / (s / a * 1) = (a : ℂ) * τ
      rw [hβ]
      field_simp
    obtain ⟨f2, aux_sym_2616⟩ := aux_eq_lem_2826 M M0 h_step_44632
    have : aux_sym_1422.P.aux_sym_3518 M = aux_sym_1422.P.aux_sym_3518 M0 := by
      unfold aux_sym_1422.P.aux_sym_3518
      rw [f2, aux_sym_2616]
    rw [this, hJ1 M0 (by rw [aux_sym_8683]; exact h_step_50325), aux_sym_8683]
  have h_step_22141 : IsAlgebraic ℚ l := by
    have h1 : IsAlgebraic ℚ (⟨l, h_step_633⟩ : aux_sym_5369) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff).mp h1
  obtain ⟨aux_sym_3960, h_step_39231⟩ := aux_lem_25920 l L h_step_22141 h_step_6521 u N aux_sym_6804 h_step_3933 M hM
  have h_step_49781 : IsAlgebraic ℚ (aux_sym_1422.P.aux_sym_3518 M) := by
    rw [← mem_algebraicClosure_iff] at aux_sym_3960 h_step_39231 ⊢
    unfold aux_sym_1422.P.aux_sym_3518
    refine div_mem (mul_mem ?_ (pow_mem aux_sym_3960 3)) (sub_mem (pow_mem aux_sym_3960 3) (mul_mem ?_ (pow_mem h_step_39231 2)))
    · have := natCast_mem (algebraicClosure ℚ ℂ) 1728
      simp
    · have := natCast_mem (algebraicClosure ℚ ℂ) 27
      simp
  have h_step_31687 : IsAlgebraic aux_sym_4354 (aux_sym_1422.P.aux_sym_3518 M) := h_step_49781.tower_top aux_sym_4354
  obtain ⟨y, hy⟩ := aux_sym_1422.C.aux_lem_21909.2 aux_sym_4354 (aux_sym_1422.P.aux_sym_3518 M) h_step_31687
    (fun σ' => hfix σ'.toRingHom (fun z hz => σ'.commutes ⟨z, hz⟩))
  refine ⟨aux_sym_4354, le_trans h_step_23344 h_step_50387, aux_sym_4641, by omega, ?_, r, h_step_27930, aux_sym_4352⟩
  rw [← h_step_27819, ← hy]
  exact y.2

end

end aux_sym_1422.G.AuxNs4928

namespace aux_sym_1422.G

theorem aux_lem_26083 : intermediateFieldFinrankComplexDef_4 := AuxNs4928.aux_lem_18986

end aux_sym_1422.G
