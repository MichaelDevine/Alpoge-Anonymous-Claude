import Mathlib
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField4
import Proofs.Weierstrass.WeierstrassComplexAnalytic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs4928

open WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U

noncomputable section

theorem complex_iff_lem_30 (l : ℂ) (L : PeriodPair) (h : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l) :
    (∀ a b : ℂ, complexDef_307 L l (a + b) = complexDef_307 L l a + complexDef_307 L l b) ∧
      (∀ z : ℂ, complexDef_307 L l z = 0 ↔ z ∈ L.lattice) ∧ Function.Surjective (complexDef_307 L l) :=
  aux_sym_8266.aux_sym_6392.AuxNs5462.complex_iff_lem_27 l L h

theorem complex_eq_lem_12 (l : ℂ) (L : PeriodPair) (h : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l) (k : ℤ)
    (z : ℂ) : complexDef_307 L l ((k : ℂ) * z) = k • complexDef_307 L l z := by
  have := map_zsmul (aux_sym_8266.aux_sym_6392.AuxNs5462.auxDef_6574 l L (complex_iff_lem_30 l L h).1) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem aux_lem_13086 (l : ℂ) (L : PeriodPair) (h : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l) (n : ℕ)
    (z : ℂ) : complexDef_307 L l ((n : ℂ) * z) = n • complexDef_307 L l z := by
  have := complex_eq_lem_12 l L h n z
  rwa [Int.cast_natCast, natCast_zsmul] at this

theorem complex_lem_17 {l m : ℂ} (h : m = l) (L : PeriodPair) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (aux_sym_8266.aux_sym_7379 m).toAffine.Point) h) (complexDef_307 L m z) = complexDef_307 L l z := by
  subst h
  rfl

theorem eq_of_ring_hom_complex_lem_47 (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (L : PeriodPair)
    (P : (aux_sym_8266.aux_sym_7379 l).toAffine.Point) (w'' : ℂ) (hP : aux_decl_699 σ l P = complexDef_307 L (σ l) w'') :
    ringHomComplexDef_13 σ l h P = complexDef_307 L l w'' := by
  unfold ringHomComplexDef_13
  rw [hP]
  exact complex_lem_17 h L w''

theorem complex_lt_lem_7 (L : PeriodPair) (w : ℂ) (m : ℤ) (hm : m ≠ 0)
    (hmw : (m : ℂ) * w ∈ L.lattice) : ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · rw [h] at hmw
    simpa using hmw
  · rw [h] at hmw
    have := neg_mem hmw
    simpa using this

theorem complex_lt_lem_4 (L : PeriodPair) (β : ℂ) (h_step_45916 : β ≠ 0)
    (h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (w : ℂ) (hw : β * w ∈ L.lattice) :
    ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h_step_48468 _ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (h_step_48468 _ L.ω₂_mem_lattice)
  have h1 : L.ω₁ ≠ 0 := aux_sym_8266.aux_sym_6392.PolyMatrixNs14.aux_ne_zero_lem_702 L
  have h2 : L.ω₂ ≠ 0 := by
    have := L.indep.ne_zero 1
    simpa using this
  have hq : β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ) = 0 := by
    have e : (β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ)) * (L.ω₁ * L.ω₂) = 0 := by
      push_cast
      linear_combination (-(c : ℂ) * L.ω₁) * hab + (-(β - (a : ℂ)) * L.ω₁) * hcd
    rcases mul_eq_zero.mp e with e | e
    · exact e
    · exact absurd e (mul_ne_zero h1 h2)
  have hn : ((a * d - b * c : ℤ) : ℂ) * w ∈ L.lattice := by
    have hm1 : ((a + d : ℤ) : ℂ) * (β * w) ∈ L.lattice := by
      have := Submodule.smul_mem L.lattice (a + d) hw
      rwa [zsmul_eq_mul] at this
    have aux_sym_3668 : β * (β * w) ∈ L.lattice := h_step_48468 _ hw
    have := sub_mem hm1 aux_sym_3668
    have e : ((a * d - b * c : ℤ) : ℂ) * w = ((a + d : ℤ) : ℂ) * (β * w) - β * (β * w) := by
      linear_combination w * hq
    rw [e]
    exact this
  by_cases aux_sym_1930 : a * d - b * c = 0
  · have hb : β = ((a + d : ℤ) : ℂ) := by
      have : β * (β - ((a + d : ℤ) : ℂ)) = 0 := by
        rw [aux_sym_1930] at hq
        push_cast at hq ⊢
        linear_combination hq
      rcases mul_eq_zero.mp this with e | e
      · exact absurd e h_step_45916
      · exact sub_eq_zero.mp e
    refine complex_lt_lem_7 L w (a + d) ?_ (by rw [← hb]; exact hw)
    intro h0
    apply h_step_45916
    rw [hb, h0]
    simp
  · exact complex_lt_lem_7 L w _ aux_sym_1930 hn

def complexDef_244 (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) : PeriodPair where
  ω₁ := s * L.ω₁
  ω₂ := s * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    refine LinearIndependent.pair_iff.mp L.indep a b ?_
    rw [Complex.real_smul, Complex.real_smul] at hab ⊢
    have e : s * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) = 0 := by
      rw [← hab]
      ring
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hs
    · exact e

theorem iff_of_complex_lem_115 (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    z ∈ (complexDef_244 L s hs).lattice ↔ s⁻¹ * z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    rw [← e]
    simp only [complexDef_244]
    field_simp
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    simp only [complexDef_244]
    have : z = s * (s⁻¹ * z) := by field_simp
    rw [this, ← e]
    ring

theorem eq_of_complex_lem_346 (l : ℂ) (L : PeriodPair) (h : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l) :
    L.g₂ = 4 * (aux_sym_8266.aux_decl_67 l ^ 2 / 3 - l) ∧
      L.g₃ = 4 * (aux_sym_8266.aux_decl_67 l ^ 3 / 27 - L.g₂ * aux_sym_8266.aux_decl_67 l / 12) := by
  have e := aux_sym_8266.aux_sym_6392.U.eq_of_complex_lem_876 L l h
  have aux_sym_755 := congrArg WeierstrassCurve.a₄ e
  have aux_sym_8197 := congrArg WeierstrassCurve.a₆ e
  simp only [aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29, aux_sym_8266.aux_sym_7379] at aux_sym_755 aux_sym_8197
  constructor
  · linear_combination (-4) * aux_sym_755
  · linear_combination (-4) * aux_sym_8197

theorem eq_of_ring_hom_complex_lem_39 (σ : ℂ →+* ℂ) (l : ℂ) (hσ : σ l = l) (L : PeriodPair)
    (h : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l) : σ L.g₂ = L.g₂ ∧ σ L.g₃ = L.g₃ := by
  obtain ⟨h2, h3⟩ := eq_of_complex_lem_346 l L h
  have ha : σ (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.aux_decl_67 l := by
    simp [aux_sym_8266.aux_decl_67, hσ]
  have e2 : σ L.g₂ = L.g₂ := by
    rw [h2]
    simp [map_div₀, ha, hσ, map_ofNat]
  refine ⟨e2, ?_⟩
  rw [h3]
  simp [map_div₀, ha, e2, map_ofNat]

theorem aux_eq_lem_2826 (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  unfold PeriodPair.g₂ PeriodPair.g₃
  rw [aux_sym_8266.aux_sym_6392.PolyMatrixNs14.aux_eq_lem_13395 L L' h 4, aux_sym_8266.aux_sym_6392.PolyMatrixNs14.aux_eq_lem_13395 L L' h 6]
  exact ⟨rfl, rfl⟩

theorem aux_lem_11931 (hG : auxDef_12234) : intermediateFieldRingHomComplexDef := by
  intro F l β hl h_step_17477 h_step_45916 L h_step_6521 h_step_48468 w hw σ hF
  have h_step_36291 : σ l = l := hF l hl
  have h_step_17872 : σ β = β := hF β h_step_17477
  have hbw : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  obtain ⟨N, hN, h_step_12667⟩ := complex_lt_lem_4 L β h_step_45916 h_step_48468 w hbw
  obtain ⟨L', hL'⟩ := aux_sym_8266.aux_sym_6392.AuxNs4934.complex_iff_lem_79 L w N hN h_step_12667
  have h_step_16919 : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 (σ l)) = aux_sym_8266.f (σ l) := by rw [h_step_36291]; exact h_step_6521
  obtain ⟨-, aux_sym_5181, -⟩ := complex_iff_lem_30 l L h_step_6521
  obtain ⟨-, h_step_42838, h_step_43175⟩ := complex_iff_lem_30 (σ l) L h_step_16919
  obtain ⟨w'', hw''⟩ := h_step_43175 (aux_decl_699 σ l (complexDef_307 L l w))
  have h_step_25270 : (N : ℂ) * w'' ∈ L.lattice := by
    rw [← h_step_42838, aux_lem_13086 (σ l) L h_step_16919 N w'', hw'', ← map_nsmul, ← aux_lem_13086 l L h_step_6521 N w,
      (aux_sym_5181 _).2 h_step_12667, map_zero]
  obtain ⟨L'', h_step_21556⟩ := aux_sym_8266.aux_sym_6392.AuxNs4934.complex_iff_lem_79 L w'' N hN h_step_25270
  obtain ⟨e2, aux_sym_7858⟩ := hG σ l L L h_step_6521 h_step_16919 w N hN h_step_12667 L' hL' w'' hw'' L'' h_step_21556
  have hb' : β⁻¹ ≠ 0 := inv_ne_zero h_step_45916
  have h_step_47151 : L'.lattice = (complexDef_244 L β⁻¹ hb').lattice := by
    ext z
    rw [hL' z, iff_of_complex_lem_115, inv_inv, ← hw z]
  obtain ⟨f2, aux_sym_2616⟩ := aux_eq_lem_2826 L' _ h_step_47151
  obtain ⟨s2, aux_sym_7098⟩ := aux_sym_8266.aux_sym_6392.aux_lem_6286 L (complexDef_244 L β⁻¹ hb') β⁻¹ hb' rfl rfl
  obtain ⟨t2, aux_sym_9222⟩ := eq_of_ring_hom_complex_lem_39 σ l h_step_36291 L h_step_6521
  have h_step_6662 : L''.lattice = L'.lattice := by
    refine aux_sym_1422.J.aux_lem_2451 L'' L' ?_ ?_
    · rw [e2, f2, s2, map_mul, map_pow, map_inv₀, map_inv₀, h_step_17872, t2]
    · rw [aux_sym_7858, aux_sym_2616, aux_sym_7098, map_mul, map_pow, map_inv₀, map_inv₀, h_step_17872, aux_sym_9222]
  have h_step_14056 : w'' ∈ L'.lattice := by
    rw [← h_step_6662]
    exact (h_step_21556 w'').2 ⟨1, by simp⟩
  obtain ⟨k, hk⟩ := (hL' w'').1 h_step_14056
  rw [eq_of_ring_hom_complex_lem_47 σ l (hF l hl) L (complexDef_307 L l w) w'' hw''.symm]
  obtain ⟨aux_sym_1264, -, -⟩ := complex_iff_lem_30 l L h_step_6521
  have e : w'' = (k : ℂ) * w + (w'' - (k : ℂ) * w) := by ring
  rw [e, aux_sym_1264, complex_eq_lem_12 l L h_step_6521, (aux_sym_5181 _).2 hk, add_zero]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩

end

end aux_sym_1422.G.AuxNs4928

namespace aux_sym_1422.G

theorem aux_lem_17008 (hG : auxDef_12234) : intermediateFieldRingHomComplexDef := AuxNs4928.aux_lem_11931 hG

end aux_sym_1422.G
