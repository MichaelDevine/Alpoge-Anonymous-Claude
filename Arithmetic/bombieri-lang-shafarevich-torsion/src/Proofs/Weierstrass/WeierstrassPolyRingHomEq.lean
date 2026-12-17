import Mathlib
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField4
import Proofs.Weierstrass.WeierstrassPolyMatrixIff
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs818

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem coeff_eq_of_complex_lem_3 (L : PeriodPair) (c : ℂ) :
    (aux_sym_8266.aux_sym_6392.aux_sym_1134 L c).coeff 1 = c ^ 2 / 3 - L.g₂ / 4 ∧
      (aux_sym_8266.aux_sym_6392.aux_sym_1134 L c).coeff 0 = c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 := by
  have e : aux_sym_8266.aux_sym_6392.aux_sym_1134 L c = X ^ 3 + C (3 * (c / 3)) * X ^ 2 +
      C (3 * (c / 3) ^ 2 - L.g₂ / 4) * X +
      C ((c / 3) ^ 3 - (c / 3) * (L.g₂ / 4) - L.g₃ / 4) := by
    simp only [aux_sym_8266.aux_sym_6392.aux_sym_1134, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have k : ∀ a b d : ℂ, (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 1 = b ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 0 = d := fun a b d => by
    constructor <;> simp [coeff_X, coeff_C, coeff_X_pow]
  rw [e, (k _ _ _).1, (k _ _ _).2]
  constructor <;> ring

theorem eq_of_complex_lem_346 (σ : ℂ →+* ℂ) (L L' : PeriodPair) (c : ℂ)
    (h : aux_sym_8266.aux_sym_6392.aux_sym_1134 L' (σ c) = (aux_sym_8266.aux_sym_6392.aux_sym_1134 L c).map σ) :
    L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) h
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) h
  simp only [coeff_map, (coeff_eq_of_complex_lem_3 L c).1, (coeff_eq_of_complex_lem_3 L c).2, (coeff_eq_of_complex_lem_3 L' (σ c)).1,
    (coeff_eq_of_complex_lem_3 L' (σ c)).2, map_sub, map_div₀, map_pow, map_mul, map_ofNat] at h1 h0
  have e2 : L'.g₂ = σ L.g₂ := by linear_combination (-4) * h1
  refine ⟨e2, ?_⟩
  rw [e2] at h0
  linear_combination (-4) * h0

theorem eq_of_complex_lem_421 (l : ℂ) (L L' : PeriodPair) (hc : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l) (w : ℂ)
    (hL' : complexDef_321 L L' w) :
    aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_26 L L' (aux_sym_8266.aux_decl_67 l) (aux_sym_8266.aux_sym_7379 l) = AddSubgroup.zmultiples (complexDef_307 L l w) := by
  obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := aux_sym_8266.aux_sym_6392.AuxNs5462.complex_iff_lem_27 l L hc
  have hk : ∀ k : ℤ, complexDef_307 L l ((k : ℂ) * w) = k • complexDef_307 L l w := by
    intro k
    have := map_zsmul (aux_sym_8266.aux_sym_6392.AuxNs5462.auxDef_6574 l L aux_sym_1264) k w
    rw [zsmul_eq_mul] at this
    exact this
  rw [aux_sym_8266.aux_sym_6392.AuxNs5462.eq_of_complex_lem_51 l L L' aux_sym_1264]
  ext T
  rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk'⟩ := (hL' z).1 hz
    refine ⟨k, ?_⟩
    have e : z = (z - (k : ℂ) * w) + (k : ℂ) * w := by ring
    change k • complexDef_307 L l w = aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L (aux_sym_8266.aux_decl_67 l) (aux_sym_8266.aux_sym_7379 l) z
    rw [e, aux_sym_1264, (aux_sym_5181 _).2 hk', zero_add]
    exact (hk k).symm
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℂ) * w, (hL' _).2 ⟨k, by simp⟩, ?_⟩
    exact hk k

theorem of_complex_lem_925 (l : ℂ) (L : PeriodPair) (hc : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l) (w : ℂ)
    (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) : IsOfFinAddOrder (complexDef_307 L l w) := by
  obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := aux_sym_8266.aux_sym_6392.AuxNs5462.complex_iff_lem_27 l L hc
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN, ?_⟩
  have := map_nsmul (aux_sym_8266.aux_sym_6392.AuxNs5462.auxDef_6574 l L aux_sym_1264) N w
  rw [nsmul_eq_mul] at this
  change N • aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L (aux_sym_8266.aux_decl_67 l) (aux_sym_8266.aux_sym_7379 l) w = 0
  rw [← (aux_sym_5181 _).2 hw]
  exact this.symm

theorem aux_lem_12236 : aux_sym_1422.G.auxDef_12234 := by
  intro σ l L aux_sym_899 hc hs w N hN hw L' hL' w'' hw'' L'' h_step_21556
  have h_step_41376 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h_step_3799 : aux_sym_899.lattice ≤ L''.lattice := fun z hz => (h_step_21556 z).2 ⟨0, by simpa using hz⟩
  have h1 := aux_sym_8266.aux_sym_6392.aux_lem_22098 l L L' hc h_step_41376
  have h2 := aux_sym_8266.aux_sym_6392.aux_lem_22098 (σ l) aux_sym_899 L'' hs h_step_3799
  rw [eq_of_complex_lem_421 l L L' hc w hL'] at h1
  rw [eq_of_complex_lem_421 (σ l) aux_sym_899 L'' hs w'' h_step_21556, hw'', ← AddMonoidHom.map_zmultiples] at h2
  have : Finite (AddSubgroup.zmultiples (complexDef_307 L l w)) :=
    (of_complex_lem_925 l L hc w N hN hw).finite_zmultiples
  have aux_sym_6589 := (aux_sym_8266.F.aux_lem_32996 ℂ ℂ σ l (aux_decl_699 σ l) (eq_of_ring_hom_complex_lem_103 σ l)
    (AddSubgroup.zmultiples (complexDef_307 L l w))).2.2.2.2
  have ha : aux_sym_8266.aux_decl_67 (σ l) = σ (aux_sym_8266.aux_decl_67 l) := by simp [aux_sym_8266.aux_decl_67]
  refine eq_of_complex_lem_346 σ L' L'' (aux_sym_8266.aux_decl_67 l) ?_
  rw [← ha, h2, h1]
  convert aux_sym_6589 using 2

end

end aux_sym_1422.G.AuxNs818

namespace aux_sym_1422.G

theorem aux_lem_6662 : auxDef_12234 := AuxNs818.aux_lem_12236

end aux_sym_1422.G
