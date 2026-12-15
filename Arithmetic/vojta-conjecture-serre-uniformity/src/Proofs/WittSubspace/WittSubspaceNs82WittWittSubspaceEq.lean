module
public import Proofs.WittSubspace.WittSubspaceNs82FieldMvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82

open PlacedTensorLiouville Polynomial

namespace WittSubspaceWittNs4

section WittSubspaceWeightsNs4

variable {R : Type} [CommRing R] {q : ℕ}

theorem witt_subspace_eq_of_mvpoly_poly_lem_90 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h

theorem mvpoly_poly_supp_mem_lem_24 {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) : d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1

theorem poly_supp_mem_of_mvpoly_lem_18 (G : MvPolynomial (Fin 2) R) :
    polyMvpolyPolyDef_2 G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [polyMvpolyPolyDef_2, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]

theorem coeff_eq_of_mvpoly_poly_lem_250 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (polyMvpolyPolyDef_2 G).coeff (d 1) = G.coeff d := by
  rw [poly_supp_mem_of_mvpoly_lem_18, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb supp_coeff_le_of_mvpoly_poly_lem_80
    by_cases h1 : d 1 = b 1
    · exact absurd (mvpoly_poly_supp_mem_lem_24 (by rw [witt_subspace_eq_of_mvpoly_poly_lem_90 hG
                            (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) supp_coeff_le_of_mvpoly_poly_lem_80
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem coeff_eq_zero_of_mvpoly_poly_lem_12 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (polyMvpolyPolyDef_2 G).coeff j = 0 := by
  rw [poly_supp_mem_of_mvpoly_lem_18, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := witt_subspace_eq_of_mvpoly_poly_lem_90 hG (MvPolynomial.mem_support_iff.1 hb)
  have coeff_ne_zero_of_val_lem : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, coeff_ne_zero_of_val_lem]

theorem coeff_eq_of_mvpoly_poly_lem_396 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (polyMvpolyPolyDef_2 G).coeff q = coeffSumDef_4 G 0 1 := by
  have h := coeff_eq_of_mvpoly_poly_lem_250 hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, coeffSumDef_4, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb supp_coeff_le_of_mvpoly_poly_lem_80
    have hsum := witt_subspace_eq_of_mvpoly_poly_lem_90 hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => supp_coeff_le_of_mvpoly_poly_lem_80 (mvpoly_poly_supp_mem_lem_24 (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem witt_subspace_eq_of_mvpoly_poly_lem_28 {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : polyMvpolyPolyDef_2 G = polyMvpolyPolyDef_2 H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← coeff_eq_of_mvpoly_poly_lem_250 hG d hd, ← coeff_eq_of_mvpoly_poly_lem_250 hH d hd, h]
  · have h_ne_zero_hyp_1506 : G.coeff d = 0 := by
      by_contra h'; exact hd (witt_subspace_eq_of_mvpoly_poly_lem_90 hG h')
    have h_ne_zero_hyp_280 : H.coeff d = 0 := by
      by_contra h'; exact hd (witt_subspace_eq_of_mvpoly_poly_lem_90 hH h')
    rw [h_ne_zero_hyp_1506, h_ne_zero_hyp_280]

theorem nat_deg_eq_of_mvpoly_poly_lem_18 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : coeffSumDef_4 G 0 1 ≠ 0) : (polyMvpolyPolyDef_2 G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [coeff_eq_of_mvpoly_poly_lem_396 hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => coeff_eq_zero_of_mvpoly_poly_lem_12 hG hN

theorem mvpoly_poly_prod_prop_lem (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp

theorem mvpoly_poly_prod_eq_lem_22 (c : R) (θ : Fin q → R) :
    polyMvpolyPolyDef_2 (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [polyMvpolyPolyDef_2, map_prod, Polynomial.algebraMap_eq]

end WittSubspaceWeightsNs4

section Witt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem witt_ideal_coeff_iff_lem (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _

theorem witt_coeff_eq_zero_of_deriv_lem (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have h_step_hyp_18768 : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, h_supp_subset_hyp_14⟩ := HenselianRing.is_henselian _ h_step_hyp_18768 (WittVector.teichmuller p a) (by
      rw [witt_ideal_coeff_iff_lem, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha, mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (witt_ideal_coeff_iff_lem p _).1 h_supp_subset_hyp_14
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e

end Witt

end WittSubspaceWittNs4

open WittSubspaceWittNs4

theorem witt_subspace_eq_lem_310 : WittSubspaceWittNs4 := by
  intro p _ q G _ hG hg h_step_hyp_61374 u w hΔ hrel
  classical
  set f := polyMvpolyPolyDef_2 G with h_step_hyp_24744
  set φ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p) →+* MatrixLinearNs370.AlgClosureLoc6 p := WittVector.constantCoeff
  have hg0 : coeffSumDef_4 G 0 1 ≠ 0 := hg.ne_zero
  have IsPolyCoeffNatDegLePred6 : f.natDegree = q := nat_deg_eq_of_mvpoly_poly_lem_18 hG hg0
  have hlead : f.leadingCoeff = coeffSumDef_4 G 0 1 := by
    rw [leadingCoeff, IsPolyCoeffNatDegLePred6, h_step_hyp_24744, coeff_eq_of_mvpoly_poly_lem_396 hG]
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (coeffSumDef_4 G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have h_nat_deg_hyp_40 : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), IsPolyCoeffNatDegLePred6]
  have hc : φ h_step_hyp_61374 ≠ 0 := (hΔ.map φ).ne_zero
  have h_step_hyp_40868 : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ h_step_hyp_61374) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ h_step_hyp_61374)⁻¹ * u.map φ, Polynomial.C (φ h_step_hyp_61374)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ h_step_hyp_61374)⁻¹ * u.map φ * fb + Polynomial.C (φ h_step_hyp_61374)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ h_step_hyp_61374)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [h_step_hyp_40868, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := MatrixLinearNs370.AlgClosureLoc6 p) (B := MatrixLinearNs370.AlgClosureLoc6 p) (p := fb)
    simpa [aroots, h_nat_deg_hyp_40] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → MatrixLinearNs370.AlgClosureLoc6 p := fun v => (e.symm v : MatrixLinearNs370.AlgClosureLoc6 p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have h_ne_zero_hyp_596 : fb ≠ 0 := fun h => by simp [h] at h_nat_deg_hyp_40; omega
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots h_ne_zero_hyp_596).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have diff_deriv_eq_lem_12 : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) h_step_hyp_40868
    simp only [eval_add, eval_mul, witt_subspace_prop_of_mvpoly_poly_lem_138 v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    witt_coeff_eq_zero_of_deriv_lem p f (by rw [hlead]; exact hg) (a v) (witt_subspace_prop_of_mvpoly_poly_lem_138 v) (diff_deriv_eq_lem_12 v)
  choose θ h_norm_le_hyp_48 h_step_hyp_3008 using hL
  have h_ne_zero_hyp_2022 : (fun v => (θ v).coeff 0) = a := funext h_step_hyp_3008
  have h_inj_hyp_156 : Function.Injective θ := fun v v' h => ha (by rw [← h_step_hyp_3008, ← h_step_hyp_3008, h])
  refine ⟨θ, by rw [h_ne_zero_hyp_2022]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map h_inj_hyp_156 Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots core_arithmetic_eq_zero_lem_46).2 (h_norm_le_hyp_48 v)
  have h_step_hyp_55248 : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [h_step_hyp_55248, ← IsPolyCoeffNatDegLePred6]; exact card_roots' f)
  have hfac : f = Polynomial.C (coeffSumDef_4 G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, h_step_hyp_55248, IsPolyCoeffNatDegLePred6])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine witt_subspace_eq_of_mvpoly_poly_lem_28 hG (mvpoly_poly_prod_prop_lem _ θ) ?_
  rw [mvpoly_poly_prod_eq_lem_22, ← h_step_hyp_24744]
  exact hfac

end Arithmetic2.WittSubspaceNs82
