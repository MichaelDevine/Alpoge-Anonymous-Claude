module
public import Foundations.WittJets.WittJetPolynomialsWittSubspaceEq

@[expose] public section

noncomputable section
namespace WittJetPolynomials
namespace PolynomialRingsNs1714
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def zmodDef_270 (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def mvpolyPolyDef_720 (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (zmodDef_270 y).toRingEquiv.toRingHom

theorem polynomial_rings_ne_of_mvpoly_poly_lem (y : σ) (P : MvPolynomial σ k) :
    mvpolyPolyDef_720 y P = (zmodDef_270 y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl

theorem mvpoly_poly_ne_lem_16 (y : σ) : mvpolyPolyDef_720 y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [polynomial_rings_ne_of_mvpoly_poly_lem, zmodDef_270]

theorem mvpoly_poly_eq_lem_1080 {y u : σ} (h : u ≠ y) : mvpolyPolyDef_720 y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [polynomial_rings_ne_of_mvpoly_poly_lem, zmodDef_270, Equiv.optionSubtypeNe_symm_of_ne h]

theorem mvpoly_poly_coeff_eq_zero_lem_48 (y : σ) (a : k) : mvpolyPolyDef_720 y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [polynomial_rings_ne_of_mvpoly_poly_lem, zmodDef_270]

theorem coeff_eq_zero_of_mvpoly_poly_lem_40 (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((mvpolyPolyDef_720 y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  classical
  rw [polynomial_rings_ne_of_mvpoly_poly_lem, Polynomial.coeff_map]
  split_ifs with hb
  · have hsub : (↑b.support : Set σ) ⊆ Set.range (Subtype.val : {u // u ≠ y} → σ) := by
      intro u hu
      refine ⟨⟨u, ?_⟩, rfl⟩
      rintro rfl; exact (Finsupp.mem_support_iff.mp hu) hb
    set d := Finsupp.comapDomain (Subtype.val : {u // u ≠ y} → σ) b
      Subtype.val_injective.injOn with core_arithmetic_exists_lem_828
    have hd : Finsupp.mapDomain Subtype.val d = b :=
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hsub
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hd, coeff_rename_mapDomain _ Subtype.val_injective, hd]
    simp only [zmodDef_270, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [optionEquivLeft_coeff_coeff]
    have : d.optionElim i =
        Finsupp.mapDomain (Equiv.optionSubtypeNe y).symm (b + Finsupp.single y i) := by
      ext o
      rw [Finsupp.mapDomain_equiv_apply]
      cases o with
      | none => simp [hb]
      | some u => simp [core_arithmetic_exists_lem_828, Ne.symm u.2]
    rw [this, coeff_rename_mapDomain _ (Equiv.injective _)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [coeff_rename_eq_zero]
    intro d hd
    exfalso; apply hb
    rw [← hd, Finsupp.mapDomain_of_notMem_range]
    simp

theorem supp_eq_zero_of_mvpoly_poly_lem_2 {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((mvpolyPolyDef_720 y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [mem_support_iff, coeff_eq_zero_of_mvpoly_poly_lem_40] at hb
  split_ifs at hb with h
  · exact ⟨h, mem_support_iff.mpr hb⟩
  · exact absurd rfl hb

omit [DecidableEq σ] in
theorem witt_subspace_eq_lem_3288 (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem coeff_prop_of_mvpoly_poly_lem_44 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : PolynomialRingsNs1934 w N P) (i : ℕ) :
    PolynomialRingsNs1934 w (N - i * w y) ((mvpolyPolyDef_720 y P).coeff i) := by
  intro b hb
  have h1 := h _ (supp_eq_zero_of_mvpoly_poly_lem_2 hb).2
  rw [witt_subspace_eq_lem_3288] at h1
  omega

theorem coeff_prop_of_mvpoly_poly_lem_28 {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : PolynomialRingsNs1090 w s P) (i : ℕ) :
    PolynomialRingsNs1090 w (s - i * w y) ((mvpolyPolyDef_720 y P).coeff i) := by
  intro b hb
  have h1 := h _ (supp_eq_zero_of_mvpoly_poly_lem_2 hb).2
  rw [witt_subspace_eq_lem_3288] at h1
  omega

theorem nat_deg_le_of_mvpoly_poly_lem_42 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : PolynomialRingsNs1934 w N P) :
    (mvpolyPolyDef_720 y P).natDegree * w y ≤ N := by
  by_cases h0 : mvpolyPolyDef_720 y P = 0
  · simp [h0]
  have hl : (mvpolyPolyDef_720 y P).coeff (mvpolyPolyDef_720 y P).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.mp hl
  rw [← mem_support_iff] at hb
  have h1 := h _ (supp_eq_zero_of_mvpoly_poly_lem_2 hb).2
  rw [witt_subspace_eq_lem_3288] at h1
  omega

theorem supp_coeff_lt_of_mvpoly_poly_lem_2 {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (mvpolyPolyDef_720 y P).coeff i ∈ supported k {v | rk v < l} := by
  classical
  rw [mem_supported] at hP ⊢
  intro u hu
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu
  obtain ⟨b, hb, combinatoricsGraphDef_132⟩ := hu
  obtain ⟨hby, hb2⟩ := supp_eq_zero_of_mvpoly_poly_lem_2 hb
  have huy : u ≠ y := by rintro rfl; exact (Finsupp.mem_support_iff.mp combinatoricsGraphDef_132) hby
  have : u ∈ P.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, hb2, ?_⟩
    rw [Finsupp.mem_support_iff] at combinatoricsGraphDef_132 ⊢
    simp [Ne.symm huy, combinatoricsGraphDef_132]
  have h2 : rk u < l + 1 := hP this
  have h3 : rk u ≠ l := fun h => huy (hrk (h.trans hy.symm))
  show rk u < l
  omega

theorem poly_eq_of_mvpoly_lem_132 {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : mvpolyPolyDef_720 y c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨c', rfl⟩ := hc
  have : (mvpolyPolyDef_720 y).comp (rename ((↑) : s → σ)).toRingHom =
      (Polynomial.C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).comp (rename ((↑) : s → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [mvpoly_poly_coeff_eq_zero_lem_48]
    · intro u
      have hu : (u : σ) ≠ y := fun h => hy (h ▸ u.2)
      simp [mvpoly_poly_eq_lem_1080 hu]
  exact congrArg (fun f => f c') this

theorem nat_deg_eq_of_mvpoly_poly_lem (y : σ) (P : MvPolynomial σ k) :
    (mvpolyPolyDef_720 y P).natDegree = (zmodDef_270 y P).natDegree := by
  rw [polynomial_rings_ne_of_mvpoly_poly_lem]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _

end PolynomialRingsNs1714
end WittJetPolynomials
