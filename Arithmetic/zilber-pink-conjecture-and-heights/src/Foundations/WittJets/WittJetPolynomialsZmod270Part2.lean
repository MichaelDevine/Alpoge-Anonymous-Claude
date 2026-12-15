module
public import Foundations.WittJets.WittJetPolynomialsWittSubspaceEqPart3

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
  simp [polynomial_rings_ne_of_mvpoly_poly_lem, zmodDef_270, optionEquivLeft_X_none]
theorem mvpoly_poly_eq_lem_1080 {y u : σ} (h : u ≠ y) : mvpolyPolyDef_720 y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [polynomial_rings_ne_of_mvpoly_poly_lem, zmodDef_270, h, optionEquivLeft_X_some]
theorem mvpoly_poly_coeff_eq_zero_lem_48 (y : σ) (a : k) : mvpolyPolyDef_720 y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [polynomial_rings_ne_of_mvpoly_poly_lem, zmodDef_270, optionEquivLeft_C]
theorem coeff_eq_zero_of_mvpoly_poly_lem_40 (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((mvpolyPolyDef_720 y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  rw [polynomial_rings_ne_of_mvpoly_poly_lem, Polynomial.coeff_map]
  change (rename Subtype.val ((optionEquivLeft k _
    (rename (Equiv.optionSubtypeNe y).symm P)).coeff i)).coeff b = _
  have hr : y ∉ Set.range (Subtype.val : {u // u ≠ y} → σ) := by simp
  split_ifs with hb
  · let b' : {u // u ≠ y} →₀ ℕ := b.subtypeDomain (· ≠ y)
    have e1 : b = b'.mapDomain Subtype.val := by
      ext v
      by_cases core_arithmetic_eq_lem_15176 : v = y
      · rw [core_arithmetic_eq_lem_15176, hb, Finsupp.mapDomain_notin_range _ _ hr]
      · exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective b' ⟨v, core_arithmetic_eq_lem_15176⟩).symm
    have e2 : b'.optionElim i =
        (b + Finsupp.single y i).mapDomain (Equiv.optionSubtypeNe y).symm := by
      ext (_ | u) <;> rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
      · simp [hb]
      · simp [b', Finsupp.single_apply, Ne.symm u.2]
    conv_lhs => rw [e1]
    rw [coeff_rename_mapDomain _ Subtype.val_injective, optionEquivLeft_coeff_coeff, e2,
      coeff_rename_mapDomain _ (Equiv.injective _)]
  · refine coeff_rename_eq_zero _ _ _ fun u hu => absurd ?_ hb
    rw [← hu, Finsupp.mapDomain_notin_range _ _ hr]
theorem supp_eq_zero_of_mvpoly_poly_lem_2 {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((mvpolyPolyDef_720 y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, coeff_eq_zero_of_mvpoly_poly_lem_40] at hb
  split_ifs at hb with h
  · exact ⟨h, MvPolynomial.mem_support_iff.2 hb⟩
  · exact absurd rfl hb
omit [DecidableEq σ] in
theorem witt_subspace_eq_lem_3288 (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [Finsupp.weight_apply, Finsupp.sum_add_index', add_mul, Finsupp.sum_single_index]
theorem coeff_prop_of_mvpoly_poly_lem_44 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : PolynomialRingsNs1934 w N P) (i : ℕ) :
    PolynomialRingsNs1934 w (N - i * w y) ((mvpolyPolyDef_720 y P).coeff i) := by
  intro b hb
  have := h _ (supp_eq_zero_of_mvpoly_poly_lem_2 hb).2
  rw [witt_subspace_eq_lem_3288] at this
  omega
theorem coeff_prop_of_mvpoly_poly_lem_28 {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : PolynomialRingsNs1090 w s P) (i : ℕ) :
    PolynomialRingsNs1090 w (s - i * w y) ((mvpolyPolyDef_720 y P).coeff i) := by
  intro b hb
  have := h _ (supp_eq_zero_of_mvpoly_poly_lem_2 hb).2
  rw [witt_subspace_eq_lem_3288] at this
  omega
theorem nat_deg_le_of_mvpoly_poly_lem_42 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : PolynomialRingsNs1934 w N P) :
    (mvpolyPolyDef_720 y P).natDegree * w y ≤ N := by
  by_cases h0 : mvpolyPolyDef_720 y P = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := ne_zero_iff.1 (Polynomial.leadingCoeff_ne_zero.2 h0)
  have := h _ (supp_eq_zero_of_mvpoly_poly_lem_2 (i := (mvpolyPolyDef_720 y P).natDegree) (MvPolynomial.mem_support_iff.2 hb)).2
  rw [witt_subspace_eq_lem_3288] at this
  omega
theorem supp_coeff_lt_of_mvpoly_poly_lem_2 {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (mvpolyPolyDef_720 y P).coeff i ∈ supported k {v | rk v < l} := by
  rw [mem_supported] at hP ⊢
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨b, hb, hvb⟩ := (mem_vars_iff_mem_support v).1 core_arithmetic_eq_lem_15176
  obtain ⟨hby, hbs⟩ := supp_eq_zero_of_mvpoly_poly_lem_2 hb
  have hbv : b v ≠ 0 := Finsupp.mem_support_iff.1 hvb
  have h_step_hyp_914 : rk v < l + 1 := hP ((mem_vars_iff_mem_support v).2
    ⟨_, hbs, Finsupp.mem_support_iff.2 (by simp [hbv])⟩)
  have : rk v ≠ l := fun e => hbv (hrk (e.trans hy.symm) ▸ hby)
  show rk v < l
  omega
theorem poly_eq_of_mvpoly_lem_132 {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : mvpolyPolyDef_720 y c = Polynomial.C c := by
  have hz : ∀ d : σ →₀ ℕ, d y ≠ 0 → c.coeff d = 0 := fun d hd => by
    by_contra coeff_ne_zero_of_val_lem
    exact hy (mem_supported.1 hc ((mem_vars_iff_mem_support y).2
      ⟨d, MvPolynomial.mem_support_iff.2 coeff_ne_zero_of_val_lem, Finsupp.mem_support_iff.2 hd⟩))
  ext n b : 2
  rw [coeff_eq_zero_of_mvpoly_poly_lem_40, Polynomial.coeff_C]
  by_cases h : b y = 0 <;> by_cases hn : n = 0 <;> simp [h, hn, hz]
theorem nat_deg_eq_of_mvpoly_poly_lem (y : σ) (P : MvPolynomial σ k) :
    (mvpolyPolyDef_720 y P).natDegree = (zmodDef_270 y P).natDegree := by
  rw [polynomial_rings_ne_of_mvpoly_poly_lem]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _
end PolynomialRingsNs1714
end WittJetPolynomials
