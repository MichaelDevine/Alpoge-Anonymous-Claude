module
public import Foundations.MvPolynomial.MvpolyPolyAlgHomEq

@[expose] public section

noncomputable section
namespace aux_sym_6310
namespace AuxNs5078
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def aux_sym_7699 (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def aux_sym_5344 (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (aux_sym_7699 y).toRingEquiv.toRingHom

theorem ne_of_mvpoly_lem (y : σ) (P : MvPolynomial σ k) :
    aux_sym_5344 y P = (aux_sym_7699 y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl

theorem mvpoly_poly_eq_lem_49 (y : σ) : aux_sym_5344 y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [ne_of_mvpoly_lem, aux_sym_7699]

theorem mvpoly_poly_eq_lem_40 {y u : σ} (h : u ≠ y) : aux_sym_5344 y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [ne_of_mvpoly_lem, aux_sym_7699, Equiv.optionSubtypeNe_symm_of_ne h]

theorem aux_sym_5429 (y : σ) (a : k) : aux_sym_5344 y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [ne_of_mvpoly_lem, aux_sym_7699]

theorem coeff_finsupp_eq_zero_of_mvpoly_lem_2 (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((aux_sym_5344 y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  classical
  rw [ne_of_mvpoly_lem, Polynomial.coeff_map]
  split_ifs with hb
  · have hsub : (↑b.support : Set σ) ⊆ Set.range (Subtype.val : {u // u ≠ y} → σ) := by
      intro u hu
      refine ⟨⟨u, ?_⟩, rfl⟩
      rintro rfl; exact (Finsupp.mem_support_iff.mp hu) hb
    set d := Finsupp.comapDomain (Subtype.val : {u // u ≠ y} → σ) b
      Subtype.val_injective.injOn with aux_sym_6653
    have hd : Finsupp.mapDomain Subtype.val d = b :=
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hsub
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hd, coeff_rename_mapDomain _ Subtype.val_injective, hd]
    simp only [aux_sym_7699, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [optionEquivLeft_coeff_coeff]
    have : d.optionElim i =
        Finsupp.mapDomain (Equiv.optionSubtypeNe y).symm (b + Finsupp.single y i) := by
      ext o
      rw [Finsupp.mapDomain_equiv_apply]
      cases o with
      | none => simp [hb]
      | some u => simp [aux_sym_6653, Ne.symm u.2]
    rw [this, coeff_rename_mapDomain _ (Equiv.injective _)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [coeff_rename_eq_zero]
    intro d hd
    exfalso; apply hb
    rw [← hd, Finsupp.mapDomain_of_notMem_range]
    simp

theorem finsupp_eq_zero_of_mvpoly_coeff_lem {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((aux_sym_5344 y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [mem_support_iff, coeff_finsupp_eq_zero_of_mvpoly_lem_2] at hb
  split_ifs at hb with h
  · exact ⟨h, mem_support_iff.mpr hb⟩
  · exact absurd rfl hb

omit [DecidableEq σ] in
theorem finsupp_eq_lem_170 (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem coeff_of_mvpoly_lem_16 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : AuxNs5760 w N P) (i : ℕ) :
    AuxNs5760 w (N - i * w y) ((aux_sym_5344 y P).coeff i) := by
  intro b hb
  have h1 := h _ (finsupp_eq_zero_of_mvpoly_coeff_lem hb).2
  rw [finsupp_eq_lem_170] at h1
  omega

theorem coeff_of_mvpoly_lem_11 {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : AuxNs3256 w s P) (i : ℕ) :
    AuxNs3256 w (s - i * w y) ((aux_sym_5344 y P).coeff i) := by
  intro b hb
  have h1 := h _ (finsupp_eq_zero_of_mvpoly_coeff_lem hb).2
  rw [finsupp_eq_lem_170] at h1
  omega

theorem poly_le_of_mvpoly_lem_19 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : AuxNs5760 w N P) :
    (aux_sym_5344 y P).natDegree * w y ≤ N := by
  by_cases h0 : aux_sym_5344 y P = 0
  · simp [h0]
  have hl : (aux_sym_5344 y P).coeff (aux_sym_5344 y P).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.mp hl
  rw [← mem_support_iff] at hb
  have h1 := h _ (finsupp_eq_zero_of_mvpoly_coeff_lem hb).2
  rw [finsupp_eq_lem_170] at h1
  omega

theorem coeff_lt_of_mvpoly_lem_2 {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (aux_sym_5344 y P).coeff i ∈ supported k {v | rk v < l} := by
  classical
  rw [mem_supported] at hP ⊢
  intro u hu
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu
  obtain ⟨b, hb, aux_sym_1520⟩ := hu
  obtain ⟨hby, hb2⟩ := finsupp_eq_zero_of_mvpoly_coeff_lem hb
  have huy : u ≠ y := by rintro rfl; exact (Finsupp.mem_support_iff.mp aux_sym_1520) hby
  have : u ∈ P.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, hb2, ?_⟩
    rw [Finsupp.mem_support_iff] at aux_sym_1520 ⊢
    simp [Ne.symm huy, aux_sym_1520]
  have h2 : rk u < l + 1 := hP this
  have h3 : rk u ≠ l := fun h => huy (hrk (h.trans hy.symm))
  show rk u < l
  omega

theorem poly_eq_of_mvpoly_lem_21 {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : aux_sym_5344 y c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨c', rfl⟩ := hc
  have : (aux_sym_5344 y).comp (rename ((↑) : s → σ)).toRingHom =
      (Polynomial.C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).comp (rename ((↑) : s → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [aux_sym_5429]
    · intro u
      have hu : (u : σ) ≠ y := fun h => hy (h ▸ u.2)
      simp [mvpoly_poly_eq_lem_40 hu]
  exact congrArg (fun f => f c') this

theorem poly_eq_of_mvpoly_lem_3 (y : σ) (P : MvPolynomial σ k) :
    (aux_sym_5344 y P).natDegree = (aux_sym_7699 y P).natDegree := by
  rw [ne_of_mvpoly_lem]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _

end AuxNs5078
end aux_sym_6310
