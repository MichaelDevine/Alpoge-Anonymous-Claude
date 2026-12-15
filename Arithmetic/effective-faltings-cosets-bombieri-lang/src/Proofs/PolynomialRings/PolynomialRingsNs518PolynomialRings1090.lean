module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsNs1416
public import Proofs.PolynomialRings.PolynomialRingsNs518MvpolyPolyEq

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open MvPolynomial

namespace PolynomialRingsNs214

variable {F : Type} [Field F] {δ : ℕ}

def polynomialRingsDef_1090 (δ : ℕ) (i : Fin (δ + 1)) : Fin 2 →₀ ℕ := Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (δ - i)

theorem polynomial_rings_eq_lem_2246 (i : Fin (δ + 1)) : polynomialRingsDef_1090 δ i 0 = i := by simp [polynomialRingsDef_1090]

theorem inj_eq_lem_430 (i : Fin (δ + 1)) : polynomialRingsDef_1090 δ i 1 = δ - i := by simp [polynomialRingsDef_1090]

theorem inj_eq_lem_474 : Function.Injective (polynomialRingsDef_1090 δ) := by
  intro i j h
  have h0 := congrArg (fun m => m 0) h
  simp only [polynomial_rings_eq_lem_2246] at h0
  exact Fin.ext h0

theorem polynomial_rings_exists_of_mvpoly_poly_lem_100 {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    {m : Fin 2 →₀ ℕ} (hm : p.coeff m ≠ 0) : ∃ i, polynomialRingsDef_1090 δ i = m := by
  have h := hp hm
  have h2 : m 0 + m 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  refine ⟨⟨m 0, by omega⟩, ?_⟩
  ext j
  fin_cases j <;> simp [polynomialRingsDef_1090]; omega

def mvpolyPolyCoeffDef_10 (c : Fin (δ + 1) → F) : MvPolynomial (Fin 2) F := ∑ i, monomial (polynomialRingsDef_1090 δ i) (c i)

theorem coeff_eq_lem_478 (c : Fin (δ + 1) → F) (i : Fin (δ + 1)) : (mvpolyPolyCoeffDef_10 c).coeff (polynomialRingsDef_1090 δ i) = c i := by
  simp [mvpolyPolyCoeffDef_10, coeff_monomial, inj_eq_lem_474.eq_iff]

theorem deg_sum_eq_lem_4 (c : Fin (δ + 1) → F) : (mvpolyPolyCoeffDef_10 c).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ ?_
  simp only [polynomialRingsDef_1090, map_add, Finsupp.degree_single]
  omega

theorem mvpoly_poly_coeff_eq_lem_116 (c : Fin (δ + 1) → F) (t : F) : eval ![t, 1] (mvpolyPolyCoeffDef_10 c) = ∑ i, c i * t ^ (i : ℕ) := by
  simp only [mvpolyPolyCoeffDef_10, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, polynomial_rings_eq_lem_2246,
    inj_eq_lem_430]
  simp

theorem coeff_eq_of_mvpoly_poly_lem_40 {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ) :
    p = mvpolyPolyCoeffDef_10 fun i => p.coeff (polynomialRingsDef_1090 δ i) := by
  ext m
  by_cases h : ∃ i, polynomialRingsDef_1090 δ i = m
  · obtain ⟨i, rfl⟩ := h
    rw [coeff_eq_lem_478]
  · have h1 : p.coeff m = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact h (polynomial_rings_exists_of_mvpoly_poly_lem_100 hp coeff_ne_zero_of_val_lem)
    have h2 : (mvpolyPolyCoeffDef_10 fun i => p.coeff (polynomialRingsDef_1090 δ i)).coeff m = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact h (polynomial_rings_exists_of_mvpoly_poly_lem_100 (deg_sum_eq_lem_4 _) coeff_ne_zero_of_val_lem)
    rw [h1, h2]

theorem polynomial_rings_eq_zero_lem_366 {a y w : Fin 2 → F} (hw : w ≠ 0) (ha : abelianHeightsDef_2 a w = 0)
    (hy : abelianHeightsDef_2 y w = 0) : abelianHeightsDef_2 a y = 0 := by
  have key : ∀ j, abelianHeightsDef_2 a y * w j = 0 := by
    intro j
    simp only [abelianHeightsDef_2] at ha hy ⊢
    fin_cases j
    · simp only [Fin.zero_eta]
      linear_combination y 0 * ha - a 0 * hy
    · simp only [Fin.mk_one]
      linear_combination y 1 * ha - a 1 * hy
  by_contra h
  exact hw (funext fun j => by simpa [h] using key j)

theorem polynomial_rings_prop_lem_1228 (f : AbelianHeightsNs180 F δ) {a : F} {y : Fin 2 → F} (ha : a ≠ 0)
    (hy : f.IsAbelianHeightsExistsPred148 y) : f.IsAbelianHeightsExistsPred148 (a • y) := by
  have hlift : ∀ (b : F) (x : Fin 2 → F), f.lift (b • x) = b ^ δ • f.lift x := by
    intro b x
    funext e
    simp only [AbelianHeightsNs180.lift, Pi.smul_apply, smul_eq_mul]
    have hp := f.homogeneous e
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hd)
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
    ring
  have h_step_hyp_28920 : ∀ n : ℕ, f.lift^[n] (a • y) = a ^ (δ ^ n) • f.lift^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hlift, ← pow_mul, pow_succ]
  obtain ⟨hy0, i, j, hij, hb⟩ := hy
  refine ⟨smul_ne_zero ha hy0, i, j, hij, ?_⟩
  rw [h_step_hyp_28920, h_step_hyp_28920]
  simp only [abelianHeightsDef_2, Pi.smul_apply, smul_eq_mul] at hb ⊢
  linear_combination a ^ δ ^ i * a ^ δ ^ j * hb

theorem polynomial_rings_ne_zero_lem_290 (E : Subfield F) (f : AbelianHeightsNs180 F δ) (hE : ∀ t : F, f.IsAbelianHeightsExistsPred148 ![t, 1] → t ∈ E)
    {y : Fin 2 → F} (hy : f.IsAbelianHeightsExistsPred148 y) :
    ∃ w : Fin 2 → E, (fun j => (w j : F)) ≠ 0 ∧ abelianHeightsDef_2 y (fun j => (w j : F)) = 0 := by
  by_cases h1 : y 1 = 0
  · refine ⟨![1, 0], fun h => ?_, ?_⟩
    · simpa using congrFun h 0
    · simp [abelianHeightsDef_2, h1]
  · have hs : y 0 / y 1 ∈ E := by
      refine hE _ ?_
      have heq : (![y 0 / y 1, 1] : Fin 2 → F) = (y 1)⁻¹ • y := by
        funext j
        fin_cases j
        · simp [div_eq_inv_mul]
        · simp [h1]
      rw [heq]
      exact polynomial_rings_prop_lem_1228 f (inv_ne_zero h1) hy
    refine ⟨![⟨_, hs⟩, 1], fun h => ?_, ?_⟩
    · simpa using congrFun h 1
    · simp only [abelianHeightsDef_2]
      simp
      field_simp
      ring

def IsSumMemPred2 {R : Type} [CommRing R] (s : R) (w : Fin 2 → R) (p : Fin 2 × Fin (δ + 1)) : R :=
  s ^ (p.2 : ℕ) * (if p.1 = 0 then w 1 else -w 0)

theorem core_arithmetic_eq_zero_lem_818 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : R) (w : Fin 2 → R)
    (p : Fin 2 × Fin (δ + 1)) : φ (IsSumMemPred2 s w p) = IsSumMemPred2 (φ s) (fun j => φ (w j)) p := by
  simp [IsSumMemPred2, apply_ite φ]

theorem sum_eq_lem_2568 (s : F) (w : Fin 2 → F) (u : Fin 2 × Fin (δ + 1) → F) :
    ∑ p, IsSumMemPred2 s w p * u p = abelianHeightsDef_2 (fun e => eval ![s, 1] (mvpolyPolyCoeffDef_10 fun i => u (e, i))) w := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [abelianHeightsDef_2, mvpoly_poly_coeff_eq_lem_116, IsSumMemPred2, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp <;> ring

theorem inj_mem_of_ncard_lem {α : Type} {s : Set α} {n : ℕ} (h : (n : ℕ∞) ≤ s.encard) :
    ∃ t : Fin n → α, Function.Injective t ∧ ∀ k, t k ∈ s := by
  obtain ⟨T, hTs, h_mem_hyp_1064⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe h_mem_hyp_1064
  have hcard : hfin.toFinset.card = n := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [h_mem_hyp_1064] at this
    exact_mod_cast this.symm
  let e := Finset.equivFinOfCardEq hcard
  exact ⟨fun k => (e.symm k : α), Subtype.val_injective.comp e.symm.injective,
    fun k => hTs (hfin.mem_toFinset.mp (e.symm k).2)⟩

end PolynomialRingsNs214

open PolynomialRingsNs214 in
theorem ncard_abs_le_lem : PolynomialRingsNs214 := by
  intro h_step_hyp_35090 h_step_hyp_58680 h_step_hyp_33184 h_le_hyp_1434 h_le_hyp_6564 F _ E δ f hE h_card_hyp_132
  have hS : ((2 * δ + 1 : ℕ) : ℕ∞) ≤ {t : F | f.IsAbelianHeightsExistsPred148 ![t, 1]}.encard := by
    by_contra h
    exact h_card_hyp_132 (abs_subset_lem_6 F δ f _ (2 * δ + 1) subset_rfl (not_le.mp h).le)
  obtain ⟨t, ht, h_step_hyp_11134⟩ := inj_mem_of_ncard_lem hS
  have h_mem_hyp_104 : ∀ k, t k ∈ E := fun k => hE _ (h_step_hyp_11134 k)
  let x : Fin (2 * δ + 1) → Fin 2 → F := fun k => ![t k, 1]
  have hdist : IsAbelianHeightsNeZeroPred70 x := by
    intro i j hij
    simp only [x, abelianHeightsDef_2]
    simpa [sub_eq_zero] using ht.ne hij
  choose w hw0 hwy using fun k => polynomial_rings_ne_zero_lem_290 E f hE (h_step_hyp_58680 F δ f _ (h_step_hyp_11134 k))
  let idx : Fin 2 × Fin (δ + 1) ≃ Fin (2 * (δ + 1)) := finProdFinEquiv
  let A : Matrix (Fin (2 * δ + 1)) (Fin (2 * (δ + 1))) E := fun k j =>
    IsSumMemPred2 (⟨t k, h_mem_hyp_104 k⟩ : E) (w k) (idx.symm j)
  let v : Fin (2 * (δ + 1)) → F := fun j => (f.form (idx.symm j).1).coeff (polynomialRingsDef_1090 δ (idx.symm j).2)
  have hmul : ∀ (u : Fin (2 * (δ + 1)) → F) (k : Fin (2 * δ + 1)),
      (A.map (E.subtype : E →+* F)).mulVec u k =
        abelianHeightsDef_2 (fun e => eval (x k) (mvpolyPolyCoeffDef_10 fun i => u (idx (e, i)))) (fun j => (w k j : F)) := by
    intro u k
    rw [show x k = ![t k, 1] from rfl, ← sum_eq_lem_2568 (t k) _ (fun p => u (idx p))]
    simp only [Matrix.mulVec, dotProduct]
    rw [← idx.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    show E.subtype (IsSumMemPred2 (⟨t k, h_mem_hyp_104 k⟩ : E) (w k) (idx.symm (idx p))) * u (idx p) = _
    rw [core_arithmetic_eq_zero_lem_818, Equiv.symm_apply_apply]
    rfl
  have h_step_hyp_23308 : ∀ e, (mvpolyPolyCoeffDef_10 fun i => v (idx (e, i))) = f.form e := by
    intro e
    simpa [v] using (coeff_eq_of_mvpoly_poly_lem_40 (f.homogeneous e)).symm
  have abs_sum_le_lem_246 : v ≠ 0 := by
    intro core_arithmetic_eq_lem_15176
    have hz : ∀ e, f.form e = 0 := by
      intro e
      rw [← h_step_hyp_23308 e]
      simp [core_arithmetic_eq_lem_15176, mvpolyPolyCoeffDef_10]
    exact h_step_hyp_35090 F δ f ![1, 0] (by simp) (funext fun e => by simp [AbelianHeightsNs180.lift, hz e])
  have hAv : (A.map (E.subtype : E →+* F)).mulVec v = 0 := by
    funext k
    rw [hmul]
    simp only [h_step_hyp_23308]
    exact hwy k
  have h_exists_hyp_20 : ∀ u, (A.map (E.subtype : E →+* F)).mulVec u = 0 → ∃ a : F, u = a • v := by
    intro u hu
    let P : Fin 2 → MvPolynomial (Fin 2) F := fun e => mvpolyPolyCoeffDef_10 fun i => u (idx (e, i))
    have h_step_hyp_38010 : ∀ k, abelianHeightsDef_2 (fun e => eval (x k) (P e)) (f.lift (x k)) = 0 := by
      intro k
      refine polynomial_rings_eq_zero_lem_366 (hw0 k) ?_ (hwy k)
      rw [← hmul, hu]
      rfl
    have hD : (P 0 * f.form 1 - P 1 * f.form 0).IsHomogeneous (2 * δ) := by
      rw [two_mul]
      exact ((deg_sum_eq_lem_4 _).mul (f.homogeneous 1)).sub
        ((deg_sum_eq_lem_4 _).mul (f.homogeneous 0))
    have hD0 := h_step_hyp_33184 F (2 * δ) _ hD x hdist fun k => by
      simpa [abelianHeightsDef_2, AbelianHeightsNs180.lift] using h_step_hyp_38010 k
    obtain ⟨a, ha0, polynomial_rings_lt_lem_106⟩ := h_le_hyp_1434 F δ f (P 0) (P 1) (deg_sum_eq_lem_4 _) (deg_sum_eq_lem_4 _)
      (sub_eq_zero.mp hD0)
    have hPe : ∀ e, P e = C a * f.form e := by
      intro e
      fin_cases e
      · exact ha0
      · exact polynomial_rings_lt_lem_106
    refine ⟨a, funext fun j => ?_⟩
    obtain ⟨⟨e, i⟩, rfl⟩ := idx.surjective j
    calc u (idx (e, i)) = (P e).coeff (polynomialRingsDef_1090 δ i) := (coeff_eq_lem_478 (fun i => u (idx (e, i))) i).symm
      _ = (a • v) (idx (e, i)) := by simp [hPe e, coeff_C_mul, v]
  obtain ⟨c, hc0, hc⟩ := h_le_hyp_6564 F E (2 * δ + 1) (2 * (δ + 1)) A v abs_sum_le_lem_246 hAv h_exists_hyp_20
  refine ⟨c, hc0, fun e m => ?_⟩
  by_cases hm : (f.form e).coeff m = 0
  · rw [hm, mul_zero]
    exact E.zero_mem
  · obtain ⟨i, rfl⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_100 (f.homogeneous e) hm
    simpa [v] using hc (idx (e, i))

end Arithmetic2.PolynomialRingsNs518
