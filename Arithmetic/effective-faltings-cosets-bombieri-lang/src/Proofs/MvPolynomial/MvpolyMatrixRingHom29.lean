module
public import Proofs.NumberField.NumberFieldMvpolyMatrix53
public import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq5

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open MvPolynomial

namespace AuxNs735

variable {F : Type} [Field F] {δ : ℕ}

def finsuppDef_51 (δ : ℕ) (i : Fin (δ + 1)) : Fin 2 →₀ ℕ := Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (δ - i)

theorem aux_eq_lem_5170 (i : Fin (δ + 1)) : finsuppDef_51 δ i 0 = i := by simp [finsuppDef_51]

theorem aux_eq_lem_12922 (i : Fin (δ + 1)) : finsuppDef_51 δ i 1 = δ - i := by simp [finsuppDef_51]

theorem aux_injective_lem_336 : Function.Injective (finsuppDef_51 δ) := by
  intro i j h
  have h0 := congrArg (fun m => m 0) h
  simp only [aux_eq_lem_5170] at h0
  exact Fin.ext h0

theorem eq_of_mvpoly_coeff_lem_13 {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    {m : Fin 2 →₀ ℕ} (hm : p.coeff m ≠ 0) : ∃ i, finsuppDef_51 δ i = m := by
  have h := hp hm
  have h2 : m 0 + m 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  refine ⟨⟨m 0, by omega⟩, ?_⟩
  ext j
  fin_cases j <;> simp [finsuppDef_51]; omega

def mvpolySumDef_13 (c : Fin (δ + 1) → F) : MvPolynomial (Fin 2) F := ∑ i, monomial (finsuppDef_51 δ i) (c i)

theorem coeff_eq_lem_94 (c : Fin (δ + 1) → F) (i : Fin (δ + 1)) : (mvpolySumDef_13 c).coeff (finsuppDef_51 δ i) = c i := by
  simp [mvpolySumDef_13, coeff_monomial, aux_injective_lem_336.eq_iff]

theorem aux_lem_26546 (c : Fin (δ + 1) → F) : (mvpolySumDef_13 c).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ ?_
  simp only [finsuppDef_51, map_add, Finsupp.degree_single]
  omega

theorem eval_sum_eq_lem_11 (c : Fin (δ + 1) → F) (t : F) : eval ![t, 1] (mvpolySumDef_13 c) = ∑ i, c i * t ^ (i : ℕ) := by
  simp only [mvpolySumDef_13, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, aux_eq_lem_5170,
    aux_eq_lem_12922]
  simp

theorem coeff_eq_of_mvpoly_lem_11 {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ) :
    p = mvpolySumDef_13 fun i => p.coeff (finsuppDef_51 δ i) := by
  ext m
  by_cases h : ∃ i, finsuppDef_51 δ i = m
  · obtain ⟨i, rfl⟩ := h
    rw [coeff_eq_lem_94]
  · have h1 : p.coeff m = 0 := by
      by_contra aux_sym_8036
      exact h (eq_of_mvpoly_coeff_lem_13 hp aux_sym_8036)
    have h2 : (mvpolySumDef_13 fun i => p.coeff (finsuppDef_51 δ i)).coeff m = 0 := by
      by_contra aux_sym_8036
      exact h (eq_of_mvpoly_coeff_lem_13 (aux_lem_26546 _) aux_sym_8036)
    rw [h1, h2]

theorem aux_eq_zero_lem_1592 {a y w : Fin 2 → F} (hw : w ≠ 0) (ha : aux_decl_39 a w = 0)
    (hy : aux_decl_39 y w = 0) : aux_decl_39 a y = 0 := by
  have key : ∀ j, aux_decl_39 a y * w j = 0 := by
    intro j
    simp only [aux_decl_39] at ha hy ⊢
    fin_cases j
    · simp only [Fin.zero_eta]
      linear_combination y 0 * ha - a 0 * hy
    · simp only [Fin.mk_one]
      linear_combination y 1 * ha - a 1 * hy
  by_contra h
  exact hw (funext fun j => by simpa [h] using key j)

theorem aux_lem_20032 (f : AuxNs2124 F δ) {a : F} {y : Fin 2 → F} (ha : a ≠ 0)
    (hy : f.auxDef_7416 y) : f.auxDef_7416 (a • y) := by
  have hlift : ∀ (b : F) (x : Fin 2 → F), f.lift (b • x) = b ^ δ • f.lift x := by
    intro b x
    funext e
    simp only [AuxNs2124.lift, Pi.smul_apply, smul_eq_mul]
    have hp := f.homogeneous e
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have aux_sym_8921 : ∑ i ∈ d.support, d i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hd)
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
    ring
  have h_step_25556 : ∀ n : ℕ, f.lift^[n] (a • y) = a ^ (δ ^ n) • f.lift^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hlift, ← pow_mul, pow_succ]
  obtain ⟨hy0, i, j, hij, hb⟩ := hy
  refine ⟨smul_ne_zero ha hy0, i, j, hij, ?_⟩
  rw [h_step_25556, h_step_25556]
  simp only [aux_decl_39, Pi.smul_apply, smul_eq_mul] at hb ⊢
  linear_combination a ^ δ ^ i * a ^ δ ^ j * hb

theorem ne_zero_of_subfield_lem (E : Subfield F) (f : AuxNs2124 F δ) (hE : ∀ t : F, f.auxDef_7416 ![t, 1] → t ∈ E)
    {y : Fin 2 → F} (hy : f.auxDef_7416 y) :
    ∃ w : Fin 2 → E, (fun j => (w j : F)) ≠ 0 ∧ aux_decl_39 y (fun j => (w j : F)) = 0 := by
  by_cases h1 : y 1 = 0
  · refine ⟨![1, 0], fun h => ?_, ?_⟩
    · simpa using congrFun h 0
    · simp [aux_decl_39, h1]
  · have hs : y 0 / y 1 ∈ E := by
      refine hE _ ?_
      have heq : (![y 0 / y 1, 1] : Fin 2 → F) = (y 1)⁻¹ • y := by
        funext j
        fin_cases j
        · simp [div_eq_inv_mul]
        · simp [h1]
      rw [heq]
      exact aux_lem_20032 f (inv_ne_zero h1) hy
    refine ⟨![⟨_, hs⟩, 1], fun h => ?_, ?_⟩
    · simpa using congrFun h 1
    · simp only [aux_decl_39]
      simp
      field_simp
      ring

def auxDef_1722 {R : Type} [CommRing R] (s : R) (w : Fin 2 → R) (p : Fin 2 × Fin (δ + 1)) : R :=
  s ^ (p.2 : ℕ) * (if p.1 = 0 then w 1 else -w 0)

theorem eq_of_ring_hom_lem_342 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : R) (w : Fin 2 → R)
    (p : Fin 2 × Fin (δ + 1)) : φ (auxDef_1722 s w p) = auxDef_1722 (φ s) (fun j => φ (w j)) p := by
  simp [auxDef_1722, apply_ite φ]

theorem eval_sum_eq_lem_18 (s : F) (w : Fin 2 → F) (u : Fin 2 × Fin (δ + 1) → F) :
    ∑ p, auxDef_1722 s w p * u p = aux_decl_39 (fun e => eval ![s, 1] (mvpolySumDef_13 fun i => u (e, i))) w := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [aux_decl_39, eval_sum_eq_lem_11, auxDef_1722, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp <;> ring

theorem aux_mem_lem_471 {α : Type} {s : Set α} {n : ℕ} (h : (n : ℕ∞) ≤ s.encard) :
    ∃ t : Fin n → α, Function.Injective t ∧ ∀ k, t k ∈ s := by
  obtain ⟨T, hTs, h_step_13241⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe h_step_13241
  have hcard : hfin.toFinset.card = n := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [h_step_13241] at this
    exact_mod_cast this.symm
  let e := Finset.equivFinOfCardEq hcard
  exact ⟨fun k => (e.symm k : α), Subtype.val_injective.comp e.symm.injective,
    fun k => hTs (hfin.mem_toFinset.mp (e.symm k).2)⟩

end AuxNs735

open AuxNs735 in
theorem aux_lem_2225 : AuxNs735 := by
  intro h_step_30939 h_step_51950 h_step_29243 h_step_5293 h_step_23481 F _ E δ f hE h_step_40890
  have hS : ((2 * δ + 1 : ℕ) : ℕ∞) ≤ {t : F | f.auxDef_7416 ![t, 1]}.encard := by
    by_contra h
    exact h_step_40890 (aux_lem_5644 F δ f _ (2 * δ + 1) subset_rfl (not_le.mp h).le)
  obtain ⟨t, ht, h_step_9778⟩ := aux_mem_lem_471 hS
  have h_step_1203 : ∀ k, t k ∈ E := fun k => hE _ (h_step_9778 k)
  let x : Fin (2 * δ + 1) → Fin 2 → F := fun k => ![t k, 1]
  have hdist : auxDef_10038 x := by
    intro i j hij
    simp only [x, aux_decl_39]
    simpa [sub_eq_zero] using ht.ne hij
  choose w hw0 hwy using fun k => ne_zero_of_subfield_lem E f hE (h_step_51950 F δ f _ (h_step_9778 k))
  let idx : Fin 2 × Fin (δ + 1) ≃ Fin (2 * (δ + 1)) := finProdFinEquiv
  let A : Matrix (Fin (2 * δ + 1)) (Fin (2 * (δ + 1))) E := fun k j =>
    auxDef_1722 (⟨t k, h_step_1203 k⟩ : E) (w k) (idx.symm j)
  let v : Fin (2 * (δ + 1)) → F := fun j => (f.form (idx.symm j).1).coeff (finsuppDef_51 δ (idx.symm j).2)
  have hmul : ∀ (u : Fin (2 * (δ + 1)) → F) (k : Fin (2 * δ + 1)),
      (A.map (E.subtype : E →+* F)).mulVec u k =
        aux_decl_39 (fun e => eval (x k) (mvpolySumDef_13 fun i => u (idx (e, i)))) (fun j => (w k j : F)) := by
    intro u k
    rw [show x k = ![t k, 1] from rfl, ← eval_sum_eq_lem_18 (t k) _ (fun p => u (idx p))]
    simp only [Matrix.mulVec, dotProduct]
    rw [← idx.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    show E.subtype (auxDef_1722 (⟨t k, h_step_1203 k⟩ : E) (w k) (idx.symm (idx p))) * u (idx p) = _
    rw [eq_of_ring_hom_lem_342, Equiv.symm_apply_apply]
    rfl
  have h_step_20629 : ∀ e, (mvpolySumDef_13 fun i => v (idx (e, i))) = f.form e := by
    intro e
    simpa [v] using (coeff_eq_of_mvpoly_lem_11 (f.homogeneous e)).symm
  have aux_sym_10642 : v ≠ 0 := by
    intro aux_sym_6589
    have hz : ∀ e, f.form e = 0 := by
      intro e
      rw [← h_step_20629 e]
      simp [aux_sym_6589, mvpolySumDef_13]
    exact h_step_30939 F δ f ![1, 0] (by simp) (funext fun e => by simp [AuxNs2124.lift, hz e])
  have hAv : (A.map (E.subtype : E →+* F)).mulVec v = 0 := by
    funext k
    rw [hmul]
    simp only [h_step_20629]
    exact hwy k
  have h_step_2799 : ∀ u, (A.map (E.subtype : E →+* F)).mulVec u = 0 → ∃ a : F, u = a • v := by
    intro u hu
    let P : Fin 2 → MvPolynomial (Fin 2) F := fun e => mvpolySumDef_13 fun i => u (idx (e, i))
    have h_step_33559 : ∀ k, aux_decl_39 (fun e => eval (x k) (P e)) (f.lift (x k)) = 0 := by
      intro k
      refine aux_eq_zero_lem_1592 (hw0 k) ?_ (hwy k)
      rw [← hmul, hu]
      rfl
    have hD : (P 0 * f.form 1 - P 1 * f.form 0).IsHomogeneous (2 * δ) := by
      rw [two_mul]
      exact ((aux_lem_26546 _).mul (f.homogeneous 1)).sub
        ((aux_lem_26546 _).mul (f.homogeneous 0))
    have hD0 := h_step_29243 F (2 * δ) _ hD x hdist fun k => by
      simpa [aux_decl_39, AuxNs2124.lift] using h_step_33559 k
    obtain ⟨a, ha0, aux_sym_4153⟩ := h_step_5293 F δ f (P 0) (P 1) (aux_lem_26546 _) (aux_lem_26546 _)
      (sub_eq_zero.mp hD0)
    have hPe : ∀ e, P e = C a * f.form e := by
      intro e
      fin_cases e
      · exact ha0
      · exact aux_sym_4153
    refine ⟨a, funext fun j => ?_⟩
    obtain ⟨⟨e, i⟩, rfl⟩ := idx.surjective j
    calc u (idx (e, i)) = (P e).coeff (finsuppDef_51 δ i) := (coeff_eq_lem_94 (fun i => u (idx (e, i))) i).symm
      _ = (a • v) (idx (e, i)) := by simp [hPe e, coeff_C_mul, v]
  obtain ⟨c, hc0, hc⟩ := h_step_23481 F E (2 * δ + 1) (2 * (δ + 1)) A v aux_sym_10642 hAv h_step_2799
  refine ⟨c, hc0, fun e m => ?_⟩
  by_cases hm : (f.form e).coeff m = 0
  · rw [hm, mul_zero]
    exact E.zero_mem
  · obtain ⟨i, rfl⟩ := eq_of_mvpoly_coeff_lem_13 (f.homogeneous e) hm
    simpa [v] using hc (idx (e, i))

end aux_sym_5167.AuxNs1607
