module
public import Proofs.Measure.MeasurePolyZmod4

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs1905
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {k : Type} [Field k]

namespace PolyFinrankNs

private def polyDef_6 (d : ℕ) (v : OnePoint k) (j : ℕ) : k[X] × k[X] →ₗ[k] k :=
  v.elim (lcoeff k (d - j) ∘ₗ LinearMap.fst k k[X] k[X])
    fun a => lcoeff k j ∘ₗ taylor a ∘ₗ (LinearMap.snd k k[X] k[X] - a • LinearMap.fst k k[X] k[X])

private theorem coeff_eq_of_poly_lem_30 (d j : ℕ) (F G : k[X]) : polyDef_6 d OnePoint.infty j (F, G) = F.coeff (d - j) := rfl

private theorem coeff_eq_of_poly_lem_65 (d j : ℕ) (a : k) (F G : k[X]) :
    polyDef_6 d (a : OnePoint k) j (F, G) = (taylor a (G - C a * F)).coeff j := by
  simp [polyDef_6, smul_eq_C_mul]

private theorem aux_lem_5438 (N : Finset (OnePoint k)) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) :
    ∃ F G : k[X], ¬(F = 0 ∧ G = 0) ∧ F.natDegree ≤ d ∧ G.natDegree ≤ d ∧
      ∀ v ∈ N, ∀ j < e v, polyDef_6 d v j (F, G) = 0 := by
  classical
  have : FiniteDimensional k (degreeLT k (d + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k (d + 1)).symm
  let Φ : (degreeLT k (d + 1) × degreeLT k (d + 1)) →ₗ[k] ((Σ v : N, Fin (e v)) → k) :=
    LinearMap.pi fun p => polyDef_6 d p.1.1 p.2 ∘ₗ
      ((degreeLT k (d + 1)).subtype.prodMap (degreeLT k (d + 1)).subtype)
  have hW : Module.finrank k (degreeLT k (d + 1)) = d + 1 := by
    rw [(degreeLTEquiv k (d + 1)).finrank_eq, Module.finrank_fin_fun]
  have hdim : Module.finrank k ((Σ v : N, Fin (e v)) → k) <
      Module.finrank k (degreeLT k (d + 1) × degreeLT k (d + 1)) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Module.finrank_prod, hW]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort N e, hsum]
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (Φ.ker_ne_bot_of_finrank_lt hdim)
  have aux_sym_8921 : ∀ y : degreeLT k (d + 1), (y : k[X]).natDegree ≤ d := fun y =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.1 y.2) (by exact_mod_cast hi))
  refine ⟨x.1, x.2, ?_, aux_sym_8921 _, aux_sym_8921 _, ?_⟩
  · rintro ⟨h1, h2⟩
    exact hx0 (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · intro v aux_sym_6589 j hj
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨⟨v, aux_sym_6589⟩, ⟨j, hj⟩⟩
    simpa [Φ] using this

private theorem aux_le_lem_10671 {F G h f g : k[X]} {d e : ℕ} {v : OnePoint k} (hh : h ≠ 0) (hF : F = h * f)
    (hG : G = h * g) (h_step_55963 : F.natDegree ≤ d) (hL : h.natDegree + aux_sym_6382 f g ≤ d)
    (hc : ∀ j < e, polyDef_6 d v j (F, G) = 0) (aux_sym_6589 : aux_sym_5435 v f g ≠ 0) :
    e - aux_sym_7900 v (d - aux_sym_6382 f g) h ≤ aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) := by
  induction v with
  | infty =>
    simp only [aux_sym_5435, aux_sym_7900, OnePoint.elim_infty] at aux_sym_6589 ⊢
    have hF0 : F ≠ 0 := by rw [hF]; exact mul_ne_zero hh aux_sym_6589
    have h_step_51916 : F.natDegree = h.natDegree + f.natDegree := by rw [hF, natDegree_mul hh aux_sym_6589]
    have h_step_29554 : f.natDegree ≤ aux_sym_6382 f g := le_max_left _ _
    have hlead : ¬ (d < F.natDegree + e) := by
      intro hlt
      have := hc (d - F.natDegree) (by omega)
      rw [coeff_eq_of_poly_lem_30, Nat.sub_sub_self h_step_55963] at this
      exact hF0 (leadingCoeff_eq_zero.1 this)
    omega
  | coe a =>
    simp only [aux_sym_5435, aux_sym_7900, OnePoint.elim_some] at aux_sym_6589 ⊢
    have aux_sym_8200 : G - C a * F = h * (g - C a * f) := by rw [hF, hG]; ring
    have aux_sym_8036 : h * (g - C a * f) ≠ 0 := mul_ne_zero hh aux_sym_6589
    have hle : e ≤ rootMultiplicity a (G - C a * F) := by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      refine le_natTrailingDegree ?_ fun j hj => ?_
      · rw [Ne, taylor_eq_zero, aux_sym_8200]; exact aux_sym_8036
      · have := hc j hj
        rwa [coeff_eq_of_poly_lem_65] at this
    rw [aux_sym_8200, rootMultiplicity_mul aux_sym_8036] at hle
    omega

private theorem poly_sum_le_of_finset_lem_2 (S : Finset k) (h : k[X]) :
    ∑ a ∈ S, rootMultiplicity a h ≤ h.natDegree := by
  classical
  calc ∑ a ∈ S, rootMultiplicity a h = ∑ a ∈ S, h.roots.count a := by simp [count_roots]
    _ ≤ ∑ a ∈ S ∪ h.roots.toFinset, h.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ h.roots.toFinset, h.roots.count a := by
        symm
        refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
        exact Multiset.count_eq_zero.2 fun hm => ha (Multiset.mem_toFinset.2 hm)
    _ = Multiset.card h.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ h.natDegree := card_roots' h

private theorem sum_le_of_poly_finset_lem_4 (N : Finset (OnePoint k)) {h : k[X]} {D : ℕ} (hD : h.natDegree ≤ D) :
    ∑ v ∈ N, aux_sym_7900 v D h ≤ D := by
  classical
  have hsplit : ∀ v : OnePoint k, aux_sym_7900 v D h ≤
      (if v = OnePoint.infty then D - h.natDegree else 0) + v.elim 0 (fun a => rootMultiplicity a h) := by
    intro v
    induction v with
    | infty => simp [aux_sym_7900]
    | coe a => simp [aux_sym_7900]
  have hinj : Set.InjOn ((↑) : k → OnePoint k) (((↑) : k → OnePoint k) ⁻¹' ↑N) :=
    fun _ _ _ _ hab => OnePoint.coe_injective hab
  have h1 : ∑ v ∈ N, v.elim 0 (fun a => rootMultiplicity a h) ≤ h.natDegree := by
    rw [← Finset.sum_preimage ((↑) : k → OnePoint k) N hinj
      (fun v : OnePoint k => v.elim 0 (fun a => rootMultiplicity a h)) ?_]
    · simpa using poly_sum_le_of_finset_lem_2 (N.preimage ((↑) : k → OnePoint k) hinj) h
    · intro v _ aux_sym_6589
      induction v with
      | infty => rfl
      | coe a => exact absurd ⟨a, rfl⟩ aux_sym_6589
  have h2 : ∑ v ∈ N, (if v = OnePoint.infty then D - h.natDegree else 0) ≤ D - h.natDegree := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ N) => hsplit v
  rw [Finset.sum_add_distrib] at h3
  omega

private theorem eq_of_poly_lem_100 {f g : k[X]} {v : OnePoint k} (hfg : IsCoprime f g) (aux_sym_6589 : aux_sym_5435 v f g ≠ 0)
    (hpos : 0 < aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g)) : polyCoeffEvalDef_11 f g v = v := by
  induction v with
  | infty =>
    simp only [aux_sym_5435, aux_sym_7900, polyCoeffEvalDef_11, OnePoint.elim_infty] at aux_sym_6589 hpos ⊢
    have hc : f.coeff (aux_sym_6382 f g) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [aux_sym_177, if_pos hc]
  | coe a =>
    simp only [aux_sym_5435, aux_sym_7900, polyCoeffEvalDef_11, OnePoint.elim_some] at aux_sym_6589 hpos ⊢
    have aux_sym_5102 : (g - C a * f).IsRoot a := (rootMultiplicity_pos aux_sym_6589).1 hpos
    have hga : g.eval a = a * f.eval a := by
      have := aux_sym_5102.eq_zero
      simp only [eval_sub, eval_mul, eval_C] at this
      exact sub_eq_zero.1 this
    have aux_sym_8343 : f.eval a ≠ 0 := by
      intro h0
      have h1 : X - C a ∣ f := dvd_iff_isRoot.2 h0
      have h2 : X - C a ∣ g := dvd_iff_isRoot.2 (by rw [IsRoot, hga, h0, mul_zero])
      exact not_isUnit_X_sub_C a (hfg.isUnit_of_dvd' h1 h2)
    rw [aux_sym_177, if_neg aux_sym_8343, hga, mul_div_cancel_right₀ _ aux_sym_8343]

private theorem ne_zero_of_poly_lem_9 {f g : k[X]} (hfg : IsCoprime f g) (hL : 1 ≤ aux_sym_6382 f g) (v : OnePoint k) :
    aux_sym_5435 v f g ≠ 0 := by
  induction v with
  | infty =>
    simp only [aux_sym_5435, OnePoint.elim_infty]
    rintro rfl
    have hg : g.natDegree = 0 := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hfg)
    simp [aux_sym_6382, hg] at hL
  | coe a =>
    simp only [aux_sym_5435, OnePoint.elim_some]
    intro h0
    have hg : g = C a * f := sub_eq_zero.1 h0
    rw [hg] at hfg hL
    have hf : f.natDegree = 0 :=
      natDegree_eq_zero_of_isUnit (hfg.isUnit_of_dvd' dvd_rfl (dvd_mul_left f (C a)))
    have hCf : (C a * f).natDegree ≤ f.natDegree := natDegree_C_mul_le a f
    unfold aux_sym_6382 at hL
    omega

private theorem eq_of_poly_lem_285 {f g : k[X]} (hfg : IsCoprime f g) {v w : OnePoint k}
    (aux_sym_6589 : aux_sym_5435 v f g = 0) (hw : aux_sym_5435 w f g = 0) : v = w := by
  have hnz : ¬(f = 0 ∧ g = 0) := by
    rintro ⟨rfl, rfl⟩
    exact not_isCoprime_zero_zero hfg
  induction v with
  | infty =>
    induction w with
    | infty => rfl
    | coe b =>
      simp only [aux_sym_5435, OnePoint.elim_infty, OnePoint.elim_some] at aux_sym_6589 hw
      rw [aux_sym_6589, mul_zero, sub_zero] at hw
      exact absurd ⟨aux_sym_6589, hw⟩ hnz
  | coe a =>
    induction w with
    | infty =>
      simp only [aux_sym_5435, OnePoint.elim_infty, OnePoint.elim_some] at aux_sym_6589 hw
      rw [hw, mul_zero, sub_zero] at aux_sym_6589
      exact absurd ⟨hw, aux_sym_6589⟩ hnz
    | coe b =>
      simp only [aux_sym_5435, OnePoint.elim_some] at aux_sym_6589 hw
      by_contra hab
      have hab' : a - b ≠ 0 := sub_ne_zero.2 fun h => hab (by rw [h])
      have h1 : C (a - b) * f = 0 := by rw [C_sub]; linear_combination hw - aux_sym_6589
      have hf : f = 0 := (mul_eq_zero.1 h1).resolve_left (by rwa [C_eq_zero])
      rw [hf, mul_zero, sub_zero] at aux_sym_6589
      exact hnz ⟨hf, aux_sym_6589⟩

private theorem aux_eq_zero_lem_1512 {f g : k[X]} (hL : aux_sym_6382 f g = 0) (v : OnePoint k) :
    aux_sym_7900 v 0 (aux_sym_5435 v f g) = 0 := by
  induction v with
  | infty => simp [aux_sym_7900, aux_sym_5435]
  | coe a =>
    simp only [aux_sym_7900, aux_sym_5435, OnePoint.elim_some]
    have hf : f.natDegree = 0 := by unfold aux_sym_6382 at hL; omega
    have hg : g.natDegree = 0 := by unfold aux_sym_6382 at hL; omega
    rw [eq_C_of_natDegree_eq_zero hf, eq_C_of_natDegree_eq_zero hg, ← C_mul, ← C_sub]
    exact rootMultiplicity_C _ _

end PolyFinrankNs

theorem aux_lem_52 (N : Finset (OnePoint k)) (hN : N.card = 3) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) (h_step_16059 : ∀ v ∈ N, ∀ w ∈ N, v ≠ w → d < e v + e w) :
    ∃ f g : k[X], IsCoprime f g ∧ 1 ≤ aux_sym_6382 f g ∧ aux_sym_6382 f g ≤ d ∧ ∃ c : OnePoint k → ℕ,
      ∑ v ∈ N, c v ≤ d - aux_sym_6382 f g ∧ ∀ v ∈ N, aux_sym_5435 v f g ≠ 0 ∧
        (c v < e v → polyCoeffEvalDef_11 f g v = v ∧ e v - c v ≤ aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g)) := by
  classical
  obtain ⟨F, G, hFG, h_step_55963, h_step_43943, hc⟩ := PolyFinrankNs.aux_lem_5438 N e d hsum
  have hgcd : gcd F G ≠ 0 := fun h0 => hFG ((gcd_eq_zero_iff F G).1 h0)
  obtain ⟨h, f, g, hh, hF, hG, hfg⟩ :
      ∃ h f g : k[X], h ≠ 0 ∧ F = h * f ∧ G = h * g ∧ IsCoprime f g :=
    ⟨gcd F G, F / gcd F G, G / gcd F G, hgcd,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_left F G)).symm,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_right F G)).symm,
      isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hgcd⟩
  have aux_sym_8921 : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → p ≠ 0 →
      h.natDegree + p.natDegree ≤ d := by
    intro P p hP h_step_28935 hp
    rw [hP, natDegree_mul hh hp] at h_step_28935
    exact h_step_28935
  have h_step_3438 : h.natDegree ≤ d := by
    by_cases aux_sym_706 : f = 0
    · have hg0 : g ≠ 0 := fun hg0 => hFG ⟨by rw [hF, aux_sym_706, mul_zero], by rw [hG, hg0, mul_zero]⟩
      have := aux_sym_8921 hG h_step_43943 hg0
      omega
    · have := aux_sym_8921 hF h_step_55963 aux_sym_706
      omega
  have h_step_13311 : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → h.natDegree + p.natDegree ≤ d := by
    intro P p hP h_step_28935
    by_cases hp : p = 0
    · rw [hp, natDegree_zero]
      omega
    · exact aux_sym_8921 hP h_step_28935 hp
  have h_step_40507 : h.natDegree + aux_sym_6382 f g ≤ d := by
    have := h_step_13311 hF h_step_55963
    have := h_step_13311 hG h_step_43943
    unfold aux_sym_6382
    omega
  have aux_sym_10268 : ∀ v ∈ N, aux_sym_5435 v f g ≠ 0 →
      e v - aux_sym_7900 v (d - aux_sym_6382 f g) h ≤ aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) :=
    fun v aux_sym_6589 aux_sym_8036 => PolyFinrankNs.aux_le_lem_10671 hh hF hG h_step_55963 h_step_40507 (hc v aux_sym_6589) aux_sym_8036
  have h_step_38792 : ∑ v ∈ N, aux_sym_7900 v (d - aux_sym_6382 f g) h ≤ d - aux_sym_6382 f g :=
    PolyFinrankNs.sum_le_of_poly_finset_lem_4 N (by omega)
  have aux_sym_9303 : 1 ≤ aux_sym_6382 f g := by
    by_contra h_step_14704
    have h_step_14704 : aux_sym_6382 f g = 0 := by omega
    have aux_sym_5944 : (N.filter fun v => aux_sym_5435 v f g = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun v aux_sym_6589 w hw =>
        PolyFinrankNs.eq_of_poly_lem_285 hfg (Finset.mem_filter.1 aux_sym_6589).2 (Finset.mem_filter.1 hw).2
    have hcard := Finset.card_filter_add_card_filter_not (s := N)
      (fun v => aux_sym_5435 v f g = 0)
    obtain ⟨v, aux_sym_6589, w, hw, hvw⟩ := Finset.one_lt_card.1
      (show 1 < (N.filter fun v => ¬aux_sym_5435 v f g = 0).card by omega)
    rw [Finset.mem_filter] at aux_sym_6589 hw
    have aux_sym_398 := aux_sym_10268 v aux_sym_6589.1 aux_sym_6589.2
    have h_step_48818 := aux_sym_10268 w hw.1 hw.2
    rw [h_step_14704, PolyFinrankNs.aux_eq_zero_lem_1512 h_step_14704] at aux_sym_398 h_step_48818
    have hsub : ({v, w} : Finset (OnePoint k)) ⊆ N :=
      Finset.insert_subset aux_sym_6589.1 (Finset.singleton_subset_iff.2 hw.1)
    have hvw' := Finset.sum_le_sum_of_subset (f := fun u => aux_sym_7900 u (d - 0) h) hsub
    beta_reduce at hvw'
    rw [Finset.sum_pair hvw] at hvw'
    rw [h_step_14704] at h_step_38792
    have := h_step_16059 v aux_sym_6589.1 w hw.1 hvw
    omega
  refine ⟨f, g, hfg, aux_sym_9303, by omega, fun v => aux_sym_7900 v (d - aux_sym_6382 f g) h, h_step_38792, fun v aux_sym_6589 => ?_⟩
  have aux_sym_8036 := PolyFinrankNs.ne_zero_of_poly_lem_9 hfg aux_sym_9303 v
  refine ⟨aux_sym_8036, fun hlt => ?_⟩
  have hlt' : aux_sym_7900 v (d - aux_sym_6382 f g) h < e v := hlt
  have hle := aux_sym_10268 v aux_sym_6589 aux_sym_8036
  exact ⟨PolyFinrankNs.eq_of_poly_lem_100 hfg aux_sym_8036 (by omega), hle⟩

end aux_sym_10207.AuxNs1905
