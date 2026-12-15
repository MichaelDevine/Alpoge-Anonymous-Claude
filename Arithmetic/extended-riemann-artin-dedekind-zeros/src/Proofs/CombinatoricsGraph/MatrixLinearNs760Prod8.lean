module
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16Part2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs760
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {k : Type} [Field k]

namespace CombinatoricsGraphNs218

private def prodDef_8 (d : ℕ) (v : OnePoint k) (j : ℕ) : k[X] × k[X] →ₗ[k] k :=
  v.elim (lcoeff k (d - j) ∘ₗ LinearMap.fst k k[X] k[X])
    fun a => lcoeff k j ∘ₗ taylor a ∘ₗ (LinearMap.snd k k[X] k[X] - a • LinearMap.fst k k[X] k[X])

private theorem coeff_eq_lem_494 (d j : ℕ) (F G : k[X]) : prodDef_8 d OnePoint.infty j (F, G) = F.coeff (d - j) := rfl

private theorem coeff_eq_lem_934 (d j : ℕ) (a : k) (F G : k[X]) :
    prodDef_8 d (a : OnePoint k) j (F, G) = (taylor a (G - C a * F)).coeff j := by
  simp [prodDef_8, smul_eq_C_mul]

private theorem core_arithmetic_le_lem_1182 (N : Finset (OnePoint k)) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) :
    ∃ F G : k[X], ¬(F = 0 ∧ G = 0) ∧ F.natDegree ≤ d ∧ G.natDegree ≤ d ∧
      ∀ v ∈ N, ∀ j < e v, prodDef_8 d v j (F, G) = 0 := by
  classical
  have : FiniteDimensional k (degreeLT k (d + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k (d + 1)).symm
  let Φ : (degreeLT k (d + 1) × degreeLT k (d + 1)) →ₗ[k] ((Σ v : N, Fin (e v)) → k) :=
    LinearMap.pi fun p => prodDef_8 d p.1.1 p.2 ∘ₗ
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
  have IsPolyCoeffNatDegLePred6 : ∀ y : degreeLT k (d + 1), (y : k[X]).natDegree ≤ d := fun y =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.1 y.2) (by exact_mod_cast hi))
  refine ⟨x.1, x.2, ?_, IsPolyCoeffNatDegLePred6 _, IsPolyCoeffNatDegLePred6 _, ?_⟩
  · rintro ⟨h1, h2⟩
    exact hx0 (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · intro v core_arithmetic_eq_lem_15176 j hj
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨⟨v, core_arithmetic_eq_lem_15176⟩, ⟨j, hj⟩⟩
    simpa [Φ] using this

private theorem combinatorics_graph_le_lem_3190 {F G h f g : k[X]} {d e : ℕ} {v : OnePoint k} (hh : h ≠ 0) (hF : F = h * f)
    (hG : G = h * g) (h_diff_hyp_104 : F.natDegree ≤ d) (hL : h.natDegree + natDegDef_16 f g ≤ d)
    (hc : ∀ j < e, prodDef_8 d v j (F, G) = 0) (core_arithmetic_eq_lem_15176 : convexMeasureDef_430 v f g ≠ 0) :
    e - valPrimeSpectrumDef_6 v (d - natDegDef_16 f g) h ≤ valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) := by
  induction v with
  | infty =>
    simp only [convexMeasureDef_430, valPrimeSpectrumDef_6, OnePoint.elim_infty] at core_arithmetic_eq_lem_15176 ⊢
    have hF0 : F ≠ 0 := by rw [hF]; exact mul_ne_zero hh core_arithmetic_eq_lem_15176
    have h_nat_deg_hyp_76 : F.natDegree = h.natDegree + f.natDegree := by rw [hF, natDegree_mul hh core_arithmetic_eq_lem_15176]
    have h_le_hyp_8228 : f.natDegree ≤ natDegDef_16 f g := le_max_left _ _
    have hlead : ¬ (d < F.natDegree + e) := by
      intro hlt
      have := hc (d - F.natDegree) (by omega)
      rw [coeff_eq_lem_494, Nat.sub_sub_self h_diff_hyp_104] at this
      exact hF0 (leadingCoeff_eq_zero.1 this)
    omega
  | coe a =>
    simp only [convexMeasureDef_430, valPrimeSpectrumDef_6, OnePoint.elim_some] at core_arithmetic_eq_lem_15176 ⊢
    have mvpoly_poly_tot_deg_le_lem_206 : G - C a * F = h * (g - C a * f) := by rw [hF, hG]; ring
    have coeff_ne_zero_of_val_lem : h * (g - C a * f) ≠ 0 := mul_ne_zero hh core_arithmetic_eq_lem_15176
    have hle : e ≤ rootMultiplicity a (G - C a * F) := by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      refine le_natTrailingDegree ?_ fun j hj => ?_
      · rw [Ne, taylor_eq_zero, mvpoly_poly_tot_deg_le_lem_206]; exact coeff_ne_zero_of_val_lem
      · have := hc j hj
        rwa [coeff_eq_lem_934] at this
    rw [mvpoly_poly_tot_deg_le_lem_206, rootMultiplicity_mul coeff_ne_zero_of_val_lem] at hle
    omega

private theorem nat_deg_sum_le_lem_2 (S : Finset k) (h : k[X]) :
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

private theorem sum_le_of_nat_deg_lem (N : Finset (OnePoint k)) {h : k[X]} {D : ℕ} (hD : h.natDegree ≤ D) :
    ∑ v ∈ N, valPrimeSpectrumDef_6 v D h ≤ D := by
  classical
  have hsplit : ∀ v : OnePoint k, valPrimeSpectrumDef_6 v D h ≤
      (if v = OnePoint.infty then D - h.natDegree else 0) + v.elim 0 (fun a => rootMultiplicity a h) := by
    intro v
    induction v with
    | infty => simp [valPrimeSpectrumDef_6]
    | coe a => simp [valPrimeSpectrumDef_6]
  have hinj : Set.InjOn ((↑) : k → OnePoint k) (((↑) : k → OnePoint k) ⁻¹' ↑N) :=
    fun _ _ _ _ hab => OnePoint.coe_injective hab
  have h1 : ∑ v ∈ N, v.elim 0 (fun a => rootMultiplicity a h) ≤ h.natDegree := by
    rw [← Finset.sum_preimage ((↑) : k → OnePoint k) N hinj
      (fun v : OnePoint k => v.elim 0 (fun a => rootMultiplicity a h)) ?_]
    · simpa using nat_deg_sum_le_lem_2 (N.preimage ((↑) : k → OnePoint k) hinj) h
    · intro v _ core_arithmetic_eq_lem_15176
      induction v with
      | infty => rfl
      | coe a => exact absurd ⟨a, rfl⟩ core_arithmetic_eq_lem_15176
  have h2 : ∑ v ∈ N, (if v = OnePoint.infty then D - h.natDegree else 0) ≤ D - h.natDegree := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ N) => hsplit v
  rw [Finset.sum_add_distrib] at h3
  omega

private theorem polynomial_rings_eq_lem_2720 {f g : k[X]} {v : OnePoint k} (hfg : IsCoprime f g) (core_arithmetic_eq_lem_15176 : convexMeasureDef_430 v f g ≠ 0)
    (hpos : 0 < valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g)) : coeffDef_78 f g v = v := by
  induction v with
  | infty =>
    simp only [convexMeasureDef_430, valPrimeSpectrumDef_6, coeffDef_78, OnePoint.elim_infty] at core_arithmetic_eq_lem_15176 hpos ⊢
    have hc : f.coeff (natDegDef_16 f g) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [artin_galois_eq_lem_56, if_pos hc]
  | coe a =>
    simp only [convexMeasureDef_430, valPrimeSpectrumDef_6, coeffDef_78, OnePoint.elim_some] at core_arithmetic_eq_lem_15176 hpos ⊢
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : (g - C a * f).IsRoot a := (rootMultiplicity_pos core_arithmetic_eq_lem_15176).1 hpos
    have hga : g.eval a = a * f.eval a := by
      have := witt_subspace_prop_of_mvpoly_poly_lem_138.eq_zero
      simp only [eval_sub, eval_mul, eval_C] at this
      exact sub_eq_zero.1 this
    have matrix_eq_lem_2288 : f.eval a ≠ 0 := by
      intro h0
      have h1 : X - C a ∣ f := dvd_iff_isRoot.2 h0
      have h2 : X - C a ∣ g := dvd_iff_isRoot.2 (by rw [IsRoot, hga, h0, mul_zero])
      exact not_isUnit_X_sub_C a (hfg.isUnit_of_dvd' h1 h2)
    rw [artin_galois_eq_lem_56, if_neg matrix_eq_lem_2288, hga, mul_div_cancel_right₀ _ matrix_eq_lem_2288]

private theorem matrix_linear_ne_zero_of_coprime_lem_4 {f g : k[X]} (hfg : IsCoprime f g) (hL : 1 ≤ natDegDef_16 f g) (v : OnePoint k) :
    convexMeasureDef_430 v f g ≠ 0 := by
  induction v with
  | infty =>
    simp only [convexMeasureDef_430, OnePoint.elim_infty]
    rintro rfl
    have hg : g.natDegree = 0 := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hfg)
    simp [natDegDef_16, hg] at hL
  | coe a =>
    simp only [convexMeasureDef_430, OnePoint.elim_some]
    intro h0
    have hg : g = C a * f := sub_eq_zero.1 h0
    rw [hg] at hfg hL
    have hf : f.natDegree = 0 :=
      natDegree_eq_zero_of_isUnit (hfg.isUnit_of_dvd' dvd_rfl (dvd_mul_left f (C a)))
    have hCf : (C a * f).natDegree ≤ f.natDegree := natDegree_C_mul_le a f
    unfold natDegDef_16 at hL
    omega

private theorem combinatorics_graph_eq_of_coprime_lem_12 {f g : k[X]} (hfg : IsCoprime f g) {v w : OnePoint k}
    (core_arithmetic_eq_lem_15176 : convexMeasureDef_430 v f g = 0) (hw : convexMeasureDef_430 w f g = 0) : v = w := by
  have hnz : ¬(f = 0 ∧ g = 0) := by
    rintro ⟨rfl, rfl⟩
    exact not_isCoprime_zero_zero hfg
  induction v with
  | infty =>
    induction w with
    | infty => rfl
    | coe b =>
      simp only [convexMeasureDef_430, OnePoint.elim_infty, OnePoint.elim_some] at core_arithmetic_eq_lem_15176 hw
      rw [core_arithmetic_eq_lem_15176, mul_zero, sub_zero] at hw
      exact absurd ⟨core_arithmetic_eq_lem_15176, hw⟩ hnz
  | coe a =>
    induction w with
    | infty =>
      simp only [convexMeasureDef_430, OnePoint.elim_infty, OnePoint.elim_some] at core_arithmetic_eq_lem_15176 hw
      rw [hw, mul_zero, sub_zero] at core_arithmetic_eq_lem_15176
      exact absurd ⟨hw, core_arithmetic_eq_lem_15176⟩ hnz
    | coe b =>
      simp only [convexMeasureDef_430, OnePoint.elim_some] at core_arithmetic_eq_lem_15176 hw
      by_contra hab
      have hab' : a - b ≠ 0 := sub_ne_zero.2 fun h => hab (by rw [h])
      have h1 : C (a - b) * f = 0 := by rw [C_sub]; linear_combination hw - core_arithmetic_eq_lem_15176
      have hf : f = 0 := (mul_eq_zero.1 h1).resolve_left (by rwa [C_eq_zero])
      rw [hf, mul_zero, sub_zero] at core_arithmetic_eq_lem_15176
      exact hnz ⟨hf, core_arithmetic_eq_lem_15176⟩

private theorem abelian_heights_ne_zero_of_val_lem {f g : k[X]} (hL : natDegDef_16 f g = 0) (v : OnePoint k) :
    valPrimeSpectrumDef_6 v 0 (convexMeasureDef_430 v f g) = 0 := by
  induction v with
  | infty => simp [valPrimeSpectrumDef_6, convexMeasureDef_430]
  | coe a =>
    simp only [valPrimeSpectrumDef_6, convexMeasureDef_430, OnePoint.elim_some]
    have hf : f.natDegree = 0 := by unfold natDegDef_16 at hL; omega
    have hg : g.natDegree = 0 := by unfold natDegDef_16 at hL; omega
    rw [eq_C_of_natDegree_eq_zero hf, eq_C_of_natDegree_eq_zero hg, ← C_mul, ← C_sub]
    exact rootMultiplicity_C _ _

end CombinatoricsGraphNs218

theorem coprime_eq_lem (N : Finset (OnePoint k)) (hN : N.card = 3) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) (h_step_hyp_18170 : ∀ v ∈ N, ∀ w ∈ N, v ≠ w → d < e v + e w) :
    ∃ f g : k[X], IsCoprime f g ∧ 1 ≤ natDegDef_16 f g ∧ natDegDef_16 f g ≤ d ∧ ∃ c : OnePoint k → ℕ,
      ∑ v ∈ N, c v ≤ d - natDegDef_16 f g ∧ ∀ v ∈ N, convexMeasureDef_430 v f g ≠ 0 ∧
        (c v < e v → coeffDef_78 f g v = v ∧ e v - c v ≤ valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g)) := by
  classical
  obtain ⟨F, G, hFG, h_diff_hyp_104, h_eq_hyp_7670, hc⟩ := CombinatoricsGraphNs218.core_arithmetic_le_lem_1182 N e d hsum
  have hgcd : gcd F G ≠ 0 := fun h0 => hFG ((gcd_eq_zero_iff F G).1 h0)
  obtain ⟨h, f, g, hh, hF, hG, hfg⟩ :
      ∃ h f g : k[X], h ≠ 0 ∧ F = h * f ∧ G = h * g ∧ IsCoprime f g :=
    ⟨gcd F G, F / gcd F G, G / gcd F G, hgcd,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_left F G)).symm,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_right F G)).symm,
      isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hgcd⟩
  have IsPolyCoeffNatDegLePred6 : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → p ≠ 0 →
      h.natDegree + p.natDegree ≤ d := by
    intro P p hP h_eq_hyp_4996 hp
    rw [hP, natDegree_mul hh hp] at h_eq_hyp_4996
    exact h_eq_hyp_4996
  have h_nat_deg_le_hyp_12 : h.natDegree ≤ d := by
    by_cases core_arithmetic_eq_zero_lem_46 : f = 0
    · have hg0 : g ≠ 0 := fun hg0 => hFG ⟨by rw [hF, core_arithmetic_eq_zero_lem_46, mul_zero], by rw [hG, hg0, mul_zero]⟩
      have := IsPolyCoeffNatDegLePred6 hG h_eq_hyp_7670 hg0
      omega
    · have := IsPolyCoeffNatDegLePred6 hF h_diff_hyp_104 core_arithmetic_eq_zero_lem_46
      omega
  have h_finrank_le_hyp_42 : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → h.natDegree + p.natDegree ≤ d := by
    intro P p hP h_eq_hyp_4996
    by_cases hp : p = 0
    · rw [hp, natDegree_zero]
      omega
    · exact IsPolyCoeffNatDegLePred6 hP h_eq_hyp_4996 hp
  have h_finrank_le_hyp_120 : h.natDegree + natDegDef_16 f g ≤ d := by
    have := h_finrank_le_hyp_42 hF h_diff_hyp_104
    have := h_finrank_le_hyp_42 hG h_eq_hyp_7670
    unfold natDegDef_16
    omega
  have coreArithmeticDef_2740 : ∀ v ∈ N, convexMeasureDef_430 v f g ≠ 0 →
      e v - valPrimeSpectrumDef_6 v (d - natDegDef_16 f g) h ≤ valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) :=
    fun v core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem => CombinatoricsGraphNs218.combinatorics_graph_le_lem_3190 hh hF hG h_diff_hyp_104 h_finrank_le_hyp_120 (hc v core_arithmetic_eq_lem_15176) coeff_ne_zero_of_val_lem
  have h_sum_hyp_240 : ∑ v ∈ N, valPrimeSpectrumDef_6 v (d - natDegDef_16 f g) h ≤ d - natDegDef_16 f g :=
    CombinatoricsGraphNs218.sum_le_of_nat_deg_lem N (by omega)
  have val_fld_5668 : 1 ≤ natDegDef_16 f g := by
    by_contra h_le_hyp_4022
    have h_le_hyp_4022 : natDegDef_16 f g = 0 := by omega
    have IsConvexMeasureExistsPred82 : (N.filter fun v => convexMeasureDef_430 v f g = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun v core_arithmetic_eq_lem_15176 w hw =>
        CombinatoricsGraphNs218.combinatorics_graph_eq_of_coprime_lem_12 hfg (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2 (Finset.mem_filter.1 hw).2
    have hcard := Finset.card_filter_add_card_filter_not (s := N)
      (fun v => convexMeasureDef_430 v f g = 0)
    obtain ⟨v, core_arithmetic_eq_lem_15176, w, hw, hvw⟩ := Finset.one_lt_card.1
      (show 1 < (N.filter fun v => ¬convexMeasureDef_430 v f g = 0).card by omega)
    rw [Finset.mem_filter] at core_arithmetic_eq_lem_15176 hw
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := coreArithmeticDef_2740 v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2
    have h_step_hyp_55148 := coreArithmeticDef_2740 w hw.1 hw.2
    rw [h_le_hyp_4022, CombinatoricsGraphNs218.abelian_heights_ne_zero_of_val_lem h_le_hyp_4022] at matrix_linear_eq_of_mvpoly_poly_lem_12 h_step_hyp_55148
    have hsub : ({v, w} : Finset (OnePoint k)) ⊆ N :=
      Finset.insert_subset core_arithmetic_eq_lem_15176.1 (Finset.singleton_subset_iff.2 hw.1)
    have hvw' := Finset.sum_le_sum_of_subset (f := fun u => valPrimeSpectrumDef_6 u (d - 0) h) hsub
    beta_reduce at hvw'
    rw [Finset.sum_pair hvw] at hvw'
    rw [h_le_hyp_4022] at h_sum_hyp_240
    have := h_step_hyp_18170 v core_arithmetic_eq_lem_15176.1 w hw.1 hvw
    omega
  refine ⟨f, g, hfg, val_fld_5668, by omega, fun v => valPrimeSpectrumDef_6 v (d - natDegDef_16 f g) h, h_sum_hyp_240, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have coeff_ne_zero_of_val_lem := CombinatoricsGraphNs218.matrix_linear_ne_zero_of_coprime_lem_4 hfg val_fld_5668 v
  refine ⟨coeff_ne_zero_of_val_lem, fun hlt => ?_⟩
  have hlt' : valPrimeSpectrumDef_6 v (d - natDegDef_16 f g) h < e v := hlt
  have hle := coreArithmeticDef_2740 v core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem
  exact ⟨CombinatoricsGraphNs218.polynomial_rings_eq_lem_2720 hfg coeff_ne_zero_of_val_lem (by omega), hle⟩

end ArtinDedekindLSeries.MatrixLinearNs760
