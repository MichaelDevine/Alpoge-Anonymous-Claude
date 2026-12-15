module
public import Proofs.AbelianHeights.CorollariesMatrixDet74

@[expose] public section

namespace Corollaries

namespace AbelianHeightsNs472

open Filter Topology

noncomputable def mvpolyPolyDerivDef (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

lemma abelian_heights_eq_lem_2280 : Meromorphic (mvpolyPolyDerivDef W L) := by
  unfold mvpolyPolyDerivDef
  fun_prop

lemma abelian_heights_eq_lem_2100 {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ (mvpolyPolyDerivDef W L) z := by
  have h₁ := L.analyticOnNhd_derivWeierstrassP z hz
  have h₂ := L.analyticOnNhd_weierstrassP z hz
  unfold mvpolyPolyDerivDef
  fun_prop

lemma abelian_heights_eq_lem_642 : meromorphicOrderAt (mvpolyPolyDerivDef W L) 0 = -3 := by
  have hP : meromorphicOrderAt L.weierstrassP 0 = -2 := L.order_weierstrassP 0 (zero_mem _)
  have hP' : meromorphicOrderAt L.derivWeierstrassP 0 = ((-3 : ℤ) : WithTop ℤ) := by
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv (by norm_num) (by rw [hP]; norm_num)
  have hA : (-2 : WithTop ℤ) ≤ meromorphicOrderAt ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP) 0 := by
    classical
    rw [meromorphicOrderAt_smul (by fun_prop) (by fun_prop), meromorphicOrderAt_const, hP]
    split_ifs <;> simp
  have hB : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 :=
    analyticAt_const.meromorphicOrderAt_nonneg
  have h_prod_mem_hyp_4 : ((-3 : ℤ) : WithTop ℤ) < meromorphicOrderAt
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 := by
    refine lt_of_lt_of_le ?_ (meromorphicOrderAt_add (by fun_prop) (by fun_prop))
    have h₃₂ : ((-3 : ℤ) : WithTop ℤ) < -2 := WithTop.coe_lt_coe.2 (by norm_num : (-3 : ℤ) < -2)
    have h_step_hyp_24180 : (-2 : WithTop ℤ) ≤ 0 := WithTop.coe_le_coe.2 (by norm_num : (-2 : ℤ) ≤ 0)
    exact lt_of_lt_of_le h₃₂ (le_min hA (h_step_hyp_24180.trans hB))
  have hsplit : mvpolyPolyDerivDef W L = L.derivWeierstrassP +
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) := by
    ext z
    simp only [mvpolyPolyDerivDef, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [hsplit, meromorphicOrderAt_add_eq_left_of_lt (by fun_prop) (hP' ▸ h_prod_mem_hyp_4), hP']
  rfl

lemma abelian_heights_eq_lem_744 {z : ℂ} (hz : z ∉ L.lattice) :
    derivDef_30 W L z = ((-2 : ℂ) • (mvpolyPolyDerivDef W L)⁻¹) z := by
  simp [derivDef_30, hz, mvpolyPolyDerivDef, div_eq_mul_inv]

lemma abelian_heights_ne_lem_40 (x : ℂ) : derivDef_30 W L =ᶠ[𝓝[≠] x] (-2 : ℂ) • (mvpolyPolyDerivDef W L)⁻¹ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds x)] with z hzx hz
  exact abelian_heights_eq_lem_744 W L fun h ↦ hz ⟨h, hzx⟩

lemma abelian_heights_eq_lem_1128 : Meromorphic (derivDef_30 W L) := fun x ↦
  ((abelian_heights_eq_lem_2280 W L x).inv.const_smul (-2 : ℂ)).congr (abelian_heights_ne_lem_40 W L x).symm

lemma abelian_heights_eq_lem_3190 (x : ℂ) :
    meromorphicOrderAt (derivDef_30 W L) x = -meromorphicOrderAt (mvpolyPolyDerivDef W L) x := by
  rw [meromorphicOrderAt_congr (abelian_heights_ne_lem_40 W L x),
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num), meromorphicOrderAt_inv]

lemma abelian_heights_eq_lem_2624 {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    derivDef_30 W L (z + l) = derivDef_30 W L z := by
  have h₁ : L.weierstrassP (z + l) = L.weierstrassP z := L.weierstrassP_add_coe z ⟨l, hl⟩
  have h₂ : L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
    L.derivWeierstrassP_add_coe z ⟨l, hl⟩
  have h₃ : z + l ∈ L.lattice ↔ z ∈ L.lattice := Submodule.add_mem_iff_left (p := L.lattice) hl
  by_cases hz : z ∈ L.lattice
  · simp [derivDef_30, hz, h₃.2 hz]
  · simp [derivDef_30, hz, mt h₃.1 hz, h₁, h₂]

lemma abelian_heights_ne_lem_2 (x : ℂ) : meromorphicOrderAt (mvpolyPolyDerivDef W L) x ≠ ⊤ :=
  MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    ((abelian_heights_eq_lem_2280 W L).meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ x)
    (by rw [abelian_heights_eq_lem_642]; exact WithTop.coe_ne_top)

lemma abs_eq_lem_1228 {l : ℂ} (hl : l ∉ L.lattice) :
    {z | derivDef_30 W L (z + l) = derivDef_30 W L z}.Countable := by
  have hf := abelian_heights_eq_lem_1128 W L
  have h_step_hyp_58956 : Meromorphic (derivDef_30 W L ∘ (· + l) - derivDef_30 W L) :=
    (Meromorphic.meromorphic_comp_add_const_iff_meromorphic.2 hf).sub hf
  have h₀ : meromorphicOrderAt (derivDef_30 W L ∘ (· + l) - derivDef_30 W L) 0 ≠ ⊤ := by
    intro htop
    have heq : derivDef_30 W L ∘ (· + l) =ᶠ[𝓝[≠] 0] derivDef_30 W L := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with z hz
      simpa [sub_eq_zero] using hz
    have h₁ := meromorphicOrderAt_congr heq
    rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add,
      abelian_heights_eq_lem_3190, abelian_heights_eq_lem_3190, abelian_heights_eq_lem_642] at h₁
    have hnn := (abelian_heights_eq_lem_2100 W L hl).meromorphicOrderAt_nonneg
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (abelian_heights_ne_lem_2 W L l)
    rw [← hn] at h₁ hnn
    have h₂ : -n = (3 : ℤ) := by
      apply WithTop.coe_injective
      change -(n : WithTop ℤ) = ((3 : ℤ) : WithTop ℤ)
      rw [h₁]
      norm_num
    have h₃ : (0 : ℤ) ≤ n := by exact_mod_cast hnn
    omega
  have core_arithmetic_eq_lem_7230 : ∀ u ∈ Set.univ, meromorphicOrderAt (derivDef_30 W L ∘ (· + l) - derivDef_30 W L) u ≠ ⊤ :=
    fun u _ ↦ MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (h_step_hyp_58956.meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) h₀
  have h_step_hyp_55714 := MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
    (h_step_hyp_58956.meromorphicOn (s := Set.univ)) core_arithmetic_eq_lem_7230
  have h_card_hyp_132 := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin
      (s := {z | (derivDef_30 W L ∘ (· + l) - derivDef_30 W L) z = 0}) (U := Set.univ)
      h_step_hyp_55714)
  simpa [sub_eq_zero] using h_card_hyp_132

end AbelianHeightsNs472

theorem abelian_heights_eq_lem_640 : AbelianHeightsNs472 := fun W L ↦
  ⟨AbelianHeightsNs472.abelian_heights_eq_lem_1128 W L, fun _ hl z ↦ AbelianHeightsNs472.abelian_heights_eq_lem_2624 W L hl z,
    fun _ hl ↦ AbelianHeightsNs472.abs_eq_lem_1228 W L hl⟩

end Corollaries
