module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries7

@[expose] public section

namespace AuxNs3019

namespace aux_sym_8694

open Filter Topology

noncomputable def aux_decl_84 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

lemma aux_lem_23642 : Meromorphic (aux_decl_84 W L) := by
  unfold aux_decl_84
  fun_prop

lemma complex_analytic_lem_97 {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ (aux_decl_84 W L) z := by
  have h₁ := L.analyticOnNhd_derivWeierstrassP z hz
  have h₂ := L.analyticOnNhd_weierstrassP z hz
  unfold aux_decl_84
  fun_prop

lemma aux_eq_lem_3472 : meromorphicOrderAt (aux_decl_84 W L) 0 = -3 := by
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
  have h_step_12352 : ((-3 : ℤ) : WithTop ℤ) < meromorphicOrderAt
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 := by
    refine lt_of_lt_of_le ?_ (meromorphicOrderAt_add (by fun_prop) (by fun_prop))
    have h₃₂ : ((-3 : ℤ) : WithTop ℤ) < -2 := WithTop.coe_lt_coe.2 (by norm_num : (-3 : ℤ) < -2)
    have h_step_21424 : (-2 : WithTop ℤ) ≤ 0 := WithTop.coe_le_coe.2 (by norm_num : (-2 : ℤ) ≤ 0)
    exact lt_of_lt_of_le h₃₂ (le_min hA (h_step_21424.trans hB))
  have hsplit : aux_decl_84 W L = L.derivWeierstrassP +
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) := by
    ext z
    simp only [aux_decl_84, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [hsplit, meromorphicOrderAt_add_eq_left_of_lt (by fun_prop) (hP' ▸ h_step_12352), hP']
  rfl

lemma complex_eq_lem_187 {z : ℂ} (hz : z ∉ L.lattice) :
    weierstrassComplexDef_5 W L z = ((-2 : ℂ) • (aux_decl_84 W L)⁻¹) z := by
  simp [weierstrassComplexDef_5, hz, aux_decl_84, div_eq_mul_inv]

lemma complex_nhds_ne_lem_7 (x : ℂ) : weierstrassComplexDef_5 W L =ᶠ[𝓝[≠] x] (-2 : ℂ) • (aux_decl_84 W L)⁻¹ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds x)] with z hzx hz
  exact complex_eq_lem_187 W L fun h ↦ hz ⟨h, hzx⟩

lemma aux_lem_11505 : Meromorphic (weierstrassComplexDef_5 W L) := fun x ↦
  ((aux_lem_23642 W L x).inv.const_smul (-2 : ℂ)).congr (complex_nhds_ne_lem_7 W L x).symm

lemma eq_of_complex_lem_1101 (x : ℂ) :
    meromorphicOrderAt (weierstrassComplexDef_5 W L) x = -meromorphicOrderAt (aux_decl_84 W L) x := by
  rw [meromorphicOrderAt_congr (complex_nhds_ne_lem_7 W L x),
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num), meromorphicOrderAt_inv]

lemma aux_sym_9111 {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    weierstrassComplexDef_5 W L (z + l) = weierstrassComplexDef_5 W L z := by
  have h₁ : L.weierstrassP (z + l) = L.weierstrassP z := L.weierstrassP_add_coe z ⟨l, hl⟩
  have h₂ : L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
    L.derivWeierstrassP_add_coe z ⟨l, hl⟩
  have h₃ : z + l ∈ L.lattice ↔ z ∈ L.lattice := Submodule.add_mem_iff_left (p := L.lattice) hl
  by_cases hz : z ∈ L.lattice
  · simp [weierstrassComplexDef_5, hz, h₃.2 hz]
  · simp [weierstrassComplexDef_5, hz, mt h₃.1 hz, h₁, h₂]

lemma ne_of_complex_lem_2 (x : ℂ) : meromorphicOrderAt (aux_decl_84 W L) x ≠ ⊤ :=
  MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    ((aux_lem_23642 W L).meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ x)
    (by rw [aux_eq_lem_3472]; exact WithTop.coe_ne_top)

lemma aux_sym_8901 {l : ℂ} (hl : l ∉ L.lattice) :
    {z | weierstrassComplexDef_5 W L (z + l) = weierstrassComplexDef_5 W L z}.Countable := by
  have hf := aux_lem_11505 W L
  have h_step_52181 : Meromorphic (weierstrassComplexDef_5 W L ∘ (· + l) - weierstrassComplexDef_5 W L) :=
    (Meromorphic.meromorphic_comp_add_const_iff_meromorphic.2 hf).sub hf
  have h₀ : meromorphicOrderAt (weierstrassComplexDef_5 W L ∘ (· + l) - weierstrassComplexDef_5 W L) 0 ≠ ⊤ := by
    intro htop
    have heq : weierstrassComplexDef_5 W L ∘ (· + l) =ᶠ[𝓝[≠] 0] weierstrassComplexDef_5 W L := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with z hz
      simpa [sub_eq_zero] using hz
    have h₁ := meromorphicOrderAt_congr heq
    rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add,
      eq_of_complex_lem_1101, eq_of_complex_lem_1101, aux_eq_lem_3472] at h₁
    have hnn := (complex_analytic_lem_97 W L hl).meromorphicOrderAt_nonneg
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_of_complex_lem_2 W L l)
    rw [← hn] at h₁ hnn
    have h₂ : -n = (3 : ℤ) := by
      apply WithTop.coe_injective
      change -(n : WithTop ℤ) = ((3 : ℤ) : WithTop ℤ)
      rw [h₁]
      norm_num
    have h₃ : (0 : ℤ) ≤ n := by exact_mod_cast hnn
    omega
  have aux_sym_3246 : ∀ u ∈ Set.univ, meromorphicOrderAt (weierstrassComplexDef_5 W L ∘ (· + l) - weierstrassComplexDef_5 W L) u ≠ ⊤ :=
    fun u _ ↦ MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (h_step_52181.meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) h₀
  have h_step_49337 := MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
    (h_step_52181.meromorphicOn (s := Set.univ)) aux_sym_3246
  have h_step_40890 := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin
      (s := {z | (weierstrassComplexDef_5 W L ∘ (· + l) - weierstrassComplexDef_5 W L) z = 0}) (U := Set.univ)
      h_step_49337)
  simpa [sub_eq_zero] using h_step_40890

end aux_sym_8694

theorem aux_lem_6739 : aux_sym_8694 := fun W L ↦
  ⟨aux_sym_8694.aux_lem_11505 W L, fun _ hl z ↦ aux_sym_8694.aux_sym_9111 W L hl z,
    fun _ hl ↦ aux_sym_8694.aux_sym_8901 W L hl⟩

end AuxNs3019
