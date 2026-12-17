module
public import Proofs.IntermediateField.IntermediateFieldPolyFinsuppEq2
public import Proofs.IntermediateField.IntermediateFieldPolyExpEq2
public import Proofs.IntermediateField.IntermediateFieldFinrank

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]

variable {sp : aux_sym_360 k L → aux_sym_360 aux_sym_1352 aux_sym_1288} {z : L}

theorem AuxNs2483.aux_eq_lem_13484 (aux_sym_2720 : R.AuxNs2483 sp) (h : R.AuxNs168) (hz : R.AuxNs456 z) :
    aux_sym_10661 aux_sym_1352 (R.aux_sym_269 z) = (aux_sym_10661 k z).mapDomain sp := by
  classical
  have hzs := hz.isSeparating
  have hzb := hz.fld_1760
  refine aux_eq_lem_13734 (fun Q => ?_) ?_
  swap
  · rw [aux_eq_lem_97, (aux_eq_lem_6994 hzs).1, (aux_eq_lem_6994 hzb).1, h.aux_sym_9579]
  obtain ⟨x, hx⟩ := h.fld_1539
  obtain ⟨t, ht, h_step_40429⟩ : ∃ t, R.AuxNs4300 t ∧ Q.1 (R.aux_sym_269 t) ≤ 1 := by
    rcases le_total (Q.1 (R.aux_sym_269 x)) 1 with hle | hle
    · exact ⟨x, hx, hle⟩
    · refine ⟨x⁻¹, hx.aux_decl_130, ?_⟩
      rw [aux_eq_lem_14107, map_inv₀]
      exact inv_le_one_of_one_le₀ hle
  obtain ⟨m₀, hm₀⟩ := finset_ne_zero_lem_5 ht.transcendental h_step_40429
  obtain ⟨m₁, hm₁⟩ := ht.aux_eq_lem_5306 h.aux_sym_9579
  obtain ⟨b, hbL, aux_sym_989, h_step_53993, -⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) ∅
  obtain ⟨a, h_step_4123, h_step_24638, hab⟩ := hm₁ (max m₀ m₁) (le_max_right _ _) b hbL
  set m := max m₀ m₁
  have hE : (0 : aux_sym_4569 k L) ≤ m • (aux_sym_3308 k t)⁻ := nsmul_nonneg (negPart_nonneg _) m
  have hd := aux_sym_2720 _ _ (aux_mem_lem_1105 hzs hE h_step_4123)
  rw [hz.fld_2805 a h_step_24638, hab] at hd
  obtain ⟨aux_sym_6653, h_step_2756⟩ := aux_ne_zero_lem_682 hzb h_step_53993
  have hQ := (aux_iff_lem_1910 aux_sym_6653).1 hd Q
  rw [h_step_2756] at hQ
  have h_step_52772 : ((2 • m • (aux_sym_3308 k t)⁻).mapDomain sp) Q = 0 := by
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, ← aux_sym_2720.aux_eq_lem_12925 ht]
    simp [(aux_iff_lem_815).2 h_step_40429]
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, h_step_52772, add_zero] at hQ
  linarith

theorem AuxNs2483.aux_eq_lem_13526 (aux_sym_2720 : R.AuxNs2483 sp) (h : R.AuxNs168) (hz : R.AuxNs456 z)
    (n : ℕ) : submoduleDef_147 aux_sym_1352 (R.aux_sym_269 z) n = aux_sym_2217 (((n : ℤ) • aux_sym_10661 k z).mapDomain sp) := by
  rw [submoduleDef_147, aux_sym_2720.aux_eq_lem_13484 h hz, Finsupp.mapDomain_smul]

omit [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
theorem aux_le_lem_5063 (hz : auxDef_12956 k z) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ aux_sym_2928 k L) :
    2 * (aux_sym_2928 k L : ℤ) ≤ ((n : ℤ) • aux_sym_10661 k z).degree := by
  rw [map_zsmul, (aux_eq_lem_6994 hz).1, smul_eq_mul]
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hg' : (2 : ℤ) ≤ aux_sym_2928 k L := by exact_mod_cast hg
  nlinarith

theorem AuxNs2483.aux_eq_lem_1578 (aux_sym_2720 : R.AuxNs2483 sp) (h : R.AuxNs168) (hz : R.AuxNs456 z)
    {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ aux_sym_2928 k L) :
    R.submoduleDef_56 (submoduleDef_147 k z n) = submoduleDef_147 aux_sym_1352 (R.aux_sym_269 z) n := by
  rw [submoduleDef_147, aux_sym_2720.aux_eq_lem_6212 h ((aux_le_lem_5063 hz.isSeparating hn hg).trans' (by omega)),
    ← aux_sym_2720.aux_eq_lem_13526 h hz n, submoduleDef_147]

end AuxNs353

end aux_sym_5167.aux_sym_3096
