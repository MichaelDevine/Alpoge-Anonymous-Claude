import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open NumberField Height Module Polynomial

namespace CombinatoricsGraphNs784

theorem inj_prod_exists_lem (f : ℤ[X]) (d : ℕ) (hf : f.natDegree = d) :
    ∃ α : Fin d → ℂ, IsProdEqPred16 f α := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  set p := f.map (algebraMap ℤ ℂ) with h_step_hyp_13888
  have hcard : Multiset.card p.roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, h_step_hyp_13888, natDegree_map_eq_of_injective hinj, hf]
  have hp : C p.leadingCoeff * (p.roots.map fun a => X - C a).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  set l := p.roots.toList with h_step_hyp_316
  have hl : l.length = d := by rw [h_step_hyp_316, Multiset.length_toList, hcard]
  subst hl
  clear_value l
  have hroots : p.roots = (l : Multiset ℂ) := by rw [h_step_hyp_316, Multiset.coe_toList]
  refine ⟨fun i => l[(i : ℕ)], ?_⟩
  unfold IsProdEqPred16
  rw [← leadingCoeff_map_of_injective hinj]
  show p = C p.leadingCoeff * ∏ i : Fin l.length, (X - C l[(i : ℕ)])
  conv_lhs => rw [← hp]
  congr 1
  rw [hroots, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem]
  exact Fintype.prod_equiv (finCongr (List.length_map _)) _ _ fun i => by simp

end CombinatoricsGraphNs784

open CombinatoricsGraphNs784 in
theorem CombinatoricsGraphNs784 : IsArtinGaloisEqPred402 := by
  intro discr hsize transform val_fld_5482 val_fld_4474 d hd ε hε
  obtain ⟨cs, h_le_hyp_8200, hcs⟩ := hsize.2 d
  obtain ⟨cc, h_step_hyp_42596, hcc⟩ := val_fld_5482 d (by omega)
  obtain ⟨IsTensorLiouvilleExistsPred64, hBD⟩ := val_fld_4474 d ε hε
  refine ⟨cc * cs ^ (d - 2) * IsTensorLiouvilleExistsPred64, ?_⟩
  intro f hf hD x y V hxy hV hV0
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := inj_prod_exists_lem f d hf
  obtain ⟨h_step_hyp_7316, g, β, hg, hgl, h_mem_hyp_16, hβ, h_lt_hyp_1854⟩ := transform f d x y V α hf hα hxy hV hV0
  have coeff_ne_zero_of_val_lem : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [h_step_hyp_7316, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := hcc α x y coeff_ne_zero_of_val_lem
  obtain ⟨-, hdisc⟩ := discr ℤ ℂ f d α core_arithmetic_eq_zero_lem_46 hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with h_step_hyp_50862
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, h_step_hyp_50862]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨hs1, -, -, -, hM, -⟩ := hcs f core_arithmetic_eq_zero_lem_46 hf
  have hM' := hM α hα
  have h_discr_ne_zero_hyp_2 : g.discr ≠ 0 := h_mem_hyp_16 ▸ hD
  have hdiam := (hBD g hg h_discr_ne_zero_hyp_2 (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, h_mem_hyp_16] at hdiam
  rw [← h_lt_hyp_1854 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm h_step_hyp_7316
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with h_step_hyp_2560
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have artin_galois_exists_of_submodule_matrix_lem : min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * s) = s * min (sum_mem_of_ideal_lem_10 f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← h_step_hyp_2560, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (sum_mem_of_ideal_lem_10 _) s]
  rw [artin_galois_exists_of_submodule_matrix_lem] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set MatrixLinearNs898 := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set coreArithmeticDef_2398 := ‖β a - β b‖
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ MatrixLinearNs898 := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have core_arithmetic_eq_lem_3242 : d - 1 = (d - 2) + 1 := by omega
  have key : s * H ^ (d - 2) ≤ s * (cc * cs ^ (d - 2) * IsTensorLiouvilleExistsPred64 * sum_mem_of_ideal_lem_10 V * min (sum_mem_of_ideal_lem_10 f.discr) s *
      MilnorWood.size f ^ (d - 2) * sum_mem_of_ideal_lem_10 (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (cc * MatrixLinearNs898 ^ (d - 2) * Lp * coreArithmeticDef_2398) := by gcongr
      _ = cc * (A * MatrixLinearNs898) ^ (d - 2) * ((A * Lp) * coreArithmeticDef_2398) := by rw [core_arithmetic_eq_lem_3242]; ring
      _ ≤ cc * (cs * MilnorWood.size f) ^ (d - 2) * (|(V : ℝ)| * coreArithmeticDef_2398) := by
          rw [← hVn]; gcongr
      _ ≤ cc * (cs * MilnorWood.size f) ^ (d - 2) *
          (IsTensorLiouvilleExistsPred64 * sum_mem_of_ideal_lem_10 V * (s * min (sum_mem_of_ideal_lem_10 f.discr) s) * sum_mem_of_ideal_lem_10 (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hs0

end Arithmetic2.MilnorWood.MatrixLinearNs110
