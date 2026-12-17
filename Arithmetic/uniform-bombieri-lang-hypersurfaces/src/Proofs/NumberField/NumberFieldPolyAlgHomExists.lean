import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

open NumberField Height Module Polynomial

namespace AuxNs5003

theorem aux_lem_19611 (f : ℤ[X]) (d : ℕ) (hf : f.natDegree = d) :
    ∃ α : Fin d → ℂ, polyProdDef_14 f α := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  set p := f.map (algebraMap ℤ ℂ) with h_step_12248
  have hcard : Multiset.card p.roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, h_step_12248, natDegree_map_eq_of_injective hinj, hf]
  have hp : C p.leadingCoeff * (p.roots.map fun a => X - C a).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  set l := p.roots.toList with h_step_249
  have hl : l.length = d := by rw [h_step_249, Multiset.length_toList, hcard]
  subst hl
  clear_value l
  have hroots : p.roots = (l : Multiset ℂ) := by rw [h_step_249, Multiset.coe_toList]
  refine ⟨fun i => l[(i : ℕ)], ?_⟩
  unfold polyProdDef_14
  rw [← leadingCoeff_map_of_injective hinj]
  show p = C p.leadingCoeff * ∏ i : Fin l.length, (X - C l[(i : ℕ)])
  conv_lhs => rw [← hp]
  congr 1
  rw [hroots, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem]
  exact Fintype.prod_equiv (finCongr (List.length_map _)) _ _ fun i => by simp

end AuxNs5003

open AuxNs5003 in
theorem AuxNs5003 : auxDef_2639 := by
  intro discr hsize transform aux_sym_9007 aux_sym_7373 d hd ε hε
  obtain ⟨cs, h_step_29430, hcs⟩ := hsize.2 d
  obtain ⟨cc, h_step_37600, hcc⟩ := aux_sym_9007 d (by omega)
  obtain ⟨aux_sym_10117, hBD⟩ := aux_sym_7373 d ε hε
  refine ⟨cc * cs ^ (d - 2) * aux_sym_10117, ?_⟩
  intro f hf hD x y V hxy hV hV0
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := aux_lem_19611 f d hf
  obtain ⟨h_step_6413, g, β, hg, hgl, h_step_234, hβ, h_step_44770⟩ := transform f d x y V α hf hα hxy hV hV0
  have aux_sym_8036 : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [h_step_6413, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := hcc α x y aux_sym_8036
  obtain ⟨-, hdisc⟩ := discr ℤ ℂ f d α aux_sym_706 hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with h_step_45036
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, h_step_45036]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨hs1, -, -, -, hM, -⟩ := hcs f aux_sym_706 hf
  have hM' := hM α hα
  have h_step_29693 : g.discr ≠ 0 := h_step_234 ▸ hD
  have hdiam := (hBD g hg h_step_29693 (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, h_step_234] at hdiam
  rw [← h_step_44770 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm h_step_6413
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with h_step_2211
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have aux_sym_2099 : min |(f.discr : ℝ)| (aux_sym_6549 f.discr * s) = s * min (aux_sym_6549 f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← h_step_2211, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (aux_sym_6549 _) s]
  rw [aux_sym_2099] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set aux_sym_3340 := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set aux_sym_9070 := ‖β a - β b‖
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ aux_sym_3340 := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have aux_sym_1538 : d - 1 = (d - 2) + 1 := by omega
  have key : s * H ^ (d - 2) ≤ s * (cc * cs ^ (d - 2) * aux_sym_10117 * aux_sym_6549 V * min (aux_sym_6549 f.discr) s *
      aux_sym_7962.size f ^ (d - 2) * aux_sym_6549 (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (cc * aux_sym_3340 ^ (d - 2) * Lp * aux_sym_9070) := by gcongr
      _ = cc * (A * aux_sym_3340) ^ (d - 2) * ((A * Lp) * aux_sym_9070) := by rw [aux_sym_1538]; ring
      _ ≤ cc * (cs * aux_sym_7962.size f) ^ (d - 2) * (|(V : ℝ)| * aux_sym_9070) := by
          rw [← hVn]; gcongr
      _ ≤ cc * (cs * aux_sym_7962.size f) ^ (d - 2) *
          (aux_sym_10117 * aux_sym_6549 V * (s * min (aux_sym_6549 f.discr) s) * aux_sym_6549 (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hs0

end aux_sym_5167.aux_sym_7962.aux_sym_279
