import Proofs.Derivation.DerivationMatrixDet33

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

namespace DerivationLaurentNs4

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_sym_8007 (P : aux_sym_9762 k F) (z : F) {i : ℤ} {f : F} (h : i < P.aux_sym_61 f) : P.aux_decl_4 z i f = 0 := by
  unfold aux_sym_9762.aux_decl_4; rw [if_pos h]

theorem coeff_eq_lem_23 (P : aux_sym_9762 k F) (z f : F) (i : ℤ) : (P.aux_decl_412 z f).coeff i = P.aux_decl_4 z i f := by
  have hb : BddBelow (Function.support fun i => P.aux_decl_4 z i f) := by
    refine ⟨P.aux_sym_61 f, fun l hl => ?_⟩
    by_contra h
    exact hl (aux_sym_8007 P z (lt_of_not_ge h))
  unfold aux_sym_9762.aux_decl_412
  rw [dif_pos hb.isWF.isPWO]

theorem aux_sym_1398 (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) : z ≠ 0 := by
  rintro rfl; rw [P.aux_sym_210] at hz; exact absurd hz (by norm_num)

end DerivationLaurentNs4

open DerivationLaurentNs4 in
theorem aux_lem_9319 : auxDef_12770 := by
  intro hC k F _ _ _ _ X P z hz
  have hM := hC.aux_sym_7194; have hA := hC.aux_sym_3120; have hK := hC.fld_124; have hV := hC.aux_sym_7926
  obtain ⟨φ, hφ, h_step_47166⟩ := hC.fld_2096 k F P z hz
  have hc : ∀ i f, P.aux_decl_4 z i f = (φ f).coeff i := fun i f => by rw [hφ, coeff_eq_lem_23]
  have z0 := aux_sym_1398 P hz
  have hA' : ∀ c : k, algebraMap k (LaurentSeries k) c = HahnSeries.single 0 c := fun c => by
    first
    | rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    | rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]; rfl
    | simp [HahnSeries.C_apply]
  have c1 : ∀ i f g, P.aux_decl_4 z i (f + g) = P.aux_decl_4 z i f + P.aux_decl_4 z i g := by
    intro i f g; simp only [hc, map_add, HahnSeries.coeff_add]
  have c2 : ∀ i (c : k) f, P.aux_decl_4 z i (c • f) = c * P.aux_decl_4 z i f := by
    intro i c f
    rw [hc, hc, Algebra.smul_def, map_mul, AlgHom.commutes, hA', HahnSeries.coeff_single_mul, sub_zero]
  have aux_sym_10146 : ∀ (i j : ℤ) f, P.aux_decl_4 z i (z ^ j * f) = P.aux_decl_4 z (i - j) f := by
    intro i j f
    rw [hc, hc, map_mul, map_zpow₀, h_step_47166, ← RatFunc.single_zpow, HahnSeries.coeff_single_mul, one_mul]
  have aux_sym_10046 : ∀ i c, P.aux_decl_4 z i (algebraMap k F c) = if i = 0 then c else 0 := by
    intro i c
    rw [hc, AlgHom.commutes]
    rw [hA', HahnSeries.coeff_single]
    by_cases h : i = 0 <;> simp [h]
  have aux_sym_4544 : ∀ i f, P.aux_decl_218 i f ↔ ∀ l < i, P.aux_decl_4 z l f = 0 := by
    intro i f
    by_cases hf : f = 0
    · subst hf
      simp only [P.aux_sym_10205, true_iff]
      intro l _
      rw [hc, map_zero, HahnSeries.coeff_zero]
    · rw [P.aux_iff_lem_967 hf]
      obtain ⟨h1, h2⟩ := hC.fld_1823 k F P z f hz hf
      constructor
      · intro h l hl; exact h1 l (by omega)
      · intro h; by_contra h'; exact h2 (h _ (by omega))
  have aux_sym_6317 : ∀ f, P.aux_decl_218 0 f → P.val f = P.aux_decl_4 z 0 f := by
    intro f hf
    have h1 := P.aux_sym_1310 hV hf
    have hg : P.aux_decl_218 0 ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      have hi : P.aux_decl_218 (-1) z⁻¹ := Or.inr (by rw [P.aux_eq_lem_15486 hM z0, hz])
      simpa using P.aux_sym_1014 hM h1 hi
    have he : f = (∑ i ∈ Finset.Ico (0 : ℤ) 1, algebraMap k F ((fun _ => P.val f) i) * z ^ i) +
        z ^ (1 : ℤ) * ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      simp only [show Finset.Ico (0 : ℤ) 1 = {0} from rfl, Finset.sum_singleton, zpow_zero,
        mul_one, zpow_one]
      field_simp
      ring
    have := (hC.fld_1145 k F P z f _ 0 1 _ hz hg (by norm_num) he).2 0 (by simp)
    exact this.symm
  refine ⟨c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, ?_, aux_sym_6317, ?_, ?_, ?_⟩
  · intro i f
    have hD := (X.aux_ne_zero_lem_1183 hK hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz).1
    let a : Derivation ℤ F F := aux_sym_31 X (X.D z)⁻¹
    have ha : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c; simp [a, aux_sym_31]
    have h := (hC.fld_264 k F P z a 0 hz ha).2 f i
    have h_step_48051 : a z = 1 := by simp [a, aux_sym_31, hD]
    have haf : a f = X.D f / X.D z := by simp [a, aux_sym_31, div_eq_inv_mul]
    rw [haf, h_step_48051, P.aux_lem_603 hM] at h
    rw [h]
    simp only [Derivation.zero_apply, zero_add]
    have h_step_11555 : ∀ j : ℤ, P.aux_decl_4 z j (1 : F) = if j = 0 then 1 else 0 := fun j => by
      simpa using aux_sym_10046 j 1
    simp only [h_step_11555, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc]
    split_ifs with hh
    · simp
    · rw [aux_sym_8007 P z (show i + 1 < P.aux_sym_61 f by omega), mul_zero]
  · intro i j f g hf hg
    have hzi : ∀ m : ℤ, P.aux_decl_218 (-m) (z ^ (-m)) := fun m => Or.inr (by rw [P.aux_eq_lem_11419 hM z0, hz]; ring_nf; rfl)
    have e1 : ∀ (m : ℤ) h, P.aux_decl_4 z m h = P.aux_decl_4 z 0 (z ^ (-m) * h) := fun m h => by
      rw [aux_sym_10146]; ring_nf
    have hf' : P.aux_decl_218 0 (z ^ (-i) * f) := by simpa using P.aux_sym_1014 hM (hzi i) hf
    have hg' : P.aux_decl_218 0 (z ^ (-j) * g) := by simpa using P.aux_sym_1014 hM (hzi j) hg
    have hfg : z ^ (-(i + j)) * (f * g) = (z ^ (-i) * f) * (z ^ (-j) * g) := by
      rw [neg_add, zpow_add₀ z0]; ring
    rw [e1 (i + j), e1 i, e1 j, hfg, ← aux_sym_6317 _ hf', ← aux_sym_6317 _ hg', ← aux_sym_6317 _ (by simpa using P.aux_sym_1014 hM hf' hg'),
      P.aux_lem_585 hM hA hK hV hf' hg']
  · intro n i q
    obtain ⟨hD, hKP⟩ := X.aux_ne_zero_lem_1183 hK hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz
    by_cases hq : q = 0
    · subst hq; simp [P.aux_sym_10205]
    · have hq' : q / X.D z ^ n ≠ 0 := div_ne_zero hq (zpow_ne_zero _ hD)
      rw [P.aux_iff_lem_967 hq, P.aux_iff_lem_967 hq', P.aux_eq_lem_10546 hM hq (zpow_ne_zero _ hD), P.aux_eq_lem_11419 hM hD, hKP]
      constructor <;> intro h <;> linarith
  · intro f
    exact hC.fld_775 k F X P P.aux_sym_350 z f (P.aux_eq_lem_12895 hC.fld_1474) hz
