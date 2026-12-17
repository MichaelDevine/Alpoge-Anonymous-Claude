import Proofs.IntermediateField.IntermediateFieldAlgHomFilter2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_23599 : auxDef_6000 := by
  intro cl va aux_sym_5955 la re k K _ _ _ _ X s b hb β L w hw hf h1 φ hφ t ht hy
  have := AuxNs699.fld_2218 (k := k) K
  have : Nonempty (Fin s) := ⟨⟨0, by have := hb.two; omega⟩⟩
  obtain ⟨-, -, -, fin, -⟩ := va.aux_sym_3699 k K X s b hb
  obtain ⟨-, -, r1, r2⟩ := re k K X s b hb w φ hφ
  refine Real.iSup_le (fun ⟨i, j⟩ => ?_) ht
  by_cases he : b j - b i = 0
  · simpa [aux_sym_7356, aux_decl_53, sub_eq_zero.mp he, hw.ne'] using ht
  simp only [aux_sym_7356, aux_decl_53]
  rw [β.map_sub_swap (b i) (b j)]
  generalize hE : b j - b i = e at he
  have hρ : (0 : ℝ) < β e := by exact_mod_cast (Valuation.pos_iff β).mpr he
  set P : ℝ := ∏ l, max (β e : ℝ) (β (b i - b l)) with hP
  have P0 : 0 < P := Finset.prod_pos fun _ _ => lt_max_of_lt_left hρ
  have aux_sym_8380 : 0 ≤ t * (P / β e) ^ w := by positivity
  rw [← inv_div, inv_pow, mul_inv_le_iff₀ (by positivity)]
  refine Real.iSup_le (fun n => ?_) aux_sym_8380
  rw [one_div, Real.rpow_inv_le_iff_of_pos (le_trans (by positivity) ((va.poly k β _ _ hρ).coeff _ 0)) aux_sym_8380
    (by positivity), ← Nat.cast_succ, Real.rpow_natCast]
  refine la k β L ((Finset.range (L + 1)).filter fun l => ¬b i + l * e ∈ Set.range b) _ _ e _ h1
    (fun l hl => by have := Finset.mem_range.mp (Finset.mem_filter.mp hl).1; omega) ?_ he fun l hl => ?_
  · have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (L + 1)) fun l : ℕ => b i + l * e ∈ Set.range b
    have h3 : ((Finset.range (L + 1)).filter fun l : ℕ => b i + l * e ∈ Set.range b).card ≤ (Finset.univ.image b).card :=
      Finset.card_le_card_of_injOn (fun l => b i + l * e) (fun l hl => by simpa using (Finset.mem_filter.mp hl).2)
        fun l _ l' _ h => by simpa [he] using h
    have h4 : (Finset.univ.image b).card ≤ s := Finset.card_image_le.trans (by simp)
    have h5 := (va.aux_sym_1537 k K X s b hb w φ hφ (n + 1)).2
    have aux_sym_10106 : (s - 2) * w * (n + 1) ≤ s * w * aux_sym_377 X := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) n.2
    rw [Finset.card_range] at h2
    unfold AuxNs3805 at hf
    omega
  obtain ⟨l1, aux_sym_1247⟩ := Finset.mem_filter.mp hl
  rw [aux_sym_5955 k K X s b hb _ (fun y hy => by simpa using aux_lem_32906 cl (r1 y hy) (n + 1)) _ aux_sym_1247]
  refine (congrArg (aux_decl_53 β) (finsum_mem_eq_finite_toFinset_sum _ (fin _))).trans_le ?_
  refine Finset.sum_induction _ (fun a => aux_decl_53 β a ≤ _) (fun a a' h h' => (of_valuation_nnreal_lem_2 β a a').trans (max_le h h'))
    (by simpa [aux_decl_53] using pow_nonneg aux_sym_8380 _) fun y hy' => ?_
  have hx := AuxNs346.aux_sym_4252 cl ((fin _).mem_toFinset.mp hy')
  have h2 := hy y ⟨hx.1, hx.2 ▸ aux_sym_1247, i, j, l, by have := Finset.mem_range.mp l1; omega, hE ▸ hx.2⟩
  obtain ⟨l₀, h3⟩ := exists_eq_ciInf_of_finite (f := fun l => aux_decl_53 β (y.val X.x - b l))
  rw [← h3, hx.2] at h2
  rw [((AuxNs346.mul cl ⟨(r2 y hx.1 (hx.2 ▸ aux_sym_1247)).1, rfl⟩ ((hx.aux_sym_310 cl b).pow cl w)).pow cl _).2]
  simp only [aux_decl_53, map_pow, map_mul, map_prod, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_prod] at h2 ⊢
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))) _
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀' hρ, hP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
  refine mul_le_mul (le_max_left _ _) (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun m _ => ?_) (by positivity)
    (by positivity)
  rw [show b i + l * e - b m = l * e + (b i - b m) by ring]
  refine (of_valuation_nnreal_lem_2 β _ _).trans (max_le_max ?_ le_rfl)
  rw [map_mul]
  exact mul_le_of_le_one_left hρ.le ((of_valuation_nnreal_lem_2 β).apply_natCast_le_one (by simp) (by simp))

end aux_sym_5167.AuxNs6225.AuxStruct29
