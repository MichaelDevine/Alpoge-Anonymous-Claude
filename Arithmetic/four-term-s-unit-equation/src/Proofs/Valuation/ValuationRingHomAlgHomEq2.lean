import Proofs.IntermediateField.IntermediateFieldValuationDerivationMem13
import Proofs.Valuation.ValuationDerivationFinsetLe2
import Proofs.Valuation.ValuationDerivationRingHomEq
import Proofs.Valuation.ValuationDerivationMatrixLt3

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_eq_lem_3325 (q : ℝ) (n m : ℕ) (h : q * n = m) : aux_sym_326 q ^ n = (1 / 2) ^ m := by
  rw [aux_sym_326, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]

theorem aux_lem_30305 : AuxNs6628.derivationAlgHomComplexDef_6 := by
  intro K F _ _ _ _ _ _ D a ζ B C X L i h2 hζ hD hC hS hM hB h_step_48495 hN hR h_step_24630 h_step_2179 h_step_49295 hcyc
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_step_6134 : (algebraMap K F ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have h_step_53540 : ‖ζ‖ = 1 := by
    have e := congrArg norm hζ
    rw [norm_pow, norm_neg, norm_one] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by norm_num)).1 e
  have z0 : ζ ≠ 0 := fun z => by rw [z, norm_zero] at h_step_53540; exact zero_ne_one h_step_53540
  obtain ⟨p, q, ε, p0, q0, ε0, h_step_22500, e0, e1, aux_sym_7858⟩ : ∃ (p q : Fin 4) (ε : K), p ≠ 0 ∧ q ≠ 0 ∧ ε ≠ 0 ∧
      ‖ε‖ = 1 ∧ aux_sym_4461.aux_sym_425 (algebraMap K F ζ) i a 0 = a 0 ∧
      aux_sym_4461.aux_sym_425 (algebraMap K F ζ) i a 1 = algebraMap K F ε * a p ∧
      aux_sym_4461.aux_sym_425 (algebraMap K F ζ) i a 3 = algebraMap K F ε * a q := by
    fin_cases i
    · exact ⟨1, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [aux_sym_4461.aux_sym_425], by simp [aux_sym_4461.aux_sym_425]⟩
    · exact ⟨2, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [aux_sym_4461.aux_sym_425], by simp [aux_sym_4461.aux_sym_425]⟩
    · exact ⟨3, 1, ζ, by decide, by decide, z0, h_step_53540, rfl, by simp [aux_sym_4461.aux_sym_425], by simp [aux_sym_4461.aux_sym_425]⟩
  set b := aux_sym_4461.aux_sym_425 (algebraMap K F ζ) i a with hb
  have aux_sym_6682 : aux_sym_4461.aux_sym_9970 D b := by
    have h := (h_step_24630 K F D (C.S C.root).aux_sym_6643 (C.S C.root).δ0 a (algebraMap K F ζ) (by simpa using (C.S C.root).small)
      (C.S C.root).aux_sym_1668 h_step_6134 hS (i, false)).1
    simpa [aux_sym_4461.aux_sym_78, aux_sym_4461.aux_sym_389] using h
  have aux_sym_5420 : ∀ j, a j ≠ 0 := hS.ne
  have h_step_53211 : algebraMap K F ε ≠ 0 := (map_ne_zero _).2 ε0
  have h_step_2913 : b 1 / b 3 = a p * (a q)⁻¹ := by rw [e1, aux_sym_7858, mul_div_mul_left _ _ h_step_53211, div_eq_mul_inv]
  obtain ⟨u, hu, hu0⟩ := IntermediateFieldValuationNs20.valuation_lt_of_derivation_lem hD (aux_sym_6682.ne 3) (aux_sym_6682.aux_sym_8187 0 3 (by decide))
  have aux_sym_1735 : ∀ (v : Valuation F Γ) j, v (a j) ≠ 0 := fun v j => (Valuation.ne_zero_iff v).2 (aux_sym_5420 j)
  have h_step_2014 : u (algebraMap K F ε) = 1 := IntermediateFieldValuationNs20.aux_lem_24280 hu ε0
  have h_step_40728 : u (a 0) < u (a q) := by
    have h := aux_lt_lem_579 hu0 ((Valuation.ne_zero_iff u).2 (aux_sym_6682.ne 3))
    rw [← map_mul, div_mul_cancel₀ _ (aux_sym_6682.ne 3), one_mul, e0, aux_sym_7858, map_mul, h_step_2014, one_mul] at h
    exact h
  have hq : u (a q) = aux_sym_4 u a := (max_eq_right h_step_40728.le).symm.trans (hM u hu 0 q q0.symm)
  have hp : u (a p) = aux_sym_4 u a := by
    have h := hM u hu 0 p p0.symm
    rcases le_total (u (a 0)) (u (a p)) with z | z
    · rwa [max_eq_right z] at h
    · rw [max_eq_left z] at h; exact absurd (h.trans hq.symm) h_step_40728.ne
  have h_step_52318 : u (a p * (a q)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hp, ← hq, mul_inv_cancel₀ (aux_sym_1735 u q)]
  have h_step_30452 : u (a 0) < u (a p) := hp ▸ hq ▸ h_step_40728
  have h_step_14659 : ∀ j, u (a 0) < u (a j) → 1 < u (a j * (a 0)⁻¹) := fun j h => by
    have := aux_lt_lem_579 h (inv_ne_zero (aux_sym_1735 u 0))
    rwa [mul_inv_cancel₀ (aux_sym_1735 u 0), ← map_inv₀, ← map_mul] at this
  obtain ⟨c, huc⟩ := IntermediateFieldValuationNs20.aux_decl_831 hC hu (div_ne_zero (aux_sym_6682.ne 0) (aux_sym_6682.ne 3)) hu0 h_step_52318.le
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h_step_52318] at huc
    exact lt_irrefl _ huc
  have h_step_6001 : ∀ j, a j ∈ B := fun j => hB ⟨j, j, Or.inl rfl⟩
  obtain ⟨x, d, aux_sym_1068⟩ := h_step_48495.marks u hu (by
    rcases lt_or_ge (u (a 0)) 1 with z | z
    · exact ⟨a 0, h_step_6001 0, (IntermediateFieldValuationNs20.aux_lt_lem_421 hu (aux_sym_5420 0) z).ne'⟩
    · exact ⟨a q, h_step_6001 q, (IntermediateFieldValuationNs20.aux_lt_lem_382 hu (aux_sym_5420 q) (z.trans_lt h_step_40728)).ne⟩)
  set w := (C.S x).w d with hw
  have ha : ∀ j, a j ∈ aux_sym_4461.aux_sym_1281 D ((C.S x).δ d) a (algebraMap K F ζ) := fun j => by
    first
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)))
    | simp [aux_sym_4461.aux_sym_1281]
  have mem : ∀ j k, a j * (a k)⁻¹ ∈ aux_sym_4461.aux_sym_10853 D ((C.S x).δ d) a (algebraMap K F ζ) := fun j k =>
    IntermediateFieldValuationNs20.mem_of_list_lem_8 (by norm_num) (ha j) (ha k)
  have aux_sym_1733 : w (a p * (a q)⁻¹) = w (algebraMap K F c) := (aux_sym_1068.1 _ (mem p q)).2 c c0 huc
  have aux_sym_631 : ∀ j, u (a 0) < u (a j) → w (a 0) < w (a j) := fun j h => by
    have h1 : 1 < w (a j * (a 0)⁻¹) := lt_of_not_ge fun z => (not_le.2 (h_step_14659 j h)) ((aux_sym_1068.1 _ (mem j 0)).1 z)
    have := aux_lt_lem_579 h1 (aux_sym_1735 w 0)
    rwa [one_mul, map_mul, map_inv₀, inv_mul_cancel_right₀ (aux_sym_1735 w 0)] at this
  have h_step_2174 : w (algebraMap K F ε) = 1 := by
    rw [hw, eq_of_derivation_lem_185 (C.S x) d ((C.S x).const d ε)]
    refine le_antisymm ?_ ?_
    · simpa using ((hN x) ε 1).2 (by rw [h_step_22500, norm_one])
    · simpa using ((hN x) 1 ε).2 (by rw [h_step_22500, norm_one])
  have aux_sym_3145 : w (b 0) < w (b 1) := by rw [e0, e1, map_mul, h_step_2174, one_mul]; exact aux_sym_631 p h_step_30452
  have h_step_12017 : w (b 0) < w (b 3) := by rw [e0, aux_sym_7858, map_mul, h_step_2174, one_mul]; exact aux_sym_631 q h_step_40728
  have aux_sym_2416 : w 2 = (C.S x).aux_sym_6643 2 := by
    rw [hw]; exact eq_of_derivation_lem_185 (C.S x) d (by have h := (C.S x).const d 2; rwa [map_ofNat] at h)
  have h_step_14473 : w 2 < 1 := by rw [aux_sym_2416]; simpa using (C.S x).small
  have aux_sym_5944 : aux_sym_4461.auxDef_71 D w ((C.S x).δ d) b X := ((h_step_49295 x).1.2.2.2 d).1
  have hL : w 2 * aux_sym_4461.auxDef_189 D w b ^ 2 ≤ X := by rw [aux_sym_2416, hw, (h_step_49295 x).2.2.1 d]; exact hcyc x
  obtain ⟨f1, f2⟩ := le_of_valuation_derivation_lem_261 h_step_14473 aux_sym_6682 aux_sym_3145 h_step_12017 aux_sym_5944 hL
  have h_step_9764 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_6682.ne 3)
  have h_step_17543 : w (b 1) = w (algebraMap K F c) * w (b 3) := by
    rw [← aux_sym_1733, e1, aux_sym_7858, map_mul, map_mul, map_mul, h_step_2174, one_mul, one_mul, map_inv₀, inv_mul_cancel_right₀ (aux_sym_1735 w q)]
  have aux_sym_4149 : w (algebraMap K F c) < 1 := aux_lt_lem_178 (by rw [one_mul, ← h_step_17543]; exact f1)
  have aux_sym_7057 : w 2 ≤ w (algebraMap K F c) ^ 4 := by
    refine aux_le_lem_10572 (c := w (b 3) ^ 4) ?_ (pow_ne_zero 4 h_step_9764)
    calc w (b 3) ^ 4 * w 2 = w 2 * w (b 3) ^ 4 := mul_comm _ _
      _ ≤ w (b 1) ^ 4 := f2
      _ = w (b 3) ^ 4 * w (algebraMap K F c) ^ 4 := by rw [h_step_17543, mul_pow, mul_comm]
  have wι : w (algebraMap K F c) = (C.S x).aux_sym_6643 (algebraMap K F c) := by
    rw [hw]; exact eq_of_derivation_lem_185 (C.S x) d ((C.S x).const d c)
  have h_step_23488 : ‖c‖ < 1 := by
    by_contra z
    push_neg at z
    have := ((hN x) 1 c).2 (by rwa [norm_one])
    simp only [map_one] at this
    rw [← wι] at this
    exact (lt_irrefl _ (aux_sym_4149.trans_le this))
  have h_step_33190 : ‖(2 : K)‖ ≤ ‖c ^ 4‖ := ((hN x) 2 (c ^ 4)).1 (by
    rw [map_ofNat, ← aux_sym_2416, map_pow, map_pow, ← wι]; exact aux_sym_7057)
  rw [h2, norm_pow] at h_step_33190
  have aux_sym_944 : aux_sym_326 (1 / 4) ^ 4 = 1 / 2 := by rw [aux_eq_lem_3325 (1 / 4) 4 1 (by norm_num), pow_one]
  refine ⟨u, c, hu, hu0, by show u (b 1 / b 3 - algebraMap K F c) < 1; rw [h_step_2913]; exact huc, le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg c) (aux_sym_944 ▸ h_step_33190),
    h_step_23488.le⟩

end aux_sym_5167.AuxNs1900
