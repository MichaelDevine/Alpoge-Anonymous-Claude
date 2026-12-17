import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

open NumberField Height Module Polynomial

namespace AuxNs3130

theorem aux_lem_19611 (f : ℤ[X]) :
    ∃ α : Fin f.natDegree → ℂ, polyProdDef_14 f α ∧ ∀ z ∈ f.rootSet ℂ, ∃ i, α i = z := by
  set p := f.map (algebraMap ℤ ℂ) with hp
  have aux_sym_8921 : p.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hcard : p.roots.card = p.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits p)
  set l := p.roots.toList with hl
  have hlen : l.length = f.natDegree := by rw [Multiset.length_toList, hcard, aux_sym_8921]
  rw [← hlen]
  refine ⟨fun i => l[(i : ℕ)], ?_, ?_⟩
  · unfold polyProdDef_14
    rw [Fin.prod_univ_fun_getElem l (fun a => X - C a)]
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe] at h
    rw [← leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) f]
    exact h.symm
  · intro z hz
    rw [mem_rootSet'] at hz
    have h_step_8231 : z ∈ l := by
      rw [hl, Multiset.mem_toList, mem_roots']
      refine ⟨hz.1, ?_⟩
      rw [IsRoot, hp, eval_map, ← aeval_def]
      exact hz.2
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h_step_8231
    exact ⟨⟨i, hi⟩, e⟩

theorem aux_decl_171 (α β q x aux_sym_3429 : ℂ) (y : ℝ) (hy : 0 < y) (hyc : aux_sym_3429 = y) (hx : x = q * aux_sym_3429)
    (hq : ‖α - q‖ ≤ ‖α - β‖) (hqa : q ≠ α) (hqb : q ≠ β) :
    1 / (2 * y ^ 2 * ‖α - q‖) ≤ ‖(α - β) / ((x - α * aux_sym_3429) * (x - β * aux_sym_3429))‖ := by
  subst hyc hx
  have h1 : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  have h2 : 0 < ‖q - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqb)
  have h_step_15593 : ‖q - β‖ ≤ 2 * ‖α - β‖ := by
    calc ‖q - β‖ = ‖(q - α) + (α - β)‖ := by ring_nf
      _ ≤ ‖q - α‖ + ‖α - β‖ := norm_add_le _ _
      _ ≤ 2 * ‖α - β‖ := by rw [norm_sub_rev]; linarith
  have e1 : ‖q * (y : ℂ) - α * y‖ = y * ‖α - q‖ := by
    rw [← sub_mul, norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  have e2 : ‖q * (y : ℂ) - β * y‖ = y * ‖q - β‖ := by
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  rw [norm_div, norm_mul, e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h_step_15593 (by positivity : 0 ≤ y ^ 2 * ‖α - q‖)]

theorem aux_decl_293 (c S Y X V D : ℝ) (d : ℕ) (hc : 1 ≤ c) (hS : 1 ≤ S) (hY : 1 ≤ Y)
    (hX : |X| ≤ 3 * c * (S * Y)) (hV : |V| ≤ c * S * max |X| |Y| ^ d)
    (hD : |D| ≤ c * S ^ (2 * d - 2)) :
    |V| * |D| ≤ c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by
  have hT : 1 ≤ S * Y := by nlinarith
  have hm : max |X| |Y| ≤ 3 * c * (S * Y) := by
    refine max_le hX ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hV' : |V| ≤ c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by
    calc |V| ≤ c * S * max |X| |Y| ^ d := hV
      _ ≤ c * (S * Y) * (3 * c * (S * Y)) ^ d := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ = c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by ring
  have hD' : |D| ≤ c * (S * Y) ^ (2 * d) := by
    calc |D| ≤ c * S ^ (2 * d - 2) := hD
      _ ≤ c * (S * Y) ^ (2 * d - 2) := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ ≤ c * (S * Y) ^ (2 * d) := by
          gcongr
          omega
  calc |V| * |D| ≤ (c * (3 * c) ^ d * (S * Y) ^ (d + 1)) * (c * (S * Y) ^ (2 * d)) :=
        mul_le_mul hV' hD' (abs_nonneg _) (by positivity)
    _ = c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by ring

end AuxNs3130

theorem AuxNs3130 : auxDef_8229 := by
  intro hS hT hD d ε hε
  obtain ⟨h_step_3470, aux_sym_2965⟩ := hS
  obtain ⟨c0, hc0, hc⟩ := aux_sym_2965 d
  set e : ℝ := ε / (3 * d + 1) with h_step_49467
  have he : 0 < e := by positivity
  obtain ⟨B, hB⟩ := hD d e he
  set aux_sym_10729 := max B 1 with hB1
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ d with hK
  have h_step_30515 : 0 < K := by positivity
  have h_step_3517 : 0 < aux_sym_10729 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * aux_sym_10729 * K ^ e),
    div_pos one_pos (mul_pos (mul_pos two_pos h_step_3517) (Real.rpow_pos_of_pos h_step_30515 e)), ?_⟩
  intro f hf hdisc α hα β hβ q hq h_step_42051
  subst hf
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨hS1, -, h_step_1118, aux_sym_5102, -, h_step_3270⟩ := hc f hfne rfl
  have h_step_38878 : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := h_step_38878 α hα
  have hqb := h_step_38878 β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with h_step_5469
  set y : ℤ := (q.den : ℤ) with h_step_11123
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [h_step_11123]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [h_step_5469, h_step_11123, Rat.cast_def]
    push_cast
    field_simp
  have h_step_21267 : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [h_step_11123]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) with h_step_49860
  have h_step_3948 : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ f.natDegree := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize f.natDegree)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [h_step_11123, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [h_step_5469, h_step_11123, Rat.num_div_den]
    have he : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, he] at h1
    rw [← h_step_49860] at h1
    simpa [h_step_11123] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ f.natDegree = 0 := by rw [← h_step_3948, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, h_step_42465, hmem⟩ := AuxNs3130.aux_lem_19611 f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, g, β', h_step_10762, h_step_54123, h_step_19107, h_step_7731, h_step_6402⟩ :=
    hT f f.natDegree x y V αs rfl h_step_42465 hcop h_step_49860 hV0
  have aux_sym_8976 := AuxNs3130.aux_decl_171 α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 h_step_21267 hxC h_step_42051 hqa hqb
  have hdiff := h_step_6402 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at aux_sym_8976
  have aux_sym_10764 := (hB g h_step_10762 (by rw [h_step_19107]; exact hdisc) (β' a) (h_step_7731 a) (β' b) (h_step_7731 b)).1
  have h_step_35767 : aux_sym_8815 g = aux_sym_8815 f := by simp only [aux_sym_8815, h_step_19107, h_step_10762]
  rw [h_step_35767, h_step_54123, h_step_19107] at aux_sym_10764
  have h_step_17563 : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  obtain ⟨hr1, aux_sym_4352, -⟩ := h_step_3470 (V * f.discr)
  have h_step_19283 := aux_sym_4352 h_step_17563
  have aux_sym_5980 : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := aux_sym_5102 α hα
    have h2 := aux_sym_5102 β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, h_step_21267, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_5980 hy0.le]
  have h_step_21590 := h_step_3270 x y
  rw [← h_step_49860, hyR] at h_step_21590
  have h_step_23407 := AuxNs3130.aux_decl_293 c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) f.natDegree
    hc0 hS1 hy1 hxR h_step_21590 h_step_1118
  have h_step_8318 : aux_sym_6549 (V * f.discr) ≤ K * (size f * q.den) ^ (3 * f.natDegree + 1) := by
    calc aux_sym_6549 (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := h_step_19283
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := h_step_23407
  set T := size f * (q.den : ℝ) with h_step_53689
  have aux_sym_9572 : 1 ≤ T := by nlinarith
  have aux_sym_5406 : aux_sym_6549 (V * f.discr) ^ e ≤ K ^ e * T ^ ε := by
    calc aux_sym_6549 (V * f.discr) ^ e ≤ (K * T ^ (3 * f.natDegree + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) h_step_8318 he.le
      _ = K ^ e * T ^ ε := by
          rw [Real.mul_rpow h_step_30515.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
          congr 2
          have h3 : (3 * (f.natDegree : ℝ) + 1) ≠ 0 := by positivity
          rw [h_step_49467]
          push_cast
          field_simp
  have h_step_3396 : 0 < aux_sym_8815 f := by
    unfold aux_sym_8815
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (h_step_3470 f.discr).1)
      (Real.rpow_pos_of_pos hD0 _))
  have aux_sym_5082 : 0 < K ^ e := Real.rpow_pos_of_pos h_step_30515 e
  have h_step_39840 : 0 < T ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  have hP : ‖β' a - β' b‖ ≤ aux_sym_10729 * aux_sym_8815 f * (K ^ e * T ^ ε) := by
    calc ‖β' a - β' b‖ ≤ B * aux_sym_8815 f * aux_sym_6549 (V * f.discr) ^ e := aux_sym_10764
      _ ≤ aux_sym_10729 * aux_sym_8815 f * aux_sym_6549 (V * f.discr) ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_3396.le)
            (Real.rpow_nonneg (by linarith) _)
      _ ≤ aux_sym_10729 * aux_sym_8815 f * (K ^ e * T ^ ε) :=
          mul_le_mul_of_nonneg_left aux_sym_5406 (mul_pos h_step_3517 h_step_3396).le
  have h2 := aux_sym_8976.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  rw [div_div, div_le_iff₀ (mul_pos (mul_pos (mul_pos two_pos h_step_3517) aux_sym_5082)
    (mul_pos (mul_pos h_step_3396 (pow_pos hy0 2)) h_step_39840))]
  convert h2 using 1
  ring


end aux_sym_5167.aux_sym_7962.aux_sym_279
