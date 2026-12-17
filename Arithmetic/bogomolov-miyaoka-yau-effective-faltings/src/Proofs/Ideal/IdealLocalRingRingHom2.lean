import Proofs.Polynomial.PolyIdealLocalRingLt

namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing PolyLocalRingNs PolyIdealNs4

theorem aux_lem_20713 (h : AuxStruct241) : auxDef_9662 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, h_step_29133, h_step_8143, aux_sym_4538, el⟩ := aux_lem_25660 hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [AuxNs364.aux_decl_367, aux_sym_4538, el]
  obtain ⟨fin, ne, -, top, cl, -⟩ := h.closure K L W hW φ h_step_29133
  have aux_sym_3679 := (h.fld_2605 K L W hW φ h_step_29133 U hU).2.2.2.2.2.2.1 h_step_8143
  obtain ⟨a, ha, va⟩ := aux_lem_14106 hU hφ h_step_8143
  have mem : φ - algebraMap K L a ∈ aux_decl_367 W φ U := sub_mem (aux_le_lem_2616 hφ aux_sym_5117) (alg_hom_mem_lem_27 ha)
  have a0 : φ - algebraMap K L a ≠ 0 := fun e => h_step_29133 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  have aux_sym_838 : ∀ V ∈ aux_decl_481 W φ, aux_decl_367 W φ U ≤ V.V.toSubring → ∃ P, aux_decl_367 W φ (AuxNs364.ring ⟨V, P⟩) = aux_decl_367 W φ U := by
    intro V aux_sym_6617 le
    obtain ⟨_, -⟩ := hV V
    let ρ : aux_decl_367 W φ U →+* V.auxDef_206 := (residue V.V).comp ((aux_decl_367 W φ U).subtype.codRestrict V.V fun y => le y.2)
    have hρ : ∀ y, ρ y = V.aux_sym_27 y := fun y => (V.aux_eq_lem_3681 (le y.2)).symm
    let I : Ideal (aux_decl_367 W φ U) := (maximalIdeal U).comap ((aux_decl_367 W φ U).subtype.codRestrict U fun y => aux_lem_1651 hU y.2)
    have hI : ∀ y, y ∈ I ↔ U.valuation y < 1 := fun y => U.valuation_lt_one_iff _
    obtain ⟨O, hO⟩ := aux_lem_16876 ρ I fun y hy e => by
      obtain ⟨n, i⟩ := aux_ne_zero_lem_1140 y.2 ((hI y).1 hy)
      refine V.aux_iff_lem_786.2 (aux_lem_319 n (le (sub_mem (one_mem _) y.2)) (le i)) ?_
      rw [V.aux_eq_lem_5028 V.V.one_mem (le y.2), V.aux_lem_22769, ← hρ, e, sub_self]
    obtain ⟨P, hP⟩ := aux_lem_11728 (k := ResidueField W) O (fun e => by
      have := (aux_iff_lem_1121 _).1 ((hO ⟨_, mem⟩).2 ((hI _).2 va))
      rw [hρ, V.aux_lem_5454 (le mem), e] at this
      exact this.elim (aux_sym_6617.2 a).not_gt fun c => c (ValuationSubring.mem_top _)) fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      rw [← V.aux_sym_4371]
      exact hρ ⟨_, alg_hom_mem_lem_27 c.2⟩ ▸ (hO _).1
    obtain ⟨aux_sym_1303, hr⟩ := hb ⟨V, P⟩
    refine ⟨P, ((aux_iff_lem_1757 hU aux_sym_1303).2 fun x hx => ⟨(hr x).2.1.2 ⟨le hx, (hP _).1 (hρ ⟨x, hx⟩ ▸ (hO _).1)⟩,
      fun l => (hr x).2.2.2 ⟨le hx, ?_⟩⟩).symm⟩
    have := (hO ⟨x, hx⟩).2 ((hI _).2 l)
    rw [hρ, show O = P.1.valuationSubring from ValuationSubring.ext _ _ hP] at this
    exact P.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 this
  have aux_sym_2364 : ∀ Q : aux_sym_360 K L, (∀ x ∈ aux_decl_367 W φ U, Q.1 x ≤ 1) → aux_decl_367 W φ (aux_sym_4787 W Q) = aux_decl_367 W φ U := by
    intro Q le
    obtain ⟨aux_sym_1303, hr⟩ := hQ Q
    have lt : ∀ x ∈ aux_decl_367 W φ U, U.valuation x < 1 → (aux_sym_4787 W Q).valuation x < 1 := fun x hx l => by
      refine (hr x).2.2.2 ⟨le x hx, (aux_iff_lem_1121 _).2 (or_iff_not_imp_left.2 fun c0 ci => ?_)⟩
      obtain ⟨n, i⟩ := aux_ne_zero_lem_1140 (mul_mem (alg_hom_mem_lem_27 ci) hx) (by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 ((hU _).2 ci))).trans_lt l)
      have := le _ i
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n)), show 1 - algebraMap K L (Q.ev x)⁻¹ * x =
        algebraMap K L (-(Q.ev x)⁻¹) * (x - algebraMap K L (Q.ev x)) by
          rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ c0, map_neg, map_neg, map_one]; ring,
        map_mul, Q.2.2 _ (by simpa using c0), one_mul] at this
      exact this.not_gt (Q.aux_lem_12156 (le x hx))
    refine ((aux_iff_lem_1757 hU aux_sym_1303).2 fun x hx => ⟨?_, lt x hx⟩).symm
    obtain ⟨c, hc, l⟩ := aux_sym_3679 x hx
    simpa using (aux_sym_4787 W Q).add_mem _ _ (((aux_sym_4787 W Q).valuation_le_one_iff _).1
      (lt _ (sub_mem hx (alg_hom_mem_lem_27 hc)) l).le) ((aux_sym_1303 c).2 hc)
  have hB : ∀ V ∈ aux_decl_481 W φ, aux_sym_2147 W.toSubring φ ≤ V.V.toSubring := fun V aux_sym_6617 => aux_lem_18066 V.above aux_sym_6617.1
  refine ⟨?_, ?_, aux_sym_838, aux_sym_2364⟩
  · by_contra! c
    choose! t aux_sym_569 ht using fun V (aux_sym_6617 : V ∈ aux_decl_481 W φ) => aux_lem_29426 hφ (hB V aux_sym_6617)
      fun le => (aux_sym_838 V aux_sym_6617 le).elim fun P => c ⟨V, P⟩ aux_sym_6617
    have aux_sym_8567 : ∏ V ∈ fin.toFinset, t V ∈ den W U φ := prod_mem fun V aux_sym_6617 => aux_sym_569 V (fin.mem_toFinset.1 aux_sym_6617)
    obtain ⟨e, e0, ⟨V, aux_sym_6617, ev⟩, he⟩ := aux_sym_226 fin ne (x := ∏ V ∈ fin.toFinset, t V)
      (fun z => by simpa [z] using aux_sym_8567.2) fun V => (hV V).2.1 _
    have := aux_lem_18066 hU hφ ((cl _).2 ⟨by
      rw [div_eq_mul_inv, ← map_inv₀]; exact mul_mem (le_of_subring_lem le_top aux_sym_8567.1) (alg_hom_mem_lem_15 trivial), he⟩)
    refine ((aux_iff_lem_803 U (by simpa using e0)).1 this).not_gt ?_
    classical
    rw [aux_sym_8567.2, aux_sym_3768 hU, ← aux_sym_3768 V.above, ← ev, ← Finset.prod_erase_mul _ t (fin.mem_toFinset.2 aux_sym_6617), map_mul]
    refine (mul_le_of_le_one_left' ((V.V.valuation_le_one_iff _).2 ?_)).trans_lt (ht V aux_sym_6617)
    exact prod_mem fun V' m' => hB V aux_sym_6617 (aux_sym_569 V' (fin.mem_toFinset.1 (Finset.mem_of_mem_erase m'))).1
  · by_contra! c
    obtain ⟨s, aux_sym_8567, hs⟩ := clear (W := W) (x := (φ - algebraMap K L a)⁻¹) hφ top fun Q le => (c Q (aux_sym_2364 Q le)).elim
    rw [← div_eq_mul_inv] at hs
    have := aux_lem_18066 hU hφ ((cl _).2 ⟨hs, fun V aux_sym_6617 => (aux_iff_lem_803 _ a0).2
      (((V.V.valuation_le_one_iff _).2 (hB V aux_sym_6617 aux_sym_8567.1)).trans (aux_sym_6617.2 a))⟩)
    exact ((aux_iff_lem_803 U a0).1 this).not_gt (aux_sym_8567.2 ▸ va)

end aux_sym_5167.AuxNs99
