import Proofs.CoreArithmetic.CombinatoricsGraphNs342AbsAbs24
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open scoped Classical

theorem core_arithmetic_eq_lem_20814 : IsArtinGaloisEqPred260 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_step_hyp_5954 h_step_hyp_24530
  have val_fld_4704 := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hMul := val_fld_4704.val_eq_lem_308
  have hK := val_fld_4704.val_fld_270
  have h_eq_hyp_3362 : ∀ e : E, S.matrix_linear_eq_lem_3368 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have h_step_hyp_39636 : ∀ β : S.CoreArithmeticNs3758, S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 → β ∈ S.convexMeasureDef_14 := fun β hb =>
    (core_arithmetic_iff_lem_542 S β).2 (fun h3 => ((core_arithmetic_iff_lem_542 S _).1 hb) (by rw [S.prop_fld_1118, h3]))
  have h_ne_zero_hyp_474 : ∀ β ∈ S.convexMeasureDef_14, M.par β ≠ 0 := by
    intro β hn h0
    obtain ⟨c0, hc0, -, h1⟩ := (hM.par β).2.2 hn
    rw [h0, zero_mul] at h1
    exact hc0 ((map_eq_zero_iff _ (algebraMap Ω F).injective).mp h1.symm)
  have v1 : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (M.par β) = 1 := by
    intro β
    refine (hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 (hM.par β).1.2.1).2 fun h0 => ?_
    have := (hM.par β).2.1
    rw [h0, Place.artin_galois_eq_zero_lem_4] at this
    exact zero_ne_one this
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (h_step_hyp_5954 e).sum_mem_of_ideal_lem_10.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have h_step_hyp_61688 : ∀ e : E, algebraMap Ω F (c e.1) ≠ 0 := fun e =>
    (map_ne_zero_iff _ (algebraMap Ω F).injective).mpr (hc e)
  have h_norm_le_hyp_160 : ∀ e : E, (C e).m (C e).z = 1 := fun e => by
    rw [(h_step_hyp_5954 e).coord]
    exact (h_step_hyp_5954 e).mid.1.combinatorics_graph_eq_lem_6374
  have h_step_hyp_1490 : ∀ e : E, (C e).red (C e).z = (C e).X.x := fun e => ((h_step_hyp_5954 e).verts.frame ()).2
  have abelian_heights_ne_lem_4 : ∀ e : E, (C e).X.x ≠ 0 := by
    intro e h0
    have := (C e).line.inf 0
    rw [map_zero, sub_zero, h0, Place.artin_galois_eq_zero_lem_4] at this
    simp at this
  have core_arithmetic_lt_lem_330 : ∀ (e : E) (c0 : Ω), M.par e.1 * M.par (S.matrix_linear_eq_lem_3368 e.1) = algebraMap Ω F c0 → b.1 (c0 / c e.1) < 1 := by
    intro e c0 h0
    have polynomial_rings_eq_lem_496 : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
    have h1 : b.1 c0 = M.v (S.matrix_linear_eq_lem_3368 e.1).1 (M.par e.1) * M.v (S.matrix_linear_eq_lem_3368 e.1).1 (M.par (S.matrix_linear_eq_lem_3368 e.1)) := by
      rw [← hM.ext (S.matrix_linear_eq_lem_3368 e.1).1 c0, ← h0, map_mul]
    have h2 : M.v (S.matrix_linear_eq_lem_3368 e.1).1 (M.par (S.matrix_linear_eq_lem_3368 e.1)) ≤ 1 := (hM.par (S.matrix_linear_eq_lem_3368 e.1)).1.2.1
    have h3 := (h_step_hyp_5954 e).sum_mem_of_ideal_lem_10.2 (hE _ e.2).1
    have h4 : b.1 c0 < b.1 (c e.1) := by
      rw [h1]
      calc _ ≤ M.v (S.matrix_linear_eq_lem_3368 e.1).1 (M.par e.1) * 1 := by gcongr
        _ = _ := mul_one _
        _ < _ := h3
    rw [map_div₀]
    exact (div_lt_one (pos_iff_ne_zero.mpr polynomial_rings_eq_lem_496)).mpr h4
  intro β'
  rcases h_step_hyp_24530.cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
  · have hpo : p (S.core_arithmetic_eq_lem_15082 C β) = M.par β := h_step_hyp_24530.core_arithmetic_eq_lem_15082 β
    by_cases h : β ∈ E
    · let e : E := ⟨β, h⟩
      have key : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) = S.coreArithmeticDef_18 C e none := I.head e
      have hs : ∀ x, (M.matrix_linear_eq_lem_220 I sp p).Over x (S.core_arithmetic_eq_lem_15082 C β) → M.Over x β := by
        intro x hx
        have h2 : (M.matrix_linear_eq_lem_220 I sp p).Over x (S.coreArithmeticDef_18 C e none) := by
          rw [← key]
          rcases hx with h3 | h3
          · exact Or.inr (h3.trans (I.coreArithmeticDef_86.prop_fld_1118 _).symm)
          · exact Or.inl h3
        exact ((h_step_hyp_24530.cut e none x).1 h2).1
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.suppSumProdDef 0 (p (S.core_arithmetic_eq_lem_15082 C β))
        rw [hpo]
        exact (hM.par β).1.1 x (hs x hx)
      · show M.v β.1 (p (S.core_arithmetic_eq_lem_15082 C β)) ≤ 1
        rw [hpo]
        exact (hM.par β).1.2.1
      · rw [key]
        show (C e).m (p (S.core_arithmetic_eq_lem_15082 C β)) ≤ 1
        rw [hpo]
        exact (h_step_hyp_5954 e).mid.2 _ (hM.par β).1
      · show β.2.nat_deg_exists_lem (M.red β.1 (p (S.core_arithmetic_eq_lem_15082 C β))) = 1
        rw [hpo]
        exact (hM.par β).2.1
      · refine ⟨c β, hc e, (h_step_hyp_5954 e).sum_mem_of_ideal_lem_10.1, ?_⟩
        rw [key]
        show p (S.core_arithmetic_eq_lem_15082 C β) * p (S.coreArithmeticDef_18 C e none) = _
        rw [hpo, h_step_hyp_24530.inf e, (h_step_hyp_5954 e).coord]
        show M.par β * (M.par β / algebraMap Ω F (c β))⁻¹ = algebraMap Ω F (c β)
        have := h_ne_zero_hyp_474 β (hE β h).1
        have : algebraMap Ω F (c β) ≠ 0 := h_step_hyp_61688 e
        field_simp
    · by_cases h' : S.matrix_linear_eq_lem_3368 β ∈ E
      · let e : E := ⟨S.matrix_linear_eq_lem_3368 β, h'⟩
        have key : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) = S.coreArithmeticDef_18 C e (some 0) := by
          have t := I.tail e
          simp only [e, S.prop_fld_1118] at t
          exact t
        have hs : ∀ x, (M.matrix_linear_eq_lem_220 I sp p).Over x (S.core_arithmetic_eq_lem_15082 C β) → M.Over x β := by
          intro x hx
          have h2 : (M.matrix_linear_eq_lem_220 I sp p).Over x (S.coreArithmeticDef_18 C e (some 0)) := by
            rw [← key]
            rcases hx with h3 | h3
            · exact Or.inr (h3.trans (I.coreArithmeticDef_86.prop_fld_1118 _).symm)
            · exact Or.inl h3
          exact M.core_arithmetic_iff_lem_572.mp ((h_step_hyp_24530.cut e (some 0) x).1 h2).1
        have hn : β ∈ S.convexMeasureDef_14 := h_step_hyp_39636 β (hE _ h').1
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.suppSumProdDef 0 (p (S.core_arithmetic_eq_lem_15082 C β))
          rw [hpo]
          exact (hM.par β).1.1 x (hs x hx)
        · show M.v β.1 (p (S.core_arithmetic_eq_lem_15082 C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show (C e).m (p (S.core_arithmetic_eq_lem_15082 C β)) ≤ 1
          rw [hpo]
          exact (h_step_hyp_5954 e).mid.2 _ (by rw [M.artin_galois_iff_lem_772]; exact (hM.par β).1)
        · show β.2.nat_deg_exists_lem (M.red β.1 (p (S.core_arithmetic_eq_lem_15082 C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par β).2.2 hn
          have h_deriv_hyp_28 : M.par e.1 * M.par (S.matrix_linear_eq_lem_3368 e.1) = algebraMap Ω F c0 := by
            show M.par (S.matrix_linear_eq_lem_3368 β) * M.par (S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β)) = _
            rw [S.prop_fld_1118, mul_comm]
            exact h0
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), core_arithmetic_lt_lem_330 e c0 h_deriv_hyp_28, ?_⟩
          rw [key]
          show p (S.core_arithmetic_eq_lem_15082 C β) * p (S.coreArithmeticDef_18 C e (some 0)) = _
          rw [hpo, h_step_hyp_24530.fin e 0, map_zero, map_zero, sub_zero, (h_step_hyp_5954 e).coord, map_div₀, ← mul_div_assoc]
          show M.par β * M.par (S.matrix_linear_eq_lem_3368 β) / _ = _
          rw [h0]
      · have key : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 β) := I.keep β h h'
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn => ?_⟩
        · show x.suppSumProdDef 0 (p (S.core_arithmetic_eq_lem_15082 C β))
          rw [hpo]
          exact (hM.par β).1.1 x ((h_step_hyp_24530.keep β h h' x).1 hx)
        · show M.v β.1 (p (S.core_arithmetic_eq_lem_15082 C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show M.v (S.matrix_linear_eq_lem_3368 β).1 (p (S.core_arithmetic_eq_lem_15082 C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.2
        · show β.2.nat_deg_exists_lem (M.red β.1 (p (S.core_arithmetic_eq_lem_15082 C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, polynomial_rings_eq_lem_496, h0⟩ := (hM.par β).2.2 ((h_step_hyp_24530.nodes.1 β).1 hn)
          refine ⟨c0, hc0, polynomial_rings_eq_lem_496, ?_⟩
          rw [key]
          show p (S.core_arithmetic_eq_lem_15082 C β) * p (S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 β)) = _
          rw [hpo, h_step_hyp_24530.core_arithmetic_eq_lem_15082]
          exact h0
  ·
    have hn := (hE _ e.2).1
    have h_step_hyp_8710 : ∀ l' : L, (C e).m ((C e).z - algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
      intro l'
      rw [(h_step_hyp_5954 e).coord, ((h_step_hyp_5954 e).mid.1 _).2]
      exact max_le le_rfl (b.artin_galois_exists_lem_4 l')
    have h_step_hyp_39408 : ∀ x, M.Over x e.1 → x.suppSumProdDef 0 (C e).z := by
      intro x hx
      have h1 : (C e).z = algebraMap Ω F (c e.1)⁻¹ * M.par e.1 := by
        rw [(h_step_hyp_5954 e).coord, div_eq_mul_inv, ← map_inv₀, mul_comm]
      rw [h1]
      have := x.matrix_linear_le_lem_176 hMul (x.artin_galois_eq_lem_1500 hK (c e.1)⁻¹) ((hM.par e.1).1.1 x hx)
      rwa [zero_add] at this
    rcases l with _ | l'
    ·
      have key : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e none) = S.core_arithmetic_eq_lem_15082 C e.1 := by
        show I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e none) = S.core_arithmetic_eq_lem_15082 C e.1
        rw [← I.head e, I.prop_fld_1118]
      have hpn : p (S.coreArithmeticDef_18 C e none) = (C e).z⁻¹ := h_step_hyp_24530.inf e
      have sum_exists_of_submodule_matrix_lem : (C e).z⁻¹ = algebraMap Ω F (c e.1) * (M.par e.1)⁻¹ := by
        rw [(h_step_hyp_5954 e).coord, inv_div, div_eq_mul_inv]
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.suppSumProdDef 0 (p (S.coreArithmeticDef_18 C e none))
        obtain ⟨hx1, hx2⟩ := (h_step_hyp_24530.cut e none x).1 hx
        have hout := ((h_step_hyp_5954 e).out x hx1).1 hx2
        have IsSumExistsPred28 := (hM.par e.1).1.1 x hx1
        have abs_sum_le_lem_246 : x.val (M.par e.1) ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hout
          simp at hout
        have ho := (x.core_arithmetic_iff_lem_16 val_fld_4704 (h_ne_zero_hyp_474 _ hn) IsSumExistsPred28).1 abs_sum_le_lem_246
        rw [hpn, sum_exists_of_submodule_matrix_lem]
        have := x.matrix_linear_le_lem_176 hMul (x.artin_galois_eq_lem_1500 hK (c e.1)) (x.core_arithmetic_ne_zero_lem_790 val_fld_4704 (h_ne_zero_hyp_474 _ hn) ho)
        rwa [zero_add] at this
      · show (C e).m (p (S.coreArithmeticDef_18 C e none)) ≤ 1
        rw [hpn, map_inv₀, h_norm_le_hyp_160, inv_one]
      · rw [key]
        show M.v e.1.1 (p (S.coreArithmeticDef_18 C e none)) ≤ 1
        rw [hpn, sum_exists_of_submodule_matrix_lem, map_mul, map_inv₀, v1, inv_one, mul_one, hM.ext]
        exact (h_step_hyp_5954 e).sum_mem_of_ideal_lem_10.1.le
      · show ((C e).pt none).nat_deg_exists_lem ((C e).red (p (S.coreArithmeticDef_18 C e none))) = 1
        rw [hpn]
        have := (h_step_hyp_5954 e).verts.core_arithmetic_ne_zero_lem_542 (i := ()) (h_norm_le_hyp_160 e)
        change (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ at this
        rw [this, h_step_hyp_1490, Place.artin_galois_eq_lem_9850 _ hMul (abelian_heights_ne_lem_4 e)]
        have h1 := (C e).line.inf 0
        rw [map_zero, sub_zero] at h1
        rw [h1]
        rfl
      · refine ⟨c e.1, hc e, (h_step_hyp_5954 e).sum_mem_of_ideal_lem_10.1, ?_⟩
        rw [key]
        show p (S.coreArithmeticDef_18 C e none) * p (S.core_arithmetic_eq_lem_15082 C e.1) = _
        rw [hpn, h_step_hyp_24530.core_arithmetic_eq_lem_15082, (h_step_hyp_5954 e).coord]
        have := h_ne_zero_hyp_474 _ hn
        have := h_step_hyp_61688 e
        field_simp
    · by_cases hl : l' = 0
      · subst hl
        have key : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e (some 0)) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e.1) := by
          show I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e (some 0)) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e.1)
          rw [← I.tail e, I.prop_fld_1118]
        have hpn : p (S.coreArithmeticDef_18 C e (some 0)) = (C e).z := by
          rw [h_step_hyp_24530.fin e 0, map_zero, map_zero, sub_zero]
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.suppSumProdDef 0 (p (S.coreArithmeticDef_18 C e (some 0)))
          rw [hpn]
          exact h_step_hyp_39408 x ((h_step_hyp_24530.cut e (some 0) x).1 hx).1
        · show (C e).m (p (S.coreArithmeticDef_18 C e (some 0))) ≤ 1
          rw [hpn, h_norm_le_hyp_160]
        · rw [key]
          show M.v (S.matrix_linear_eq_lem_3368 e.1).1 (p (S.coreArithmeticDef_18 C e (some 0))) ≤ 1
          rw [hpn, (h_step_hyp_5954 e).coord, map_div₀, hM.ext]
          have polynomial_rings_eq_lem_496 : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
          exact ((div_lt_one (pos_iff_ne_zero.mpr polynomial_rings_eq_lem_496)).mpr ((h_step_hyp_5954 e).sum_mem_of_ideal_lem_10.2 hn)).le
        · show ((C e).pt (some 0)).nat_deg_exists_lem ((C e).red (p (S.coreArithmeticDef_18 C e (some 0)))) = 1
          rw [hpn, h_step_hyp_1490]
          have h1 := (C e).line.fin 0 0
          rw [map_zero, sub_zero, if_pos rfl] at h1
          exact h1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par e.1).2.2 hn
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), core_arithmetic_lt_lem_330 e c0 h0, ?_⟩
          rw [key]
          show p (S.coreArithmeticDef_18 C e (some 0)) * p (S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e.1)) = _
          rw [hpn, h_step_hyp_24530.core_arithmetic_eq_lem_15082, (h_step_hyp_5954 e).coord, map_div₀, div_mul_eq_mul_div, h0]
      · have hnn : S.coreArithmeticDef_18 C e (some l') ∉ I.coreArithmeticDef_86.convexMeasureDef_14 := fun hn' => by
          rcases (h_step_hyp_24530.nodes.2 e (some l')).1 hn' with h3 | h3 <;> simp_all
        have hpn : p (S.coreArithmeticDef_18 C e (some l')) = (C e).z - algebraMap Ω F (algebraMap L Ω l') := h_step_hyp_24530.fin e l'
        have key : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e (some l')) = S.coreArithmeticDef_18 C e (some l') := I.free e l' hl
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn' => absurd hn' hnn⟩
        · show x.suppSumProdDef 0 (p (S.coreArithmeticDef_18 C e (some l')))
          rw [hpn]
          exact x.matrix_linear_eq_lem_4472 hMul val_fld_4704.artinGaloisDef_482 (h_step_hyp_39408 x ((h_step_hyp_24530.cut e (some l') x).1 hx).1)
            (x.artin_galois_eq_lem_1500 hK (algebraMap L Ω l'))
        · show (C e).m (p (S.coreArithmeticDef_18 C e (some l'))) ≤ 1
          rw [hpn]
          exact h_step_hyp_8710 l'
        · rw [key]
          show (C e).m (p (S.coreArithmeticDef_18 C e (some l'))) ≤ 1
          rw [hpn]
          exact h_step_hyp_8710 l'
        · show ((C e).pt (some l')).nat_deg_exists_lem ((C e).red (p (S.coreArithmeticDef_18 C e (some l')))) = 1
          have hc1 : (C e).m (algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
            rw [(h_step_hyp_5954 e).verts.ext () _]
            exact b.artin_galois_exists_lem_4 l'
          have := (h_step_hyp_5954 e).verts.core_arithmetic_eq_lem_7778 (i := ()) (h_norm_le_hyp_160 e).le hc1
          change (C e).red ((C e).z - _) = (C e).red (C e).z - (C e).red _ at this
          rw [hpn, this, h_step_hyp_1490]
          have h2 := (h_step_hyp_5954 e).verts.val_iff_lem_208 () l'
          change (C e).red _ = _ at h2
          rw [h2]
          have h1 := (C e).line.fin l' l'
          rw [if_pos rfl] at h1
          exact h1

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
