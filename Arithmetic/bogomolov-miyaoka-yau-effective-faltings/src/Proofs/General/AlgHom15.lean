import Proofs.Finset.FinsetOptionEq
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open scoped Classical

theorem aux_lem_26920 : auxDef_1859 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_step_5210 h_step_21720
  have aux_sym_7773 := G.aux_sym_5632
  have hMul := aux_sym_7773.aux_sym_7194
  have hK := aux_sym_7773.fld_124
  have h_step_19063 : ∀ e : E, S.aux_sym_2786 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have h_step_34996 : ∀ β : S.aux_sym_10325, S.aux_sym_2786 β ∈ S.aux_decl_114 → β ∈ S.aux_decl_114 := fun β hb =>
    (aux_iff_lem_1052 S β).2 (fun h3 => ((aux_iff_lem_1052 S _).1 hb) (by rw [S.aux_sym_5386, h3]))
  have h_step_14031 : ∀ β ∈ S.aux_decl_114, M.par β ≠ 0 := by
    intro β hn h0
    obtain ⟨c0, hc0, -, h1⟩ := (hM.par β).2.2 hn
    rw [h0, zero_mul] at h1
    exact hc0 ((map_eq_zero_iff _ (algebraMap Ω F).injective).mp h1.symm)
  have v1 : ∀ β : S.aux_sym_10325, M.v β.1 (M.par β) = 1 := by
    intro β
    refine (hM.toAuxStruct159.aux_iff_lem_2068 (hM.par β).1.2.1).2 fun h0 => ?_
    have := (hM.par β).2.1
    rw [h0, aux_sym_9762.aux_sym_210] at this
    exact zero_ne_one this
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (h_step_5210 e).aux_sym_6549.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have h_step_54585 : ∀ e : E, algebraMap Ω F (c e.1) ≠ 0 := fun e =>
    (map_ne_zero_iff _ (algebraMap Ω F).injective).mpr (hc e)
  have h_step_51707 : ∀ e : E, (C e).m (C e).z = 1 := fun e => by
    rw [(h_step_5210 e).coord]
    exact (h_step_5210 e).mid.1.aux_eq_lem_16600
  have h_step_1267 : ∀ e : E, (C e).red (C e).z = (C e).X.x := fun e => ((h_step_5210 e).verts.frame ()).2
  have aux_sym_1016 : ∀ e : E, (C e).X.x ≠ 0 := by
    intro e h0
    have := (C e).line.inf 0
    rw [map_zero, sub_zero, h0, aux_sym_9762.aux_sym_210] at this
    simp at this
  have aux_sym_4440 : ∀ (e : E) (c0 : Ω), M.par e.1 * M.par (S.aux_sym_2786 e.1) = algebraMap Ω F c0 → b.1 (c0 / c e.1) < 1 := by
    intro e c0 h0
    have aux_sym_989 : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
    have h1 : b.1 c0 = M.v (S.aux_sym_2786 e.1).1 (M.par e.1) * M.v (S.aux_sym_2786 e.1).1 (M.par (S.aux_sym_2786 e.1)) := by
      rw [← hM.ext (S.aux_sym_2786 e.1).1 c0, ← h0, map_mul]
    have h2 : M.v (S.aux_sym_2786 e.1).1 (M.par (S.aux_sym_2786 e.1)) ≤ 1 := (hM.par (S.aux_sym_2786 e.1)).1.2.1
    have h3 := (h_step_5210 e).aux_sym_6549.2 (hE _ e.2).1
    have h4 : b.1 c0 < b.1 (c e.1) := by
      rw [h1]
      calc _ ≤ M.v (S.aux_sym_2786 e.1).1 (M.par e.1) * 1 := by gcongr
        _ = _ := mul_one _
        _ < _ := h3
    rw [map_div₀]
    exact (div_lt_one (pos_iff_ne_zero.mpr aux_sym_989)).mpr h4
  intro β'
  rcases h_step_21720.cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
  · have hpo : p (S.aux_sym_6542 C β) = M.par β := h_step_21720.aux_sym_6542 β
    by_cases h : β ∈ E
    · let e : E := ⟨β, h⟩
      have key : I.auxDef_223.aux_sym_2786 (S.aux_sym_6542 C β) = S.aux_decl_74 C e none := I.head e
      have hs : ∀ x, (M.aux_sym_374 I sp p).Over x (S.aux_sym_6542 C β) → M.Over x β := by
        intro x hx
        have h2 : (M.aux_sym_374 I sp p).Over x (S.aux_decl_74 C e none) := by
          rw [← key]
          rcases hx with h3 | h3
          · exact Or.inr (h3.trans (I.auxDef_223.aux_sym_5386 _).symm)
          · exact Or.inl h3
        exact ((h_step_21720.cut e none x).1 h2).1
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.aux_decl_218 0 (p (S.aux_sym_6542 C β))
        rw [hpo]
        exact (hM.par β).1.1 x (hs x hx)
      · show M.v β.1 (p (S.aux_sym_6542 C β)) ≤ 1
        rw [hpo]
        exact (hM.par β).1.2.1
      · rw [key]
        show (C e).m (p (S.aux_sym_6542 C β)) ≤ 1
        rw [hpo]
        exact (h_step_5210 e).mid.2 _ (hM.par β).1
      · show β.2.aux_sym_61 (M.red β.1 (p (S.aux_sym_6542 C β))) = 1
        rw [hpo]
        exact (hM.par β).2.1
      · refine ⟨c β, hc e, (h_step_5210 e).aux_sym_6549.1, ?_⟩
        rw [key]
        show p (S.aux_sym_6542 C β) * p (S.aux_decl_74 C e none) = _
        rw [hpo, h_step_21720.inf e, (h_step_5210 e).coord]
        show M.par β * (M.par β / algebraMap Ω F (c β))⁻¹ = algebraMap Ω F (c β)
        have := h_step_14031 β (hE β h).1
        have : algebraMap Ω F (c β) ≠ 0 := h_step_54585 e
        field_simp
    · by_cases h' : S.aux_sym_2786 β ∈ E
      · let e : E := ⟨S.aux_sym_2786 β, h'⟩
        have key : I.auxDef_223.aux_sym_2786 (S.aux_sym_6542 C β) = S.aux_decl_74 C e (some 0) := by
          have t := I.tail e
          simp only [e, S.aux_sym_5386] at t
          exact t
        have hs : ∀ x, (M.aux_sym_374 I sp p).Over x (S.aux_sym_6542 C β) → M.Over x β := by
          intro x hx
          have h2 : (M.aux_sym_374 I sp p).Over x (S.aux_decl_74 C e (some 0)) := by
            rw [← key]
            rcases hx with h3 | h3
            · exact Or.inr (h3.trans (I.auxDef_223.aux_sym_5386 _).symm)
            · exact Or.inl h3
          exact M.aux_sym_5876.mp ((h_step_21720.cut e (some 0) x).1 h2).1
        have hn : β ∈ S.aux_decl_114 := h_step_34996 β (hE _ h').1
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.aux_decl_218 0 (p (S.aux_sym_6542 C β))
          rw [hpo]
          exact (hM.par β).1.1 x (hs x hx)
        · show M.v β.1 (p (S.aux_sym_6542 C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show (C e).m (p (S.aux_sym_6542 C β)) ≤ 1
          rw [hpo]
          exact (h_step_5210 e).mid.2 _ (by rw [M.aux_lem_29337]; exact (hM.par β).1)
        · show β.2.aux_sym_61 (M.red β.1 (p (S.aux_sym_6542 C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par β).2.2 hn
          have h_step_51736 : M.par e.1 * M.par (S.aux_sym_2786 e.1) = algebraMap Ω F c0 := by
            show M.par (S.aux_sym_2786 β) * M.par (S.aux_sym_2786 (S.aux_sym_2786 β)) = _
            rw [S.aux_sym_5386, mul_comm]
            exact h0
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), aux_sym_4440 e c0 h_step_51736, ?_⟩
          rw [key]
          show p (S.aux_sym_6542 C β) * p (S.aux_decl_74 C e (some 0)) = _
          rw [hpo, h_step_21720.fin e 0, map_zero, map_zero, sub_zero, (h_step_5210 e).coord, map_div₀, ← mul_div_assoc]
          show M.par β * M.par (S.aux_sym_2786 β) / _ = _
          rw [h0]
      · have key : I.auxDef_223.aux_sym_2786 (S.aux_sym_6542 C β) = S.aux_sym_6542 C (S.aux_sym_2786 β) := I.keep β h h'
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn => ?_⟩
        · show x.aux_decl_218 0 (p (S.aux_sym_6542 C β))
          rw [hpo]
          exact (hM.par β).1.1 x ((h_step_21720.keep β h h' x).1 hx)
        · show M.v β.1 (p (S.aux_sym_6542 C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show M.v (S.aux_sym_2786 β).1 (p (S.aux_sym_6542 C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.2
        · show β.2.aux_sym_61 (M.red β.1 (p (S.aux_sym_6542 C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, aux_sym_989, h0⟩ := (hM.par β).2.2 ((h_step_21720.nodes.1 β).1 hn)
          refine ⟨c0, hc0, aux_sym_989, ?_⟩
          rw [key]
          show p (S.aux_sym_6542 C β) * p (S.aux_sym_6542 C (S.aux_sym_2786 β)) = _
          rw [hpo, h_step_21720.aux_sym_6542]
          exact h0
  ·
    have hn := (hE _ e.2).1
    have h_step_7652 : ∀ l' : L, (C e).m ((C e).z - algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
      intro l'
      rw [(h_step_5210 e).coord, ((h_step_5210 e).mid.1 _).2]
      exact max_le le_rfl (b.alg_hom_le_lem l')
    have h_step_34821 : ∀ x, M.Over x e.1 → x.aux_decl_218 0 (C e).z := by
      intro x hx
      have h1 : (C e).z = algebraMap Ω F (c e.1)⁻¹ * M.par e.1 := by
        rw [(h_step_5210 e).coord, div_eq_mul_inv, ← map_inv₀, mul_comm]
      rw [h1]
      have := x.aux_sym_1014 hMul (x.aux_sym_1816 hK (c e.1)⁻¹) ((hM.par e.1).1.1 x hx)
      rwa [zero_add] at this
    rcases l with _ | l'
    ·
      have key : I.auxDef_223.aux_sym_2786 (S.aux_decl_74 C e none) = S.aux_sym_6542 C e.1 := by
        show I.aux_sym_2786 (S.aux_decl_74 C e none) = S.aux_sym_6542 C e.1
        rw [← I.head e, I.aux_sym_5386]
      have hpn : p (S.aux_decl_74 C e none) = (C e).z⁻¹ := h_step_21720.inf e
      have aux_sym_6451 : (C e).z⁻¹ = algebraMap Ω F (c e.1) * (M.par e.1)⁻¹ := by
        rw [(h_step_5210 e).coord, inv_div, div_eq_mul_inv]
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.aux_decl_218 0 (p (S.aux_decl_74 C e none))
        obtain ⟨hx1, hx2⟩ := (h_step_21720.cut e none x).1 hx
        have hout := ((h_step_5210 e).out x hx1).1 hx2
        have aux_sym_1561 := (hM.par e.1).1.1 x hx1
        have aux_sym_10642 : x.val (M.par e.1) ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hout
          simp at hout
        have ho := (x.aux_iff_lem_31 aux_sym_7773 (h_step_14031 _ hn) aux_sym_1561).1 aux_sym_10642
        rw [hpn, aux_sym_6451]
        have := x.aux_sym_1014 hMul (x.aux_sym_1816 hK (c e.1)) (x.aux_lem_32867 aux_sym_7773 (h_step_14031 _ hn) ho)
        rwa [zero_add] at this
      · show (C e).m (p (S.aux_decl_74 C e none)) ≤ 1
        rw [hpn, map_inv₀, h_step_51707, inv_one]
      · rw [key]
        show M.v e.1.1 (p (S.aux_decl_74 C e none)) ≤ 1
        rw [hpn, aux_sym_6451, map_mul, map_inv₀, v1, inv_one, mul_one, hM.ext]
        exact (h_step_5210 e).aux_sym_6549.1.le
      · show ((C e).pt none).aux_sym_61 ((C e).red (p (S.aux_decl_74 C e none))) = 1
        rw [hpn]
        have := (h_step_5210 e).verts.aux_eq_lem_11444 (i := ()) (h_step_51707 e)
        change (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ at this
        rw [this, h_step_1267, aux_sym_9762.aux_eq_lem_15486 _ hMul (aux_sym_1016 e)]
        have h1 := (C e).line.inf 0
        rw [map_zero, sub_zero] at h1
        rw [h1]
        rfl
      · refine ⟨c e.1, hc e, (h_step_5210 e).aux_sym_6549.1, ?_⟩
        rw [key]
        show p (S.aux_decl_74 C e none) * p (S.aux_sym_6542 C e.1) = _
        rw [hpn, h_step_21720.aux_sym_6542, (h_step_5210 e).coord]
        have := h_step_14031 _ hn
        have := h_step_54585 e
        field_simp
    · by_cases hl : l' = 0
      · subst hl
        have key : I.auxDef_223.aux_sym_2786 (S.aux_decl_74 C e (some 0)) = S.aux_sym_6542 C (S.aux_sym_2786 e.1) := by
          show I.aux_sym_2786 (S.aux_decl_74 C e (some 0)) = S.aux_sym_6542 C (S.aux_sym_2786 e.1)
          rw [← I.tail e, I.aux_sym_5386]
        have hpn : p (S.aux_decl_74 C e (some 0)) = (C e).z := by
          rw [h_step_21720.fin e 0, map_zero, map_zero, sub_zero]
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.aux_decl_218 0 (p (S.aux_decl_74 C e (some 0)))
          rw [hpn]
          exact h_step_34821 x ((h_step_21720.cut e (some 0) x).1 hx).1
        · show (C e).m (p (S.aux_decl_74 C e (some 0))) ≤ 1
          rw [hpn, h_step_51707]
        · rw [key]
          show M.v (S.aux_sym_2786 e.1).1 (p (S.aux_decl_74 C e (some 0))) ≤ 1
          rw [hpn, (h_step_5210 e).coord, map_div₀, hM.ext]
          have aux_sym_989 : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
          exact ((div_lt_one (pos_iff_ne_zero.mpr aux_sym_989)).mpr ((h_step_5210 e).aux_sym_6549.2 hn)).le
        · show ((C e).pt (some 0)).aux_sym_61 ((C e).red (p (S.aux_decl_74 C e (some 0)))) = 1
          rw [hpn, h_step_1267]
          have h1 := (C e).line.fin 0 0
          rw [map_zero, sub_zero, if_pos rfl] at h1
          exact h1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par e.1).2.2 hn
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), aux_sym_4440 e c0 h0, ?_⟩
          rw [key]
          show p (S.aux_decl_74 C e (some 0)) * p (S.aux_sym_6542 C (S.aux_sym_2786 e.1)) = _
          rw [hpn, h_step_21720.aux_sym_6542, (h_step_5210 e).coord, map_div₀, div_mul_eq_mul_div, h0]
      · have hnn : S.aux_decl_74 C e (some l') ∉ I.auxDef_223.aux_decl_114 := fun hn' => by
          rcases (h_step_21720.nodes.2 e (some l')).1 hn' with h3 | h3 <;> simp_all
        have hpn : p (S.aux_decl_74 C e (some l')) = (C e).z - algebraMap Ω F (algebraMap L Ω l') := h_step_21720.fin e l'
        have key : I.auxDef_223.aux_sym_2786 (S.aux_decl_74 C e (some l')) = S.aux_decl_74 C e (some l') := I.free e l' hl
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn' => absurd hn' hnn⟩
        · show x.aux_decl_218 0 (p (S.aux_decl_74 C e (some l')))
          rw [hpn]
          exact x.aux_sym_3675 hMul aux_sym_7773.aux_sym_3120 (h_step_34821 x ((h_step_21720.cut e (some l') x).1 hx).1)
            (x.aux_sym_1816 hK (algebraMap L Ω l'))
        · show (C e).m (p (S.aux_decl_74 C e (some l'))) ≤ 1
          rw [hpn]
          exact h_step_7652 l'
        · rw [key]
          show (C e).m (p (S.aux_decl_74 C e (some l'))) ≤ 1
          rw [hpn]
          exact h_step_7652 l'
        · show ((C e).pt (some l')).aux_sym_61 ((C e).red (p (S.aux_decl_74 C e (some l')))) = 1
          have hc1 : (C e).m (algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
            rw [(h_step_5210 e).verts.ext () _]
            exact b.alg_hom_le_lem l'
          have := (h_step_5210 e).verts.aux_eq_lem_5028 (i := ()) (h_step_51707 e).le hc1
          change (C e).red ((C e).z - _) = (C e).red (C e).z - (C e).red _ at this
          rw [hpn, this, h_step_1267]
          have h2 := (h_step_5210 e).verts.aux_sym_4371 () l'
          change (C e).red _ = _ at h2
          rw [h2]
          have h1 := (C e).line.fin l' l'
          rw [if_pos rfl] at h1
          exact h1

end aux_sym_5167.AuxNs6291.AuxNs2339
