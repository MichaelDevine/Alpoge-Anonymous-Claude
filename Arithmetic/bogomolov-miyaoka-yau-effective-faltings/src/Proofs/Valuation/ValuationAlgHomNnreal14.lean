import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_sym_5723 : AuxNs3209 := by
  intro G h_step_2677 h_step_46992 h_step_8071 L Ω F _ _ _ _ _ _ t hB X b S M hM β u hu0 hu1 hu2
  have hC := G.aux_sym_5632
  have hR := G.fld_761.mean L Ω t hB
  have hV := hM.toAuxStruct159
  have g1 := fun i => ((h_step_2677 L Ω F t hB X b).2 S M.toAuxStruct285 hV i).2.1
  obtain ⟨aux_sym_7160, aux_sym_7853, h_step_27447, -⟩ := h_step_46992 L Ω F t hB X b S M hM β
  obtain ⟨aux_sym_7200, aux_sym_5657, -⟩ := h_step_8071 L Ω F t hB X b S M hM β
  obtain ⟨h_step_30374, hx1, hx2⟩ := hM.par β
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hu : u ≠ 0 := nz hu1
  have hx0 := nz h_step_27447
  have aux_sym_5810 : ∀ x, M.Over x β → x.aux_decl_218 0 u := fun x hx => .inr (hu0 x hx).ge
  have D : ∀ (γ : S.aux_sym_10325) (e : Ω), M.v γ.1 u = 1 → γ.2.aux_decl_218 1 (M.red γ.1 u - 1) → ¬b.1 (e - 1) < 1 →
      u - algebraMap Ω F e ≠ 0 ∧ M.toAuxStruct285.o Ω γ.1 γ.2 (u - algebraMap Ω F e) = 0 ∧
        (b.1 e ≤ 1 → M.v γ.1 (u - algebraMap Ω F e) = 1) := by
    intro γ e h1 h2 h3
    rcases le_or_gt (b.1 e) 1 with he | he
    · obtain ⟨l, hl⟩ := hR.residue b e he
      have aux_sym_2961 : (1 - l : L) ≠ 0 := fun h => h3 (by rwa [← sub_eq_zero.mp h, map_one] at hl)
      have hle := (hV.ext γ.1 e).le.trans he
      have e1 : M.red γ.1 (u - algebraMap Ω F e) = algebraMap L _ (1 - l) + (M.red γ.1 u - 1) := by
        rw [hV.aux_eq_lem_5028 h1.le hle, hV.alg_hom_eq_lem_282 (b.alg_hom_le_lem l) hl, map_sub, map_one]
        ring
      have aux_sym_6612 : γ.2.aux_decl_218 0 (M.red γ.1 (u - algebraMap Ω F e)) :=
        e1 ▸ hC.aux_sym_3120 _ _ _ _ _ _ (γ.2.aux_sym_1816 hC.fld_124 _) (γ.2.aux_lem_27824 zero_le_one h2)
      have r1 := γ.2.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (a := M.red γ.1 (u - algebraMap Ω F e))
        (c := 1 - l) (by rwa [e1, add_sub_cancel_left])
      have r2 : M.red γ.1 (u - algebraMap Ω F e) ≠ 0 := fun h =>
        aux_sym_2961 (r1 ▸ (γ.2.aux_iff_lem_8 hC aux_sym_6612).mpr (.inl h))
      have aux_sym_1252 := (hV.aux_iff_lem_2068 (hV.aux_le_lem_7799 h1.le hle)).mpr r2
      exact ⟨nz aux_sym_1252, (hV.aux_eq_lem_6448 hC hR _ aux_sym_1252).trans ((γ.2.aux_iff_lem_31 hC r2 aux_sym_6612).mp (r1 ▸ aux_sym_2961)), fun _ => aux_sym_1252⟩
    · have he0 : e ≠ 0 := fun h => by simp [h] at he
      refine ⟨fun h => ?_, ?_, fun h => (he.not_ge h).elim⟩
      · rw [sub_eq_zero.mp h, hV.ext] at h1
        exact he.ne' h1
      · rw [hV.aux_eq_lem_10180 hC hR (g1 _) γ.2 (a := algebraMap Ω F (-e)), hV.alg_hom_eq_zero_lem_26 hC hR _ (neg_ne_zero.mpr he0)]
        rwa [hV.ext, Valuation.map_neg, map_neg, sub_neg_eq_add, sub_add_cancel, h1]
  have two : M.v (S.aux_sym_2786 β).1 u = 1 ∧ (S.aux_sym_2786 β).2.aux_decl_218 1 (M.red (S.aux_sym_2786 β).1 u - 1) := by
    by_cases hβ : β ∈ S.aux_decl_114
    swap
    · rw [S.aux_iff_lem_272.mp hβ]
      exact ⟨hu1, hu2⟩
    have h_step_8300 : M.toAuxStruct285.o Ω β.1 β.2 (M.par β) = 1 := (hV.aux_eq_lem_6448 hC hR _ h_step_27447).trans hx1
    have h_step_55211 : M.toAuxStruct285.o Ω (S.aux_sym_2786 β).1 (S.aux_sym_2786 β).2 (M.par β) = -1 := by
      have := hM.aux_lem_31969 hC hR g1 β hx0
      rw [(M.aux_iff_lem_1819 hC hx0 h_step_30374.1).mpr (aux_sym_5657 hβ), if_pos hβ] at this
      omega
    have A : ∀ a, (∀ x, M.Over x β → x.aux_decl_218 0 a) → M.v β.1 a = 1 → M.toAuxStruct285.o Ω β.1 β.2 a = 0 →
        1 ≤ M.v (S.aux_sym_2786 β).1 a := by
      intro a h1 h2 h3
      by_contra hlt
      obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one
        (pos_iff_ne_zero.mpr ((map_ne_zero (M.v (S.aux_sym_2786 β).1)).mpr hx0)) (not_le.mp hlt)
      have hp : M.v β.1 (a ^ N) = 1 := by rw [map_pow, h2, one_pow]
      have aux_sym_5026 := (hV.aux_iff_lem_2068 h2.le).mp h2
      rw [hV.aux_eq_lem_6448 hC hR _ h2] at h3
      have e0 : β.2.aux_sym_61 (M.red β.1 a ^ N) = 0 := by rw [β.2.aux_lem_108 hC.aux_sym_7194 aux_sym_5026, h3, mul_zero]
      have e1 : M.red β.1 (a ^ N + M.par β) = M.red β.1 a ^ N + M.red β.1 (M.par β) := by
        rw [hV.aux_sym_3771 _ _ _ hp.le h_step_27447.le, hV.aux_eq_lem_5221 h2.le]
      have e2 : M.red β.1 (a ^ N + M.par β) ≠ 0 := by
        intro h
        rw [e1, add_eq_zero_iff_eq_neg] at h
        rw [h, β.2.aux_sym_285 hC.aux_sym_7194, hx1] at e0
        exact one_ne_zero e0
      have aux_sym_7858 := (hV.aux_iff_lem_2068 (hV.aux_le_lem_9934 hp.le h_step_27447.le)).mpr e2
      have aux_sym_755 := hM.aux_lem_31969 hC hR g1 β (nz aux_sym_7858)
      rw [if_pos hβ, hV.aux_eq_lem_6448 hC hR _ aux_sym_7858, e1, β.2.aux_lem_25731 hC (pow_ne_zero _ aux_sym_5026) (by omega), e0,
        hV.aux_eq_lem_10180 hC hR (g1 _) _ (a := M.par β) (by rwa [add_sub_cancel_right, map_pow]), h_step_55211] at aux_sym_755
      have aux_sym_6595 := M.aux_le_lem_10130 hC (nz aux_sym_7858) fun x hx =>
        hC.aux_sym_3120 _ _ _ _ _ _ (x.aux_lem_14900 hC (h1 x hx) N) (h_step_30374.1 x hx)
      omega
    have ou : M.toAuxStruct285.o Ω β.1 β.2 u = 0 := (hV.aux_eq_lem_6448 hC hR _ hu1).trans (β.2.aux_eq_zero_lem_2154 hC hu2)
    have v2 : M.v (S.aux_sym_2786 β).1 u = 1 := by
      have h1 := A u aux_sym_5810 hu1 ou
      have h2 := A u⁻¹ (fun x hx => x.aux_lem_32867 hC hu (hu0 x hx)) (by rw [map_inv₀, hu1, inv_one])
        (by rw [hV.aux_eq_lem_2112 hC hR (g1 _) _ hu, ou, neg_zero])
      rw [map_inv₀] at h2
      exact le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le h1)).mp h2) h1
    have aux_sym_6212 := hM.aux_lem_31969 hC hR g1 β hu
    rw [(M.aux_iff_lem_1819 hC hu aux_sym_5810).mpr hu0, if_pos hβ, ou, zero_add, hV.aux_eq_lem_6448 hC hR _ v2] at aux_sym_6212
    have s1 := (S.aux_sym_2786 β).2.alg_hom_lem_99 hC (a := M.red (S.aux_sym_2786 β).1 u) (.inr aux_sym_6212.le)
    generalize (S.aux_sym_2786 β).2.val (M.red (S.aux_sym_2786 β).1 u) = l at s1
    refine ⟨v2, ?_⟩
    by_cases hl : l = 1
    · rwa [hl, map_one] at s1
    exfalso
    obtain ⟨a0, a1, a2⟩ := D β (algebraMap L Ω l) hu1 hu2 (by
      rw [← map_one (algebraMap L Ω), ← map_sub, b.aux_eq_lem_84 (sub_ne_zero.mpr hl)]
      exact lt_irrefl _)
    replace a2 := a2 (b.alg_hom_le_lem l)
    have hle := (hV.ext (S.aux_sym_2786 β).1 _).le.trans (b.alg_hom_le_lem l)
    rw [← hV.aux_sym_4371, ← hV.aux_eq_lem_5028 v2.le hle] at s1
    have h_step_51139 : ∀ x, M.Over x β → x.aux_decl_218 0 (u - algebraMap Ω F (algebraMap L Ω l)) := fun x hx =>
      x.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 (aux_sym_5810 x hx) (x.aux_sym_1816 hC.fld_124 _)
    have a3 := le_antisymm (hV.aux_le_lem_7799 v2.le hle) (A _ h_step_51139 a2 a1)
    generalize u - algebraMap Ω F (algebraMap L Ω l) = a at *
    have aux_sym_6438 := hM.aux_lem_31969 hC hR g1 β a0
    have aux_sym_6135 := s1.resolve_left ((hV.aux_iff_lem_2068 a3.le).mp a3)
    rw [if_pos hβ, a1, zero_add, hV.aux_eq_lem_6448 hC hR _ a3] at aux_sym_6438
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.aux_sym_61 a ≠ 0 := by
      by_contra h
      have := (M.aux_iff_lem_1819 hC a0 h_step_51139).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    obtain ⟨m1, aux_sym_1112⟩ := aux_sym_7160 y hy
    obtain ⟨d1, d2, d3⟩ := aux_sym_7200 _ m1
    have d0 := nz d1
    have key := A (a * M.par β * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹) (fun x hx => .inr ?_)
      (by rw [map_mul, map_mul, map_inv₀, a2, h_step_27447, d1]; simp) (by
        rw [hV.aux_eq_lem_10451 hC hR (g1 _) _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hV.aux_eq_lem_10451 hC hR (g1 _) _ a0 hx0,
          hV.aux_eq_lem_2112 hC hR (g1 _) _ d0, hV.aux_eq_lem_6448 hC hR _ d1, d2, hx1, a1, h_step_8300]
        rfl)
    · rw [map_mul, map_mul, map_inv₀, a3, one_mul, d3 hβ, ← div_eq_mul_inv,
        one_le_div₀ (zero_le.trans_lt (m1.2 hβ))] at key
      exact key.not_gt (m1.2 hβ)
    · rw [hC.aux_sym_7194 _ _ x _ _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hC.aux_sym_7194 _ _ x _ _ a0 hx0,
        x.aux_eq_lem_15486 hC.aux_sym_7194 d0, aux_sym_5657 hβ x hx]
      have aux_sym_6612 := (h_step_51139 x hx).resolve_left a0
      by_cases hxy : x = y
      · subst hxy
        omega
      · have r1 := h_step_30374.1 x hx
        have r2 := x.aux_sym_1816 hC.fld_124 (y.val (M.par β))
        have aux_sym_1252 := (x.aux_iff_lem_31 hC d0 (x.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 r1 r2)).mp (by
          rw [x.aux_lem_432 hC r1 r2, x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926, sub_ne_zero]
          exact fun h => hxy ((aux_sym_7853 _ m1).unique ⟨hx, h⟩ ⟨hy, rfl⟩))
        omega
  refine ⟨fun x hx => ⟨hu0 x hx, ?_⟩, ?_⟩
  · by_contra h
    obtain ⟨a0, a1, -⟩ := D β _ hu1 hu2 h
    have a2 := (D (S.aux_sym_2786 β) _ two.1 two.2 h).2.1
    have a3 := hM.aux_lem_31969 hC hR g1 β a0
    have aux_sym_6438 := M.aux_le_lem_6204 hC a0 (fun y hy => y.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 (aux_sym_5810 y hy) (y.aux_sym_1816 hC.fld_124 _)) hx
    have aux_sym_6135 := (x.alg_hom_lem_99 hC (aux_sym_5810 x hx)).resolve_left a0
    rw [a1, a2, ite_self] at a3
    omega
  · rintro _ (rfl | rfl)
    exacts [⟨hu1, hu2⟩, two]

end aux_sym_5167.AuxNs6291.aux_sym_141
