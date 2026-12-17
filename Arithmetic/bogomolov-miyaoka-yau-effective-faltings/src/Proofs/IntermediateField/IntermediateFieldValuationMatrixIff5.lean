import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_1825

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_iff_lem_1384 (hM : auxDef_6758) (P : aux_sym_9762 k F) {a g : F} (hg : g ≠ 0) :
    P.aux_decl_218 0 (a / g) ↔ P.aux_decl_218 (P.aux_sym_61 g) a := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_div]
    exact ⟨fun _ => P.aux_sym_10205 _, fun _ => P.aux_sym_10205 _⟩
  · rw [P.aux_iff_lem_967 (div_ne_zero ha hg), P.aux_iff_lem_967 ha, P.aux_eq_lem_10546 hM ha hg]
    constructor <;> intro h <;> linarith

end aux_sym_1825

theorem aux_sym_1825 : auxDef_3528 := by
  intro k hR aux_sym_4939 hO L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG hT h h_step_19063 aux_sym_2965 hfin
  have cl := k.aux_sym_5632
  have h_step_9791 := cl.aux_sym_7194
  have h_step_50526 := cl.aux_sym_3120
  have aux_sym_4640 := k.aux_decl_222 ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := aux_sym_4939 L Ω F t ht X b S M hM G hG
  obtain ⟨h_step_30610, hon⟩ := hO L Ω F t ht X b S M hM G T hG hT
  have := S.pos
  have hs0 : ∀ i, nnrealISupDef M G i ≠ 0 := g1.2.2.1
  have h_step_30092 : ∀ i, 0 < nnrealISupDef M G i := fun i => pos_iff_ne_zero.mpr (hs0 i)
  have h_step_26091 : ∀ (β : S.aux_sym_10325) j, (j = β.1 ∨ j = (S.aux_sym_2786 β).1) → M.v j (G β) = nnrealISupDef M G j := by
    rintro β j (rfl | rfl)
    · exact ((g1.2.1 β).2.2.1).symm
    · exact ((g1.2.1 β).2.2.2).symm
  have hdx : ∀ x : aux_sym_9762 Ω F, aux_sym_2075 M G x = -x.aux_sym_61 (G (M.sp x)) := fun x =>
    g1.1 x (M.sp x) (Or.inl rfl)
  have hP : ∀ i, Nonempty (aux_sym_9762 L (S.K i)) := fun i => by
    have := cl.fld_2430 L (S.K i)
    infer_instance
  let P0 : ∀ i, aux_sym_9762 L (S.K i) := fun i => (hP i).some
  obtain ⟨i0⟩ := S.pos
  set m : ℝ≥0 := Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩ (nnrealISupDef M G) with hm
  have hm0 : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ => h_step_30092 i
  obtain ⟨aux_sym_1305, aux_sym_706⟩ := k.approx L Ω F b.1 (k.aux_lem_516 ht b) S.ι M.v hM.inj
    (fun i => aux_sym_4640.fld_1013 i) (fun i => h ⟨i, P0 i⟩) m hm0
  have h_step_14599 : ∀ i, M.v i (aux_sym_1305 - h ⟨i, P0 i⟩) ≤ nnrealISupDef M G i := fun i =>
    (aux_sym_706 i).le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hB1 : ∀ β : S.aux_sym_10325, M.v β.1 (h β - aux_sym_1305) ≤ nnrealISupDef M G β.1 := by
    intro β
    have e : h β - aux_sym_1305 = (h β - h ⟨β.1, P0 β.1⟩) - (aux_sym_1305 - h ⟨β.1, P0 β.1⟩) := by ring
    rw [e]
    exact ((M.v β.1).map_sub _ _).trans (max_le (aux_sym_2965 β.1 β.2 (P0 β.1)) (h_step_14599 β.1))
  have hB : ∀ (β : S.aux_sym_10325) j, (j = β.1 ∨ j = (S.aux_sym_2786 β).1) →
      M.v j (h β - aux_sym_1305) ≤ nnrealISupDef M G j := by
    rintro β j (rfl | rfl)
    · exact hB1 β
    · have h1 := (h_step_19063 β).2.2
      have hpos : 0 < M.v (S.aux_sym_2786 β).1 (G β) := by
        rw [h_step_26091 β _ (Or.inr rfl)]
        exact h_step_30092 _
      rw [map_div₀, div_le_one hpos, h_step_26091 β _ (Or.inr rfl)] at h1
      have e : h β - aux_sym_1305 = -(h (S.aux_sym_2786 β) - h β) + (h (S.aux_sym_2786 β) - aux_sym_1305) := by ring
      rw [e]
      refine ((M.v _).map_add _ _).trans (max_le ?_ (hB1 (S.aux_sym_2786 β)))
      rw [Valuation.map_neg]
      exact h1
  have aux_sym_5944 := hfin.union hG.fin
  obtain ⟨f1, h_step_53600, h_step_13505⟩ := (cl.aux_sym_982 Ω F X (aux_sym_2075 M G) aux_sym_5944.toFinset
      (fun x => h (M.sp x))).mpr (by
    intro q hq
    have aux_sym_2439 : q = 0 := by
      have h' : q ∈ aux_sym_2217 Ω ((1 : ℤ) • X.K + -aux_sym_2075 M G) := hq
      rw [one_smul, ← sub_eq_add_neg, h_step_30610] at h'
      exact (Submodule.mem_bot Ω).mp h'
    subst aux_sym_2439
    apply Finset.sum_eq_zero
    intro P _
    have h3 := (cl.fld_2548 Ω F X P 0 0 0).1
    simp only [mul_zero, add_zero] at h3 ⊢
    linear_combination -h3)
  have h_step_52168 : ∀ x : aux_sym_9762 Ω F, x.aux_decl_218 (-(aux_sym_2075 M G x)) (f1 - h (M.sp x)) := by
    intro x
    by_cases hx : x ∈ aux_sym_5944.toFinset
    · exact h_step_53600 x hx
    · have hx' := hx
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
        not_not] at hx'
      have h0 : aux_sym_2075 M G x = 0 := by rw [hdx x, hx'.2, neg_zero]
      have h1 := h_step_13505 x hx
      rw [h0, neg_zero] at h1 ⊢
      exact x.aux_sym_3675 h_step_9791 h_step_50526 h1 hx'.1
  have h_step_14446 : ∀ ℓ ∈ aux_sym_2217 Ω (aux_sym_2075 M G), ∀ x : aux_sym_9762 Ω F, x.aux_decl_218 (-(aux_sym_2075 M G x)) ℓ :=
    fun ℓ hℓ => (cl.aux_sym_3971 Ω F (aux_sym_2075 M G) ℓ).mp hℓ
  set E := aux_sym_2217 Ω (aux_sym_2075 M G) with hE
  set g := f1 - aux_sym_1305 with hg
  have : FiniteDimensional Ω E := cl.fld_1753 Ω F (aux_sym_2075 M G)
  set W : Submodule Ω F := E ⊔ Submodule.span Ω {g} with hW
  have h_step_11129 : g ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self g)
  have h_step_27805 := g1.2.2.2.2.2 W inferInstance
  obtain ⟨v, h_step_144, h_step_508, h_step_48820⟩ := ((k.fld_761.norm Ω F (F ⧸ E) b.1).linear_map_nnreal_fld_2 (aux_sym_10002 M G) E.mkQ W
    h_step_27805).2 (E.mkQ g) (Submodule.mem_map_of_mem h_step_11129)
  have aux_sym_2099 : ∀ ℓ ∈ E, aux_sym_10002 M G v ≤ aux_sym_10002 M G (g + ℓ) := by
    intro ℓ hℓ
    rw [h_step_48820]
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨g + ℓ, W.add_mem h_step_11129 (Submodule.mem_sup_left hℓ), ?_, rfl⟩
    simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero E).mpr hℓ, add_zero]
  have h_step_17229 : v - g ∈ E := by
    have := h_step_508
    simp only [Submodule.mkQ_apply] at this
    exact (Submodule.Quotient.eq E).mp this
  have hvm : ∀ (ψ : F) j, M.v j ψ ≤ aux_sym_10002 M G ψ * nnrealISupDef M G j := fun ψ j => by
    have h1 : M.v j ψ / nnrealISupDef M G j ≤ aux_sym_10002 M G ψ :=
      Finset.le_sup (f := fun i => M.v i ψ / nnrealISupDef M G i) (Finset.mem_univ j)
    rwa [div_le_iff₀ (h_step_30092 j)] at h1
  have hA : ∀ r : Ω, b.1 r ≤ 1 → b.1 r * aux_sym_10002 M G v ≤ 1 → ∀ β : S.aux_sym_10325,
      r • ((v + aux_sym_1305 - h β) / G β) ∈ M.AuxStruct4 β := by
    intro r hr1 hrm β
    have h_step_20349 : ∀ j, (j = β.1 ∨ j = (S.aux_sym_2786 β).1) →
        M.v j (r • ((v + aux_sym_1305 - h β) / G β)) ≤ 1 := by
      intro j hj
      have hpos : 0 < M.v j (G β) := by
        rw [h_step_26091 β j hj]
        exact h_step_30092 j
      rw [aux_sym_4640.smul, map_div₀, mul_div_assoc', div_le_one hpos, h_step_26091 β j hj]
      have e : v + aux_sym_1305 - h β = v + -(h β - aux_sym_1305) := by ring
      have h1 : M.v j (v + aux_sym_1305 - h β) ≤ max (M.v j v) (M.v j (h β - aux_sym_1305)) := by
        rw [e]
        exact ((M.v j).map_add _ _).trans (by rw [Valuation.map_neg])
      calc b.1 r * M.v j (v + aux_sym_1305 - h β) ≤ b.1 r * max (M.v j v) (M.v j (h β - aux_sym_1305)) :=
            mul_le_mul' le_rfl h1
        _ ≤ nnrealISupDef M G j := by
            rcases max_cases (M.v j v) (M.v j (h β - aux_sym_1305)) with ⟨h_step_54988, -⟩ | ⟨h_step_54988, -⟩ <;>
              rw [h_step_54988]
            · calc b.1 r * M.v j v ≤ b.1 r * (aux_sym_10002 M G v * nnrealISupDef M G j) :=
                    mul_le_mul' le_rfl (hvm v j)
                _ = (b.1 r * aux_sym_10002 M G v) * nnrealISupDef M G j := (mul_assoc _ _ _).symm
                _ ≤ 1 * nnrealISupDef M G j := mul_le_mul' hrm le_rfl
                _ = nnrealISupDef M G j := one_mul _
            · calc b.1 r * M.v j (h β - aux_sym_1305) ≤ 1 * nnrealISupDef M G j := mul_le_mul' hr1 (hB β j hj)
                _ = nnrealISupDef M G j := one_mul _
    refine ⟨fun x hx => ?_, h_step_20349 β.1 (Or.inl rfl), h_step_20349 _ (Or.inr rfl)⟩
    have e1 : x.aux_sym_61 (G β) = -(aux_sym_2075 M G x) := by rw [g1.1 x β hx, neg_neg]
    have h3 : x.aux_decl_218 (-(aux_sym_2075 M G x)) (h (M.sp x) - h β) := by
      rcases hx with hx | hx
      · rw [hx, sub_self]
        exact x.aux_sym_10205 _
      · rw [hx, ← e1]
        exact (aux_sym_1825.aux_iff_lem_1384 h_step_9791 x (hG.ne β)).mp ((h_step_19063 β).1 x (Or.inr hx))
    have e2 : v + aux_sym_1305 - h β = (f1 - h (M.sp x)) + (v - g) + (h (M.sp x) - h β) := by
      rw [hg]
      ring
    have h4 : x.aux_decl_218 (x.aux_sym_61 (G β)) (v + aux_sym_1305 - h β) := by
      rw [e2, e1]
      exact h_step_50526 _ _ x _ _ _ (h_step_50526 _ _ x _ _ _ (h_step_52168 x) (h_step_14446 _ h_step_17229 x)) h3
    have h5 := x.aux_sym_1014 h_step_9791 (x.aux_sym_1816 cl.fld_124 r)
      ((aux_sym_1825.aux_iff_lem_1384 h_step_9791 x (hG.ne β)).mpr h4)
    rw [zero_add, ← Algebra.smul_def] at h5
    exact h5
  have hle : aux_sym_10002 M G v ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨aux_sym_7635, -, hi1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => M.v i v / nnrealISupDef M G i)
    have h_step_42304 : aux_sym_10002 M G v = M.v aux_sym_7635 v / nnrealISupDef M G aux_sym_7635 := hi1
    obtain ⟨c1, hc1⟩ := (aux_sym_4640.fld_1013 aux_sym_7635).2 v
    obtain ⟨c2, aux_sym_514⟩ := (aux_sym_4640.fld_1013 aux_sym_7635).2 (G ⟨aux_sym_7635, P0 aux_sym_7635⟩)
    have aux_sym_4074 : nnrealISupDef M G aux_sym_7635 = b.1 c2 := by
      rw [← aux_sym_514]
      exact (h_step_26091 ⟨aux_sym_7635, P0 aux_sym_7635⟩ aux_sym_7635 (Or.inl rfl)).symm
    have hb1 : b.1 c1 ≠ 0 := by
      intro h0
      rw [h_step_42304, hc1, h0, zero_div] at hlt
      simp at hlt
    have hb2 : b.1 c2 ≠ 0 := by
      rw [← aux_sym_4074]
      exact hs0 aux_sym_7635
    obtain ⟨c, hc⟩ : ∃ c : Ω, c = c2 / c1 := ⟨_, rfl⟩
    have aux_sym_7610 : b.1 c * aux_sym_10002 M G v = 1 := by
      rw [h_step_42304, hc1, aux_sym_4074, hc, map_div₀, div_mul_div_comm, mul_comm (b.1 c2),
        div_self (mul_ne_zero hb1 hb2)]
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at aux_sym_7610
      exact zero_ne_one aux_sym_7610
    have h_step_8484 : b.1 c < 1 := by
      by_contra h0
      push Not at h0
      have := one_lt_mul_of_le_of_lt h0 hlt
      rw [aux_sym_7610] at this
      exact lt_irrefl _ this
    set u : S.aux_sym_10325 → F := fun β => c • ((v + aux_sym_1305 - h β) / G β) with hu
    set e : S.aux_sym_10325 → F := fun β => c • ((h β - aux_sym_1305) / G β) with he
    have h_step_12282 : ∀ β, c • v / G β = u β + e β := fun β => by
      simp only [hu, he, Algebra.smul_def, div_eq_mul_inv]
      ring
    have h_step_11422 : ∀ β, u β ∈ M.AuxStruct4 β := fun β => hA c h_step_8484.le aux_sym_7610.le β
    have aux_sym_398 : ∀ (β : S.aux_sym_10325) j, (j = β.1 ∨ j = (S.aux_sym_2786 β).1) → M.v j (e β) < 1 := by
      intro β j hj
      have hpos : 0 < M.v j (G β) := by
        rw [h_step_26091 β j hj]
        exact h_step_30092 j
      simp only [he]
      rw [aux_sym_4640.smul, map_div₀]
      calc b.1 c * (M.v j (h β - aux_sym_1305) / M.v j (G β)) ≤ b.1 c * 1 :=
            mul_le_mul' le_rfl ((div_le_one hpos).mpr (by rw [h_step_26091 β j hj]; exact hB β j hj))
        _ < 1 := by rw [mul_one]; exact h_step_8484
    have huv : ∀ (β : S.aux_sym_10325) j, (j = β.1 ∨ j = (S.aux_sym_2786 β).1) → M.v j (u β) ≤ 1 := by
      rintro β j (rfl | rfl)
      · exact (h_step_11422 β).2.1
      · exact (h_step_11422 β).2.2
    have h_step_23599 : ∀ (β : S.aux_sym_10325) j, (j = β.1 ∨ j = (S.aux_sym_2786 β).1) →
        M.v j (c • v / G β) ≤ 1 ∧ M.red j (c • v / G β) = M.red j (u β) := by
      intro β j hj
      rw [h_step_12282]
      refine ⟨((M.v j).map_add _ _).trans (max_le (huv β j hj) (aux_sym_398 β j hj).le), ?_⟩
      rw [hM.aux_sym_3771 _ _ _ (huv β j hj) (aux_sym_398 β j hj).le,
        (hM.aux_sym_2057 _ _ (aux_sym_398 β j hj).le).mpr (aux_sym_398 β j hj), add_zero]
    have h_step_42392 : ∀ β : S.aux_sym_10325, (fun _ : S.ι => c • v) β.1 / G β ∈ auxDef_2326 M β := by
      intro β
      show c • v / G β ∈ auxDef_2326 M β
      rw [(hRb β).1]
      obtain ⟨h1, h2⟩ := h_step_23599 β β.1 (Or.inl rfl)
      refine ⟨h1, ?_⟩
      rw [h2]
      exact (((hRb β).1 (u β)).mp ((hRb β).2.2.2 (u β) (h_step_11422 β)).1).2
    have aux_sym_10268 : ∀ β ∈ S.aux_decl_114, M.ev β ((fun _ : S.ι => c • v) β.1 / G β) =
        M.ev (S.aux_sym_2786 β) ((fun _ : S.ι => c • v) (S.aux_sym_2786 β).1 / G β) := by
      intro β _
      show β.2.val (M.red β.1 (c • v / G β)) =
        (S.aux_sym_2786 β).2.val (M.red (S.aux_sym_2786 β).1 (c • v / G β))
      rw [(h_step_23599 β β.1 (Or.inl rfl)).2, (h_step_23599 β _ (Or.inr rfl)).2]
      exact ((hRb β).2.2.2 (u β) (h_step_11422 β)).2.1.symm
    obtain ⟨φ', hφ', h_step_5731⟩ := hon (fun _ => c • v) h_step_42392 aux_sym_10268
    have h_step_18507 : φ' ∈ E := ((g1.2.2.2.1 φ').mp hφ').1
    have h_step_28252 : aux_sym_10002 M G (c • v - φ') < 1 := by
      show Finset.univ.sup (fun i => M.v i (c • v - φ') / nnrealISupDef M G i) < 1
      rw [Finset.sup_lt_iff (by simp)]
      intro i _
      rw [div_lt_one (h_step_30092 i), Valuation.map_sub_swap]
      exact h_step_5731 i
    have aux_sym_3668 := aux_sym_2099 (v - g - c⁻¹ • φ') (E.sub_mem h_step_17229 (E.smul_mem _ h_step_18507))
    have aux_sym_7858 : g + (v - g - c⁻¹ • φ') = c⁻¹ • (c • v - φ') := by
      rw [smul_sub, inv_smul_smul₀ hc0]
      abel
    rw [aux_sym_7858, g1.2.2.2.2.1, map_inv₀, inv_eq_of_mul_eq_one_right aux_sym_7610] at aux_sym_3668
    exact lt_irrefl _ (aux_sym_3668.trans_lt (mul_lt_of_lt_one_right (zero_lt_one.trans hlt) h_step_28252))
  refine ⟨v + aux_sym_1305, fun β => ?_⟩
  have := hA 1 (by rw [map_one]) (by rw [map_one, one_mul]; exact hle) β
  rwa [one_smul] at this

end aux_sym_5167.AuxNs6225.AuxNs36
