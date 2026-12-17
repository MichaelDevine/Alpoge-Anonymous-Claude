import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] {S : AuxNs5357 L}

theorem finset_sum_mem_of_valuation_lem (hC : AuxNs2638) {b : Valuation Ω ℝ≥0} {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b M) (β : S.aux_sym_10325) (n : ℕ)
    {c c' : ℕ → Ω} (h : ∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) (A : Subring F) (h1 : M.par β ∈ A)
    (h2 : M.par (S.aux_sym_2786 β) ∈ A) (h3 : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ A) : ∃ p ∈ A, ∃ q ∈ A,
      ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.aux_sym_2786 β) ^ (k + 1)) =
        M.par β * p + M.par (S.aux_sym_2786 β) * q :=
  ⟨_, A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).1) (A.pow_mem h1 k), _,
    A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).2) (A.pow_mem h2 k), by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def]
    ring⟩

theorem aux_decl_15 : auxDef_5997 := by
  intro G h_step_46992 h_step_20551 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  obtain ⟨aux_sym_7160, aux_sym_7853, x1, aux_sym_9368⟩ := h_step_46992 L Ω F t hB X b S M hM β
  obtain ⟨h_step_8797, -, aux_sym_2778, y2⟩ := h_step_46992 L Ω F t hB X b S M hM (S.aux_sym_2786 β)
  refine ⟨?_, fun a ha => ?_⟩
  · by_cases hβ : β ∈ S.aux_decl_114
    · obtain ⟨c, -, h1, h2⟩ := aux_sym_3292.aux_lem_375 hB b
        ((iff_of_nnreal_lem_11 ((map_ne_zero (M.v (S.aux_sym_2786 β).1)).mpr fun h => by simp [h] at x1)).mp (aux_sym_9368 hβ).1)
      exact (aux_sym_7853 c ⟨h2, fun _ => h1⟩).exists.imp fun _ h => h.1
    · exact (aux_sym_7853 0 ⟨by simp, fun h => (hβ h).elim⟩).exists.imp fun _ h => h.1
  let T : F → L → Prop := fun f l => (M.v β.1 f ≤ 1 ∧ β.2.aux_decl_218 0 (M.red β.1 f) ∧ β.2.val (M.red β.1 f) = l) ∧
    ∀ x, M.Over x β → x.aux_decl_218 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1
  have add : ∀ {f g l r}, T f l → T g r → T (f + g) (l + r) := by
    rintro f g _ _ ⟨⟨h1, h2, rfl⟩, h3⟩ ⟨⟨h4, h5, rfl⟩, aux_sym_10106⟩
    refine ⟨⟨hV.aux_le_lem_9934 h1 h4, ?_⟩, fun x hx => ⟨hC.aux_sym_3120 _ _ _ _ _ _ (h3 x hx).1 (aux_sym_10106 x hx).1, ?_⟩⟩
    · rw [hV.aux_sym_3771 _ _ _ h1 h4]
      exact ⟨hC.aux_sym_3120 _ _ _ _ _ _ h2 h5, β.2.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h2 h5⟩
    · rw [x.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (h3 x hx).1 (aux_sym_10106 x hx).1, map_add, add_sub_add_comm]
      exact b.1.map_add_lt (h3 x hx).2 (aux_sym_10106 x hx).2
  have mul : ∀ {f g l r}, T f l → T g r → T (f * g) (l * r) := by
    rintro f g l r ⟨⟨h1, h2, e1⟩, h3⟩ ⟨⟨h4, h5, e2⟩, aux_sym_10106⟩
    refine ⟨⟨hV.aux_le_lem_6363 h1 h4, ?_⟩, fun x hx => ⟨x.aux_sym_1014 hC.aux_sym_7194 (h3 x hx).1 (aux_sym_10106 x hx).1, ?_⟩⟩
    · rw [hV.aux_sym_6601 _ _ _ h1 h4, ← e1, ← e2]
      exact ⟨β.2.aux_sym_1014 hC.aux_sym_7194 h2 h5, β.2.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h2 h5⟩
    · have g1 := b.1.map_add_le (aux_sym_10106 x hx).2.le (b.alg_hom_le_lem r)
      rw [sub_add_cancel] at g1
      rw [x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (h3 x hx).1 (aux_sym_10106 x hx).1, map_mul,
        show x.val f * x.val g - algebraMap L Ω l * algebraMap L Ω r =
          (x.val f - algebraMap L Ω l) * x.val g + (x.val g - algebraMap L Ω r) * algebraMap L Ω l by ring]
      exact b.1.map_add_lt (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (h3 x hx).2 g1)
        (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (aux_sym_10106 x hx).2 (b.alg_hom_le_lem l))
  have mk : ∀ f (l : L), M.v β.1 f ≤ 1 → β.2.aux_decl_218 1 (M.red β.1 f - algebraMap L _ l) →
      (∀ x, M.Over x β → x.aux_decl_218 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1) → T f l := fun f l h1 h2 h3 =>
    ⟨⟨h1, by simpa using hC.aux_sym_3120 _ _ _ 0 _ _ (β.2.aux_lem_27824 zero_le_one h2) (β.2.aux_sym_1816 hC.fld_124 l),
      β.2.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h2⟩, h3⟩
  have aux_sym_2745 : ∀ e, b.1 e ≤ 1 → ∃ l, T (algebraMap Ω F e) l := fun e he => by
    obtain ⟨l, hl⟩ := (G.fld_761.mean L Ω t hB).residue b e he
    exact ⟨l, mk _ l ((hV.ext _ e).le.trans he) (.inl (sub_eq_zero.mpr (hV.alg_hom_eq_lem_282 (b.alg_hom_le_lem l) hl)))
      fun x _ => ⟨x.aux_sym_1816 hC.fld_124 e, by rwa [x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]⟩⟩
  let A : Subring F :=
    { carrier := {f | ∃ l, T f l}
      mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, mul h h'⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, add h h'⟩
      one_mem' := by simpa using aux_sym_2745 1 (by simp)
      zero_mem' := by simpa using aux_sym_2745 0 (by simp)
      neg_mem' := fun ⟨_, h⟩ => by
        obtain ⟨_, h'⟩ := aux_sym_2745 (-1) (by simp)
        exact ⟨_, by simpa using mul h' h⟩ }
  have hx : M.par β ∈ A := ⟨0, mk _ 0 x1.le (.inr (by simp [(hM.par β).2.1])) fun x hx =>
    ⟨(hM.par β).1.1 x hx, by simpa using (aux_sym_7160 x hx).1.1⟩⟩
  have hy : M.par (S.aux_sym_2786 β) ∈ A := by
    by_cases hβ : β ∈ S.aux_decl_114
    swap
    · rwa [S.aux_iff_lem_272.mp hβ]
    have h := (iff_of_nnreal_lem_11 ((map_ne_zero (M.v (S.aux_sym_2786 (S.aux_sym_2786 β)).1)).mpr fun h => by simp [h] at aux_sym_2778)).mp
      (y2 (S.aux_sym_1375.mpr hβ)).1
    rw [S.aux_sym_5386] at h
    exact ⟨0, mk _ 0 h.le (.inl (by simpa using (hV.aux_sym_2057 _ _ h.le).mpr h)) fun x hx =>
      ⟨(hM.par _).1.1 x (M.aux_sym_5876.mpr hx), by simpa using (h_step_8797 x (M.aux_sym_5876.mpr hx)).1.1⟩⟩
  obtain ⟨n, e, c, c', u, he, hc, hu, rfl⟩ := h_step_20551 L Ω F t hB X b S M hM β a ha
  obtain ⟨p, hp, q, hq, h⟩ := finset_sum_mem_of_valuation_lem hC hM β n hc A hx hy aux_sym_2745
  obtain ⟨_, ⟨-, h1, rfl⟩, h2⟩ := A.mul_mem (A.add_mem (aux_sym_2745 e he) (A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)))
    ⟨1, mk u 1 hu.aux_lem_8092.2.1 (by simpa using (hu.2 β (.inl rfl)).2) fun x hx =>
      ⟨hu.aux_lem_8092.1 x hx, by simpa using (hu.1 x hx).2⟩⟩
  rw [h, ← Algebra.algebraMap_eq_smul_one]
  exact ⟨h1, fun x hx => (h2 x hx).2⟩

end aux_sym_5167.AuxNs6291.aux_sym_141
