import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_22033 : auxDef_8881 := by
  intro T h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS n
  have hC := T.aux_sym_6199.aux_sym_5632
  have sk := T.loc.skel L S
  have key : 2 ≤ n → ∀ y ∈ S.aux_sym_4509 n 0, ∃ s ∈ aux_decl_65 X b.1 n, ∀ β : S.aux_sym_10325, β.2.aux_decl_218 0 (y β.1 * S.gen β ^ (n : ℤ)) ∧
      ∃ u, u ≠ 0 ∧ β.2.aux_sym_61 u = 0 ∧ (β ∈ S.aux_decl_114 → β.2.val u = 1) ∧ aux_decl_441 X M n β s = y β.1 * S.gen β ^ (n : ℤ) * u :=
    fun hn y hy => by
    obtain ⟨q, aux_sym_1323, aux_sym_1492, rfl⟩ := T.aux_sym_6199.form.aux_sym_1139 L Ω F t₀ hB hg X b S M hM hS n (by omega) y hy
    refine ⟨q, ⟨aux_sym_1323, aux_sym_1492⟩, fun β => ⟨?_, ?_⟩⟩
    · have := β.2.aux_sym_1014 hC.aux_sym_7194 ((hC.aux_sym_3971 _ _ _ _).mp (((sk.2.2.2.2.2.1 n 0 _ fun _ _ => rfl).mp hy).1 β.1) β.2)
        (.inr (β.2.aux_eq_lem_11419 hC.aux_sym_7194 (sk.2.2.1 β).1 n).ge)
      refine β.2.aux_lem_27824 (le_of_eq ?_) this
      simp [(sk.2.2.1 β).2, mul_add]
    · obtain ⟨u, u0, u1, aux_sym_8753, aux_sym_10939⟩ := (T.aux_sym_6199.form.fld_2117 L Ω F t₀ hB X b S M hM.pre β n q).2.2.2
      rw [(T.aux_sym_6199.form.aux_sym_5384 L Ω F t₀ hB X b S M hM.pre n (by omega) q aux_sym_1323).2, Finset.sup_le_iff] at aux_sym_1492
      exact ⟨u, u0, u1, aux_sym_8753, by rw [aux_decl_441, ← zpow_natCast, aux_sym_10939 (aux_sym_1492 _ (Finset.mem_univ _))]⟩
  have aux_sym_10539 := fun (β : S.aux_sym_10325) {a a'} => β.2.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (a := a) (b := a')
  refine ⟨fun hn γ => ?_, fun hn E e1 e2 l => ?_, fun hn γ hγ => ?_⟩
  · obtain ⟨y, aux_sym_2778, y2⟩ := h3 L S γ n hS (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y aux_sym_2778
    obtain ⟨g, u, u0, u1, -, e⟩ := s2 γ
    refine ⟨s, s1, ?_⟩
    rw [e, aux_sym_10539 γ g (.inr u1.ge)]
    exact mul_ne_zero y2 ((γ.2.aux_iff_lem_31 hC u0 (.inr u1.ge)).mpr u1)
  · obtain ⟨y, aux_sym_2778, y2⟩ := h1 L S E n l hS e1 e2 (by omega)
    obtain ⟨s, s1, s2⟩ := key hn y aux_sym_2778
    refine ⟨s, s1, fun β h => ?_⟩
    obtain ⟨g, u, -, u1, aux_sym_8753, e⟩ := s2 β
    rw [e, aux_sym_10539 β g (.inr u1.ge), aux_sym_8753 (Finset.mem_filter.mp (e1 h)).1, mul_one, y2 β h]
  · obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := (h2 L S γ n hγ).2 (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y aux_sym_2778
    refine ⟨s, s1, ?_, fun β h h' => ?_⟩
    · obtain ⟨-, u, u0, u1, -, e⟩ := s2 γ
      rw [e, hC.aux_sym_7194 _ _ _ _ _ (fun h => by simp only [h, aux_sym_9762.aux_sym_210, zero_ne_one] at y2) u0, y2, u1, add_zero]
    · obtain ⟨-, u, -, u1, -, e⟩ := s2 β
      rw [e]
      exact β.2.aux_lem_27824 (by omega) (β.2.aux_sym_1014 hC.aux_sym_7194 (h_step_28263 β h h') (.inr u1.ge))

end aux_sym_5167.AuxNs6225.Loc
