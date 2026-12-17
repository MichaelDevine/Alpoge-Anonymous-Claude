import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module
open scoped NNReal Classical

private theorem aux_sym_290 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (cl : AuxNs2638)
    (P : aux_sym_9762 k F) : P.val 0 = 0 := (P.aux_iff_lem_8 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem aux_ne_zero_lem_585 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    {P : aux_sym_9762 k F} {a : F} (h : P.aux_sym_61 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.aux_sym_210

theorem aux_lem_8684 : auxDef_1641 := by
  intro cl hK L Ω F _ _ _ _ _ b hb _ X S M hM s
  have hV := hM.toAuxStruct159
  have K := hK L Ω F b S M.toAuxStruct285 hb hV
  induction hn : s.ncard using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  intro ⟨i₁, hi₁⟩ aux_sym_446
  by_contra aux_sym_8036
  obtain ⟨i₀, hi₀⟩ := (Set.ne_univ_iff_exists_notMem s).1 aux_sym_8036
  have side : ∀ x (β : S.aux_sym_10325), M.Over x β → ((M.sp x).1 ∈ s ↔ β.1 ∈ s) := fun x β h => by
    rcases h with h | h <;> rw [h]
    exact ⟨fun h => by simpa only [S.aux_sym_5386] using aux_sym_446 _ h, aux_sym_446 β⟩
  obtain ⟨P₀⟩ := (cl.fld_2430 L (S.K i₀)).nonempty
  obtain ⟨P₁⟩ := (cl.fld_2430 L (S.K i₁)).nonempty
  obtain ⟨x₀, hx₀⟩ := hM.aux_sym_6565 ⟨i₀, P₀⟩
  obtain ⟨y, hy⟩ := hM.aux_sym_6565 ⟨i₁, P₁⟩
  have off : ∀ x (β : S.aux_sym_10325), β.1 ∈ s → M.Over x β → x ≠ x₀ := fun x β hβ h e =>
    hi₀ ((side _ _ hx₀).1 (e ▸ (side _ _ h).2 hβ))
  have hp := y.aux_eq_lem_12895 cl.fld_1474
  obtain ⟨a₀, h1, h2⟩ := cl.fld_2416 Ω F {y} x₀ (fun _ => y.aux_sym_350) (fun _ => 2)
    (by simpa using (off y _ hi₁ hy).symm)
  replace h1 := h1 y (by simp)
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    rw [zero_sub, y.aux_iff_lem_967 (neg_ne_zero.2 (y.aux_ne_zero_lem_266 cl.fld_1474)), y.aux_sym_285 cl.aux_sym_7194] at h1
    omega
  have h3 : y.aux_decl_218 1 a₀ := by simpa using cl.aux_sym_3120 _ _ y 1 _ _ (y.aux_lem_27824 (by norm_num) h1) (Or.inr hp.ge)
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image s (fun i => M.v i a₀) s.toFinite ⟨i₁, hi₁⟩
  obtain ⟨c, hc⟩ := K.scale j a₀ ha₀
  have aux_sym_10448 : ∀ (x : aux_sym_9762 Ω F) m, x.aux_decl_218 m a₀ → x.aux_decl_218 m (c • a₀) := fun x m h => by
    simpa [Algebra.smul_def] using x.aux_sym_1014 cl.aux_sym_7194 (x.aux_sym_1816 cl.fld_124 c) h
  have int : ∀ i ∈ s, M.v i (c • a₀) ≤ 1 := fun i hi => by
    rw [← hc, K.smul, K.smul]
    exact mul_le_mul_right (hmax i hi) _
  have hO : ∀ β : S.aux_sym_10325, β.1 ∈ s → c • a₀ ∈ M.AuxStruct4 β := fun β hβ => ⟨fun x hx => aux_sym_10448 x 0 (by
    by_cases h : x = y
    · exact h ▸ y.aux_lem_27824 (by norm_num) h3
    · exact h2 x (by simpa using h) (off x β hβ hx)), int _ hβ, int _ (aux_sym_446 β hβ)⟩
  have unit : ∀ β : S.aux_sym_10325, β.1 ∈ s → ∀ x, M.Over x β → (M.v β.1 (c • a₀) = 1 ↔ b (x.val (c • a₀)) = 1) := by
    intro β hβ x hx
    obtain ⟨l, hl⟩ := cl.fld_1799 L _ (M.red β.1 (c • a₀)) fun P => (hM.value ⟨β.1, P⟩ _ (hO _ hβ)).1
    rw [hb.iff_of_alg_hom_lem_24 ((hM.value β _ (hO _ hβ)).2 x hx), hV.aux_iff_lem_2068 (int _ hβ), hl,
      β.2.alg_hom_eq_lem_71 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926]
    simp
  have hout : i₁ ∉ {i ∈ s | M.v i (c • a₀) = 1} := fun h => by
    have := (unit ⟨i₁, P₁⟩ hi₁ y hy).1 h.2
    rw [(y.aux_iff_lem_8 cl (y.aux_lem_27824 (by norm_num) (aux_sym_10448 y 1 h3))).2 (aux_sym_10448 y 1 h3)] at this
    simp at this
  refine hout (Set.eq_univ_iff_forall.1 (ih _ (hn ▸ Set.ncard_lt_ncard ⟨Set.sep_subset _ _, fun h => hout (h hi₁)⟩
    s.toFinite) {i ∈ s | M.v i (c • a₀) = 1} rfl ⟨j, hj, hc⟩ fun β hβ => ⟨aux_sym_446 β hβ.1, ?_⟩) i₁)
  obtain ⟨x, hx⟩ := hM.aux_sym_6565 β
  have hx' : M.Over x (S.aux_sym_2786 β) := hx.symm.imp id fun h => by rw [S.aux_sym_5386, h]
  exact (unit _ (aux_sym_446 β hβ.1) x hx').2 ((unit β hβ.1 x hx).1 hβ.2)

end aux_sym_5167.AuxNs6291.AuxNs6813
