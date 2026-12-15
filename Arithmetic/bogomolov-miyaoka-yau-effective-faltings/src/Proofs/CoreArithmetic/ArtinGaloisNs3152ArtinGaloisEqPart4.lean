import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module
open scoped NNReal Classical

private theorem artin_galois_eq_zero_lem_6 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (cl : LinearRecurrenceNs64)
    (P : Place k F) : P.val 0 = 0 := (P.matrix_linear_iff_lem_4 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem combinatorics_graph_ne_zero_lem_260 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    {P : Place k F} {a : F} (h : P.nat_deg_exists_lem a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.artin_galois_eq_zero_lem_4

theorem core_arithmetic_eq_lem_6766 : IsArtinGaloisEqPred222 := by
  intro cl hK L Ω F _ _ _ _ _ b hb _ X S M hM s
  have hV := hM.toCoreArithmeticNs1792
  have K := hK L Ω F b S M.toCoreArithmeticNs3360 hb hV
  induction hn : s.ncard using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  intro ⟨i₁, hi₁⟩ polynomial_rings_eq_lem_148
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨i₀, hi₀⟩ := (Set.ne_univ_iff_exists_notMem s).1 coeff_ne_zero_of_val_lem
  have side : ∀ x (β : S.CoreArithmeticNs3758), M.Over x β → ((M.sp x).1 ∈ s ↔ β.1 ∈ s) := fun x β h => by
    rcases h with h | h <;> rw [h]
    exact ⟨fun h => by simpa only [S.prop_fld_1118] using polynomial_rings_eq_lem_148 _ h, polynomial_rings_eq_lem_148 β⟩
  obtain ⟨P₀⟩ := (cl.val_fld_5518 L (S.K i₀)).nonempty
  obtain ⟨P₁⟩ := (cl.val_fld_5518 L (S.K i₁)).nonempty
  obtain ⟨x₀, hx₀⟩ := hM.core_arithmetic_le_of_exp_norm_lem ⟨i₀, P₀⟩
  obtain ⟨y, hy⟩ := hM.core_arithmetic_le_of_exp_norm_lem ⟨i₁, P₁⟩
  have off : ∀ x (β : S.CoreArithmeticNs3758), β.1 ∈ s → M.Over x β → x ≠ x₀ := fun x β hβ h e =>
    hi₀ ((side _ _ hx₀).1 (e ▸ (side _ _ h).2 hβ))
  have hp := y.matrix_linear_exists_lem_1188 cl.val_fld_3306
  obtain ⟨a₀, h1, h2⟩ := cl.val_fld_5480 Ω F {y} x₀ (fun _ => y.polynomial_rings_exists_lem_18) (fun _ => 2)
    (by simpa using (off y _ hi₁ hy).symm)
  replace h1 := h1 y (by simp)
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    rw [zero_sub, y.matrix_linear_iff_lem_570 (neg_ne_zero.2 (y.matrix_linear_ne_zero_lem_230 cl.val_fld_3306)), y.artin_galois_eq_lem_102 cl.val_eq_lem_308] at h1
    omega
  have h3 : y.suppSumProdDef 1 a₀ := by simpa using cl.artinGaloisDef_482 _ _ y 1 _ _ (y.sum_mem_lem_1812 (by norm_num) h1) (Or.inr hp.ge)
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image s (fun i => M.v i a₀) s.toFinite ⟨i₁, hi₁⟩
  obtain ⟨c, hc⟩ := K.scale j a₀ ha₀
  have matrix_linear_le_lem_2338 : ∀ (x : Place Ω F) m, x.suppSumProdDef m a₀ → x.suppSumProdDef m (c • a₀) := fun x m h => by
    simpa [Algebra.smul_def] using x.matrix_linear_le_lem_176 cl.val_eq_lem_308 (x.artin_galois_eq_lem_1500 cl.val_fld_270 c) h
  have int : ∀ i ∈ s, M.v i (c • a₀) ≤ 1 := fun i hi => by
    rw [← hc, K.smul, K.smul]
    exact mul_le_mul_right (hmax i hi) _
  have hO : ∀ β : S.CoreArithmeticNs3758, β.1 ∈ s → c • a₀ ∈ M.CoreArithmeticNs16 β := fun β hβ => ⟨fun x hx => matrix_linear_le_lem_2338 x 0 (by
    by_cases h : x = y
    · exact h ▸ y.sum_mem_lem_1812 (by norm_num) h3
    · exact h2 x (by simpa using h) (off x β hβ hx)), int _ hβ, int _ (polynomial_rings_eq_lem_148 β hβ)⟩
  have unit : ∀ β : S.CoreArithmeticNs3758, β.1 ∈ s → ∀ x, M.Over x β → (M.v β.1 (c • a₀) = 1 ↔ b (x.val (c • a₀)) = 1) := by
    intro β hβ x hx
    obtain ⟨l, hl⟩ := cl.val_fld_4084 L _ (M.red β.1 (c • a₀)) fun P => (hM.value ⟨β.1, P⟩ _ (hO _ hβ)).1
    rw [hb.core_arithmetic_iff_lem_628 ((hM.value β _ (hO _ hβ)).2 x hx), hV.core_arithmetic_iff_lem_1046 (int _ hβ), hl,
      β.2.val_iff_lem_102 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816]
    simp
  have hout : i₁ ∉ {i ∈ s | M.v i (c • a₀) = 1} := fun h => by
    have := (unit ⟨i₁, P₁⟩ hi₁ y hy).1 h.2
    rw [(y.matrix_linear_iff_lem_4 cl (y.sum_mem_lem_1812 (by norm_num) (matrix_linear_le_lem_2338 y 1 h3))).2 (matrix_linear_le_lem_2338 y 1 h3)] at this
    simp at this
  refine hout (Set.eq_univ_iff_forall.1 (ih _ (hn ▸ Set.ncard_lt_ncard ⟨Set.sep_subset _ _, fun h => hout (h hi₁)⟩
    s.toFinite) {i ∈ s | M.v i (c • a₀) = 1} rfl ⟨j, hj, hc⟩ fun β hβ => ⟨polynomial_rings_eq_lem_148 β hβ.1, ?_⟩) i₁)
  obtain ⟨x, hx⟩ := hM.core_arithmetic_le_of_exp_norm_lem β
  have hx' : M.Over x (S.matrix_linear_eq_lem_3368 β) := hx.symm.imp id fun h => by rw [S.prop_fld_1118, h]
  exact (unit _ (polynomial_rings_eq_lem_148 β hβ.1) x hx').2 ((unit β hβ.1 x hx).1 hβ.2)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
