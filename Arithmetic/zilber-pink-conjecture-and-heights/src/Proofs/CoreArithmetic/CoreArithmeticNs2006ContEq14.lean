import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.CoreArithmeticNs2006
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimuraBounds PureShimuraBounds.K
open PureShimuraBounds.PolynomialRingsNs736 (matrix_linear_le_lem_2262 matrix_le_lem_198)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : PolynomialRingsNs280}
theorem cont_eq_lem_14 (k) : ad D.L ℤ (Pi.single k 1) = D.L.c k := by
  simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl
theorem abs_le_of_inj_lem_4 {κ : Type} [DecidableEq κ] (s : ArtinGaloisNs818 D R) {f : Fin D.n → κ} (i : f.Injective) (k p q) :
    |ad D.L ℤ ((Pi.single k 1 : κ → ℤ) ∘ f) p q| ≤ R := by
  obtain ⟨l, rfl⟩ | n := em (∃ l, f l = k)
  · rw [show (Pi.single (f l) 1 : κ → ℤ) ∘ f = Pi.single l 1 from funext fun j => by simp [Pi.single_apply, i.eq_iff], cont_eq_lem_14]
    exact s.2.1.2 l p q
  · rw [show (Pi.single k 1 : κ → ℤ) ∘ f = 0 from funext fun j => by simp [not_exists.1 n j], sum_eq_zero_lem_176]
    exact Int.natCast_nonneg R
theorem core_arithmetic_eq_lem_7150 {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : MatrixLinearStruct24 e) (a : ArtinGaloisNs818 D R) (b : ArtinGaloisNs818 D' R) : ArtinGaloisNs818 E (R + R) := by
  have l := Nat.le_add_right R R
  refine ⟨a.1.trans l, ⟨le_trans (by simpa using (Fintype.card_congr e).ge) (add_le_add a.2.1.1 b.2.1.1), fun k p q => ?_⟩, fun y => ?_⟩
  · have := h.1 ℤ ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inl) ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inr)
    rw [show card_abs_prod_le_lem e _ _ = (Pi.single k 1 : _ → ℤ) from funext (e.surjective.forall.2 (by rintro (i | i) <;> simp [card_abs_prod_le_lem]))] at this
    rw [← cont_eq_lem_14, this]
    have u := abs_le_of_inj_lem_4 (matrix_linear_le_lem_2262 a l) (e.injective.comp Sum.inl_injective) k
    have v := abs_le_of_inj_lem_4 (matrix_linear_le_lem_2262 b l) (e.injective.comp Sum.inr_injective) k
    obtain ⟨p | p, rfl⟩ := e.surjective p <;> obtain ⟨q | q, rfl⟩ := e.surjective q <;>
      simp only [MatrixLinearNs806.matrixLinearDef_486, reindex_apply, submatrix_apply, e.symm_apply_apply]
    exacts [u p q, Int.natCast_nonneg _, Int.natCast_nonneg _, v p q]
  · change PolynomialRingsNs410 _ (E.y₀ y.1)
    rw [h.2.2, card_abs_prod_le_lem, Function.comp_apply]
    obtain i | i := e.symm y.1
    exacts [matrix_le_lem_198 a.2.2 l (i, ()), matrix_le_lem_198 b.2.2 l (i, ())]
end MixedShimuraBounds.CoreArithmeticNs2006
