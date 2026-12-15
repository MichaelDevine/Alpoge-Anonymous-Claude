import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

open Arithmetic2.V.SchemeSetting Arithmetic2.ArtinGaloisNs2112

namespace Arithmetic2.PolynomialRingsNs1682

theorem prod_prop_lem_36 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (y : Fin p → K) :
    CoreArithmeticNs2582 (sum_eq_lem_32 L ![1 / ∏ i, y i] ![y]) := fun O _ =>
  ⟨1, ![1], ![y], fun a => by fin_cases a; exact O.one_mem, by simp [sum_eq_lem_32]⟩

theorem core_arithmetic_prop_lem_2158 {L K : Type} [Field L] [Field K] [Algebra L K] {X : ArtinGaloisNs80 L K} {Δ : PolynomialRingsNs1372 X}
    {n p m : ℕ} {τ : Fin p → K} {f : Fin (p + 1) → K} (h : IsFinPlaceIdealPrimeExistsPred Δ n m τ f) :
    IsIdealPrimeExistsPred10 Δ n m (wedgeD L p τ) f := h

theorem core_arithmetic_eq_zero_lem_570 : IsAbsExistsPred288 (n := 0) (J := Unit) (fun _ => Set.univ) (fun _ _ => Set.univ) (fun _ _ => id)
    (fun _ _ _ => 1) (fun _ _ => 0) fun _ _ _ => 0 where
  isOpen _ _ := ⟨isOpen_univ, isOpen_univ, le_rfl⟩
  transition _ _ _ _ := ⟨trivial, rfl, differentiableAt_id⟩
  smooth _ _ := ⟨contDiffOn_const, fun _ _ => zero_le_one⟩
  agree _ _ _ _ _ := rfl
  support _ _ _ h := (h.2 trivial).elim
  compact _ := ⟨Set.univ, le_rfl, (Set.toFinite _).isCompact, fun _ h => (h.2 trivial).elim⟩
  core_arithmetic_eq_lem_15304 _ _ _ := by simp
  coreArithmeticDef_1122 _ := ⟨contDiffOn_const, fun _ => contDiffOn_const⟩
  val_fld_3416 _ _ _ _ := by simp
  top _ _ _ _ := by simp
  below _ _ _ _ _ := Subsingleton.elim _ _

end Arithmetic2.PolynomialRingsNs1682
