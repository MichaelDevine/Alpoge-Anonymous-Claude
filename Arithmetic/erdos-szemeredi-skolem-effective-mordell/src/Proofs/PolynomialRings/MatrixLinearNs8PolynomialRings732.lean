module
public import Proofs.MatrixLinear.MatrixLinearNs8CardSumLt
public import Proofs.CoreArithmetic.MatrixLinearNs8Card2

@[expose] public section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial MatrixLinearNs2248

theorem polynomial_rings_prop_lem_732 (h_eq_hyp_6426 : CardStruct36.{u})
    (h_step_hyp_260 : MvpolyPolyIdealStruct22.{u}) (matrix_linear_exists_of_mvpoly_poly_lem_80 : CardStruct76.{u}) :
    MvpolyPolyIdealStruct132.{u} := by
  intro ι B _ _ _ _ C 𝔞 d₀ h_step_hyp_57022 h_step_hyp_6472 hex hloc
  obtain ⟨n₀, hn₀⟩ := h_eq_hyp_6426 ι B C d₀ hex
  exact ⟨n₀, fun d hd => matrix_linear_exists_of_mvpoly_poly_lem_80 ι B C d (fun n hn => hn₀ d hd n hn)
    (fun J matrix_eq_zero_lem_168 => h_step_hyp_260 ι B C 𝔞 h_step_hyp_57022 h_step_hyp_6472 hloc J matrix_eq_zero_lem_168 d)⟩

theorem polynomial_rings_prop_of_card_lem_4 {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B]
    (C : MatrixLinearNs2248 ι B) (q : ℕ) (m : ℤ) (hq : Fintype.card ι < q) :
    C.IsMatrixLinearExistsPred28 0 q m := by
  intro c e hc _ _ _
  have hc0 : c = 0 := by
    funext J
    by_contra matrix_eq_zero_lem_168
    have := hc.card_eq J matrix_eq_zero_lem_168
    have := J.card_le_univ
    omega
  refine ⟨0, 0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hc0, IsCardSumLtPred, matrixLinearDef_1014]

theorem polynomial_rings_prop_lem_1260 (huni : CardStruct62.{0})
    (h_log_height_hyp_54 : MvpolyPolyIdealStruct132.{0}) (hpres : MvpolyPolyIdealStruct176.{0})
    (h_step_hyp_56470 : IsPolynomialRingsLePred80.{0}) (hbc : IsMvpolyPolyIdealIffPred28.{0})
    (h_mem_hyp_1406 : MvpolyPolyIdealStruct48.{0}) (h_supp_mem_hyp_54 : IsMvpolyPolyIdealEqPred16.{0})
    (hempty : IsMvpolyPolyIdealLePred28.{0}) : MvpolyPolyIdealStruct190 := by
  intro B ι _ _ _ _ 𝔞 hhom hloc
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, fun B' ν _ _ q m hm => hempty ι B B' ν 𝔞 q m hm⟩
  obtain ⟨C, hrank, h_step_hyp_57022, h_step_hyp_6472, hex⟩ := hpres ι B 𝔞 hhom
  obtain ⟨n₁, hn₁⟩ := h_log_height_hyp_54 ι B C 𝔞 0 h_step_hyp_57022 h_step_hyp_6472 (fun j _ => hex j 0) hloc
  obtain ⟨n₀, hn₀⟩ := huni ι B C
  refine ⟨n₀.toNat, fun B' ν _ _ q m hm => ?_⟩
  apply h_supp_mem_hyp_54 ι B B' ν 𝔞 q m
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι → (C.injDef (algebraMap B B')).IsMatrixLinearExistsPred138 j n₁ :=
    fun j hj => h_step_hyp_56470 ι B B' C n₁ (Fintype.card ι) (fun j' _ => hex j' n₁) hn₁ j (by omega)
  have h_eq_hyp_6338 : (C.injDef (algebraMap B B')).IsMatrixLinearExistsPred28 0 q m := by
    rcases le_or_gt q (Fintype.card ι) with hq | hq
    · exact hn₀ B' (algebraMap B B') n₁ hex' m (by omega) q hq
    · exact polynomial_rings_prop_of_card_lem_4 _ q m hq
  exact h_mem_hyp_1406 ι B' (C.injDef (algebraMap B B')) (𝔞.map (MvPolynomial.map (algebraMap B B')))
    hrank h_step_hyp_57022 (hbc ι B B' (algebraMap B B') C 𝔞 h_step_hyp_6472) q m h_eq_hyp_6338

end Arithmetic2.AbelianHeights.MatrixLinearNs8
