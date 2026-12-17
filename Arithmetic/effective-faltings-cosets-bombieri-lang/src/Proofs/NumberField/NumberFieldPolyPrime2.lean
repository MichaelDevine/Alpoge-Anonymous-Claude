module
public import Proofs.Polynomial.PolyPrimeFinset6
public import Proofs.Polynomial.PolyPrimeCoprime5
public import Proofs.Polynomial.PolyPrimeCoprime6
public import Proofs.Polynomial.PolyPrimeTendstoLe
public import Proofs.Polynomial.PolyPrimeLogLe
public import Proofs.Polynomial.PolyLocalizationRingHomNeZero
public import Proofs.Polynomial.PolyFinsetCoeffEq2
public import Proofs.Polynomial.PolyPrimeCoeffEq
public import Proofs.Polynomial.PolyPrimeCoprime7
public import Proofs.Polynomial.PolyNormFinsetLe
public import Proofs.Prime.PrimeMod10
public import Proofs.NumberField.NumberFieldPolyIdealLe
public import Proofs.NumberField.NumberFieldMvpolyPoly75
public import Proofs.NumberField.NumberFieldMvpolyPoly80
public import Proofs.NumberField.NumberFieldMvpolyPoly94
public import Proofs.NumberField.NumberFieldMvpolyPolyLe40
public import Proofs.NumberField.NumberFieldCoprimeEq
public import Proofs.Polynomial.Poly7
public import Proofs.Polynomial.PolySqrtFinset
public import Proofs.NumberField.NumberFieldMvpolyPoly79
public import Proofs.NumberField.NumberFieldMvpolyPoly95
public import Proofs.NumberField.NumberFieldMvpolyPoly90
public import Proofs.NumberField.NumberFieldMvpolyPolyLe38
public import Proofs.Polynomial.PolyPrime
public import Proofs.Prime.PrimeCoprimeFinset3
public import Proofs.Polynomial.PolyFinsetCardMem
public import Proofs.Polynomial.PolyLogFinsetLe3
public import Proofs.Finset.FinsetCardProdLe4
public import Proofs.Finset.ExpLogFinsetLe12
public import Proofs.Polynomial.PolyFinsetCard10
public import Proofs.Polynomial.PolyFinsetSumLe
public import Proofs.Integration.IntegralFinsetSumLe2
public import Proofs.Polynomial.PolyPrimeCoprimeLe2
public import Proofs.ZMod.ZmodPrimeSum
public import Proofs.Polynomial.PolyPrimeCoprimeLe
public import Proofs.ZMod.ZmodFinsetCardEq6
public import Proofs.ZMod.ZmodPrimeCoprimeLe4
public import Proofs.Polynomial.PolyExpLogLe2
public import Proofs.Finset.ExpLogFinsetLe11
public import Proofs.Prime.PrimeFinsetFinsuppLe
public import Proofs.NumberField.NumberFieldMod36
public import Proofs.Polynomial.PolyPrimeFinset2
public import Proofs.Polynomial.PolyCoprimeFinsetIff
public import Proofs.Polynomial.PolyPrimeCoprimeEq
public import Proofs.Polynomial.PolyZmodFinsetNeZero
public import Proofs.Polynomial.PolyPrimeCoprimeIff
public import Proofs.Polynomial.PolyLogFinset3
public import Proofs.Polynomial.PolyFinsetEq
public import Proofs.Polynomial.Poly4
public import Proofs.Polynomial.PolyAlgHomComplex2
public import Proofs.Polynomial.PolySqrtFinsetLe
public import Proofs.Finset.FinsetSubset
public import Proofs.General.AuxLemmas1104
public import Proofs.Polynomial.PolyMatrixPrimeLe2
public import Proofs.NumberField.NumberFieldMvpolyPoly87
public import Proofs.NumberField.NumberFieldSubmoduleIdealIff
public import Proofs.Finset.FinsetCardLe11

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial NumberField

theorem aux_lem_6180 : polyDef_165 :=
  aux_lem_15265 (aux_lem_29293 aux_lem_8119 aux_lem_7723) (aux_lem_31770 aux_lem_905)
    (aux_lem_22291 aux_lem_12102) aux_lem_12102 (aux_lem_7090 aux_lem_15682 aux_lem_3430 aux_lem_31261 aux_lem_30525)
    aux_lem_28298 (aux_lem_8674 aux_lem_19854) aux_lem_19854

theorem aux_lem_745 : polyFinsetDef_7 :=
  aux_lem_25303 aux_lem_33267 aux_lem_7227 aux_lem_29756 aux_lem_14483 aux_lem_24442

theorem aux_lem_4571 : polyPrimeEvalDef_21 :=
  aux_lem_14494 (aux_lem_16071 aux_lem_27055 (aux_lem_7090 aux_lem_15682 aux_lem_3430 aux_lem_31261
    aux_lem_30525)) aux_lem_22238 (aux_lem_24105 (aux_lem_7090 aux_lem_15682 aux_lem_3430 aux_lem_31261
    aux_lem_30525)) aux_lem_32226 aux_lem_12164

theorem aux_lem_4053 {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n) (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (n + 1) δ A) :
    polyLogCoeffDef n δ A :=
  aux_lem_1548 aux_lem_1252 aux_lem_22055 aux_lem_11998 aux_lem_22937 aux_lem_12463 aux_lem_5998 aux_lem_21853 hn hF

theorem poly_le_lem_168 {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    {k : ℕ} (hk : 2 ≤ k) {A : ℝ} (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(polyFinsetCardDef_6 f k X : ℝ) - polySumDef_29 f k * X| ≤ C * (X : ℝ) ^ (1 - auxDef_898 f.natDegree A / 2) :=
  poly_le_lem_76 aux_lem_1252 aux_lem_22055 aux_lem_11998 aux_lem_22937 aux_lem_12463 aux_lem_5998 aux_lem_21853
    aux_lem_29842 aux_lem_745 aux_lem_25107 aux_lem_6180 hsep hr hk hF

theorem prime_eval_of_poly_lem {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    (hl : polyPrimeEvalDef_14 f) {A : ℝ} (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  prime_eval_of_poly_lem_3 aux_lem_1252 aux_lem_22055 aux_lem_11998 aux_lem_22937 aux_lem_12463 aux_lem_5998
    aux_lem_21853 aux_lem_29842 aux_lem_745 aux_lem_25107 aux_lem_4571 hsep hr hl hF

theorem tendsto_nhds_lt_of_poly_lem_2 (h_step_46808 : primeCoprimeTendstoDef) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (polyPrimeEvalDef_14 f → 0 < c) ∧ Filter.Tendsto (polyCardDef f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (polyPrimeFinsetDef_14 f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) :=
  tendsto_nhds_lt_of_poly_lem aux_lem_1252 aux_lem_22055 aux_lem_11998 aux_lem_22937 aux_lem_12463 aux_lem_5998
    aux_lem_21853 aux_lem_29842 aux_lem_745 aux_lem_25107
    (aux_lem_2931 aux_lem_19721 aux_lem_3542 (aux_lem_16071 aux_lem_27055
      (aux_lem_7090 aux_lem_15682 aux_lem_3430 aux_lem_31261 aux_lem_30525)))
    (aux_lem_24105 (aux_lem_7090 aux_lem_15682 aux_lem_3430 aux_lem_31261 aux_lem_30525)) h_step_46808 hsep hr hF

theorem aux_lem_6464 {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 d (n + 1) δ A) : numberFieldPolyFinrankDef_53 d n δ A :=
  aux_lem_12750 aux_lem_22972 aux_lem_8835 aux_lem_19628 aux_lem_21094 aux_lem_26970 aux_lem_9154
    hn hδ hA hF

theorem exp_le_of_poly_log_lem {n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (n + 1) δ A) {g : ℤ[X]} (hg : g.natDegree = n)
    (hsep : (g.map (Int.castRingHom ℚ)).Separable) {B : ℝ} (hB : ∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B)
    {a b : ℤ} (hab : IsCoprime a b) (aux_sym_8036 : b * AuxNs3019.aux_decl_911 g a b ≠ 0) :
    Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
      (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 g a b).natAbs : ℝ) :=
  aux_lem_27970 n δ A hn hδ hA (aux_lem_4053 (by omega) hF) g hg hsep B hB a b hab aux_sym_8036

theorem aux_lem_10126 (h : auxDef_5948) : auxDef_6557 :=
  aux_lem_25086 aux_lem_1252 aux_lem_22055 aux_lem_11998 aux_lem_22937 aux_lem_12463 aux_lem_5998
    aux_lem_21853 h

theorem aux_lem_30182 (h : auxDef_5948) : AuxNs3019.AuxNs2755.polyCoeffDef_28 := aux_lem_18691 (aux_lem_10126 h)

theorem aux_lem_27714 (h : auxDef_5948) : AuxNs3019.auxDef_917 :=
  aux_lem_4943 aux_lem_27970 (aux_lem_10126 h)

theorem aux_lem_26745 (h : auxDef_5948) : AuxNs3019.AuxNs2755.polyPrimeEvalDef_7 :=
  poly_prime_exists_lem aux_lem_1252 aux_lem_22055 aux_lem_11998 aux_lem_22937 aux_lem_12463 aux_lem_5998
    aux_lem_21853 aux_lem_29842 aux_lem_745 aux_lem_25107 aux_lem_4571 aux_lem_19432 aux_lem_31641 h

theorem aux_lem_26289 (h : auxDef_5948) : AuxNs3019.AuxNs2755.polyDef_145 := by
  intro f hsep
  obtain ⟨η, hη, C, hC⟩ := poly_finset_le_lem_4 aux_lem_1252 aux_lem_22055 aux_lem_11998 aux_lem_22937
    aux_lem_12463 aux_lem_5998 aux_lem_21853 aux_lem_29842 aux_lem_745 aux_lem_25107 aux_lem_6180
    (aux_lem_14861 aux_lem_15682 (aux_lem_7090 aux_lem_15682 aux_lem_3430 aux_lem_31261 aux_lem_30525) aux_lem_28298)
    aux_lem_3920 (aux_lem_6709 aux_lem_8119) h f hsep
  refine ⟨η, hη, C, fun X hX => ?_⟩
  convert hC X hX using 4
  unfold AuxNs3019.AuxNs2755.polyFinsetCardDef_16
  congr 1

end aux_sym_5167.AuxNs6011
