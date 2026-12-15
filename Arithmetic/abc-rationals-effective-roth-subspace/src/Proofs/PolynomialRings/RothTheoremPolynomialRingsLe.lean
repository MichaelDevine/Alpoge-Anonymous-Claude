import Proofs.PolynomialRings.RothPolynomialRings1134Part2
import Proofs.CoreArithmetic.RothTheoremComputableLePred8
import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122Part2
import Proofs.PolynomialRings.PolynomialRingsNs2266LogSuppLe

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth

theorem polynomial_rings_le_lem_604 (n d t : ℕ) : n ≤ coreArithmeticDef_118 n d t ∧ 3 ≤ coreArithmeticDef_118 n d t ∧ 4 * (d + 2) ≤ coreArithmeticDef_118 n d
    t := by
  unfold coreArithmeticDef_118 coreArithmeticDef_2606
  generalize coreArithmeticDef_2692 (2 * (n - 1)) (polynomialRingsDef_1134 n d t) = a
  generalize polynomialRingsDef_482 n d t = b
  generalize polynomialRingsDef_1134 n d t = c
  omega

theorem polynomial_rings_prop_of_mvpoly_poly_lem_776 {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (h : IsSumEventuallyPred2 d (κ + β) 0 C F) :
    IsSumEventuallyPred2 d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem polynomial_rings_prop_of_mvpoly_poly_lem_196 {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C)
    (hβ : β' ≤ β)
    (h : IsSumEventuallyPred2 d κ β' C F) : IsSumEventuallyPred2 d κ β C F := by
  intro x y hxy hm hH
  have hL := PolynomialRingsNs2266.log_supp_le_of_mvpoly_poly_lem F
  have h0 : 0 ≤ Real.log (mvpolyPolyAbsDef_56 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem polynomial_rings_eq_lem_1226 {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PolynomialRingsNs32 (Fin 3) Unit (Fin 2) n 2 (coreArithmeticDef_118 n d t) (J₀ n (coreArithmeticDef_118 n d t)) (Q n (coreArithmeticDef_118 n d t)))
    (hP : IsCoreArithmeticExistsPred436 coreArithmeticDef_118 adm) (hL : IsMvpolyPolyNeZeroPred10) (hS : IsMvpolyPolyNeZeroPred14) :
    IsMvpolyPolyLePred12 adm fun n d t => polynomialRingsDef_1066
        (polynomialRingsDef_388 (J₀ n (coreArithmeticDef_118 n d t)) (Q n (coreArithmeticDef_118 n d t)) (coreArithmeticDef_118 n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact polynomial_rings_prop_of_mvpoly_poly_lem_776 (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem polynomial_rings_prop_lem_124 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (n d t : ℕ) (hn : 2 ≤ n) :
    PolynomialRingsNs32 (Fin 3) Unit (Fin 2) n 2 (coreArithmeticDef_118 n d t) (B (coreArithmeticDef_118 n d t)) (B (coreArithmeticDef_118 n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (coreArithmeticDef_118 n d t)
    (by rw [Fintype.card_fin]; exact (polynomial_rings_le_lem_604 n d t).2.1)
    (by rw [Fintype.card_unit]; have := (polynomial_rings_le_lem_604 n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (polynomial_rings_le_lem_604 n d t).2.1; omega)
    (by omega) (polynomial_rings_le_lem_604 n d t).1 (by have := (polynomial_rings_le_lem_604 n d t).2.1; omega)

theorem polynomial_rings_eq_lem_6426 {C : ℕ → ℕ → ℕ → ℕ} (h : IsMvpolyPolyLePred16 C) : IsMvpolyPolyExistsPred46 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ h_step_hyp_28388 F hF =>
    polynomial_rings_prop_of_mvpoly_poly_lem_196 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem polynomial_rings_eq_lem_1166 {C : ℕ → ℕ → ℕ} (h : IsPolynomialRingsLePred4 C) : IsPolynomialRingsExistsPred236 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
      (h d t hd f hf hirr α hα x y hy hY)

theorem polynomial_rings_prop_lem_1148 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (hP : IsCoreArithmeticExistsPred436 coreArithmeticDef_118 IsPolynomialRingsLePred96) (hL
    : IsMvpolyPolyNeZeroPred10)
    (hS : IsMvpolyPolyNeZeroPred14) :
    IsMvpolyPolyLePred16 (coreArithmeticDef_2180 B) :=
  polynomial_rings_eq_lem_1226 (J₀ := fun _ k => B k) (Q := fun _ k => B k)
      (fun n d t hn _ => polynomial_rings_prop_lem_124 hB n d t hn)
    hP hL hS

theorem polynomial_rings_prop_lem_866 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (h_step_hyp_33864 : IsCoreArithmeticExistsPred436 coreArithmeticDef_118 IsPolynomialRingsLePred90)
    (hL : IsMvpolyPolyNeZeroPred10)
    (hS : IsMvpolyPolyNeZeroPred14) (hR : IsPolynomialRingsEqPred1420) : IsPolynomialRingsLePred4 (mvpolyPolyPrimeDef_14 (coreArithmeticDef_2180 B)) :=
  hR _ (polynomial_rings_eq_lem_1226 (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => polynomial_rings_prop_lem_124 hB n d t hn) h_step_hyp_33864 hL hS)

theorem polynomial_rings_prop_of_computable_lem_8 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (artinGaloisDef_92 : Computable B)
    (hc : IsComputableLePred8)
    (h_step_hyp_33864 : IsCoreArithmeticExistsPred436 coreArithmeticDef_118 IsPolynomialRingsLePred90) (hL : IsMvpolyPolyNeZeroPred10) (hS : IsMvpolyPolyNeZeroPred14)
        (hR : IsPolynomialRingsEqPred1420) : IsComputableExistsPred14 :=
  ⟨_, (hc B artinGaloisDef_92).2, polynomial_rings_prop_lem_866 hB h_step_hyp_33864 hL hS hR⟩

theorem polynomial_rings_prop_of_computable_lem_4 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (artinGaloisDef_92 : Computable B)
    (hc : IsComputableLePred8) (hP : IsCoreArithmeticExistsPred436 coreArithmeticDef_118 IsPolynomialRingsLePred96)
    (hL : IsMvpolyPolyNeZeroPred10) (hS : IsMvpolyPolyNeZeroPred14) : IsComputableExistsPred20 :=
  ⟨_, (hc B artinGaloisDef_92).1, polynomial_rings_prop_lem_1148 hB hP hL hS⟩

end ExplicitBounds.RothTheorem
