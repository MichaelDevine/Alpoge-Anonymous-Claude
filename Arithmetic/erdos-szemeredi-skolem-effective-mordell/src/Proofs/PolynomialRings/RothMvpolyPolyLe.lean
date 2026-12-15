module
public import Proofs.PolynomialRings.RothPolynomialRings1134
public import Proofs.PolynomialRings.RothLogSuppLePart2
public import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth

theorem mvpoly_poly_le_lem_336 (n d t : ℕ) : n ≤ polynomialRingsDef_770 n d t ∧ 3 ≤ polynomialRingsDef_770 n d t ∧ 4 * (d + 2) ≤ polynomialRingsDef_770 n d t := by
  unfold polynomialRingsDef_770 polynomialRingsDef_310
  generalize polynomialRingsDef_1092 (2 * (n - 1)) (polynomialRingsDef_1134 n d t) = a
  generalize polynomialRingsDef_482 n d t = b
  generalize polynomialRingsDef_1134 n d t = c
  omega

theorem polynomial_rings_prop_of_mvpoly_poly_lem_776 {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (h : IsSumEventuallyPred2 d (κ + β) 0 C F) :
    IsSumEventuallyPred2 d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem polynomial_rings_prop_of_mvpoly_poly_lem_196 {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : IsSumEventuallyPred2 d κ β' C F) : IsSumEventuallyPred2 d κ β C F := by
  intro x y hxy hm hH
  have hL := log_supp_le_of_mvpoly_poly_lem F
  have h0 : 0 ≤ Real.log (mvpolyPolyAbsDef_56 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem polynomial_rings_eq_lem_1226 {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PolynomialRingsNs32 (Fin 3) Unit (Fin 2) n 2 (polynomialRingsDef_770 n d t) (J₀ n (polynomialRingsDef_770 n d t)) (Q n (polynomialRingsDef_770 n d t)))
    (hP : IsPolynomialRingsExistsPred358 adm) (hL : IsMvpolyPolyNeZeroPred10) (hS : IsMvpolyPolyNeZeroPred14) :
    IsMvpolyPolyLePred12 adm fun n d t => polynomialRingsDef_1066 (polynomialRingsDef_388 (J₀ n (polynomialRingsDef_770 n d t)) (Q n (polynomialRingsDef_770 n d t)) (polynomialRingsDef_770 n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact polynomial_rings_prop_of_mvpoly_poly_lem_776 (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem polynomial_rings_prop_lem_1156 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (n d t : ℕ) (hn : 2 ≤ n) :
    PolynomialRingsNs32 (Fin 3) Unit (Fin 2) n 2 (polynomialRingsDef_770 n d t) (B (polynomialRingsDef_770 n d t)) (B (polynomialRingsDef_770 n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (polynomialRingsDef_770 n d t)
    (by rw [Fintype.card_fin]; exact (mvpoly_poly_le_lem_336 n d t).2.1)
    (by rw [Fintype.card_unit]; have := (mvpoly_poly_le_lem_336 n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (mvpoly_poly_le_lem_336 n d t).2.1; omega)
    (by omega) (mvpoly_poly_le_lem_336 n d t).1 (by have := (mvpoly_poly_le_lem_336 n d t).2.1; omega)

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
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (h d t hd f hf hirr α hα x y hy hY)

theorem polynomial_rings_prop_lem_1684 {constantSizeC : ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC) (n k : ℕ) (hn : 0 < n) (hnk : n ≤ k)
    (hk : 3 ≤ k) : ∃ J₀ Q : ℕ, PolynomialRingsNs32 (Fin 3) Unit (Fin 2) n 2 k J₀ Q := by
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 3) Unit (Fin 2) n 2 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_fin]; omega) hn hnk (by omega)
  obtain ⟨J₀, Q, hH⟩ := abs_exists_lem_18 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem polynomial_rings_le_lem_1236 {constantSizeC : ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC) :
    ∃ J₀ Q : ℕ → ℕ → ℕ, ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PolynomialRingsNs32 (Fin 3) Unit (Fin 2) n 2 (polynomialRingsDef_770 n d t) (J₀ n (polynomialRingsDef_770 n d t)) (Q n (polynomialRingsDef_770 n d t)) := by
  choose! J₀ Q h_le_hyp_6572 using polynomial_rings_prop_lem_1684 hM hC
  exact ⟨J₀, Q, fun n d t hn _ => h_le_hyp_6572 n _ (by omega) (mvpoly_poly_le_lem_336 n d t).1 (mvpoly_poly_le_lem_336 n d t).2.1⟩

theorem polynomial_rings_prop_lem_1116 {constantSizeC : ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC) (h_step_hyp_33864 : IsPolynomialRingsExistsPred358 IsPolynomialRingsLePred90)
    (hL : IsMvpolyPolyNeZeroPred10) (hS : IsMvpolyPolyNeZeroPred14) (hR : IsPolynomialRingsEqPred1420) : IsPolynomialRingsExistsPred236 := by
  obtain ⟨J₀, Q, hk⟩ := polynomial_rings_le_lem_1236 hM hC
  exact polynomial_rings_eq_lem_1166 (hR _ (polynomial_rings_eq_lem_1226 hk h_step_hyp_33864 hL hS))

theorem polynomial_rings_prop_lem_96 {constantSizeC : ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC) (hP : IsPolynomialRingsEqPred976) (hL : IsMvpolyPolyNeZeroPred10)
    (hS : IsMvpolyPolyNeZeroPred14) : IsMvpolyPolyExistsPred46 := by
  obtain ⟨J₀, Q, hk⟩ := polynomial_rings_le_lem_1236 hM hC
  exact polynomial_rings_eq_lem_6426 (polynomial_rings_eq_lem_1226 hk hP hL hS)

theorem polynomial_rings_prop_lem_1778 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (hP : IsPolynomialRingsEqPred976) (hL : IsMvpolyPolyNeZeroPred10) (hS : IsMvpolyPolyNeZeroPred14) :
    IsMvpolyPolyLePred16 (polynomialRingsDef_696 B) :=
  polynomial_rings_eq_lem_1226 (J₀ := fun _ k => B k) (Q := fun _ k => B k) (fun n d t hn _ => polynomial_rings_prop_lem_1156 hB n d t hn)
    hP hL hS

theorem polynomial_rings_prop_lem_194 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (h_step_hyp_33864 : IsPolynomialRingsExistsPred358 IsPolynomialRingsLePred90) (hL : IsMvpolyPolyNeZeroPred10)
    (hS : IsMvpolyPolyNeZeroPred14) (hR : IsPolynomialRingsEqPred1420) : IsPolynomialRingsLePred4 (mvpolyPolyPrimeDef_14 (polynomialRingsDef_696 B)) :=
  hR _ (polynomial_rings_eq_lem_1226 (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => polynomial_rings_prop_lem_1156 hB n d t hn) h_step_hyp_33864 hL hS)

def IsComputableEqPred100 : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => polynomialRingsDef_696 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => mvpolyPolyPrimeDef_14 (polynomialRingsDef_696 B) a.1 a.2)

theorem polynomial_rings_prop_of_computable_lem_2 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (artinGaloisDef_92 : Computable B) (hc : IsComputableEqPred100)
    (h_step_hyp_33864 : IsPolynomialRingsExistsPred358 IsPolynomialRingsLePred90) (hL : IsMvpolyPolyNeZeroPred10) (hS : IsMvpolyPolyNeZeroPred14) (hR : IsPolynomialRingsEqPred1420) : IsComputableExistsPred14 :=
  ⟨_, (hc B artinGaloisDef_92).2, polynomial_rings_prop_lem_194 hB h_step_hyp_33864 hL hS hR⟩

theorem polynomial_rings_prop_of_computable_lem_6 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (artinGaloisDef_92 : Computable B) (hc : IsComputableEqPred100) (hP : IsPolynomialRingsEqPred976)
    (hL : IsMvpolyPolyNeZeroPred10) (hS : IsMvpolyPolyNeZeroPred14) : IsComputableExistsPred20 :=
  ⟨_, (hc B artinGaloisDef_92).1, polynomial_rings_prop_lem_1778 hB hP hL hS⟩

end Arithmetic2.Roth
