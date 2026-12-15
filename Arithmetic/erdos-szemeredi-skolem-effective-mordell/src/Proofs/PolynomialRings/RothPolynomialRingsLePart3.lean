module
public import Proofs.PolynomialRings.RothPolynomialRings418
public import Proofs.PolynomialRings.RothLogSuppLePart2
public import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth

theorem polynomial_rings_le_lem_616 (n d t : ℕ) :
    n ≤ polynomialRingsDef_190 n d t ∧ 3 ≤ polynomialRingsDef_190 n d t ∧ 2 * polynomialRingsDef_418 n d t ^ 2 + 7 ≤ polynomialRingsDef_190 n d t := by
  have h : n ≤ polynomialRingsDef_770 n d t := by
    unfold polynomialRingsDef_770 polynomialRingsDef_310
    generalize polynomialRingsDef_1092 (2 * (n - 1)) (polynomialRingsDef_1134 n d t) = a
    generalize polynomialRingsDef_482 n d t = b
    generalize polynomialRingsDef_1134 n d t = c
    omega
  unfold polynomialRingsDef_190
  generalize polynomialRingsDef_418 n d t ^ 2 = a
  generalize polynomialRingsDef_770 n d t = b at h ⊢
  generalize (d + 2 * polynomialRingsDef_994 d t + 2) ^ 8 = c
  refine ⟨?_, by omega, by omega⟩
  nlinarith

theorem card_le_lem_636 (n d t : ℕ) :
    Fintype.card (PolynomialRingsStruct234 (polynomialRingsDef_418 n d t ^ 2 + 1)) ≤ polynomialRingsDef_190 n d t ∧
      Fintype.card (PolynomialRingsStruct322 (polynomialRingsDef_418 n d t ^ 2 + 1)) ≤ polynomialRingsDef_190 n d t ∧
      Fintype.card (PolynomialRingsStruct320 (polynomialRingsDef_418 n d t ^ 2 + 1)) ≤ polynomialRingsDef_190 n d t := by
  have hk := (polynomial_rings_le_lem_616 n d t).2.2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  generalize polynomialRingsDef_418 n d t ^ 2 = a at hk ⊢
  omega

theorem polynomial_rings_prop_of_mvpoly_poly_lem_762 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : IsLogCoprimeMvpolyNeZeroPred n d κ β' C F) : IsLogCoprimeMvpolyNeZeroPred n d κ β C F := by
  intro x y hxy hm hH
  have hL := log_supp_le_of_mvpoly_poly_lem F
  have h0 : 0 ≤ Real.log (mvpolyPolyAbsDef_56 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_624 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : IsLogPrimeCoprimeNeZeroPred n d κ β' C F) : IsLogPrimeCoprimeNeZeroPred n d κ β C F := by
  intro S hS x y hxy hm hH
  have hL := log_supp_le_of_mvpoly_poly_lem F
  have h0 : 0 ≤ Real.log (mvpolyPolyAbsDef_56 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h S hS x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_66 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : IsLogPrimeCoprimeNeZeroPred2 n d κ β' C F) : IsLogPrimeCoprimeNeZeroPred2 n d κ β C F := by
  intro S hS x y hxy hm h_step_hyp_57186
  rcases h S hS x y hxy hm h_step_hyp_57186 with h1 | h1
  · exact Or.inl h1
  · by_cases hH : C * (1 + Real.log (PolynomialRingsNs2010 F)) ≤ Real.log (mvpolyPolyAbsDef_56 x y)
    · have hL := log_supp_le_of_mvpoly_poly_lem F
      have h0 : 0 ≤ Real.log (mvpolyPolyAbsDef_56 x y) := le_trans (mul_nonneg hC (by linarith)) hH
      exact Or.inr (by nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0])
    · exact Or.inl (not_le.mp hH)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1128 {n d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 1 ≤ C)
    (hneg : (d : ℝ) - κ - 2 * β < 0) : IsLogCoprimeMvpolyNeZeroPred n d κ β C F := by
  intro x y _ _ hH
  have hL := log_supp_le_of_mvpoly_poly_lem F
  have h0 : 0 < Real.log (mvpolyPolyAbsDef_56 x y) := by nlinarith
  have hN : 0 ≤ IsPrimeSpectrumIdealNormIdealLtPred4 (n - 1) (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) := Finset.sum_nonneg fun l hl =>
    mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le))
  nlinarith [mul_neg_of_neg_of_pos hneg h0]

theorem polynomial_rings_eq_lem_2712 {C : ℕ → ℕ → ℕ → ℕ} (h : IsMvpolyPolyLePred22 C) : IsMvpolyPolyExistsPred38 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => polynomial_rings_prop_of_mvpoly_poly_lem_762 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem polynomial_rings_eq_lem_6372 {C : ℕ → ℕ → ℕ → ℕ} (h : IsMvpolyPolyLePred14 C) : IsMvpolyPolyExistsPred316 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => polynomial_rings_prop_of_mvpoly_poly_lem_624 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem polynomial_rings_eq_lem_2024 {C : ℕ → ℕ → ℕ → ℕ} (h : IsMvpolyPolyLePred8 C) : IsMvpolyPolyExistsPred326 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => polynomial_rings_prop_of_mvpoly_poly_lem_66 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem polynomial_rings_eq_lem_4992 {C : ℕ → ℕ → ℕ} (h : RidoutWith C) : IsPolynomialRingsExistsPred374 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα S hS x y hx hy hxy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (h d t hd f hf hirr α hα S hS x y hx hy hxy hY)

theorem polynomial_rings_eq_lem_2752 {C : ℕ → ℕ} (h : IsPolynomialRingsLePred164 C) : IsPolynomialRingsExistsPred30 := by
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C t, fun a b c ha hb hab hc hC => ?_⟩
  have hr : (1 : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  exact lt_of_lt_of_le (h t a b c ha hb hab hc hC) (Real.rpow_le_rpow_of_exponent_le hr (by linarith))

theorem polynomial_rings_eq_lem_6398 {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PolynomialRingsNs32 (PolynomialRingsStruct234 (polynomialRingsDef_418 n d t ^ 2 + 1)) (PolynomialRingsStruct322 (polynomialRingsDef_418 n d t ^ 2 + 1)) (PolynomialRingsStruct320 (polynomialRingsDef_418 n d t ^ 2 + 1))
        n 2 (polynomialRingsDef_190 n d t) (J₀ n d t) (Q n d t))
    (hP : IsPolynomialRingsExistsPred434 adm) (hL : IsMvpolyPolyNeZeroPred24) (hS : IsMvpolyPolyNeZeroPred34) :
    IsMvpolyPolyLePred92 adm fun n d t => polynomialRingsDef_1066 (polynomialRingsDef_388 (J₀ n d t) (Q n d t) (polynomialRingsDef_190 n d t)) d := by
  intro n d t hn hd κ hκ F hF
  by_cases hβ : 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ
  swap
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_1128 (by unfold polynomialRingsDef_1066; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
      (by linarith)
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact hS n d _ κ _ hd
    (fun F' hF' ha => hL n d _ _ K h e t₀ _ _ κ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF

theorem polynomial_rings_prop_lem_1098 {constantSizeC : ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC) (n d t : ℕ) (hn : 0 < n) :
    ∃ J₀ Q : ℕ, PolynomialRingsNs32 (PolynomialRingsStruct234 (polynomialRingsDef_418 n d t ^ 2 + 1)) (PolynomialRingsStruct322 (polynomialRingsDef_418 n d t ^ 2 + 1))
      (PolynomialRingsStruct320 (polynomialRingsDef_418 n d t ^ 2 + 1)) n 2 (polynomialRingsDef_190 n d t) J₀ Q := by
  have hk := polynomial_rings_le_lem_616 n d t
  have hc := card_le_lem_636 n d t
  obtain ⟨𝒯, hT, h⟩ := hC (PolynomialRingsStruct234 _) (PolynomialRingsStruct322 _) (PolynomialRingsStruct320 _) n 2 (polynomialRingsDef_190 n d t) hc.1 hc.2.1 hc.2.2 hn
    hk.1 (by omega)
  obtain ⟨J₀, Q, hH⟩ := abs_exists_lem_18 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem polynomial_rings_prop_lem_1326 {adm h_step_hyp_332 : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, h_step_hyp_332 n d κ → adm n d κ)
    (h : IsMvpolyPolyLePred92 adm C) : IsMvpolyPolyLePred92 h_step_hyp_332 C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem polynomial_rings_prop_lem_886 {adm h_step_hyp_332 : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, h_step_hyp_332 n d κ → adm n d κ)
    (h : IsMvpolyPolyLePred4 adm C) : IsMvpolyPolyLePred4 h_step_hyp_332 C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem polynomial_rings_prop_lem_680 {constantSizeC : ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC) (hP : IsMvpolyPolyEqPred60) (hL : IsMvpolyPolyNeZeroPred24)
    (hS : IsMvpolyPolyNeZeroPred34) (hCS : IsPolynomialRingsEqPred1642) (h_step_hyp_10942 : IsPolynomialRingsEqPred1340) (hR : IsPolynomialRingsEqPred1242) (hA : IsPolynomialRingsEqPred810) (hK : IsPolynomialRingsEqPred1324) :
    IsMvpolyPolyExistsPred38 ∧ IsMvpolyPolyExistsPred316 ∧ IsMvpolyPolyExistsPred326 ∧ IsPolynomialRingsExistsPred374 ∧ IsPolynomialRingsExistsPred30 := by
  choose! J₀ Q h_le_hyp_6572 using polynomial_rings_prop_lem_1098 hM hC
  have h := polynomial_rings_eq_lem_6398 (J₀ := J₀) (Q := Q) (fun n d t hn _ => h_le_hyp_6572 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨polynomial_rings_eq_lem_2712 h, polynomial_rings_eq_lem_6372 hs, polynomial_rings_eq_lem_2024 (h_step_hyp_10942 _ _ hs), polynomial_rings_eq_lem_4992 (hR _ (polynomial_rings_prop_lem_886 hK hs)),
    polynomial_rings_eq_lem_2752 (hA _ (polynomial_rings_prop_lem_1326 hK h))⟩

theorem polynomial_rings_exists_lem_670 {constantSizeC : ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC) (hP : IsPolynomialRingsExistsPred434 IsSqrtLePred14)
    (hL : IsMvpolyPolyNeZeroPred24) (hS : IsMvpolyPolyNeZeroPred34) (hCS : IsPolynomialRingsEqPred1642) (h_step_hyp_10942 : IsPolynomialRingsEqPred1340) (hR : IsPolynomialRingsEqPred1242) (hA : IsPolynomialRingsEqPred810) :
    (∃ C : ℕ → ℕ → ℕ → ℕ, IsMvpolyPolyLePred92 IsSqrtLePred14 C ∧ IsMvpolyPolyLePred4 IsSqrtLePred14 C ∧ IsMvpolyPolyLePred20 IsSqrtLePred14 C) ∧
      IsPolynomialRingsExistsPred374 ∧ IsPolynomialRingsExistsPred30 := by
  choose! J₀ Q h_le_hyp_6572 using polynomial_rings_prop_lem_1098 hM hC
  have h := polynomial_rings_eq_lem_6398 (J₀ := J₀) (Q := Q) (fun n d t hn _ => h_le_hyp_6572 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨⟨_, h, hs, h_step_hyp_10942 _ _ hs⟩, polynomial_rings_eq_lem_4992 (hR _ hs), polynomial_rings_eq_lem_2752 (hA _ h)⟩

theorem polynomial_rings_prop_lem_294 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (hP : IsMvpolyPolyEqPred60) (hL : IsMvpolyPolyNeZeroPred24)
    (hS : IsMvpolyPolyNeZeroPred34) (hCS : IsPolynomialRingsEqPred1642) (h_step_hyp_10942 : IsPolynomialRingsEqPred1340) (hR : IsPolynomialRingsEqPred1242) (hA : IsPolynomialRingsEqPred810) (hK : IsPolynomialRingsEqPred1324) :
    IsMvpolyPolyLePred22 (polynomialRingsDef_814 B) ∧ IsMvpolyPolyLePred14 (polynomialRingsDef_814 B) ∧ IsMvpolyPolyLePred8 (polynomialRingsDef_814 B) ∧ RidoutWith (polynomialRingsDef_788 (polynomialRingsDef_814 B)) ∧
      IsPolynomialRingsLePred164 (mvpolyPolyDef_1224 (polynomialRingsDef_814 B)) := by
  have h : IsMvpolyPolyLePred22 (polynomialRingsDef_814 B) := polynomial_rings_eq_lem_6398 (J₀ := fun n d t => B (polynomialRingsDef_190 n d t))
    (Q := fun n d t => B (polynomialRingsDef_190 n d t))
    (fun n d t hn _ => hB _ _ _ n 2 (polynomialRingsDef_190 n d t) (card_le_lem_636 n d t).1 (card_le_lem_636 n d t).2.1
      (card_le_lem_636 n d t).2.2 (by omega) (polynomial_rings_le_lem_616 n d t).1 (by have := (polynomial_rings_le_lem_616 n d t).2.1; omega))
    hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, h_step_hyp_10942 _ _ hs, hR _ (polynomial_rings_prop_lem_886 hK hs), hA _ (polynomial_rings_prop_lem_1326 hK h)⟩

theorem polynomial_rings_prop_lem_1016 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (n d t : ℕ) (hn : 2 ≤ n) :
    PolynomialRingsNs32 (PolynomialRingsStruct234 (polynomialRingsDef_418 n d t ^ 2 + 1)) (PolynomialRingsStruct322 (polynomialRingsDef_418 n d t ^ 2 + 1)) (PolynomialRingsStruct320 (polynomialRingsDef_418 n d t ^ 2 + 1))
      n 2 (polynomialRingsDef_190 n d t) (B (polynomialRingsDef_190 n d t)) (B (polynomialRingsDef_190 n d t)) :=
  hB _ _ _ n 2 (polynomialRingsDef_190 n d t) (card_le_lem_636 n d t).1 (card_le_lem_636 n d t).2.1 (card_le_lem_636 n d t).2.2
    (by omega) (polynomial_rings_le_lem_616 n d t).1 (by have := (polynomial_rings_le_lem_616 n d t).2.1; omega)

theorem polynomial_rings_prop_lem_770 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (hP : IsPolynomialRingsExistsPred434 IsSqrtLePred14) (hL : IsMvpolyPolyNeZeroPred24)
    (hS : IsMvpolyPolyNeZeroPred34) (hCS : IsPolynomialRingsEqPred1642) (h_step_hyp_10942 : IsPolynomialRingsEqPred1340) (hR : IsPolynomialRingsEqPred1242) (hA : IsPolynomialRingsEqPred810) :
    IsMvpolyPolyLePred92 IsSqrtLePred14 (polynomialRingsDef_814 B) ∧ IsMvpolyPolyLePred4 IsSqrtLePred14 (polynomialRingsDef_814 B) ∧ IsMvpolyPolyLePred20 IsSqrtLePred14 (polynomialRingsDef_814 B) ∧
      RidoutWith (polynomialRingsDef_788 (polynomialRingsDef_814 B)) ∧ IsPolynomialRingsLePred164 (mvpolyPolyDef_1224 (polynomialRingsDef_814 B)) := by
  have h : IsMvpolyPolyLePred92 IsSqrtLePred14 (polynomialRingsDef_814 B) := polynomial_rings_eq_lem_6398 (J₀ := fun n d t => B (polynomialRingsDef_190 n d t))
    (Q := fun n d t => B (polynomialRingsDef_190 n d t)) (fun n d t hn _ => polynomial_rings_prop_lem_1016 hB n d t hn) hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, h_step_hyp_10942 _ _ hs, hR _ hs, hA _ h⟩

def IsComputableEqPred138 : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => polynomialRingsDef_814 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => polynomialRingsDef_788 (polynomialRingsDef_814 B) a.1 a.2)

theorem polynomial_rings_prop_of_computable_lem_12 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (artinGaloisDef_92 : Computable B) (hc : IsComputableEqPred138)
    (hP : IsMvpolyPolyEqPred60) (hL : IsMvpolyPolyNeZeroPred24) (hS : IsMvpolyPolyNeZeroPred34) (hCS : IsPolynomialRingsEqPred1642) (h_step_hyp_10942 : IsPolynomialRingsEqPred1340)
    (hR : IsPolynomialRingsEqPred1242) (hA : IsPolynomialRingsEqPred810) (hK : IsPolynomialRingsEqPred1324) : IsMvpolyPolyComputableExistsPred6 ∧ IsComputableExistsPred108 ∧ IsComputableExistsPred162 := by
  obtain ⟨h1, -, h3, h4, -⟩ := polynomial_rings_prop_lem_294 hB hP hL hS hCS h_step_hyp_10942 hR hA hK
  exact ⟨⟨_, (hc B artinGaloisDef_92).1, h1⟩, ⟨_, (hc B artinGaloisDef_92).1, h3⟩, ⟨_, (hc B artinGaloisDef_92).2, h4⟩⟩

theorem polynomial_rings_eq_lem_274 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (hP : IsPolynomialRingsExistsPred434 IsSqrtLePred14) (hL : IsMvpolyPolyNeZeroPred24)
    (hS : IsMvpolyPolyNeZeroPred34) (hCS : IsPolynomialRingsEqPred1642) (h_step_hyp_10942 : IsPolynomialRingsEqPred1340) (hR : IsPolynomialRingsEqPred1242) (hA : IsPolynomialRingsEqPred810) (h_step_hyp_44922 : IsPolynomialRingsEqPred888) :
    IsMvpolyPolyLePred90 polynomialRingsDef_792 (fun d t => polynomialRingsDef_814 B (polynomialRingsDef_792 d t) d (polynomialRingsDef_224 t)) ∧
      IsMvpolyPolyIffPred6 polynomialRingsDef_792 (fun d t => polynomialRingsDef_814 B (polynomialRingsDef_792 d t) d (polynomialRingsDef_224 t)) := by
  obtain ⟨h1, h2, -⟩ := polynomial_rings_prop_lem_770 hB hP hL hS hCS h_step_hyp_10942 hR hA
  exact h_step_hyp_44922 _ h1 h2

theorem polynomial_rings_prop_of_computable_lem {B : ℕ → ℕ} (hB : IsCardLePred14 B) (artinGaloisDef_92 : Computable B) (hc : IsComputableEqPred138)
    (hP : IsPolynomialRingsExistsPred434 IsSqrtLePred14) (hL : IsMvpolyPolyNeZeroPred24) (hS : IsMvpolyPolyNeZeroPred34) (hCS : IsPolynomialRingsEqPred1642) (h_step_hyp_10942 : IsPolynomialRingsEqPred1340)
    (hR : IsPolynomialRingsEqPred1242) (hA : IsPolynomialRingsEqPred810) : IsComputableExistsPred76 ∧ IsComputableExistsPred162 := by
  obtain ⟨h1, -, -, h4, -⟩ := polynomial_rings_prop_lem_770 hB hP hL hS hCS h_step_hyp_10942 hR hA
  exact ⟨⟨_, (hc B artinGaloisDef_92).1, h1⟩, ⟨_, (hc B artinGaloisDef_92).2, h4⟩⟩

end Arithmetic2.Roth
