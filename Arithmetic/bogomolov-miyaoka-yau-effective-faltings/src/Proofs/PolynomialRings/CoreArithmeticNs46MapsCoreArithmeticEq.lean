import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs230MvpolyPolyEq
import Proofs.CoreArithmetic.CoreArithmeticNs3098CoreArithmeticLe
import Proofs.PolynomialRings.PolynomialRingsNs2196CoeffEqZero
import Proofs.MatrixLinear.BaseChangeMatrixLinear54
import Proofs.PolynomialRings.PolynomialRingsBoundedNsBoundedSuppCoeffMem
import Proofs.PolynomialRings.PolynomialRingsNormsNsNormsPolynomialRingsLe

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
open PolynomialRingsNs50
open HahnSeries (single)
open PolynomialRingsBoundedNs PolynomialRingsNormsNs

variable {g : ℕ}


section Maps

variable {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']

private theorem core_arithmetic_eq_lem_25308 (C : CoreArithmeticNs2430 A g) (ρ : A →+* A') (ρ' : A' →+* A'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem polynomial_rings_eq_lem_6636 (C : CoreArithmeticNs2430 A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).polynomial_rings_eq_lem_74 (ρ ∘ b) = (C.polynomial_rings_eq_lem_74 b).map ρ := by
  ext n
  simp [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, CoreArithmeticNs2430.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem polynomial_rings_eq_lem_2776 {N : ℕ} (C : CoreArithmeticNs2430 A g) (ρ : A →+* A') (co : Fin N → ℕ × ℤ) (p : Fin N) :
    (C.map ρ).combinatorics_graph_eq_of_finrank_lem co p = ρ (C.combinatorics_graph_eq_of_finrank_lem co p) := rfl

private theorem combinatorics_graph_mem_lem_160 (core_arithmetic_eq_lem_24118 : WittSubspaceNs56) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : CoreArithmeticEchelonNs2 a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ)
    (h_step_hyp_26326 : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : IsCoeffEqZeroPred6 1 Ψ)
    (h_step_hyp_7876 : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', h_step_hyp_48670, hcomm⟩ := (((core_arithmetic_eq_lem_24118.val_fld_4804 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at h_step_hyp_48670
  have h_step_hyp_18768 : CoreArithmeticEchelonNs2 a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, h_step_hyp_26326, BaseChange.deriv_coeff_lt_lem_10, map_one]
  have := (core_arithmetic_eq_lem_24118.root A' a (y.map ρ) ha hu' h_step_hyp_18768).unique ⟨hΨ, h_step_hyp_7876⟩ ⟨h_step_hyp_48670, h1⟩
  intro z
  rw [this, hcomm]

private theorem polynomial_rings_eq_lem_2690 (C : CoreArithmeticNs2430 A g) (ρ : A →+* A') {Φ : A⸨X⸩ → A⸨X⸩} {Ψ : A'⸨X⸩ → A'⸨X⸩}
    (h : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ) (S : Finset ℕ) :
    (C.map ρ).mvpolyPolyMatrixDef_90 Ψ S = ρ (C.mvpolyPolyMatrixDef_90 Φ S) := by
  unfold CoreArithmeticNs2430.mvpolyPolyMatrixDef_90
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [CoreArithmeticNs2430.map, h, RingHom.mapMatrix_apply, HahnSeries.map_coeff]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_864 {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

private theorem matrix_linear_eq_lem_4268 {a x y : A} (hx : a * x = 1) (hy : a * y = 1) : x = y := by
  calc x = x * (a * y) := by rw [hy, mul_one]
    _ = (a * x) * y := by ring
    _ = y := by rw [hx, one_mul]

private theorem matrix_linear_dvd_lem_58 (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem mvpoly_poly_surj_lt_lem (hg : 0 < g) {S : Finset ℕ} (hS : IsCardLePred18 g S) : S.sup id < 2 * g :=
  (Finset.sup_lt_iff (by simp; omega)).2 fun i hi => (hS.2 i hi).2

private theorem surj_eq_of_mvpoly_poly_lem {σ V L : Type} [CommRing L] [Algebra A L] {δ : σ → A} (m : A)
    [IsLocalization.Away m L] (h : Function.Surjective (aeval δ : MvPolynomial σ ℤ → A)) (γ : V → L) (e : σ → V)
    (i : V) (he : ∀ k, γ (e k) = algebraMap A L (δ k)) (hi : γ i = IsLocalization.Away.invSelf m) :
    Function.Surjective (aeval γ : MvPolynomial V ℤ → L) := by
  have key : ∀ q : MvPolynomial σ ℤ, aeval (γ ∘ e) q = algebraMap A L (aeval δ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, he]
  intro z
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj m z
  obtain ⟨q, rfl⟩ := h a
  refine ⟨rename e q * X i ^ n, ?_⟩
  rw [map_mul, map_pow, aeval_rename, aeval_X, hi, key, ← hz]
  try simp only [map_pow]
  rw [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

end Maps

theorem polynomial_rings_eq_lem_4500 : IsCoreArithmeticEqPred3040 := by
  intro cells val_fld_3094 val_fld_5762 val_fld_5004 val_fld_5050 val_fld_4088 g N S₀ co hg h_eq_hyp_2056 matrix_linear_eq_lem_10524 hrange S hS
  obtain ⟨U, _, t, MatrixLinearNs2538, ht, h_eq_hyp_7768, h_step_hyp_44862, hsurj, huniv, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := val_fld_5004 g N S₀ co hg h_eq_hyp_2056 hrange
  have core_arithmetic_eq_lem_24118 := cells.core_arithmetic_eq_lem_24118
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let CoreArithmeticNs2008 := MatrixLinearNs2538.map ιB
  have hCB : CoreArithmeticNs2008.CoreArithmeticModelNs := BaseChange.artin_galois_prop_lem_444 ιB h_eq_hyp_7768
  have h_step_hyp_23630 : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have h_step_hyp_7624 : CoreArithmeticEchelonNs2 (2 * g) (CoreArithmeticNs2008.polynomial_rings_eq_lem_74 (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    PolynomialRingsNs2196.polynomial_rings_prop_lem_1166 hCB le_rfl _
  obtain ⟨h_step_hyp_53814, ⟨h_ne_zero_hyp_230, h_step_hyp_8622⟩, -⟩ := core_arithmetic_eq_lem_24118.root _ (2 * g) (CoreArithmeticNs2008.polynomial_rings_eq_lem_74 X) (by omega) (matrix_linear_dvd_lem_58 hg h_step_hyp_23630) h_step_hyp_7624
  obtain ⟨m0, hm0⟩ : ∃ m, m = CoreArithmeticNs2008.mvpolyPolyMatrixDef_90 h_step_hyp_53814 S := ⟨_, rfl⟩
  let lam : MvPolynomial (Fin (2 * g)) U →+* Localization.Away m0 := algebraMap _ _
  let CoreArithmeticNs2082 := CoreArithmeticNs2008.map lam
  have val_fld_4704 : CoreArithmeticNs2082.CoreArithmeticModelNs := BaseChange.artin_galois_prop_lem_444 lam hCB
  have h_step_hyp_16722 : (small g : Localization.Away m0) * lam (ιB t) = 1 := by
    rw [← map_natCast lam, ← map_mul, h_step_hyp_23630, map_one]
  have h_step_hyp_49732 : CoreArithmeticNs2082.polynomial_rings_eq_lem_74 (lam ∘ X) = (CoreArithmeticNs2008.polynomial_rings_eq_lem_74 X).map lam := polynomial_rings_eq_lem_6636 CoreArithmeticNs2008 lam X
  obtain ⟨h_step_hyp_35224, ⟨h_coeff_mem_hyp_8, h_step_hyp_40190⟩, -⟩ := core_arithmetic_eq_lem_24118.root _ (2 * g) (CoreArithmeticNs2082.polynomial_rings_eq_lem_74 (lam ∘ X)) (by omega)
    (matrix_linear_dvd_lem_58 hg h_step_hyp_16722) (PolynomialRingsNs2196.polynomial_rings_prop_lem_1166 val_fld_4704 le_rfl _)
  have h_step_hyp_32472 : ∀ z, h_step_hyp_35224 (z.map lam) = (h_step_hyp_53814 z).map lam :=
    combinatorics_graph_mem_lem_160 core_arithmetic_eq_lem_24118 lam (by omega) (matrix_linear_dvd_lem_58 hg h_step_hyp_23630) h_step_hyp_7624 h_ne_zero_hyp_230 h_step_hyp_8622 h_coeff_mem_hyp_8 (by rw [← h_step_hyp_49732]; exact h_step_hyp_40190)
  have h_det_hyp_50 : CoreArithmeticNs2082.mvpolyPolyMatrixDef_90 h_step_hyp_35224 S = lam m0 := by
    rw [polynomial_rings_eq_lem_2690 CoreArithmeticNs2008 lam h_step_hyp_32472 S]
    congr 1
    exact hm0.symm
  obtain ⟨C', hC', h_step_hyp_42966, h_step_hyp_44726⟩ := (core_arithmetic_eq_lem_24118.move _ g CoreArithmeticNs2082 1 h_step_hyp_35224 S val_fld_4704 h_coeff_mem_hyp_8 hS).1
    (by rw [h_det_hyp_50]; exact IsLocalization.Away.algebraMap_isUnit m0)
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (MatrixLinearNs2538.combinatorics_graph_eq_of_finrank_lem co p)) (Sum.elim X fun _ => ιB t)
  have h_surj_hyp_80 : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine PolynomialRingsNs230.mvpoly_poly_surj_prop_lem_2 γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (PolynomialRingsNs230.mvpoly_poly_surj_prop_lem_4 (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  let γ₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Localization.Away m0 :=
    Sum.elim (fun p => lam (ιB (MatrixLinearNs2538.combinatorics_graph_eq_of_finrank_lem co p)))
      (Sum.elim (fun h => lam (X h)) ![lam (ιB t), IsLocalization.Away.invSelf (S := Localization.Away m0) m0])
  have h_eq_hyp_3914 := surj_eq_of_mvpoly_poly_lem (L := Localization.Away m0) m0 h_surj_hyp_80 γ₁
    (Sum.elim Sum.inl (Sum.elim (fun h => Sum.inr (Sum.inl h)) fun _ => Sum.inr (Sum.inr 0)) :
      Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin (2 * g) ⊕ Fin 2) (Sum.inr (Sum.inr 1))
    (fun k => by
      rcases k with p | h | i
      · rfl
      · rfl
      · rw [Fin.fin_one_eq_zero i]; rfl) rfl
  obtain ⟨h_step_hyp_23374, h_lt_hyp_968, h_step_hyp_46566, h_step_hyp_58830⟩ := val_fld_3094.1 _ _ γ₀ h_surj_hyp_80
  obtain ⟨ν₁, hν₁, h_mem_hyp_1934, h_step_hyp_18544⟩ := val_fld_3094.1 _ _ γ₁ h_eq_hyp_3914
  have hfB := supp_coeff_le_of_mvpoly_poly_lem_80 _ ιB h_step_hyp_23374 h_lt_hyp_968 (h_step_hyp_46566 (Sum.inr (Sum.inr 0))) (fun p => h_step_hyp_46566 (Sum.inl p))
  have h_le_hyp_8228 : ∀ j, AbelianHeightsNs314 ν₁ (ex^[20 * (g + j + 1)] g) (CoreArithmeticNs2082.f j) :=
    supp_coeff_le_of_mvpoly_poly_lem_80 _ (lam.comp ιB) ν₁ hν₁ (h_mem_hyp_1934 (Sum.inr (Sum.inr 0))) (fun p => h_mem_hyp_1934 (Sum.inl p))
  obtain ⟨h_eq_hyp_4344, h_step_hyp_61572, h_eq_hyp_5318⟩ := h_step_hyp_58830 m0 _ (hm0 ▸ polynomial_rings_le_lem_1312 val_fld_5762 val_fld_5050 h_step_hyp_23374 h_lt_hyp_968 hg hCB h_step_hyp_23630
    (h_step_hyp_46566 (Sum.inr (Sum.inr 0))) X (fun h => h_step_hyp_46566 (Sum.inr (Sum.inl h))) hfB h_ne_zero_hyp_230 h_step_hyp_8622 S)
  have hw : CoreArithmeticNs2082.mvpolyPolyMatrixDef_90 h_step_hyp_35224 C'.card_le_of_prime_lem_16 * IsLocalization.Away.invSelf (S := Localization.Away m0) m0 = 1 := by
    rw [h_step_hyp_42966, h_det_hyp_50, IsLocalization.Away.mul_invSelf]
  obtain ⟨h_step_hyp_5298, hcoeff⟩ := polynomial_rings_prop_lem_972 val_fld_5762 val_fld_5050 val_fld_4088 ν₁ hν₁ hg val_fld_4704 hC' h_step_hyp_16722
    (h_mem_hyp_1934 (Sum.inr (Sum.inr 0))) (lam ∘ X) (fun h => h_mem_hyp_1934 (Sum.inr (Sum.inl h))) h_le_hyp_8228 h_coeff_mem_hyp_8 h_step_hyp_40190 h_step_hyp_44726 hw
    (h_mem_hyp_1934 (Sum.inr (Sum.inr 1)))
  obtain ⟨h_mvpoly_poly_hyp_86, h_step_hyp_42132, h_step_hyp_55480⟩ := h_step_hyp_18544 _ _ h_step_hyp_5298
  have htop : C'.top < 2 * g := by
    simpa [CoreArithmeticNs2430.top, h_step_hyp_42966] using mvpoly_poly_surj_lt_lem hg hS
  choose h_step_hyp_60766 h_step_hyp_40622 hQe using fun h : Fin (2 * g) =>
    h_step_hyp_18544 ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) _ (hcoeff _ (by omega) _ (by
      have : (0 : ℤ) ≤ ((4 * g + 2) ^ 2 : ℤ) := by positivity
      omega))
  have prod_prop_lem : ∀ p, co p ∈ matrixLinearDef_1230 g := fun p => by
    have : co p ∈ Set.range co := ⟨p, rfl⟩
    rw [hrange] at this
    exact this
  choose matrix_linear_eq_zero_lem_310 h_step_hyp_4066 hQz using fun p : Fin N =>
    h_step_hyp_18544 (C'.combinatorics_graph_eq_of_finrank_lem co p) _ (by
      have hp := prod_prop_lem p
      simp only [matrixLinearDef_1230, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      exact hcoeff _ (by omega) _ (by omega))
  let h_step_hyp_29036 : Fin 3 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun k => Sum.inr (Sum.inr (Fin.natAdd (2 * g) k))
  let idealDef_142 : Fin (2 * g) → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))
  let e₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim idealDef_142 fun _ => h_step_hyp_29036 0)
  let e₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim idealDef_142 fun i => h_step_hyp_29036 (Fin.castSucc i))
  have he₀ : Function.Injective e₀ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₀, idealDef_142, h_step_hyp_29036, Fin.ext_iff] at hh ⊢ <;> omega
  have he₁ : Function.Injective e₁ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₁, idealDef_142, h_step_hyp_29036, Fin.ext_iff] at hh ⊢ <;> omega
  let E : Fin 3 ⊕ Fin (2 * g) ⊕ Fin (2 * g) ⊕ Fin N → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ :=
    Sum.elim ![((small g : ℕ) : MvPolynomial _ ℤ) * X (h_step_hyp_29036 0) - 1, rename e₀ h_eq_hyp_4344 * X (h_step_hyp_29036 1) - 1,
        rename e₁ h_mvpoly_poly_hyp_86 * X (h_step_hyp_29036 2) - 1]
      (Sum.elim (fun h => if h.1 ∈ S₀ then X (idealDef_142 h) else 0)
        (Sum.elim (fun h => if h.1 ∉ S then rename e₁ (h_step_hyp_60766 h) else 0)
          fun p => X (Sum.inr (Sum.inl p)) - rename e₁ (matrix_linear_eq_zero_lem_310 p)))
  have hL2 : 2 ≤ ex^[109 * g + 68] g :=
    le_trans (by omega) (CoreArithmeticNs3098.abs_le_lem_1806 g (k := 109 * g + 68) (by omega))
  have h_step_hyp_47216 : small g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := by
    have h1 := CoreArithmeticNs3098.core_arithmetic_le_lem_4204 g (k := 2) le_rfl
    have h2 : ex^[2] g ≤ ex^[109 * g + 68] g := CoreArithmeticNs3098.mono_le_lem_126 g (by omega)
    have h3 : 2 ^ ex^[2] g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h_mem_hyp_680 : ∀ j, Bounded2 (ex^[109 * g + 68] g + 3) (E j) := by
    rintro (k | h | h | p)
    · fin_cases k
      · exact mvpoly_poly_prop_lem_258 h_step_hyp_47216 _
      · exact polynomial_rings_prop_of_mvpoly_poly_lem_1042 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 he₀ h_step_hyp_61572) _
      · exact polynomial_rings_prop_of_mvpoly_poly_lem_1042 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 he₁ h_step_hyp_42132) _
    · show Bounded2 _ (if h.1 ∈ S₀ then X (idealDef_142 h) else 0)
      split_ifs
      · exact mvpoly_poly_inj_le_lem_8 (by omega) _
      · exact mvpoly_poly_le_lem_90 _
    · show Bounded2 _ (if h.1 ∉ S then rename e₁ (h_step_hyp_60766 h) else 0)
      split_ifs
      all_goals first
        | exact mvpoly_poly_le_lem_90 _
        | exact witt_subspace_prop_of_mvpoly_poly_lem_190 (s := ex^[109 * g + 68] g + 1) (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 he₁ (h_step_hyp_40622 h))
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_386 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 he₁ (h_step_hyp_4066 p)) _)
  have h_card_le_hyp_212 : ex^[109 * g + 68] g + 3 ≤ IsPolynomialRingsEqPred900 g := by
    have h1 := CoreArithmeticNs3098.core_arithmetic_le_lem_1502 (ex^[109 * g + 68] g)
    have h2 : ex (ex^[109 * g + 68] g) = ex^[109 * g + 69] g := (Function.iterate_succ_apply' ex _ g).symm
    have h3 := CoreArithmeticNs3098.core_arithmetic_le_lem_2582 (g := g) (k := 109 * g + 69) (by omega)
    omega
  obtain ⟨P, hPb, hP⟩ := mvpoly_poly_iff_lem_46 (card_le_of_inj_lem_2 co matrix_linear_eq_lem_10524 hrange) E h_mem_hyp_680
  refine ⟨P, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 h_card_le_hyp_212 (hPb i), ?_⟩
  intro L R _ _ _ ρ C hC z b
  have hvu : ∀ (u : Fin 3 → R) (k : Fin 3), Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u)) (h_step_hyp_29036 k) = u k :=
    fun u k => by simp [h_step_hyp_29036]
  have hvb : ∀ (u : Fin 3 → R) (h : Fin (2 * g)),
      Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u)) (idealDef_142 h) = b h := fun u h => by simp [idealDef_142]
  have hE : ∀ u : Fin 3 → R, (∀ j, aeval (Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u))) (E j) = 0) ↔
      ((small g : R) * u 0 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u))) (rename e₀ h_eq_hyp_4344) * u 1 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u))) (rename e₁ h_mvpoly_poly_hyp_86) * u 2 = 1) ∧
      (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) ∧
      (∀ h : Fin (2 * g), h.1 ∉ S →
        aeval (Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u))) (rename e₁ (h_step_hyp_60766 h)) = 0) ∧
      ∀ p, z p = aeval (Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u))) (rename e₁ (matrix_linear_eq_zero_lem_310 p)) := by
    intro u
    constructor
    · intro H
      refine ⟨⟨?_, ?_, ?_⟩, fun h hh => ?_, fun h hh => ?_, fun p => ?_⟩
      · have := H (Sum.inl 0)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 1)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 2)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inr (Sum.inl h))
        simpa [E, hh, hvb] using this
      · have := H (Sum.inr (Sum.inr (Sum.inl h)))
        simpa [E, hh] using this
      · have := H (Sum.inr (Sum.inr (Sum.inr p)))
        simpa [E, sub_eq_zero] using this
    · rintro ⟨⟨h0, h1, h2⟩, polynomial_rings_eq_lem_496, heq, hz⟩ (k | h | h | p)
      · fin_cases k
        · simp [E, hvu, h0]
        · simp [E, hvu, h1]
        · simp [E, hvu, h2]
      · by_cases hh : h.1 ∈ S₀
        · simp [E, hh, hvb, polynomial_rings_eq_lem_496 h hh]
        · simp [E, hh]
      · by_cases hh : h.1 ∈ S
        · simp [E, hh]
        · simp [E, hh, heq h hh]
      · simp [E, ← hz p]
  obtain ⟨σ, hσ⟩ := huniv L C (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hC.1 hC.2.2.1 hC.2.2.2
  let h_mem_hyp_1896 : MvPolynomial (Fin (2 * g)) U →+* R := MvPolynomial.eval₂Hom (ρ.comp σ) b
  have h_step_hyp_47476 : ∀ a, h_mem_hyp_1896 (ιB a) = ρ (σ a) := fun a => MvPolynomial.eval₂Hom_C _ _ _
  have h_step_hyp_15812 : ∀ h, h_mem_hyp_1896 (X h) = b h := fun h => MvPolynomial.eval₂Hom_X' _ _ _
  have h_eq_hyp_7562 : (small g : R) * ρ (σ t) = 1 := by
    rw [← map_natCast ρ, ← map_mul, ← map_natCast σ, ← map_mul, ht, map_one, map_one]
  have h_step_hyp_20340 : IsUnit (small g : R) := ⟨⟨_, _, h_eq_hyp_7562, by rw [mul_comm]; exact h_eq_hyp_7562⟩, rfl⟩
  have zmodDef_324 : C.map ρ = CoreArithmeticNs2008.map h_mem_hyp_1896 := by
    rw [← hσ, core_arithmetic_eq_lem_25308, core_arithmetic_eq_lem_25308]
    congr 1
    exact RingHom.ext fun a => (h_step_hyp_47476 a).symm
  have h_eq_hyp_3266 : (C.map ρ).CoreArithmeticModelNs := BaseChange.artin_galois_prop_lem_444 ρ hC.1
  have h_eq_hyp_6086 : (C.map ρ).card_le_of_prime_lem_16 = S₀ := hC.2.2.2
  have h_step_hyp_21054 : ∀ u : Fin 3 → R, u 0 = ρ (σ t) →
      ∀ k, h_mem_hyp_1896 (γ₀ k) = Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u)) (e₀ k) := by
    intro u hu
    rintro (p | h | i)
    · show h_mem_hyp_1896 (ιB _) = ρ (C.combinatorics_graph_eq_of_finrank_lem co p)
      rw [h_step_hyp_47476, ← hσ, polynomial_rings_eq_lem_2776]
    · show h_mem_hyp_1896 (X h) = Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u)) (idealDef_142 h)
      rw [h_step_hyp_15812, hvb]
    · show h_mem_hyp_1896 (ιB t) = Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u)) (h_step_hyp_29036 0)
      rw [h_step_hyp_47476, hvu, hu]
  have h_step_hyp_54994 : ∀ u : Fin 3 → R, u 0 = ρ (σ t) → ∀ hm : IsUnit (h_mem_hyp_1896 m0), h_mem_hyp_1896 m0 * u 1 = 1 →
      ∀ k, IsLocalization.Away.lift m0 hm (γ₁ k) =
        Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u)) (e₁ k) := by
    intro u hu hm h1
    have hψ : ∀ a, IsLocalization.Away.lift m0 hm (lam a) = h_mem_hyp_1896 a := IsLocalization.Away.lift_eq m0 hm
    rintro (p | h | i)
    · show IsLocalization.Away.lift m0 hm (lam (ιB _)) = ρ (C.combinatorics_graph_eq_of_finrank_lem co p)
      rw [hψ, h_step_hyp_47476, ← hσ, polynomial_rings_eq_lem_2776]
    · show IsLocalization.Away.lift m0 hm (lam (X h)) =
        Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u)) (idealDef_142 h)
      rw [hψ, h_step_hyp_15812, hvb]
    · fin_cases i
      · show IsLocalization.Away.lift m0 hm (lam (ιB t)) =
          Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u)) (h_step_hyp_29036 0)
        rw [hψ, h_step_hyp_47476, hvu, hu]
      · show IsLocalization.Away.lift m0 hm (IsLocalization.Away.invSelf (S := Localization.Away m0) m0) =
          Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u)) (h_step_hyp_29036 1)
        rw [hvu]
        refine matrix_linear_eq_lem_4268 (a := h_mem_hyp_1896 m0) ?_ (by simpa using h1)
        rw [← hψ m0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h_step_hyp_21356 : ∀ hm : IsUnit (h_mem_hyp_1896 m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (C.map ρ).IsWittSubspaceExistsPred278 S b (C'.map (IsLocalization.Away.lift m0 hm)) := by
    intro hm polynomial_rings_eq_lem_496
    have h_step_hyp_20958 : C.map ρ = CoreArithmeticNs2082.map (IsLocalization.Away.lift m0 hm) := by
      rw [zmodDef_324, core_arithmetic_eq_lem_25308]
      exact congrArg CoreArithmeticNs2008.map (IsLocalization.Away.lift_comp (S := Localization.Away m0) m0 hm).symm
    have h_step_hyp_5100 : b = IsLocalization.Away.lift m0 hm ∘ (lam ∘ X) := funext fun h => by
      simp only [Function.comp_apply]
      rw [IsLocalization.Away.lift_eq, h_step_hyp_15812]
    obtain ⟨Φ', h_step_hyp_48670, hcomm⟩ := (((core_arithmetic_eq_lem_24118.val_fld_4804 _).2 1).2 h_step_hyp_35224 h_coeff_mem_hyp_8).2.2.1 R (IsLocalization.Away.lift m0 hm)
    have hiso := BaseChange.core_arithmetic_exists_lem_2 (IsLocalization.Away.lift m0 hm) h_step_hyp_44726 h_step_hyp_48670 hcomm
    rw [map_one] at h_step_hyp_48670 hiso
    refine ⟨fun h hh => polynomial_rings_eq_lem_496 h (h_eq_hyp_6086 ▸ hh), BaseChange.artin_galois_prop_lem_444 _ hC', h_step_hyp_42966, Φ', by rw [h_step_hyp_20958]; exact hiso, ?_⟩
    rw [h_step_hyp_20958, h_step_hyp_5100, polynomial_rings_eq_lem_6636, hcomm, h_step_hyp_40190, BaseChange.deriv_coeff_lt_lem_10, map_one]
  have normal : ∀ hm : IsUnit (h_mem_hyp_1896 m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (∀ h : Fin (2 * g), h.1 ∉ S →
        IsLocalization.Away.lift m0 hm ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) = 0) →
      (C'.map (IsLocalization.Away.lift m0 hm)).PolynomialRingsNs74 := by
    intro hm polynomial_rings_eq_lem_496 heq
    refine ⟨((cells.val_fld_4310 R g (C.map ρ) hg h_step_hyp_20340 h_eq_hyp_3266).1 S b _ (h_step_hyp_21356 hm polynomial_rings_eq_lem_496)).1, fun h hh hnot => ?_⟩
    exact heq ⟨h, hh⟩ (by simpa [CoreArithmeticNs2430.map, h_step_hyp_42966] using hnot)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨D, hD, hDz⟩
    have polynomial_rings_eq_lem_496 : ∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0 := fun h hh => hD.1.1 h (h_eq_hyp_6086.symm ▸ hh)
    obtain ⟨-, h_step_hyp_43102, h_eq_hyp_986, h_step_hyp_58608, h_step_hyp_25884, h_step_hyp_8882⟩ := hD.1
    obtain ⟨h_step_hyp_3940, h_step_hyp_55744, h_step_hyp_36692⟩ := (((core_arithmetic_eq_lem_24118.val_fld_4804 _).2 1).2 h_step_hyp_53814 h_ne_zero_hyp_230).2.2.1 R h_mem_hyp_1896
    rw [map_one] at h_step_hyp_55744
    have h_eq_hyp_5956 : (C.map ρ).polynomial_rings_eq_lem_74 b = (CoreArithmeticNs2008.polynomial_rings_eq_lem_74 X).map h_mem_hyp_1896 := by
      rw [zmodDef_324, ← polynomial_rings_eq_lem_6636]
      congr 1
      exact funext fun h => (h_step_hyp_15812 h).symm
    have h_step_hyp_24088 : CoreArithmeticEchelonNs2 (2 * g) ((C.map ρ).polynomial_rings_eq_lem_74 b) := PolynomialRingsNs2196.polynomial_rings_prop_lem_1166 h_eq_hyp_3266 le_rfl b
    have h_step_hyp_4870 : h_step_hyp_58608 = h_step_hyp_3940 := (core_arithmetic_eq_lem_24118.root R (2 * g) _ (by omega) (matrix_linear_dvd_lem_58 hg h_eq_hyp_7562) h_step_hyp_24088).unique
      ⟨h_step_hyp_25884.1, h_step_hyp_8882⟩ ⟨h_step_hyp_55744, by rw [h_eq_hyp_5956, h_step_hyp_36692, h_step_hyp_8622, BaseChange.deriv_coeff_lt_lem_10, map_one]⟩
    have hm : IsUnit (h_mem_hyp_1896 m0) := by
      have hu := (core_arithmetic_eq_lem_24118.move R g (C.map ρ) 1 h_step_hyp_58608 S h_eq_hyp_3266 h_step_hyp_25884.1 hS).2 ⟨D, h_step_hyp_43102, h_eq_hyp_986, h_step_hyp_25884⟩
      rw [h_step_hyp_4870, zmodDef_324, polynomial_rings_eq_lem_2690 CoreArithmeticNs2008 h_mem_hyp_1896 h_step_hyp_36692 S, ← hm0] at hu
      exact hu
    have h_step_hyp_25818 : D = C'.map (IsLocalization.Away.lift m0 hm) :=
      ((cells.val_fld_4310 R g (C.map ρ) hg h_step_hyp_20340 h_eq_hyp_3266).1 S b _ (h_step_hyp_21356 hm polynomial_rings_eq_lem_496)).2.1 D hD.1
    let u : Fin 3 → R := ![ρ (σ t), ↑hm.unit⁻¹, ↑hD.2.2.unit⁻¹]
    have hu0 : u 0 = ρ (σ t) := rfl
    have h1 : h_mem_hyp_1896 m0 * u 1 = 1 := hm.mul_val_inv
    refine ⟨u, fun i => ?_⟩
    revert i
    rw [hP R]
    refine (hE u).2 ⟨⟨h_eq_hyp_7562, ?_, ?_⟩, polynomial_rings_eq_lem_496, fun h hh => ?_, fun p => ?_⟩
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₀ e₀ _ h_mem_hyp_1896 (h_step_hyp_21054 u hu0) h_eq_hyp_4344, h_eq_hyp_5318]
      exact h1
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₁ e₁ _ _ (h_step_hyp_54994 u hu0 hm h1) h_mvpoly_poly_hyp_86, h_step_hyp_55480, ← BaseChange.matrix_det_eq_of_mvpoly_poly_lem_14, ← h_step_hyp_25818]
      exact hD.2.2.mul_val_inv
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₁ e₁ _ _ (h_step_hyp_54994 u hu0 hm h1) (h_step_hyp_60766 h), hQe h]
      have := hD.2.1.2 h.1 h.2 (by rw [h_eq_hyp_986]; exact hh)
      rw [h_step_hyp_25818] at this
      exact this
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₁ e₁ _ _ (h_step_hyp_54994 u hu0 hm h1) (matrix_linear_eq_zero_lem_310 p), hQz p, ← polynomial_rings_eq_lem_2776, ← h_step_hyp_25818, hDz]
  · rintro ⟨u, hu⟩
    rw [hP R] at hu
    obtain ⟨⟨h0, h1, h2⟩, polynomial_rings_eq_lem_496, heq, hz⟩ := (hE u).1 hu
    have hu0 : u 0 = ρ (σ t) := matrix_linear_eq_lem_4268 h0 h_eq_hyp_7562
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₀ e₀ _ h_mem_hyp_1896 (h_step_hyp_21054 u hu0) h_eq_hyp_4344, h_eq_hyp_5318] at h1
    have hm : IsUnit (h_mem_hyp_1896 m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₁ e₁ _ _ (h_step_hyp_54994 u hu0 hm h1) h_mvpoly_poly_hyp_86, h_step_hyp_55480] at h2
    refine ⟨C'.map (IsLocalization.Away.lift m0 hm), ⟨h_step_hyp_21356 hm polynomial_rings_eq_lem_496, normal hm polynomial_rings_eq_lem_496 fun h hh => ?_, ?_⟩, ?_⟩
    · have := heq h hh
      rwa [polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₁ e₁ _ _ (h_step_hyp_54994 u hu0 hm h1) (h_step_hyp_60766 h), hQe h] at this
    · rw [BaseChange.matrix_det_eq_of_mvpoly_poly_lem_14]
      exact ⟨⟨_, _, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    · funext p
      rw [polynomial_rings_eq_lem_2776, ← hQz p, ← polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₁ e₁ _ _ (h_step_hyp_54994 u hu0 hm h1) (matrix_linear_eq_zero_lem_310 p), ← hz p]
  · intro u hu u' hu'
    simp only [Set.mem_ofPred_eq] at hu hu'
    rw [hP R] at hu hu'
    obtain ⟨⟨h0, h1, h2⟩, -⟩ := (hE u).1 hu
    obtain ⟨⟨h_deriv_hyp_28, h_eq_hyp_8490, h2'⟩, -⟩ := (hE u').1 hu'
    have hu0 : u 0 = ρ (σ t) := matrix_linear_eq_lem_4268 h0 h_eq_hyp_7562
    have h_ne_zero_hyp_1544 : u' 0 = ρ (σ t) := matrix_linear_eq_lem_4268 h_deriv_hyp_28 h_eq_hyp_7562
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₀ e₀ _ h_mem_hyp_1896 (h_step_hyp_21054 u hu0) h_eq_hyp_4344, h_eq_hyp_5318] at h1
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₀ e₀ _ h_mem_hyp_1896 (h_step_hyp_21054 u' h_ne_zero_hyp_1544) h_eq_hyp_4344, h_eq_hyp_5318] at h_eq_hyp_8490
    have hm : IsUnit (h_mem_hyp_1896 m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₁ e₁ _ _ (h_step_hyp_54994 u hu0 hm h1) h_mvpoly_poly_hyp_86, h_step_hyp_55480] at h2
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_864 γ₁ e₁ _ _ (h_step_hyp_54994 u' h_ne_zero_hyp_1544 hm h_eq_hyp_8490) h_mvpoly_poly_hyp_86, h_step_hyp_55480] at h2'
    funext k
    fin_cases k
    · exact hu0.trans h_ne_zero_hyp_1544.symm
    · exact matrix_linear_eq_lem_4268 h1 h_eq_hyp_8490
    · exact matrix_linear_eq_lem_4268 h2 h2'

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
