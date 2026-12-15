module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
public import Proofs.PolynomialRings.Algebraic2IntegralPolynomialRingsExists
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 Arithmetic2.PolynomialRingsNs858.Algebraic2
open Fintype (card)

namespace PolynomialRingsNs2308

variable {M γ : Type} [Field M] [CharZero M]

theorem poly_eq_of_mvpoly_lem_120 (x : M) (y : γ → M) (H : MvPolynomial (Option γ) ℤ) :
    aeval (fun o : Option γ => o.elim x y) H = ((optionEquivLeft ℤ γ H).map (aeval y).toRingHom).eval x := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem inj_prop_lem_200 {y : γ → M} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (aeval y : MvPolynomial γ ℤ →ₐ[ℤ] M) :=
  hy.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int

theorem polynomial_rings_prop_of_mvpoly_poly_lem_712 {σ : Type} {g h c : ℕ} {F : MvPolynomial σ ℤ} (hF : Bounded2 g F) (hc : c ≤ 2 ^ h) :
    Bounded2 (h + g) (c • F) := by
  have hC : Bounded2 h (C (c : ℤ) : MvPolynomial σ ℤ) :=
    (combinatorics_graph_eq_lem_6106 σ σ h h 0 0).2.2.2.1 c (by simpa using hc)
  have e : c • F = C (c : ℤ) * F := by rw [map_natCast, nsmul_eq_mul]
  rw [e]
  exact (combinatorics_graph_eq_lem_6106 σ σ h g (C (c : ℤ)) F).2.2.2.2.2.2.1 hC hF

theorem poly_deriv_prop_of_mvpoly_lem_2 {g : ℕ} {Q : Polynomial (MvPolynomial γ ℤ)} (hQ : PolynomialRingsNs1488 g Q)
    (j n : ℕ) : Bounded2 (g * g + g) ((Polynomial.derivative^[j] Q).coeff n) := by
  rw [Polynomial.coeff_iterate_derivative]
  by_cases h0 : Q.coeff (n + j) = 0
  · rw [h0, smul_zero]
    exact (combinatorics_graph_eq_lem_6106 γ γ _ 0 0 0).2.1
  have hle : n + j ≤ g := (Polynomial.le_natDegree_of_ne_zero h0).trans hQ.1
  refine polynomial_rings_prop_of_mvpoly_poly_lem_712 (hQ.2 _) ?_
  calc (n + j).descFactorial j ≤ (n + j) ^ j := Nat.descFactorial_le_pow _ _
    _ ≤ (2 ^ g) ^ j := Nat.pow_le_pow_left (hle.trans Nat.lt_two_pow_self.le) j
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem mvpoly_poly_deriv_ne_zero_lem_4 {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : AlgOfSize g y x) :
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ g ∧
      (∀ j n, Bounded2 (g * g + g) ((Polynomial.derivative^[j] P).coeff n)) ∧ aeval y P.leadingCoeff ≠ 0 ∧
        (P.map (aeval y).toRingHom).eval x = 0 ∧ (P.map (aeval y).toRingHom).derivative.eval x ≠ 0 := by
  classical
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hx
  set Q := optionEquivLeft ℤ γ H with h_step_hyp_17932
  have hQ : PolynomialRingsNs1488 g Q := (combinatorics_graph_eq_lem_6106 γ γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H h_step_hyp_60686
  set f : MvPolynomial γ ℤ →+* M := (aeval y).toRingHom with h_step_hyp_3754
  have hf : Function.Injective f := inj_prop_lem_200 hy
  have h_ne_zero_hyp_604 : Q ≠ 0 := fun h => h_ne_zero_hyp_280 ((optionEquivLeft ℤ γ).injective (h.trans (map_zero _).symm))
  set h_eq_hyp_4344 := Q.map f with h_step_hyp_18262
  have h_ne_zero_hyp_1606 : h_eq_hyp_4344 ≠ 0 := by rw [Ne, h_step_hyp_18262, Polynomial.map_eq_zero_iff hf]; exact h_ne_zero_hyp_604
  have h_step_hyp_21016 : h_eq_hyp_4344.eval x = 0 := by rw [h_step_hyp_18262, h_step_hyp_3754, ← poly_eq_of_mvpoly_lem_120]; exact h_step_hyp_45232
  have ex : ∃ j, (Polynomial.derivative^[j] h_eq_hyp_4344).eval x ≠ 0 := by
    refine ⟨h_eq_hyp_4344.natDegree, ?_⟩
    have IsPolyCoeffNatDegLePred6 : (Polynomial.derivative^[h_eq_hyp_4344.natDegree] h_eq_hyp_4344).natDegree ≤ 0 :=
      (Polynomial.natDegree_iterate_derivative h_eq_hyp_4344 h_eq_hyp_4344.natDegree).trans (by omega)
    rw [Polynomial.eq_C_of_natDegree_le_zero IsPolyCoeffNatDegLePred6, Polynomial.eval_C, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.leadingCoeff_ne_zero.2 h_ne_zero_hyp_1606)
  have hm0 : Nat.find ex ≠ 0 := fun h => (h ▸ Nat.find_spec ex) h_step_hyp_21016
  set k := Nat.find ex - 1
  have hk : (Polynomial.derivative^[k] h_eq_hyp_4344).eval x = 0 := not_not.1 (Nat.find_min ex (by omega))
  have schemes_curves_mem_lem_272 : (Polynomial.derivative (Polynomial.derivative^[k] h_eq_hyp_4344)).eval x ≠ 0 := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative k h_eq_hyp_4344]
    have hk' : k.succ = Nat.find ex := by omega
    rw [hk']
    exact Nat.find_spec ex
  have h_step_hyp_1450 : (Polynomial.derivative^[k] Q).map f = Polynomial.derivative^[k] h_eq_hyp_4344 :=
    (Polynomial.iterate_derivative_map Q f k).symm
  have hP0 : Polynomial.derivative^[k] Q ≠ 0 := by
    rintro h
    rw [h, Polynomial.map_zero] at h_step_hyp_1450
    rw [← h_step_hyp_1450, Polynomial.derivative_zero, Polynomial.eval_zero] at schemes_curves_mem_lem_272
    exact schemes_curves_mem_lem_272 rfl
  refine ⟨Polynomial.derivative^[k] Q, (Polynomial.natDegree_iterate_derivative Q k).trans (by have := hQ.1; omega),
    fun j n => ?_, ?_, by rw [h_step_hyp_1450]; exact hk, by rw [h_step_hyp_1450]; exact schemes_curves_mem_lem_272⟩
  · rw [← Function.iterate_add_apply]
    exact poly_deriv_prop_of_mvpoly_lem_2 hQ _ n
  · have := hf.ne (Polynomial.leadingCoeff_ne_zero.2 hP0)
    rwa [map_zero] at this

theorem poly_prop_of_mvpoly_lem_12 {y : γ → M} {P : Polynomial (MvPolynomial γ ℤ)} (hl : aeval y P.leadingCoeff ≠ 0) :
    (P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).Monic := by
  have e : (P.map (aeval y).toRingHom).leadingCoeff = aeval y P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hl
  rw [← e]
  exact Polynomial.monic_mul_leadingCoeff_inv fun h => hl (by rw [← e, h, Polynomial.leadingCoeff_zero])

theorem poly_coeff_prop_of_mvpoly_lem_4 {y : γ → M} {s : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (hb : ∀ n, Bounded2 s (P.coeff n))
    (hl : aeval y P.leadingCoeff ≠ 0) (n : ℕ) :
    QuotOfSize s y ((P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).coeff n) := by
  refine ⟨P.coeff n, P.leadingCoeff, hb n, hb _, hl, ?_⟩
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  field_simp

theorem artin_galois_prop_lem_1890 {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : AlgOfSize g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, h_ne_zero_hyp_280, -, h_step_hyp_45232⟩ := hx
  by_contra h
  have hind := (hy.option_iff_transcendental x).2 h
  have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind (by rw [MvPolynomial.aeval_map_algebraMap, map_zero]; exact h_step_hyp_45232)
  exact h_ne_zero_hyp_280 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (mvpoly_poly_coeff_eq_lem_106.trans (map_zero _).symm))

theorem artin_galois_prop_lem_1482 {y : γ → M} {x : M} (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x)
    (F : MvPolynomial (Option γ) ℤ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (aeval (fun o : Option γ => o.elim x y) F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simpa using isAlgebraic_algebraMap (A := M) (r : Algebra.adjoin ℚ (Set.range y))
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p o hp =>
    rw [map_mul]
    refine hp.mul ?_
    cases o with
    | none => simpa using hx
    | some i =>
      simpa using isAlgebraic_algebraMap (A := M)
        (⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range y))

theorem matrix_linear_le_lem_2 {a : ℕ} {G : ℕ → ℕ} (hT : ArtinGaloisNs2378 a G) (g : ℕ) : 2 * (g * g + g) + 2 ≤ G g := by
  refine le_trans ?_ ((Nat.pow_le_pow_left (by omega : g + 2 ≤ a + g + 2) 4).trans (hT.submodule_mem_lem_284 g))
  have h : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
  have h2 : 2 ≤ (g + 2) ^ 2 := le_trans (by omega : 2 ≤ g + 2) (Nat.le_self_pow (by norm_num) _)
  have h3 : 2 * (g * g + g) + 2 ≤ (g + 2) ^ 2 * 2 := by
    rw [show (g + 2) ^ 2 = (g + 2) * (g + 2) by ring]
    nlinarith
  rw [h]
  exact h3.trans (Nat.mul_le_mul_left _ h2)

end PolynomialRingsNs2308

open PolynomialRingsNs2308 in
theorem polynomial_rings_eq_lem_6450 : PolynomialRingsNs2308 := by
  intro h_step_hyp_59630 combinatorics_graph_eq_lem_5172 a G G' core_arithmetic_exists_lem_630 M γ ι _ _ _ O n g t e ξ R hO ht hn he hR
  have hT := core_arithmetic_exists_lem_630.1
  set y : γ → M := t ∘ e with h_step_hyp_61354
  have hy : AlgebraicIndependent ℚ y := ht.1.comp e he
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := hT.field M n t ht hn
  have hγ : card γ ≤ a := (Fintype.card_le_of_injective e he).trans (by rw [Fintype.card_fin]; exact hn)
  have coef : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {s : ℕ} {c : M}, s ≤ G' g → c ≠ 0 →
      QuotOfSize s y c → (c ∈ R ∨ c⁻¹ ∈ R) ∧ IsIntegral R (D c / c) := by
    rintro D hD s c hs hc ⟨u, v, hu, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, huv⟩
    have hu0 : aeval y u ≠ 0 := fun h => hc ((mul_eq_zero.1 (huv.trans h)).resolve_left abs_sum_le_lem_246)
    have hq : QuotOfSize (G' g) y c := ⟨u, v, witt_subspace_prop_of_mvpoly_poly_lem_190 hs hu, witt_subspace_prop_of_mvpoly_poly_lem_190 hs core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, huv⟩
    have h_ideal_mem_hyp_54 : QuotOfSize (G' g) y c⁻¹ :=
      ⟨v, u, witt_subspace_prop_of_mvpoly_poly_lem_190 hs core_arithmetic_eq_lem_15176, witt_subspace_prop_of_mvpoly_poly_lem_190 hs hu, hu0, by rw [← huv, mul_assoc, mul_inv_cancel₀ hc, mul_one]⟩
    refine ⟨?_, (hR.2.2.2 D hD).2 c hq⟩
    rcases O.mem_or_inv_mem c with h | h
    · exact Or.inl (hR.2.2.1 c hq h)
    · exact Or.inr (hR.2.2.1 c⁻¹ h_ideal_mem_hyp_54 h)
  have diff_on_diff_exists_lem_8 : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : M, AlgOfSize g y x →
      IsIntegral R (D x / x) := by
    intro D hD x hx
    by_cases hx0 : x = 0
    · rw [hx0, div_zero]
      exact isIntegral_zero
    obtain ⟨P, hPdeg, hPb, hPl, hPx, h_eq_hyp_4996⟩ := mvpoly_poly_deriv_ne_zero_lem_4 hy hx
    set p := P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹ with h_step_hyp_616
    have matrix_linear_eq_lem_7668 : p.Monic := poly_prop_of_mvpoly_lem_12 hPl
    have hpx : p.eval x = 0 := by rw [h_step_hyp_616, Polynomial.eval_mul, hPx, zero_mul]
    have hpd : p.derivative.eval x = (P.map (aeval y).toRingHom).derivative.eval x * (aeval y P.leadingCoeff)⁻¹ := by
      rw [h_step_hyp_616, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_mul,
        Polynomial.eval_C]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact mul_ne_zero h_eq_hyp_4996 (inv_ne_zero hPl)
    set A : MvPolynomial (Option γ) ℤ := rename some P.leadingCoeff with h_step_hyp_56000
    set B : MvPolynomial (Option γ) ℤ := X none * (optionEquivLeft ℤ γ).symm (Polynomial.derivative P) with h_step_hyp_36818
    have h_eq_hyp_822 : aeval (fun o : Option γ => o.elim x y) A = aeval y P.leadingCoeff := by
      rw [h_step_hyp_56000, aeval_rename]
      rfl
    have h_mem_hyp_2510 : aeval (fun o : Option γ => o.elim x y) B = x * (P.map (aeval y).toRingHom).derivative.eval x := by
      rw [h_step_hyp_36818, map_mul, aeval_X, poly_eq_of_mvpoly_lem_120, AlgEquiv.apply_symm_apply, ← Polynomial.derivative_map]
      rfl
    have hB0 : aeval (fun o : Option γ => o.elim x y) B ≠ 0 := by
      rw [h_mem_hyp_2510]
      exact mul_ne_zero hx0 h_eq_hyp_4996
    have hBA : aeval (fun o : Option γ => o.elim x y) B * (x * p.derivative.eval x)⁻¹ =
        aeval (fun o : Option γ => o.elim x y) A := by
      rw [h_mem_hyp_2510, h_eq_hyp_822, hpd]
      field_simp
    have hsA : Bounded2 (g * g + g) A :=
      (combinatorics_graph_eq_lem_6106 γ (Option γ) (g * g + g) 0 P.leadingCoeff 0).2.2.2.2.2.2.2.2.2.1 (hPb 0 P.natDegree) some
    have hsB : Bounded2 (2 * (g * g + g) + 2) B := by
      have hB' : Bounded2 (2 * (g * g + g) + 1) ((optionEquivLeft ℤ γ).symm (Polynomial.derivative P)) := by
        refine (combinatorics_graph_eq_lem_6106 γ γ (g * g + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ?_
        rw [AlgEquiv.apply_symm_apply]
        exact ⟨(Polynomial.natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans (hPdeg.trans (Nat.le_add_left _ _))),
          fun k => hPb 1 k⟩
      have hX1 : Bounded2 1 (X none : MvPolynomial (Option γ) ℤ) := (combinatorics_graph_eq_lem_6106 (Option γ) (Option γ) 1 1 0 0).2.2.1 none
      have := (combinatorics_graph_eq_lem_6106 (Option γ) (Option γ) 1 (2 * (g * g + g) + 1) (X none) _).2.2.2.2.2.2.1 hX1 hB'
      rwa [show 1 + (2 * (g * g + g) + 1) = 2 * (g * g + g) + 2 by ring] at this
    have log_height_finrank_log_le_lem_8 := matrix_linear_le_lem_2 hT g
    have hquot : QuotOfSize (G g) (fun o : Option γ => o.elim x y) (x * p.derivative.eval x)⁻¹ :=
      ⟨A, B, witt_subspace_prop_of_mvpoly_poly_lem_190 (by linarith) hsA, witt_subspace_prop_of_mvpoly_poly_lem_190 log_height_finrank_log_le_lem_8 hsB, hB0, hBA⟩
    have hxt : AlgOfSize g t x := by
      obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hx
      refine ⟨rename (Option.map e) H, fun h => h_ne_zero_hyp_280 (rename_injective _ (Option.map_injective he)
        (h.trans (map_zero _).symm)), (combinatorics_graph_eq_lem_6106 (Option γ) (Option (Fin n)) g 0 H 0).2.2.2.2.2.2.2.2.2.1 h_step_hyp_60686 _, ?_⟩
      have hcomp : (fun o : Option (Fin n) => o.elim x t) ∘ Option.map e = fun o : Option γ => o.elim x y := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, hcomp]
      exact h_step_hyp_45232
    have am := hT.core_arithmetic_eq_lem_13166 ⟨M, Fin n, t, ht.1⟩ g x x hxt hxt
    have hwt : ∀ l, AlgOfSize (G g) t ((fun o : Option γ => o.elim x y) l) := by
      rintro (_ | i)
      · exact artin_galois_prop_lem_3028 (hT.core_arithmetic_le_lem_262 1 g) hxt
      · exact am.2.2.2.2.1 (e i)
    have hcard : card (Option γ) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_option]
      nlinarith
    have h_eq_hyp_298 := witt_subspace_eq_of_mvpoly_poly_lem_350.quot (G g) (Option γ) _ _ hcard hwt hquot
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (x * p.derivative.eval x)⁻¹ := by
      have hxa := artin_galois_prop_lem_1890 hy hx
      have h_step_hyp_10732 : (x * p.derivative.eval x)⁻¹ =
          aeval (fun o : Option γ => o.elim x y) A / aeval (fun o : Option γ => o.elim x y) B :=
        eq_div_of_mul_eq hB0 (by rw [mul_comm]; exact hBA)
      rw [h_step_hyp_10732, div_eq_mul_inv]
      exact (artin_galois_prop_lem_1482 hxa A).mul (IsAlgebraic.inv_iff.2 (artin_galois_prop_lem_1482 hxa B))
    have h_step_hyp_11832 := witt_subspace_eq_of_mvpoly_poly_lem_350.base (G (G g)) γ y _ hy (fun l => artin_galois_prop_lem_3028 (hT.core_arithmetic_le_lem_262 1 _) (hwt (some l))) h_eq_hyp_298 halg
    obtain ⟨Q, -, hQb, hQl, hQx, -⟩ := mvpoly_poly_deriv_ne_zero_lem_4 hy h_step_hyp_11832
    set q := Q.map (aeval y).toRingHom * Polynomial.C (aeval y Q.leadingCoeff)⁻¹ with h_step_hyp_38540
    have hqm : q.Monic := poly_prop_of_mvpoly_lem_12 hQl
    have h_ideal_hyp_46 : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by rw [h_step_hyp_38540, Polynomial.eval_mul, hQx, zero_mul]
    have hs1 : g * g + g ≤ G' g := by
      have h1 : G g ≤ G' g := core_arithmetic_exists_lem_630.le (i := 1) (b := g) (b' := g) (by norm_num) le_rfl
      linarith
    have det_eq_lem_132 : G (G (G g)) * G (G (G g)) + G (G (G g)) ≤ G' g := by
      have h4 : G (G (G (G g))) ≤ G' g := core_arithmetic_exists_lem_630.le (i := 4) (b := g) (b' := g) (by norm_num) le_rfl
      have := matrix_linear_le_lem_2 hT (G (G (G g)))
      linarith
    refine polynomial_rings_prop_of_poly_deriv_lem D h_step_hyp_59630 hR.1 (hR.2.2.2 D hD).1 matrix_linear_eq_lem_7668 hqm ?_ hx0 hpx hd h_ideal_hyp_46
    rintro c (hc | hc) <;> obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    · exact coef D hD hs1 (Polynomial.mem_support_iff.1 hk) (poly_coeff_prop_of_mvpoly_lem_4 (fun n => hPb 0 n) hPl k)
    · exact coef D hD det_eq_lem_132 (Polynomial.mem_support_iff.1 hk) (poly_coeff_prop_of_mvpoly_lem_4 (fun n => hQb 0 n) hQl k)
  have hfin : {x | AlgOfSize g y x ∧ x ∈ O}.Finite := (combinatorics_graph_eq_lem_5172 M γ g y hy).1.subset fun x hx => hx.1
  set T := hfin.toFinset
  have h_step_hyp_29812 : ∀ x, x ∈ (T : Set M) ↔ AlgOfSize g y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set M) = Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set M), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs h_eq_hyp_2826 => le_sup_right (a := R) (Algebra.subset_adjoin ((h_step_hyp_29812 s).2 ⟨hs, h_eq_hyp_2826⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs => polynomial_rings_exists_lem_536 le_sup_left (diff_on_diff_exists_lem_8 D hD s hs)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun z hz => ((h_step_hyp_29812 z).1 hz).2) :
      R ⊔ Algebra.adjoin ℚ (T : Set M) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact polynomial_rings_exists_lem_536 le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hrs, -⟩ := (h_step_hyp_29812 r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (polynomial_rings_prop_lem_1866 (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (polynomial_rings_exists_lem_536 le_sup_left (diff_on_diff_exists_lem_8 D hD r hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu core_arithmetic_eq_lem_15176 =>
      rw [map_add]
      exact hu.add core_arithmetic_eq_lem_15176
    | mul u v hu' hv' hu core_arithmetic_eq_lem_15176 =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((polynomial_rings_prop_lem_1866 hu').mul core_arithmetic_eq_lem_15176).add ((polynomial_rings_prop_lem_1866 hv').mul hu)

end Arithmetic2.PolynomialRingsNs1842
