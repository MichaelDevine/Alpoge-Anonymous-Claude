import Proofs.PolynomialRings.CoreArithmeticNs1128MvpolyPolyEqPart3
import Proofs.PolynomialRings.CoreArithmeticNs1128NatDegLePart3
import Proofs.PolynomialRings.CoreArithmeticNs1128PolynomialRingsEqPart6
import Proofs.AbelianHeights.CoreArithmeticNs1128PointMatrixLinearEqPart3

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
open MvPolynomial

namespace PolynomialRingsNs320

variable {s : ℕ} {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]

def tensor_liouville_eq_of_matrix_lem : ι ⊕ Option (Fin s) ≃ Option (ι ⊕ Fin s) where
  toFun := Sum.elim (fun l => some (.inl l)) fun o => o.elim none fun i => some (.inr i)
  invFun := fun o => o.elim (.inr none) (Sum.elim .inl fun i => .inr (some i))
  left_inv := by rintro (l | _ | i) <;> rfl
  right_inv := by rintro (_ | l | i) <;> rfl

def mvpolyPolyProdDef : MvPolynomial (ι ⊕ Option (Fin s)) F ≃ₐ[F] Polynomial (MvPolynomial (ι ⊕ Fin s) F) :=
  (renameEquiv F tensor_liouville_eq_of_matrix_lem).trans (optionEquivLeft F _)

def mvpolyPolyCoeffDef_16 (t : Fin s → K) : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K :=
  aeval (Sum.elim X fun i => C (t i))

def mvpoly_poly_eq_lem_1410 (x : ι → K) : MvPolynomial ι K := ∑ l, C (x l) * X l

theorem poly_deriv_eq_of_mvpoly_lem_18 {S : Type} (p : MvPolynomial (Option S) F) :
    optionEquivLeft F S (pderiv none p) = Polynomial.derivative (optionEquivLeft F S p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    cases n <;> simp [Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, h, mul_comm]

omit [Fintype ι] in
theorem deriv_eq_of_mvpoly_poly_lem_198 (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    mvpolyPolyProdDef (pderiv (.inr none) p) = Polynomial.derivative (mvpolyPolyProdDef p) := by
  have h := pderiv_rename (R := F) (tensor_liouville_eq_of_matrix_lem (ι := ι) (s := s)).injective (.inr none) p
  simp only [mvpolyPolyProdDef, AlgEquiv.trans_apply, renameEquiv_apply, ← h]
  exact poly_deriv_eq_of_mvpoly_lem_18 _

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1100 (x : ι → K) (t : Fin s → K) (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    aeval (mvpolyPolyDef_30 x t) p = (mvpolyPolyProdDef p).eval₂ (mvpolyPolyCoeffDef_16 t).toRingHom (mvpoly_poly_eq_lem_1410 x) := by
  have hX : ∀ n, aeval (mvpolyPolyDef_30 x t) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F) =
      (mvpolyPolyProdDef (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)).eval₂ (mvpolyPolyCoeffDef_16 t).toRingHom
          (mvpoly_poly_eq_lem_1410 x) := by
    rintro (l | _ | i) <;> simp [mvpolyPolyProdDef, tensor_liouville_eq_of_matrix_lem, mvpolyPolyCoeffDef_16, mvpolyPolyDef_30, mvpoly_poly_eq_lem_1410]
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyProdDef, mvpolyPolyCoeffDef_16, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => rw [map_mul, map_mul, Polynomial.eval₂_mul, h, hX]

omit [Fintype ι] in
theorem inj_prop_lem_148 {t : Fin s → K} (ht : AlgebraicIndependent F t) :
    Function.Injective (mvpolyPolyCoeffDef_16 (F := F) (ι := ι) t) := by
  have h : (mvpolyPolyCoeffDef_16 (F := F) (ι := ι) t : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K) =
      (mapAlgHom (aeval t)).comp (sumAlgEquiv F ι (Fin s)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (l | i) <;> simp [mvpolyPolyCoeffDef_16, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  rw [h]
  exact (map_injective _ (algebraicIndependent_iff_injective_aeval.mp ht)).comp
    (sumAlgEquiv F ι (Fin s)).injective

theorem irred_exists_lem_2 {A B : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B]
    [IsDomain B] (φ : A →+* B) {W : A} (hW : W ≠ 0) (hz : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  revert hW hz
  refine UniqueFactorizationMonoid.induction_on_prime W ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro u hu _ hz
    exact absurd hz (hu.map φ).ne_zero
  · intro a p _ hp ih hW hz
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨V, hV, hd, hz'⟩ := ih (right_ne_zero_of_mul hW) h
      exact ⟨V, hV, hd.mul_left p, hz'⟩

theorem tot_deg_le_of_mvpoly_poly_lem_124 {σ τ R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (g : σ → MvPolynomial τ A) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (g i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
            (by simpa using Nat.mul_le_mul_left (m i) (hg i))
    _ ≤ p.totalDegree := le_totalDegree hm

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {σ R : Type} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  refine le_trans ?_ (le_totalDegree hmem)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_right _ _

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 [CharZero K] {Q : MvPolynomial ι K} (hQ : Q ≠ 0) {d : ℕ}
    (hd : Q.totalDegree ≤ d) :
    ∃ μ : ι → ℕ, (∀ l, μ l ≤ d) ∧ eval (fun l => (μ l : K)) Q ≠ 0 := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  apply hQ
  refine eq_zero_of_eval_zero_at_prod_finset Q
      (fun _ => (Finset.range (d + 1)).image (Nat.cast : ℕ → K))
    (fun l => ?_) (fun y hy => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q l).trans hd)
  · choose μ hμ using fun l => Finset.mem_image.mp (hy l)
    have hy' : y = fun l => (μ l : K) := funext fun l => ((hμ l).2).symm
    rw [hy']
    exact coeff_ne_zero_of_val_lem μ (fun l => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hμ l).1))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_884 (μ : ι → ℕ) (x : ι → K) (t : Fin s → K)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    eval (fun l => (μ l : K)) (aeval (mvpolyPolyDef_30 x t) p) = aeval (sumDef_458 μ x t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [map_mul, h]
    rcases n with l | _ | i <;> simp [mvpolyPolyDef_30, sumDef_458, mul_comm]

theorem deriv_eq_of_mvpoly_poly_lem_168 (x : ι → K) (t : Fin s → K) (l : ι)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv l (aeval (mvpolyPolyDef_30 x t) p) = aeval (mvpolyPolyDef_30 x t) (pderiv (.inl l) p) +
      C (x l) * aeval (mvpolyPolyDef_30 x t) (pderiv (.inr none) p) := by
  classical
  have hX : ∀ n, pderiv l (mvpolyPolyDef_30 x t n) =
      aeval (mvpolyPolyDef_30 x t) (pderiv (.inl l) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) +
        C (x l) * aeval (mvpolyPolyDef_30 x t)
            (pderiv (.inr none) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) := by
    rintro (j | _ | i)
    · by_cases hj : j = l
      · subst hj
        simp [mvpolyPolyDef_30]
      · simp [mvpolyPolyDef_30, pderiv_X_of_ne hj, pderiv_X_of_ne (Sum.inl_injective.ne hj)]
    · simp [mvpolyPolyDef_30, pderiv_X, Pi.single_apply]
    · simp [mvpolyPolyDef_30]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p n h =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h, hX]
    ring

theorem eval₂_derivative_ne_zero {R B : Type} (k L : Type) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R]
    [CharZero R] [CommRing B] [IsDomain B] [Field k] [Algebra R k] [IsFractionRing R k] [Field L]
        [Algebra B L]
    [IsFractionRing B L] (ψ : R →+* B) (hψ : Function.Injective ψ) {p : Polynomial R}
        (hp : Irreducible p)
    (IsPolyCoeffNatDegLePred6 : p.natDegree ≠ 0) {θ : B} (hθ : p.eval₂ ψ θ = 0) :
        (Polynomial.derivative p).eval₂ ψ θ ≠ 0 := by
  have hg : Function.Injective ((algebraMap B L).comp ψ) := (IsFractionRing.injective B L).comp hψ
  have hj : (IsFractionRing.lift (K := k) hg).comp (algebraMap R k) = (algebraMap B L).comp ψ := by
    ext r
    exact IsFractionRing.lift_algebraMap hg r
  have heval : ∀ q : Polynomial R, (q.map (algebraMap R k)).eval₂ (IsFractionRing.lift hg)
      (algebraMap B L θ) =
      algebraMap B L (q.eval₂ ψ θ) := by
    intro q
    rw [Polynomial.eval₂_map, hj, Polynomial.hom_eval₂]
  have h_eq_hyp_4452 := ((hp.isPrimitive IsPolyCoeffNatDegLePred6).irreducible_iff_irreducible_map_fraction_map (K := k)).mp hp
  have hsep : (p.map (algebraMap R k)).Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero h_eq_hyp_4452, Polynomial.derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R k)).mpr
      fun h => IsPolyCoeffNatDegLePred6 (Polynomial.derivative_eq_zero.mp h)
  have h1 := hsep.eval₂_derivative_ne_zero (IsFractionRing.lift hg) (x := algebraMap B L θ)
    (by rw [heval, hθ, map_zero])
  rw [Polynomial.derivative_map, heval] at h1
  exact fun h => h1 (by rw [h, map_zero])

theorem tot_deg_le_lem_50 (x : ι → K) (t : Fin s → K) (n : ι ⊕ Option (Fin s)) :
    (mvpolyPolyDef_30 x t n).totalDegree ≤ 1 := by
  rcases n with l | _ | i
  · exact (totalDegree_X l).le
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X l).le
  · simp [mvpolyPolyDef_30]

theorem deriv_ne_zero_of_mvpoly_poly_lem_18 [CharZero F] {x : ι → K} {t : Fin s → K}
    (ht : AlgebraicIndependent F t)
    {V : MvPolynomial (ι ⊕ Option (Fin s)) F} (hV : Irreducible V)
    (hz : aeval (mvpolyPolyDef_30 x t) V = 0) :
    aeval (mvpolyPolyDef_30 x t) (pderiv (.inr none) V) ≠ 0 := by
  have hirr : Irreducible (mvpolyPolyProdDef V) :=
    (MulEquiv.irreducible_iff (mvpolyPolyProdDef (F := F) (ι := ι) (s := s)).toMulEquiv).mpr hV
  have hpz : (mvpolyPolyProdDef V).eval₂ (mvpolyPolyCoeffDef_16 t).toRingHom (mvpoly_poly_eq_lem_1410 x) = 0 := by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1100]
    exact hz
  have IsPolyCoeffNatDegLePred6 : (mvpolyPolyProdDef V).natDegree ≠ 0 := by
    intro h0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hc, Polynomial.eval₂_C] at hpz
    have h1 : (mvpolyPolyProdDef V).coeff 0 = 0 := inj_prop_lem_148 ht (by simpa using hpz)
    exact hirr.ne_zero (by rw [hc, h1, map_zero])
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1100, deriv_eq_of_mvpoly_poly_lem_198]
  exact eval₂_derivative_ne_zero (FractionRing (MvPolynomial (ι ⊕ Fin s) F))
      (FractionRing (MvPolynomial ι K)) _
    (inj_prop_lem_148 ht) hirr IsPolyCoeffNatDegLePred6 hpz

end PolynomialRingsNs320

open PolynomialRingsNs320 in
theorem polynomial_rings_eq_lem_6088 : PolynomialRingsNs320 := by
  intro s F K ι _ _ _ _ _ W x t hW ht hz
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨V, hirr, hdvd, hV⟩ := irred_exists_lem_2 (aeval (mvpolyPolyDef_30 x t)).toRingHom hW hz
  replace hV : aeval (mvpolyPolyDef_30 x t) V = 0 := hV
  have hD := deriv_ne_zero_of_mvpoly_poly_lem_18 ht hirr hV
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp hirr.ne_zero
  obtain ⟨c, hc⟩ : ∃ c, c = (V.coeff α)⁻¹ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ inv_ne_zero hα
  have h_le_hyp_15204 : algebraMap F K c ≠ 0 := (map_ne_zero _).mpr hc0
  have h_step_hyp_30842 : ∀ P, aeval (mvpolyPolyDef_30 x t) (C c * P) =
      C (algebraMap F K c) * aeval (mvpolyPolyDef_30 x t) P := by
    intro P
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_apply]
  have hVW : C c * V ∣ W := (IsUnit.mul_left_dvd ((Ne.isUnit hc0).map C)).mpr hdvd
  have hQ : aeval (mvpolyPolyDef_30 x t) (pderiv (.inr none) (C c * V)) ≠ 0 := by
    rw [pderiv_C_mul, h_step_hyp_30842]
    exact mul_ne_zero (by simpa using h_le_hyp_15204) hD
  have IsPolyCoeffNatDegLePred6 : (aeval (mvpolyPolyDef_30 x t) (pderiv (.inr none) (C c * V))).totalDegree ≤
      W.totalDegree := by
    obtain ⟨U, hU⟩ := hVW
    have h_le_hyp_6554 : U ≠ 0 := by
      rintro rfl
      exact hW (by simpa using hU)
    have hV0 : C c * V ≠ 0 := mul_ne_zero (by simpa using hc0) hirr.ne_zero
    have h1 := tot_deg_le_of_mvpoly_poly_lem_124 (R := F) (A := K) (mvpolyPolyDef_30 x t)
        (tot_deg_le_lem_50 x t)
      (pderiv (.inr none) (C c * V))
    have h2 := deriv_tot_deg_le_of_mvpoly_poly_lem_30 (.inr none) (C c * V)
    have h3 : (C c * V).totalDegree ≤ W.totalDegree := by
      rw [hU, totalDegree_mul_of_isDomain hV0 h_le_hyp_6554]
      exact Nat.le_add_right _ _
    exact h1.trans (h2.trans h3)
  obtain ⟨μ, hμ, h_step_hyp_2052⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hQ IsPolyCoeffNatDegLePred6
  refine ⟨C c * V, μ, hVW, ⟨α, by rw [coeff_C_mul, hc, inv_mul_cancel₀ hα]⟩, hμ, ?_, ?_, ?_⟩
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_884, h_step_hyp_30842, hV, mul_zero, map_zero]
  · rwa [← polynomial_rings_eq_of_mvpoly_poly_lem_884]
  · intro l
    have h := deriv_eq_of_mvpoly_poly_lem_168 x t l (C c * V)
    rw [h_step_hyp_30842, hV, mul_zero, map_zero] at h
    have h2 := congrArg (eval fun l => (μ l : K)) h
    rw [map_zero, map_add, MvPolynomial.eval_mul, eval_C, polynomial_rings_eq_of_mvpoly_poly_lem_884,
        polynomial_rings_eq_of_mvpoly_poly_lem_884] at h2
    linear_combination -h2

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Height
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace AbelianHeightsNs308

variable {F γ : Type} [Field F] [Fintype γ] {s : ℕ}

private lemma prod_eq_lem_94 (c : γ → F) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    subst c (monomial m a) = C ((a : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) := by
  simp only [subst]
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [map_mul, map_prod, map_pow, mul_assoc]

private lemma supp_coeff_mem_of_mvpoly_poly_lem_18 (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    subst c q = ∑ m ∈ q.support,
      C ((q.coeff m : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) := by
  conv_lhs => rw [← support_sum_monomial_coeff q]
  simp only [subst, map_sum]
  exact Finset.sum_congr rfl fun m _ => prod_eq_lem_94 c m _

private lemma mvpoly_poly_coeff_le_lem_78 (v : AbsoluteValue F ℝ) (e : Fin s → ℕ) (α : Fin s →₀ ℕ) :
    v ((∏ i, X i ^ e i : MvPolynomial (Fin s) F).coeff α) ≤ 1 := by
  simp_rw [X_pow_eq_monomial]
  rw [← monomial_sum_one, coeff_monomial]
  split_ifs <;> simp

private lemma abs_le_lem_2018 (v : AbsoluteValue F ℝ) (n : ℤ) : v (n : F) ≤ n.natAbs := by
  have log_height_abs_le_lem : ∀ k : ℕ, v (k : F) ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (v.add_le _ _).trans (by simp [ih])
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using log_height_abs_le_lem k
  · simpa using log_height_abs_le_lem k

private lemma abelian_heights_le_lem_990 (v : AbsoluteValue F ℝ) (x : F) {e g : ℕ} (he : e ≤ g) :
    v x ^ e ≤ max (v (x ^ g)) 1 := by
  rw [map_pow]
  rcases le_or_gt (v x) 1 with h | h
  · exact (pow_le_one₀ (v.nonneg x) h).trans (le_max_right _ _)
  · exact (pow_le_pow_right₀ h.le he).trans (le_max_left _ _)

private lemma mvpoly_poly_coeff_le_lem_90 (v : AbsoluteValue F ℝ) (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : q.totalDegree ≤ g) {m : γ ⊕ Fin s →₀ ℕ} (hm : m ∈ q.support) (α : Fin s →₀ ℕ) :
    v ((C ((q.coeff m : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) :
      MvPolynomial (Fin s) F).coeff α) ≤ v (q.coeff m : F) * ∏ k, max (v (c k ^ g)) 1 := by
  have IsPolyCoeffNatDegLePred6 : ∀ k, m (Sum.inl k) ≤ g := fun k =>
    (Finsupp.le_degree _ m).trans ((le_totalDegree hm).trans hq)
  have h1 := mvpoly_poly_coeff_le_lem_78 v (fun i => m (Sum.inr i)) α
  have h2 : v (∏ k, c k ^ m (Sum.inl k)) ≤ ∏ k, max (v (c k ^ g)) 1 := by
    rw [map_prod]
    gcongr with k
    rw [map_pow]
    exact abelian_heights_le_lem_990 v (c k) (IsPolyCoeffNatDegLePred6 k)
  rw [coeff_C_mul, map_mul, map_mul]
  calc v (q.coeff m : F) * v (∏ k, c k ^ m (Sum.inl k)) * v ((∏ i, X i ^ m (Sum.inr i) :
        MvPolynomial (Fin s) F).coeff α)
      ≤ v (q.coeff m : F) * v (∏ k, c k ^ m (Sum.inl k)) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 (v.nonneg _)

private lemma supp_coeff_le_of_mvpoly_poly_lem_96 (v : AbsoluteValue F ℝ) (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : Bounded2 g q) (polynomial_rings_eq_lem_1442 : q ≠ 0) (α : Fin s →₀ ℕ) :
    max (v ((subst c q).coeff α)) 1 ≤
      ((∑ m ∈ q.support, (q.coeff m).natAbs : ℕ) : ℝ) * ∏ k, max (v (c k ^ g)) 1 := by
  have hP : 1 ≤ ∏ k, max (v (c k ^ g)) 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  obtain ⟨m₀, hm₀⟩ : q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr polynomial_rings_eq_lem_1442)
  have hS : (1 : ℝ) ≤ ((∑ m ∈ q.support, (q.coeff m).natAbs : ℕ) : ℝ) := by
    have : 1 ≤ (q.coeff m₀).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm₀)
    exact_mod_cast this.trans (Finset.single_le_sum (f := fun m => (q.coeff m).natAbs)
        (fun _ _ => Nat.zero_le _) hm₀)
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le hS hP)
  rw [supp_coeff_mem_of_mvpoly_poly_lem_18, coeff_sum]
  refine (v.sum_le _ _).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm => (mvpoly_poly_coeff_le_lem_90 v c hq.1 hm α).trans
    (mul_le_mul_of_nonneg_right (abs_le_lem_2018 v _) (by positivity))

private lemma coeff_prod_le_of_mvpoly_poly_lem_4 (v : AbsoluteValue F ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : q.totalDegree ≤ g) (α : Fin s →₀ ℕ) :
    max (v ((subst c q).coeff α)) 1 ≤ ∏ k, max (v (c k ^ g)) 1 := by
  have hP : 1 ≤ ∏ k, max (v (c k ^ g)) 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  refine max_le ?_ hP
  rw [supp_coeff_mem_of_mvpoly_poly_lem_18, coeff_sum]
  rcases q.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    linarith
  refine (core_arithmetic_eq_lem_15176.apply_sum_le_sup h).trans (Finset.sup'_le _ _ fun m hm => ?_)
  refine (mvpoly_poly_coeff_le_lem_90 v c hq hm α).trans ?_
  have h1 : v (q.coeff m : F) ≤ 1 := core_arithmetic_eq_lem_15176.apply_intCast_le_one (by simp) (map_one v)
      (map_neg_eq_map v)
  calc _ ≤ 1 * ∏ k, max (v (c k ^ g)) 1 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _

private lemma tot_deg_le_of_mvpoly_poly_lem_340 (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : q.totalDegree ≤ g) :
    (subst c q).totalDegree ≤ g := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_18]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp only [totalDegree_X_pow]
  calc ∑ i, m (Sum.inr i) ≤ ∑ k, m (Sum.inl k) + ∑ i, m (Sum.inr i) := Nat.le_add_left _ _
    _ = m.degree := by rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
    _ ≤ g := (le_totalDegree hm).trans hq

variable [NumberField F]

private lemma abelian_heights_prop_lem_626 (x : F) :
    (fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v core_arithmetic_eq_lem_15176 => ?_
  intro h
  simp [h] at core_arithmetic_eq_lem_15176

private lemma prod_le_lem_106 (x : F) (y : γ → F) (A : ℕ)
    (h_mem_hyp_368 : ∀ v : AbsoluteValue F ℝ, max (v x) 1 ≤ A * ∏ k, max (v (y k)) 1)
    (hnon : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → max (v x) 1 ≤ ∏ k, max (v (y k)) 1) :
    mulHeight₁ x ≤ A ^ totalWeight F * ∏ k, mulHeight₁ (y k) := by
  have hf := abelian_heights_prop_lem_626 (F := F)
  simp only [Height.mulHeight₁_eq, Height.totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (fun k _ => hf (y k)), ← Multiset.prod_map_prod, ← mul_assoc,
        ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ h_mem_hyp_368 v
  · exact finprod_le_finprod₀ (hf x) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun k => hf (y k)) _) <|
      fun v ↦ hnon v.1 (AdmissibleAbsValues.isNonarchimedean _ v.prop)

private lemma log_coeff_le_of_mvpoly_poly_lem (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : Bounded2 g q)
    (polynomial_rings_eq_lem_1442 : q ≠ 0)
    (α : Fin s →₀ ℕ) : ht ((subst c q).coeff α) ≤ (g + 1) * (1 + ∑ k, ht (c k)) := by
  set S : ℕ := ∑ m ∈ q.support, (q.coeff m).natAbs with h_step_hyp_43226
  obtain ⟨m₀, hm₀⟩ : q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr polynomial_rings_eq_lem_1442)
  have hS1 : (1 : ℝ) ≤ S := by
    have : 1 ≤ (q.coeff m₀).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm₀)
    exact_mod_cast this.trans (Finset.single_le_sum (f := fun m => (q.coeff m).natAbs)
        (fun _ _ => Nat.zero_le _) hm₀)
  have hS2 : (S : ℝ) ≤ 2 ^ g := by exact_mod_cast hq.2
  have hmul := prod_le_lem_106 ((subst c q).coeff α) (fun k => c k ^ g) S
    (fun v => supp_coeff_le_of_mvpoly_poly_lem_96 v c hq polynomial_rings_eq_lem_1442 α) (fun v core_arithmetic_eq_lem_15176 => coeff_prod_le_of_mvpoly_poly_lem_4 v core_arithmetic_eq_lem_15176 c hq.1 α)
  have diff_on_diff_exists_lem_8 : logHeight₁ ((subst c q).coeff α) ≤
      totalWeight F * Real.log S + g * ∑ k, logHeight₁ (c k) := by
    rw [logHeight₁_eq_log_mulHeight₁]
    refine (Real.log_le_log (mulHeight₁_pos _) hmul).trans_eq ?_
    have hpos : ∀ k ∈ (Finset.univ : Finset γ), mulHeight₁ (c k ^ g) ≠ 0 :=
        fun k _ => mulHeight₁_ne_zero _
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hpos), Real.log_pow,
        Real.log_prod hpos,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow]
  have h_log_hyp_372 : Real.log S ≤ g := by
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    calc Real.log S ≤ Real.log (2 ^ g) := Real.log_le_log (by linarith) hS2
      _ = g * Real.log 2 := Real.log_pow _ _
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = g := mul_one _
  rw [totalWeight_eq_finrank] at diff_on_diff_exists_lem_8
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ ∑ k, logHeight₁ (c k) := Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _
  have hsum : ∑ k, ht (c k) = (∑ k, logHeight₁ (c k)) / Module.finrank ℚ F := by
    simp only [ht, Finset.sum_div]
  rw [hsum, ht, div_le_iff₀ hd]
  have e : ((g : ℝ) + 1) * (1 + (∑ k, logHeight₁ (c k)) / Module.finrank ℚ F) * Module.finrank ℚ F =
      (g + 1) * (Module.finrank ℚ F + ∑ k, logHeight₁ (c k)) := by
    field_simp
  rw [e]
  have h3 : (Module.finrank ℚ F : ℝ) * Real.log S ≤ Module.finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left h_log_hyp_372 hd.le
  nlinarith

end AbelianHeightsNs308

theorem abelian_heights_ne_zero_lem_264 : IsMvpolyPolySumNeZeroPred4 := by
  intro g s F γ _ _ _ c q t hq hH core_arithmetic_eq_lem_15176
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rintro rfl
    exact hH (by simp [subst])
  refine ⟨subst c q, hH, AbelianHeightsNs308.tot_deg_le_of_mvpoly_poly_lem_340 c hq.1,
    fun α => AbelianHeightsNs308.log_coeff_le_of_mvpoly_poly_lem c hq polynomial_rings_eq_lem_1442 α, ?_⟩
  rwa [← coe_aeval_eq_eval]

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128

end

end

section

namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128

theorem core_arithmetic_eq_lem_18778 : Arithmetic2.V.WittSubspaceNs66.IsPolynomialRingsEqPred744 :=
  Arithmetic2.V.WittSubspaceNs66.abelian_heights_prop_lem_214 polynomial_rings_eq_lem_3588 abelian_heights_ne_zero_lem_264 polynomial_rings_eq_lem_2356

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128

end
