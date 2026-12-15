import Proofs.PolynomialRings.MatrixLinearNs1028PolynomialRingsNs1632
import Proofs.ComplexAnalytic.PolynomialRingsNs120NormAbsNe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CombinatoricsGraph.NMvpolyPolyTot

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1028
open MvPolynomial Finset Filter Topology
variable {s a a' m r n d R : ℕ} {ζ : V s} {ρ : ℝ} {κ κ' : Type} {F : ℕ → ℕ} {S : Set (V a)}

def mvpolyPolyDef_186 (ζ : V s) (κ : Type) : Set (MvPolynomial κ ℂ) := Set.range (Sum.elim (fun i => C (ζ i)) X)
section
variable {Q : MvPolynomial κ ℂ}
theorem PolynomialRingsNs1632.X (i : κ) : PolynomialRingsNs1632 (mvpolyPolyDef_186 ζ κ) n (X i) := .gen ⟨.inr i, rfl⟩
theorem PolynomialRingsNs1632.deg_ne_lem (h : PolynomialRingsNs1632 (mvpolyPolyDef_186 ζ κ) n Q) : Q.totalDegree ≤ 2 ^ n := by
  induction h with
  | gen h => obtain ⟨i | i, rfl⟩ := h <;> simp [Nat.one_le_two_pow]
  | one => simp
  | zero => simp
  | neg _ h => simpa using h
  | add _ _ h k => exact (totalDegree_add _ _).trans (max_le (by omega) (by omega))
  | mul _ _ h k => exact (totalDegree_mul _ _).trans (by omega)
theorem PolynomialRingsNs1632.mvpoly_poly_eq_of_computable_lem (h : PolynomialRingsNs1632 (mvpolyPolyDef_186 ζ κ) n Q) (o : κ) : PolynomialRingsNs1632 (mvpolyPolyDef_186 ζ κ) (2 * n) (pderiv o Q) := by
  classical
  induction h with
  | gen h =>
    obtain ⟨i | i, rfl⟩ := h
    · rw [Sum.elim_inl, pderiv_C]; exact .zero
    · rw [Sum.elim_inr, pderiv_X, Pi.single_apply]; split_ifs; exacts [.one, .zero]
  | one => rw [pderiv_one]; exact .zero
  | zero => rw [map_zero]; exact .zero
  | neg _ h => rw [map_neg]; exact h.neg
  | add _ _ h k => rw [map_add]; exact (h.add k).mono
  | mul p q h k => rw [pderiv_mul]; exact (h.mul q.mono).add (.mul p.mono k)
theorem coeff_abs_eq_zero_lem {j : ℕ} (h : n ≤ A j R) : 2 ^ 2 ^ (n + 5) ≤ A (j + 1) R := (N.matrix_linear_mem_of_mvpoly_poly_lem_134 n).trans (ArtinGaloisNs2270.core_arithmetic_eq_lem_4466 ▸ ack_mono_right 6 h)
theorem lin_indep_iff_of_mvpoly_poly_lem {j k : ℕ} (h : n ≤ A j R) (l : k ≤ 32 * 2 ^ n) : k ≤ A (j + 1) R ∧ 2 ^ k ≤ A (j + 1) R :=
  have := (Nat.pow_le_pow_right two_pos (show k ≤ 2 ^ (n + 5) by rw [pow_add]; omega)).trans (coeff_abs_eq_zero_lem h)
  ⟨k.lt_two_pow_self.le.trans this, this⟩
variable (L : PolynomialRingsNs1454 ζ F)
include L
theorem complex_analytic_le_lem_14 (R : ℕ) : R ≤ F R := (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans (L.matrixLinearDef_1292.le R)
theorem complex_analytic_eq_lem_196 (h : PolynomialRingsNs1632 (mvpolyPolyDef_186 ζ κ) n Q) (l : n ≤ A 8 R) : PolynomialRingsNs1074 ζ (F R) Q := by
  obtain ⟨P, p, e⟩ := h.lift (U := Set.range X)
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨X i, ⟨i, rfl⟩, aeval_X _ i⟩)
  have := lin_indep_iff_of_mvpoly_poly_lem l (k := 2 ^ n) (by omega)
  exact ⟨P, ⟨p.matrix_linear_le_lem_4.1.trans (this.1.trans (L.matrixLinearDef_1292.le R)), fun m => (p.matrix_linear_le_lem_4.2 m).trans (Nat.cast_le.2 (this.2.trans (L.matrixLinearDef_1292.le R)))⟩, e.symm⟩
theorem complex_analytic_eq_of_mvpoly_poly_lem_36 (B : ContainsSpecialLinear R) {Q : MvPolynomial (Option (Fin r)) ℂ} (h : PolynomialRingsNs1074 ζ R Q) (l : r ≤ R) : PolynomialRingsNs1632 (mvpolyPolyDef_186 ζ _) (A 3 (F R)) Q := by
  obtain ⟨P, p, rfl⟩ := h
  have h0 := complex_analytic_le_lem_14 L R
  have h1 := L.up.1.trans (L.matrixLinearDef_1292.mono R.zero_le)
  have h2 : s + (R + 1) ≤ A 1 (F R) := (lin_indep_iff_of_mvpoly_poly_lem (j := 0) le_rfl (by have := (F R).lt_two_pow_self; change _ ≤ 32 * 2 ^ F R; omega)).1
  have h3 := ArtinGaloisNs2270.tensorPower (B.trans h0) (le_add_self.trans h2) h2
  have h4 := ArtinGaloisNs2270.up (k := 1 + 1) h2
  exact ((PolynomialRingsNs1632.IsSchemesCurvesNeZeroPred10 p.1 p.2 (m := s + (R + 1)) (by simpa using l)).polynomial_rings_eq_lem_3488
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ _) ℤ →ₐ[ℤ] MvPolynomial _ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨i, (aeval_X _ i).symm⟩)).mono
    (lin_indep_iff_of_mvpoly_poly_lem (j := 1 + 1) le_rfl (by have := (A (1 + 1) (F R)).lt_two_pow_self; omega)).1
end

variable {Q : MvPolynomial (Option (Fin r)) ℂ}
theorem mvpoly_poly_deriv_lt_lem_32 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) (y : ℂ) : (convex_measure_eq_lem_120 Q p).eval y = eval (fun o => o.elim y p) Q := by
  unfold convex_measure_eq_lem_120
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem mvpoly_poly_deriv_exists_lem_22 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : (convex_measure_eq_lem_120 Q p).derivative = convex_measure_eq_lem_120 (pderiv none Q) p := by
  unfold convex_measure_eq_lem_120
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp] <;> ring
theorem complex_analytic_exists_lem_98 (h : Q ≠ 0) {x : V r} (hx : x ∈ MatrixLinearNs1610 ρ r) : ∃ x ∈ MatrixLinearNs1610 ρ r, convex_measure_eq_lem_120 Q x ≠ 0 := by_contra fun c => h (by
  refine artin_galois_eq_zero_lem_192 (x := fun o => o.elim 0 x) ?_
  filter_upwards [(norm_abs_ne_zero_lem_10.preimage (show Continuous fun (y : Option (Fin r) → ℂ) i => y (some i) by fun_prop)).mem_nhds hx] with y hy
  have := mvpoly_poly_deriv_lt_lem_32 Q (fun i => y (some i)) (y none)
  rw [show convex_measure_eq_lem_120 Q (fun i => y (some i)) = 0 from by_contra fun e => c ⟨_, hy, e⟩, Polynomial.eval_zero] at this
  exact (congrArg (eval · Q) (funext fun o => by cases o <;> rfl)).trans this.symm)

def CombinatoricsGraphNs1064 (S : Set (V a)) : Subalgebra ℂ (S → ℂ) where
  carrier := {f | ∃ F, AnalyticOnNhd ℂ F S ∧ f = fun x => F x.1}
  mul_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F * G, h.mul k, rfl⟩
  add_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F + G, h.add k, rfl⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticOnNhd_const, rfl⟩
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {x : V a} (hx : x ∈ MatrixLinearNs1610 ρ a) : IsDomain (CombinatoricsGraphNs1064 (MatrixLinearNs1610 ρ a)) := by
  haveI : Nonempty (MatrixLinearNs1610 ρ a) := ⟨⟨x, hx⟩⟩
  haveI : NoZeroDivisors (CombinatoricsGraphNs1064 (MatrixLinearNs1610 ρ a)) := ⟨by
    rintro ⟨_, F, h, rfl⟩ ⟨_, G, k, rfl⟩ e
    refine or_iff_not_imp_left.2 fun c => Subtype.ext (funext fun y => ?_)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 fun e => c (Subtype.ext e)
    exact complex_analytic_eq_zero_of_analytic_cont_lem norm_abs_ne_zero_lem_10 complex_analytic_le_lem_8 x.2 (h x x.2).continuousAt hx k (fun y hy => congrFun (congrArg Subtype.val e) ⟨y, hy⟩) y y.2⟩
  exact NoZeroDivisors.to_isDomain _
def ev (x : S) : CombinatoricsGraphNs1064 S →+* ℂ := (Pi.evalRingHom _ x).comp (CombinatoricsGraphNs1064 S).val.toRingHom
def matrix_norm_sum_eq_lem (γ : Fin r → CombinatoricsGraphNs1064 S) : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (CombinatoricsGraphNs1064 S) :=
  aeval fun o => o.elim Polynomial.X fun i => Polynomial.C (γ i)
theorem poly_eq_lem_366 (γ : Fin r → CombinatoricsGraphNs1064 S) (c : ℂ) : (matrix_norm_sum_eq_lem γ).toRingHom (C c) = .C (algebraMap ℂ _ c) := by simp [matrix_norm_sum_eq_lem, Polynomial.algebraMap_apply]
theorem complex_analytic_eq_lem_824 (γ : Fin r → CombinatoricsGraphNs1064 S) : (matrix_norm_sum_eq_lem γ).toRingHom (X none) = .X := by simp [matrix_norm_sum_eq_lem]
theorem mvpoly_poly_eq_lem_2060 (γ : Fin r → CombinatoricsGraphNs1064 S) (i : Fin r) : (matrix_norm_sum_eq_lem γ).toRingHom (X (some i)) = .C (γ i) := by simp [matrix_norm_sum_eq_lem]
theorem matrix_linear_eq_lem_7702 (γ : Fin r → CombinatoricsGraphNs1064 S) (x : S) (Q : MvPolynomial (Option (Fin r)) ℂ) : (matrix_norm_sum_eq_lem γ Q).map (ev x) = convex_measure_eq_lem_120 Q fun i => ev x (γ i) := by
  unfold convex_measure_eq_lem_120 matrix_norm_sum_eq_lem
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, Polynomial.algebraMap_apply, Polynomial.map_C]; rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem poly_ne_zero_lem_52 (γ : Fin r → CombinatoricsGraphNs1064 S) (x : S) (b : CombinatoricsGraphNs1064 S) : ev x ((matrix_norm_sum_eq_lem γ Q).eval b) = (convex_measure_eq_lem_120 Q fun i => ev x (γ i)).eval (ev x b) := by
  rw [← matrix_linear_eq_lem_7702, Polynomial.eval_map, Polynomial.eval₂_at_apply]
theorem artin_galois_mem_lem_454 {γ : Fin r → CombinatoricsGraphNs1064 S} {b : CombinatoricsGraphNs1064 S} {U : Set (CombinatoricsGraphNs1064 S)} (h : PolynomialRingsNs1632 (mvpolyPolyDef_186 ζ _) n Q) (u : ∀ i, algebraMap ℂ _ (ζ i) ∈ U) (v : ∀ i, γ i ∈ U)
    (z : ∀ x, (convex_measure_eq_lem_120 Q fun i => ev x (γ i)).eval (ev x b) = 0) (x : S) (c : (convex_measure_eq_lem_120 Q fun i => ev x (γ i)) ≠ 0) : WittSubspaceNs1056 U (8 * 2 ^ n) b := by
  have := (h.polynomial_rings_eq_lem_3488 (matrix_norm_sum_eq_lem γ).toRingHom (W := IsCoeffNatDegLePred6 U) (by
    rintro _ ⟨i | _ | i, rfl⟩
    exacts [.inr ⟨_, u i, (poly_eq_lem_366 γ _).symm⟩, .inl (complex_analytic_eq_lem_824 γ), .inr ⟨_, v i, (mvpoly_poly_eq_lem_2060 γ i).symm⟩])).coeff_eq_lem_6
  exact ⟨matrix_norm_sum_eq_lem γ Q, fun e => c (by rw [← matrix_linear_eq_lem_7702, e, Polynomial.map_zero]), this.1.trans (by omega), this.2,
    Subtype.ext (funext fun x => (poly_ne_zero_lem_52 γ x b).trans (z x))⟩

theorem polynomial_rings_le_lem_176 : IsSumLtPred2 := fun s ζ F R L B a m ρ g h Q la lm hg hh complex_analytic_eq_lem_432 matrixMatrixDef_106 z ⟨x, hx, c⟩ => by
  classical
  haveI := matrix_linear_prop_of_mvpoly_poly_lem_2 hx
  let ξ : Fin a → CombinatoricsGraphNs1064 (MatrixLinearNs1610 ρ a) := fun i => ⟨_, (· i), analyticOnNhd_pi_iff.1 analyticOnNhd_id i, rfl⟩
  let γ : Fin m → CombinatoricsGraphNs1064 (MatrixLinearNs1610 ρ a) := fun i => ⟨_, (g · i), analyticOnNhd_pi_iff.1 hg i, rfl⟩
  let U := Set.range (Sum.elim (fun i => algebraMap ℂ _ (ζ i)) ξ)
  obtain ⟨p, p0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := WittSubspaceNs1056.tower (U := U) (c := ⟨_, h, hh, rfl⟩) (univ.image γ) _ (forall_mem_image.2 fun i _ => by
      obtain ⟨P, a1, a2, a3⟩ := complex_analytic_eq_lem_432 i
      obtain ⟨y, hy, c⟩ := complex_analytic_exists_lem_98 a2 hx
      exact artin_galois_mem_lem_454 (γ := ξ) (complex_analytic_eq_of_mvpoly_poly_lem_36 L B a1 la) (fun i => ⟨.inl i, rfl⟩) (fun i => ⟨.inr i, rfl⟩)
        (fun x => (mvpoly_poly_deriv_lt_lem_32 _ _ _).trans (a3 x x.2)) ⟨y, hy⟩ c)
    (artin_galois_mem_lem_454 (γ := γ) (complex_analytic_eq_of_mvpoly_poly_lem_36 L B matrixMatrixDef_106 lm) (fun i => .inl ⟨.inl i, rfl⟩) (fun i => .inr (mem_image_of_mem γ (mem_univ i)))
      (fun x => z x x.2) ⟨x, hx⟩ c)
  obtain ⟨P, a1, rfl⟩ := (PolynomialRingsNs1632.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 p1 p2).lift (U := mvpolyPolyDef_186 ζ _) (matrix_norm_sum_eq_lem ξ).toRingHom (by
    rintro _ (rfl | ⟨_, ⟨i | i, rfl⟩, rfl⟩)
    exacts [⟨_, ⟨.inr none, rfl⟩, complex_analytic_eq_lem_824 ξ⟩, ⟨_, ⟨.inl i, rfl⟩, poly_eq_lem_366 ξ _⟩, ⟨_, ⟨.inr (some i), rfl⟩, mvpoly_poly_eq_lem_2060 ξ i⟩])
  have mvpoly_poly_eq_lem_1986 : (univ.image γ).card ≤ A 3 (F R) := card_image_le.trans (ArtinGaloisNs2270.IsIdealAbsExistsPred (by simpa using lm.trans (complex_analytic_le_lem_14 L R)))
  have polynomial_rings_eq_lem_4406 := (abs_le_of_mono_lem_12 _ _).trans ((ack_mono_right 6 (lin_indep_iff_of_mvpoly_poly_lem (j := 3) (R := F R) le_rfl (k := 8 * 2 ^ A 3 (F R) + 2 * (univ.image γ).card)
    (by have := (A 3 (F R)).lt_two_pow_self; omega)).1).trans_eq ArtinGaloisNs2270.core_arithmetic_eq_lem_4466.symm)
  refine ⟨P, complex_analytic_eq_lem_196 (R := F R) L a1 (ArtinGaloisNs2270.up (lin_indep_iff_of_mvpoly_poly_lem polynomial_rings_eq_lem_4406 ?_).1), fun e => p0 (e ▸ map_zero _), fun x hx => ?_⟩
  · generalize (ack 5)^[_] _ = k
    have := k.lt_two_pow_self; omega
  · exact (mvpoly_poly_deriv_lt_lem_32 _ _ _).symm.trans ((poly_ne_zero_lem_52 ξ ⟨x, hx⟩ ⟨_, h, hh, rfl⟩).symm.trans ((congrArg _ core_arithmetic_ne_zero_lem_70).trans (map_zero _)))

theorem complex_analytic_prop_of_analytic_lem_18 (L : PolynomialRingsNs1454 ζ F) (B : ContainsSpecialLinear R) {g : V a → V r} {h : V a → ℂ} (la : a ≤ R) (primeDef_224 : r ≤ R) (hg : AnalyticOnNhd ℂ g (MatrixLinearNs1610 ρ a))
    (hh : AnalyticOnNhd ℂ h (MatrixLinearNs1610 ρ a)) (complex_analytic_eq_lem_432 : ∀ i, CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 ρ a) (g · i)) (z : (MatrixLinearNs1610 ρ a).Nonempty → ∃ Q, PolynomialRingsNs1074 ζ R Q ∧
      (∀ x ∈ MatrixLinearNs1610 ρ a, (convex_measure_eq_lem_120 Q (g x)).eval (h x) = 0) ∧ ∃ x ∈ MatrixLinearNs1610 ρ a, convex_measure_eq_lem_120 Q (g x) ≠ 0) : CoreArithmeticNs3388 ζ (F (F R)) (MatrixLinearNs1610 ρ a) h := by
  rcases (MatrixLinearNs1610 ρ a).eq_empty_or_nonempty with e | e
  · exact ⟨1, complex_analytic_eq_lem_196 L .one (Nat.zero_le _), one_ne_zero, by simp [e]⟩
  · obtain ⟨Q, a1, a2, a3⟩ := z e
    exact polynomial_rings_le_lem_176 s ζ F R L B a r ρ g h Q la primeDef_224 hg hh complex_analytic_eq_lem_432 a1 a2 a3

theorem shift {S Y : Set (V r)} (o : IsOpen S) (u : Y ⊆ S) (y : Y.Nonempty) {f : V r → ℂ} (hf : ∀ x ∈ S, ContinuousAt f x)
    (h : PolynomialRingsNs1632 (mvpolyPolyDef_186 ζ _) n Q) (h0 : Q ≠ 0) (z : ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0) :
    ∃ P, PolynomialRingsNs1632 (mvpolyPolyDef_186 ζ _) (8 * 2 ^ (2 ^ n + 3 + n)) P ∧ (∀ p ∈ Y, (convex_measure_eq_lem_120 P p).eval (f p) = 0) ∧ ∃ p ∈ Y, convex_measure_eq_lem_120 P p ≠ 0 := by
  classical
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ : ∃ w : Option (Fin r) → ℕ, (∀ i, w i ≤ 2 ^ n) ∧ eval (fun i => (w i : ℂ)) Q ≠ 0 := by_contra fun c =>
    h0 (eq_zero_of_eval_zero_at_prod_finset Q (fun _ => (range (2 ^ n + 1)).image Nat.cast) (fun i => by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q i).trans h.deg_ne_lem)) fun v core_arithmetic_eq_lem_15176 => by
      choose w abelianHeightsDef_260 complexAnalyticDef_38 using fun i => mem_image.1 (core_arithmetic_eq_lem_15176 i)
      exact by_contra fun e => c ⟨w, fun i => Nat.lt_succ_iff.1 (mem_range.1 (abelianHeightsDef_260 i)), by rwa [funext complexAnalyticDef_38]⟩)
  let Φ : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Option (Fin r)) ℂ) := aeval fun o =>
    o.elim (.C (X none)) fun i => .C (X (some i)) + .X * ((w (some i) : Polynomial _) - .C (X (some i)))
  have e : ∀ (y : ℂ) (p : V r) (t : ℂ) P, ((Φ P).map (eval fun o => o.elim y p)).eval t =
      eval (fun o => o.elim y fun i => p i + t * (w (some i) - p i)) P := fun y p t P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [Φ, Polynomial.algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; cases i <;> simp [Φ]
  have g : ∀ o, ∀ {k}, PolynomialRingsNs1632 (IsCoeffNatDegLePred6 (mvpolyPolyDef_186 ζ (Option (Fin r)))) k (.C (X o)) := fun o _ => .gen (.inr ⟨_, ⟨.inr o, rfl⟩, rfl⟩)
  have d := (h.map Φ.toRingHom (W := IsCoeffNatDegLePred6 (mvpolyPolyDef_186 ζ _)) (m := 2 ^ n + 3) (by
    rintro _ ⟨i | _ | i, rfl⟩
    · exact .gen (.inr ⟨_, ⟨.inl i, rfl⟩, by simp [Φ, Polynomial.algebraMap_apply]⟩)
    · simpa [Φ] using g none
    · simpa [Φ] using (g (some i)).add (.mul (.gen (.inl rfl)) (((PolynomialRingsNs1632.polynomial_rings_eq_of_mvpoly_poly_lem_4 _).mono (abelianHeightsDef_260 (some i))).core_arithmetic_prop_lem_12 (g (some i)))))).coeff_eq_lem_6
  have ex : ∃ k, ∃ p ∈ Y, convex_measure_eq_lem_120 ((Φ Q).coeff k) p ≠ 0 := by_contra fun c => complexAnalyticDef_38 (by
    obtain ⟨p, hp⟩ := y
    have := e (w none) p 1 Q
    rw [show (Φ Q).map _ = 0 from Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, ← mvpoly_poly_deriv_lt_lem_32, show convex_measure_eq_lem_120 _ p = 0 from by_contra fun e => c ⟨k, p, hp, e⟩]; simp, Polynomial.eval_zero] at this
    exact (congrArg (eval · Q) (funext fun o => by cases o <;> simp)).trans this.symm)
  refine ⟨_, d.2 _, fun p hp => ?_, Nat.find_spec ex⟩
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (Option (Fin r)) ℂ), ∀ j, W.coeff j = (Φ Q).coeff (j + Nat.find ex) := by
    induction Nat.find ex with
    | zero => exact ⟨_, fun _ => rfl⟩
    | succ k ih => exact ih.elim fun W h => ⟨W.divX, fun j => by rw [Polynomial.coeff_divX, h, add_right_comm, add_assoc]⟩
  let l : ℂ → V r := fun t i => p i + t * (w (some i) - p i)
  have convexMeasureDef_642 : l 0 = p := funext fun i => by simp [l]
  have l1 : Continuous l := by fun_prop
  have c1 : ContinuousAt (fun t => (W.map (eval fun o => o.elim (f (l t)) p)).eval t) 0 := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, ← mvpoly_poly_deriv_lt_lem_32]
    exact tendsto_finset_sum _ fun j _ => ContinuousAt.mul
      ((Polynomial.continuous _).continuousAt.comp ((hf p (u hp)).comp_of_eq l1.continuousAt convexMeasureDef_642)) (by fun_prop)
  have c2 := tendsto_nhds_unique (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds (x := (0 : ℂ)).congr' (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((o.preimage l1).mem_nhds (show l 0 ∈ S from convexMeasureDef_642 ▸ u hp))] with t t0 ht
    have := (e (f (l t)) p t Q).trans (z _ ht)
    rw [show (Φ Q).map _ = .X ^ Nat.find ex * W.map (eval fun o => o.elim (f (l t)) p) from Polynomial.ext fun k => by
      rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_map, Polynomial.coeff_map, hW]
      split_ifs with c
      · rw [Nat.sub_add_cancel c]
      · rw [← mvpoly_poly_deriv_lt_lem_32, show convex_measure_eq_lem_120 _ p = 0 from by_contra fun e => Nat.find_min ex (not_le.1 c) ⟨p, hp, e⟩, Polynomial.eval_zero],
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ t0)).symm))
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hW, zero_add, convexMeasureDef_642, ← mvpoly_poly_deriv_lt_lem_32] at c2
  exact c2

theorem complex_analytic_prop_of_analytic_deriv_lem [Fintype κ] (u : κ → V a → ℂ) {φ : V a → V r} (lc : Fintype.card κ ≤ R) (la : a ≤ R) (primeDef_224 : r ≤ R)
    (matrix_linear_eq_lem_6810 : ∀ i, AnalyticOnNhd ℂ (u i) (MatrixLinearNs1610 ρ a) ∧ CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 ρ a) (u i)) (pl : ∀ m (f : V a → V m), (∀ i, CoreArithmeticNs226 1 (MatrixLinearNs1610 ρ a) f (u i)) →
      ∀ j i, CoreArithmeticNs226 R (MatrixLinearNs1610 ρ a) f fun x => fderiv ℂ (u i) x (Pi.single j 1)) (e : ∀ k, ∃ i, ∀ x ∈ MatrixLinearNs1610 ρ a, φ x k = u i x) : ArtinGaloisNs144 ζ R ρ φ :=
  ⟨la, primeDef_224, _, lc, fun x i => u ((Fintype.equivFin κ).symm i) x, .convexMeasureDef_16 fun i => ⟨(matrix_linear_eq_lem_6810 _).1, fun j => pl _ _
    (fun i => .matrix_linear_prop_lem_36 ⟨Fintype.equivFin κ i, by simp⟩) j _⟩, fun _ => (matrix_linear_eq_lem_6810 _).2, fun k => (e k).elim fun i e => ⟨Fintype.equivFin κ i, by simpa using e⟩⟩
theorem core_arithmetic_eq_lem_15082 {f : V a → V m} {f' : V a → V r} {g : V a → ℂ} (n : PolynomialRingsNs1072 R (MatrixLinearNs1610 ρ a) f) (h : ∀ i, CoreArithmeticNs226 1 (MatrixLinearNs1610 ρ a) f' (f · i))
    (k : CoreArithmeticNs226 1 (MatrixLinearNs1610 ρ a) f g) (j : Fin a) : CoreArithmeticNs226 (1 + R) (MatrixLinearNs1610 ρ a) f' fun x => fderiv ℂ g x (Pi.single j 1) :=
  ((k.deriv_sum_eq_of_coeff_lem norm_abs_ne_zero_lem_10 n j).comp h).mono (mul_one _).le

theorem val_mem_lem : IsMatrixLinearEqPred1446 := fun s ζ F R L B a r ρ φ H => by
  have l1 := complex_analytic_le_lem_14 L R
  have sqrtNormIntegralDef := l1.trans (complex_analytic_le_lem_14 L _)
  have core_arithmetic_le_lem_1308 := (complex_analytic_le_lem_14 L (F (F R))).trans (complex_analytic_le_lem_14 L _)
  have core_arithmetic_le_lem_2090 : ∀ k ≤ 32 * 2 ^ A 3 (F R), k ≤ F^[4] R := fun k h => ((ArtinGaloisNs2270.up (lin_indep_iff_of_mvpoly_poly_lem le_rfl h).1).trans (L.matrixLinearDef_1292.le _)).trans core_arithmetic_le_lem_1308
  have core_arithmetic_le_lem_6338 : R < 2 ^ A 3 (F R) := (ArtinGaloisNs2270.IsIdealAbsExistsPred l1).trans_lt Nat.lt_two_pow_self
  have core_arithmetic_le_lem_4034 := (A 3 (F R)).lt_two_pow_self
  have matrix_linear_eq_lem_6810 := H.matrix_linear_eq_lem_6810
  have complex_analytic_eq_lem_432 := H.complex_analytic_eq_lem_432
  refine ⟨matrix_linear_eq_lem_6810, fun _ _ => H.mono, fun a' ρ' ψ K u => ?_, fun r' φ' K => ?_, fun r' primeDef_224 h Q absSumDef_22 q => ?_⟩ <;>
    obtain ⟨la, h_step_hyp_18428, m, lm, f, n, g, e⟩ := H
  · have h_eq_hyp_7766 := K.matrix_linear_eq_lem_6810
    have h_step_hyp_46078 := K.complex_analytic_eq_lem_432
    obtain ⟨la', -, m', h_step_hyp_27040, f', n', g', e'⟩ := K
    have c := analyticOnNhd_pi_iff.1 (n.1.comp h_eq_hyp_7766 u)
    refine complex_analytic_prop_of_analytic_deriv_lem (Sum.elim (fun i w => f (ψ w) i) fun i w => f' w i) (core_arithmetic_le_lem_2090 _ (by simp; omega)) (core_arithmetic_le_lem_2090 _ (by omega)) (core_arithmetic_le_lem_2090 _ (by omega))
      ?_ (fun _ f₁ p j => ?_) fun k => (e k).elim fun i e => ⟨.inl i, fun x hx => e _ (u hx)⟩
    · rintro (i | i)
      · refine ⟨c i, complex_analytic_prop_of_analytic_lem_18 L (B.trans sqrtNormIntegralDef) (la'.trans sqrtNormIntegralDef) (la.trans sqrtNormIntegralDef) h_eq_hyp_7766 (c i)
          (fun i => (h_step_hyp_46078 i).mono sqrtNormIntegralDef subset_rfl fun _ _ => rfl) fun y => ?_⟩
        obtain ⟨Q, a1, a2, a3⟩ := g i
        obtain ⟨P, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, _, ⟨x, hx, rfl⟩, polynomial_rings_eq_lem_3516⟩ := shift norm_abs_ne_zero_lem_10 u.image_subset (y.image ψ)
          (fun x hx => (analyticOnNhd_pi_iff.1 n.1 i x hx).continuousAt) (complex_analytic_eq_of_mvpoly_poly_lem_36 L B a1 la) a2 a3
        exact ⟨P, complex_analytic_eq_lem_196 L mvpoly_poly_eq_lem_1986 (ArtinGaloisNs2270.up (lin_indep_iff_of_mvpoly_poly_lem (lin_indep_iff_of_mvpoly_poly_lem (j := 3) le_rfl (by omega)).1 (Nat.mul_le_mul_right _ (by omega))).1), fun x hx => polynomial_rings_eq_lem_4406 _ ⟨x, hx, rfl⟩, x, hx, polynomial_rings_eq_lem_3516⟩
      · exact ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308) subset_rfl fun _ _ => rfl⟩
    · rintro (i | i)
      · refine ((CoreArithmeticNs226.core_arithmetic_prop_lem_8 univ fun l _ => (core_arithmetic_eq_lem_15082 n' (fun i => p (.inr i)) (.matrix_linear_prop_lem_36 (e' l)) j).mul
          (((n.2 i l).pull u).comp fun i => p (.inl i))).mono (core_arithmetic_le_lem_2090 _ (by omega))).congr fun x hx => ?_
        have d1 := (n.1 _ (u hx)).differentiableAt
        have d2 := (h_eq_hyp_7766 x hx).differentiableAt
        refine (analytic_deriv_eq_of_diff_lem (d1.comp x d2) _ i).symm.trans ?_
        rw [fderiv_comp x d1 d2, ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ ψ x (Pi.single j 1)), map_sum,
          Finset.sum_apply]
        exact sum_congr rfl fun l _ => by rw [map_smul, analytic_deriv_eq_of_diff_lem d2]; rfl
      · exact (core_arithmetic_eq_lem_15082 n' (fun i => p (.inr i)) (.polynomialRingsDef_42 i) j).mono (core_arithmetic_le_lem_2090 _ (by omega))
  · obtain ⟨-, h_finrank_log_le_hyp_6, m', h_step_hyp_27040, f', n', g', e'⟩ := K
    refine complex_analytic_prop_of_analytic_deriv_lem (Sum.elim (fun i w => f w i) fun i w => f' w i) (core_arithmetic_le_lem_2090 _ (by simp; omega)) (core_arithmetic_le_lem_2090 _ (by omega)) (core_arithmetic_le_lem_2090 _ (by omega))
      ?_ (fun _ f₁ p j => ?_) (Fin.addCases (fun k => (e k).elim fun i e => ⟨.inl i, by simpa using e⟩)
        fun k => (e' k).elim fun i e => ⟨.inr i, by simpa using e⟩)
    · rintro (i | i)
      exacts [⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308) subset_rfl fun _ _ => rfl⟩,
        ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308) subset_rfl fun _ _ => rfl⟩]
    · rintro (i | i)
      exacts [(core_arithmetic_eq_lem_15082 n (fun i => p (.inl i)) (.polynomialRingsDef_42 i) j).mono (core_arithmetic_le_lem_2090 _ (by omega)),
        (core_arithmetic_eq_lem_15082 n' (fun i => p (.inr i)) (.polynomialRingsDef_42 i) j).mono (core_arithmetic_le_lem_2090 _ (by omega))]
  · let w : Fin r' → V a → Option (Fin r) → ℂ := fun i x o => o.elim (h x i) (φ x)
    have h_eq_hyp_3712 := analyticOnNhd_pi_iff.1 absSumDef_22
    have matrix_linear_iff_lem_906 : ∀ i, ∀ x ∈ MatrixLinearNs1610 ρ a, ∀ o, AnalyticAt ℂ (w i · o) x := fun i x hx o => by
      cases o
      exacts [h_eq_hyp_3712 i x hx, analyticOnNhd_pi_iff.1 matrix_linear_eq_lem_6810 _ x hx]
    have q0 := fun i => complex_analytic_eq_of_mvpoly_poly_lem_36 L B (q i).1 h_step_hyp_18428
    have core_arithmetic_exists_lem_182 : ∀ i, ∀ x ∈ MatrixLinearNs1610 ρ a, eval (w i x) (pderiv none (Q i)) ≠ 0 := fun i x hx => by
      have := ((q i).2 x hx).2
      rwa [mvpoly_poly_deriv_exists_lem_22, mvpoly_poly_deriv_lt_lem_32] at this
    have abelian_heights_le_lem_112 : ∀ i, AnalyticOnNhd ℂ (fun x => (eval (w i x) (pderiv none (Q i)))⁻¹) (MatrixLinearNs1610 ρ a) := fun i x hx =>
      (mvpoly_poly_eq_lem_680 (matrix_linear_iff_lem_906 i x hx) _).inv (core_arithmetic_exists_lem_182 i x hx)
    have polyDef_88 : ∀ i, CoreArithmeticNs3388 ζ (F (F R)) (MatrixLinearNs1610 ρ a) (h · i) := fun i => complex_analytic_prop_of_analytic_lem_18 L B la h_step_hyp_18428 matrix_linear_eq_lem_6810 (h_eq_hyp_3712 i) complex_analytic_eq_lem_432 fun ⟨x, hx⟩ =>
      ⟨Q i, (q i).1, fun x hx => ((q i).2 x hx).1, x, hx, fun e => ((q i).2 x hx).2 (by rw [e]; simp)⟩
    have fd := fun i x hx P => deriv_sum_eq_of_mvpoly_poly_lem_78 (fun o => (matrix_linear_iff_lem_906 i x hx o).differentiableAt.hasFDerivAt) P
    refine complex_analytic_prop_of_analytic_deriv_lem (Sum.elim (fun i x => f x i) (Sum.elim (fun i x => h x i) fun i x => (eval (w i x) (pderiv none (Q i)))⁻¹))
      (core_arithmetic_le_lem_2090 _ (by simp; omega)) (core_arithmetic_le_lem_2090 _ (by omega)) (core_arithmetic_le_lem_2090 _ (by omega)) ?_ (fun _ f₁ p j => ?_) fun k => ⟨.inr (.inl k), fun _ _ => rfl⟩
    · rintro (i | i | i)
      · exact ⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308) subset_rfl fun _ _ => rfl⟩
      · exact ⟨h_eq_hyp_3712 i, (polyDef_88 i).mono core_arithmetic_le_lem_1308 subset_rfl fun _ _ => rfl⟩
      · have complexAnalyticDef_42 : ∀ x y, (convex_measure_eq_lem_120 (X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1)
            fun k => w i x (_root_.finSuccEquiv r k)).eval y = y * eval (w i x) (pderiv none (Q i)) - 1 := fun x y => by
          rw [mvpoly_poly_deriv_lt_lem_32, map_sub, map_mul, eval_X, eval_rename, map_one]
          exact congrArg (y * eval · _ - 1) (funext fun o => by simp)
        refine ⟨abelian_heights_le_lem_112 i, complex_analytic_prop_of_analytic_lem_18 L (B.trans sqrtNormIntegralDef) (g := fun x k => w i x (_root_.finSuccEquiv r k)) (la.trans sqrtNormIntegralDef)
          ((ArtinGaloisNs2270.up (lin_indep_iff_of_mvpoly_poly_lem (j := 3) le_rfl (by omega)).1).trans (L.matrixLinearDef_1292.le _)) (analyticOnNhd_pi_iff.2 fun k x hx => matrix_linear_iff_lem_906 i x hx _) (abelian_heights_le_lem_112 i)
          (fun k => ?_) fun ⟨x, hx⟩ => ⟨X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1,
            complex_analytic_eq_lem_196 L (((PolynomialRingsNs1632.X none).mul (((q0 i).mvpoly_poly_eq_of_computable_lem none).polynomial_rings_eq_lem_3488
            (rename fun o => some ((_root_.finSuccEquiv r).symm o)).toRingHom ?_)).core_arithmetic_prop_lem_12 .one)
            (ArtinGaloisNs2270.up (lin_indep_iff_of_mvpoly_poly_lem (j := 3) le_rfl (by omega)).1), fun x hx => (complexAnalyticDef_42 x _).trans
              (sub_eq_zero.2 (inv_mul_cancel₀ (core_arithmetic_exists_lem_182 i x hx))), x, hx, fun c => by
                have := (complexAnalyticDef_42 x 0).symm.trans (congrArg (Polynomial.eval 0) c)
                simp at this⟩⟩
        · cases _root_.finSuccEquiv r k
          exacts [polyDef_88 i, (complex_analytic_eq_lem_432 _).mono sqrtNormIntegralDef subset_rfl fun _ _ => rfl]
        · rintro _ ⟨i | i, rfl⟩
          exacts [⟨.inl i, by simp⟩, ⟨.inr (some ((_root_.finSuccEquiv r).symm i)), by simp⟩]
    · have tensorPower : ∀ i o, CoreArithmeticNs226 1 (MatrixLinearNs1610 ρ a) f₁ (w i · o) := fun i o => by
        cases o
        exacts [p (.inr (.inl i)), (CoreArithmeticNs226.matrix_linear_prop_lem_36 (e _)).comp fun i => p (.inl i)]
      have h_eq_hyp_5824 := fun l => core_arithmetic_eq_lem_15082 n (fun i => p (.inl i)) (.matrix_linear_prop_lem_36 (e l)) j
      have absDef_232 : ∀ i, CoreArithmeticNs226 (1 + (2 ^ A 3 (F R) * 1 + (1 + R))) (MatrixLinearNs1610 ρ a) f₁ fun x => fderiv ℂ (h · i) x (Pi.single j 1) := fun i =>
        ((p (.inr (.inr i))).mul (CoreArithmeticNs226.core_arithmetic_prop_lem_8 univ fun l _ => (CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 ((deriv_tot_deg_lt_of_mvpoly_poly_lem _ (some l)).trans (q0 i).deg_ne_lem) (tensorPower i)).mul (h_eq_hyp_5824 l))).mvpoly_poly_eq_lem_14.congr
          fun x hx => by
          have := congrArg (· (Pi.single j 1)) ((fd i x hx (Q i)).unique ((hasFDerivAt_const 0 x).congr_of_eventuallyEq
            (mem_of_superset (norm_abs_ne_zero_lem_10.mem_nhds hx) fun y hy => (mvpoly_poly_deriv_lt_lem_32 _ _ _).symm.trans ((q i).2 y hy).1)))
          simp only [Fintype.sum_option, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply] at this
          rw [← mul_neg]
          exact (eq_inv_mul_iff_mul_eq₀ (core_arithmetic_exists_lem_182 i x hx)).2 (eq_neg_of_add_eq_zero_left this)
      rintro (i | i | i)
      · exact (core_arithmetic_eq_lem_15082 n (fun i => p (.inl i)) (.polynomialRingsDef_42 i) j).mono (core_arithmetic_le_lem_2090 _ (by omega))
      · exact (absDef_232 i).mono (core_arithmetic_le_lem_2090 _ (by omega))
      · refine ((((p (.inr (.inr i))).pow 2).mvpoly_poly_eq_lem_14.mul (CoreArithmeticNs226.core_arithmetic_prop_lem_8 univ fun o _ =>
          (CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 ((deriv_tot_deg_lt_of_mvpoly_poly_lem _ o).trans ((deriv_tot_deg_lt_of_mvpoly_poly_lem _ none).trans (q0 i).deg_ne_lem)) (tensorPower i)).mul
            (g' := fun x => fderiv ℂ (w i · o) x (Pi.single j 1)) (d' := 1 + (2 ^ A 3 (F R) * 1 + (1 + R))) ?_)).mono
              (core_arithmetic_le_lem_2090 _ (by omega))).congr fun x hx => ?_
        · cases o
          exacts [absDef_232 i, (h_eq_hyp_5824 _).mono (by omega)]
        · refine (congrArg (· (Pi.single j 1)) ((hasDerivAt_inv (core_arithmetic_exists_lem_182 i x hx)).comp_hasFDerivAt x (fd i x hx _)).fderiv).trans ?_
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, Sum.elim_inr, inv_pow]

end PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1028
