import Proofs.ArtinGalois.MixedShimuraBoundsFinrankSumLe
import Proofs.ArtinGalois.ArtinGaloisNs1916ConvexMeasureEq
import Proofs.MatrixLinear.MatrixLinearNs1588MatrixLinearEq
import Proofs.ArtinGalois.ZArtinGaloisLe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.PolynomialRings.PolynomialRingsNs1080AbsLe828

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ArtinGaloisNs1916
open MvPolynomial Height PureShimura PureShimura.Z.ConvexMeasureSitesNs PureShimura.Z.MatrixLinearNs466 IntermediateField
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht IsAbelianHeightsExistsPred94 CardStruct log_height_le_lem_88)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796 (absSumDef_22 log_height_le_lem_46 artin_galois_eq_lem_4484 artin_galois_le_lem_400)
open PureShimuraBounds (A PolynomialRingsNs410 PolynomialRingsNs8 ArtinGaloisNs2632 MatrixLinearNs44 ContainsSpecialLinear PolynomialRingsNs712 IsCombinatoricsGraphLePred60 ArtinGaloisNs818 ConvexMeasureSitesNs)
open PureShimuraBounds.ArtinGaloisNs2270 (IsIdealAbsExistsPred IsAbelianHeightsLePred24 ad core_arithmetic_le_lem_90 tensorPower)
section
variable {k : AlgClosureLoc10} [NumberField k] {ι : Type} {s : Finset ι} {H : ℝ} {b : ℕ} {x : k}
theorem log_card_abs_le_lem_2 {f : ι → k} (h : ∀ i ∈ s, absSumDef_22 (f i) ≤ H) : absSumDef_22 (∑ i ∈ s, f i) ≤ s.card * (1 + H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [absSumDef_22]
  | insert a s n ih =>
    rw [Finset.sum_insert n, Finset.card_insert_of_notMem n, Nat.cast_succ]
    linarith [mvpoly_poly_log_height_exists_lem_2 (f a) (∑ i ∈ s, f i), h a (Finset.mem_insert_self _ _), ih fun i m => h i (Finset.mem_insert_of_mem m),
      Real.log_two_lt_d9]
theorem poly_log_height_abs_ne_zero_lem {w : ι → k} (e : ι → ℕ) (h : ∀ i, absSumDef_22 (w i) ≤ H) : absSumDef_22 (∏ i ∈ s, w i ^ e i) ≤ (∑ i ∈ s, e i : ℕ) * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [absSumDef_22]
  | insert a s n ih =>
    rw [Finset.prod_insert n, Finset.sum_insert n, Nat.cast_add, add_mul]
    refine (matrix_linear_eq_lem_4358 _ _).trans (add_le_add ?_ ih)
    rw [absSumDef_22, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h a) (Nat.cast_nonneg _)
theorem artin_galois_le_of_poly_coeff_lem_2 {f : Polynomial k} (linear_recurrence_eq_lem_96 : f ≠ 0) (e : f.eval x = 0) (d : f.natDegree ≤ b) (h : ∀ i, absSumDef_22 (f.coeff i) ≤ H) :
    absSumDef_22 x ≤ b * (1 + 2 * H) := by
  have H0 := (log_height_le_lem_46 _).trans (h 0)
  have a : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 linear_recurrence_eq_lem_96
  rw [Polynomial.eval_eq_sum_range] at e
  generalize f.natDegree = n at a e d
  cases n with
  | zero => exact (a (by simpa using e)).elim
  | succ n =>
    have := div_le_div_of_nonneg_right (OptimalSubvarieties.MatrixLinearNs1842.K.log_height_finrank_le_of_sum_lem_4 (x := x) (n := n) (c := fun i => f.coeff i / f.coeff (n + 1)) (by
      rw [Finset.sum_range_succ] at e
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left e, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (convex_measure_eq_zero_lem_18 (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ convex_measure_eq_zero_lem_18.ne', Finset.sum_div] at this
    refine (this.trans (add_le_add (mul_le_of_le_one_right n.cast_nonneg (by linarith [Real.log_two_lt_d9]))
      (Finset.sum_le_card_nsmul _ _ (H + H) fun i _ => (log_height_log_le_lem_14 _ _).trans (add_le_add (h _) (h _))))).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) (by linarith)))
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    linarith
theorem artin_galois_le_of_abs_lem {n : ℤ} (h : |n| ≤ b) : absSumDef_22 (n : k) ≤ b := by
  have a : ∀ m : ℕ, absSumDef_22 (m : k) ≤ m := fun m => by
    simpa using log_card_abs_le_lem_2 (k := k) (s := Finset.range m) (f := fun _ => 1) (H := 0) fun _ _ => by simp [absSumDef_22]
  refine le_trans ?_ ((a n.natAbs).trans (Nat.cast_le.2 (Nat.cast_le.1 ((Int.natCast_natAbs n).trans_le h))))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [absSumDef_22, logHeight₁_neg]
theorem artin_galois_le_lem_430 (h : PolynomialRingsNs410 b (x : ℂ)) : absSumDef_22 x ≤ b * (1 + 2 * b) := by
  obtain ⟨P, p, d, c, e⟩ := h
  exact artin_galois_le_of_poly_coeff_lem_2 ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ k) Int.cast_injective).2 p) ((Polynomial.eval_map_algebraMap _ _).trans
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x P).symm.trans e))) (Polynomial.natDegree_map_le.trans d)
    fun i => by rw [Polynomial.coeff_map]; exact artin_galois_le_of_abs_lem (c i)
theorem artin_galois_le_of_card_lem_4 [Fintype ι] (matrix_linear_le_lem_2338 : ∀ z : ℂ, PolynomialRingsNs410 b z → z ∈ k) {w : ι → k} (c : Fintype.card ι ≤ b) (H0 : 0 ≤ H) (hw : ∀ i, absSumDef_22 (w i) ≤ H)
    (h : ArtinGaloisNs2632 ℂ b (fun i => (w i : ℂ)) (x : ℂ)) : absSumDef_22 x ≤ (b * (1 + 2 * ((b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b)))) : ℕ) * (H + 1) := by
  classical
  have q : ∀ t : ℂ, MatrixLinearNs44.e (K := ℂ) ((fun i => (w i : ℂ)), t) = Sum.elim (fun i : ι × Unit => (w i.1 : ℂ)) fun _ : Unit => t := fun t =>
    funext (by rintro (i | ⟨⟩) <;> rfl)
  obtain ⟨P, ⟨d, p⟩, e, t, n⟩ : ∃ P : MvPolynomial (ι × Unit ⊕ Unit) ℂ, PolynomialRingsNs8 b P ∧ eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => x) P = 0 ∧
      ∃ t, eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P ≠ 0 := (h ()).imp fun P u =>
    ⟨u.1, (congrArg (eval · P) (q x)).symm.trans u.2.1, u.2.2.imp fun t v => (congrArg (eval · P) (q t)).symm.trans_ne v⟩
  have dg : ∀ m ∈ P.support, ∑ i, m (.inl i) + m (.inr ()) ≤ b := fun m u => by
    have := (le_totalDegree u).trans d
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique fun a : Unit => m (.inr a)] at this
  obtain ⟨f, hf⟩ : ∃ f : Polynomial k, f = ∑ m ∈ P.support,
    Polynomial.monomial (m (.inr ())) (⟨P.coeff m, matrix_linear_le_lem_2338 _ (p m)⟩ * ∏ i, w i.1 ^ m (.inl i)) := ⟨_, rfl⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t f = eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P := fun t => by
    rw [hf, map_sum, eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.aeval_monomial, Fintype.prod_sum_type, Fintype.prod_unique, map_mul, map_prod, map_pow, mul_assoc]
    rfl
  have N : (P.support.card : ℝ) ≤ (b + 1) ^ (b + 1) := by
    exact_mod_cast (PureShimuraBounds.PolynomialRingsNs1080.card_supp_le_of_tot_deg_lem_2 d).trans (Nat.pow_le_pow_right b.succ_pos (by simpa using c))
  refine (artin_galois_le_of_poly_coeff_lem_2 (f := f) (b := b) (H := (b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b * H))) (fun z => n (by rw [← ev, z, map_zero]))
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x f).symm.trans ((ev x).trans e)))
    (hf ▸ Polynomial.natDegree_sum_le_of_forall_le _ _ fun m u => (Polynomial.natDegree_monomial_le _).trans (le_add_self.trans (dg m u)))
    fun i => ?_).trans ?_
  · rw [hf, Polynomial.finset_sum_coeff]
    refine (log_card_abs_le_lem_2 fun m u => ?_).trans (mul_le_mul_of_nonneg_right N (by positivity))
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact (matrix_linear_eq_lem_4358 _ _).trans (add_le_add (artin_galois_le_lem_430 (p m)) ((poly_log_height_abs_ne_zero_lem _ fun i => hw _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_self_add.trans (dg m u))) H0)))
    · exact le_of_eq_of_le (by simp [absSumDef_22]) (by positivity : (0 : ℝ) ≤ _)
  push_cast
  have : (0 : ℝ) ≤ b * (H + 2 * ((b + 1) ^ (b + 1) * ((1 + b * (1 + 2 * b)) * H + b))) := by positivity
  generalize ((b : ℝ) + 1) ^ (b + 1) = N at this ⊢
  linarith
end
theorem tensor_liouville_eq_zero_lem_2 {O : ValuationSubring ℂ} (h : ¬ ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) {N : ℕ} (n : 0 < N) : O.valuation (N : ℂ) = 1 := by
  induction N using induction_on_primes with
  | zero => exact n.false.elim
  | one => rw [Nat.cast_one, map_one]
  | prime_mul p a q ih => rw [Nat.cast_mul, map_mul, ih (Nat.pos_of_mul_pos_left n), mul_one,
      ((O.valuation_le_one_iff _).2 (natCast_mem O p)).eq_of_not_lt fun u => h ⟨p, q, u⟩]
attribute [local irreducible] A
open PureShimuraBounds.Z PureShimuraBounds.Z.MatrixLinearNs1588 in
theorem artin_galois_eq_lem_9174 {F : ℕ → ℕ} {S : WittSubspaceNs1120} (g : PolynomialRingsNs712 F) (nm : PureShimuraBounds.ExplicitInequalities F S) (red : PureShimuraBounds.IsArtinGaloisExistsPred504 F) {D : PolynomialRingsNs280} {M R : ℕ} (sd : ArtinGaloisNs818 D R) (l : ConvexMeasureSitesNs M R) :
    PolynomialRingsNs160 (S.C D) (F (F R)) M fun _ : Fin (0 + 1) => 1 := by
  have le : ∀ R, R ≤ F R := fun R => (IsIdealAbsExistsPred le_rfl).trans (g.le R)
  have s2 := matrix_linear_eq_lem_12628 sd (le R)
  have l' : ConvexMeasureSitesNs M (F R) := ⟨l.1, l.2.1, l.2.2.trans (le _)⟩
  have core_arithmetic_le_lem_1308 : ConvexMeasureSitesNs 3 R := ⟨three_pos, dvd_rfl, PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 sd.1⟩
  have z0 : ∀ {R}, ArtinGaloisNs818 D R → PureShimuraBounds.IsArtinGaloisEqPred1018 ℝ R (0 : IsPolynomialRingsEqPred490 D.n ℝ) := fun s _ => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 s.1)
  have zmod_le_lem_104 := nm.nm D M _ sd l
  have convexMeasureDef_106 := nm.nm D 3 _ sd core_arithmetic_le_lem_1308
  obtain ⟨k', -, -, -, h_step_hyp_38630, -⟩ := zmod_le_lem_104.bs
  have dq : H.MatrixLinearNs2350 D 1 1 := ⟨core_arithmetic_eq_lem_15778, fun i j => by rw [Matrix.one_apply]; split_ifs <;> rfl⟩
  refine ⟨⟨⟨l.1, ⟨1, l.2.1, fun _ => ⟨dq, by rwa [inv_one]⟩⟩, fun _ γ u => ⟨γ, core_arithmetic_le_lem_6248 l.2.1 u, by rw [one_mul, mul_one]⟩⟩, rfl⟩,
    ⟨(PureShimuraBounds.ArtinGaloisNs2270.up (ad (j := 2) s2.1 (ad (j := 1) s2.1 (ad (j := 0) s2.1 (IsIdealAbsExistsPred l'.2.2) (IsIdealAbsExistsPred zmod_le_lem_104.r)) (IsIdealAbsExistsPred convexMeasureDef_106.r)) (IsIdealAbsExistsPred s2.2.1.1))).trans (g.le _),
      matrix_linear_le_lem_554 zmod_le_lem_104.ζ (le _), matrix_linear_le_lem_554 convexMeasureDef_106.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
  · rw [matrix_linear_eq_lem_13020]
    exact artin_galois_le_lem_1798 (nm.matrixLinearDef_1292 D D _ 0 M 3 _ sd sd l core_arithmetic_le_lem_1308 (fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      exacts [PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (c := 1) (by exact_mod_cast l.1.trans_le l.2.2) (l.1.trans_le l.2.2), PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 (l.1.trans_le l.2.2)])
      (z0 sd) (witt_subspace_eq_lem_6 core_arithmetic_eq_lem_15778)) (le _)
  · obtain ⟨t, st, t1, hδ⟩ := ((red D _ sd).2.2 M l.1 l.2.2).2 γ (core_arithmetic_exists_lem_1084 hγ fun _ _ => one_dvd _)
    have e : matrixLinearDef_440 (S.C D) M M (submoduleDef_162 γ) = matrixLinearDef_440 (S.C D) M M (submoduleDef_162 t) := funext fun u => propext
      ⟨fun p => by simpa using mvpolyPolyDef_12 h_step_hyp_38630 (inv_mem hδ) p, fun p => by simpa using mvpolyPolyDef_12 h_step_hyp_38630 hδ p⟩
    rw [e, matrix_linear_eq_lem_13020]
    exact nm.matrixLinearDef_1292 D D _ 0 M M _ s2 s2 l' l' (fun i j => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (st i j).1 (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 s2.1)) (z0 s2) (witt_subspace_eq_lem_6 (core_arithmetic_mem_lem_410 t1))
theorem artin_galois_prop_lem_1638 (a : CoreArithmeticStruct268) (deriv_eq_of_has_deriv_lem : Z.IsPrimeValLtPred) (r2 : Z.IsDiscrPrimeValExistsPred2) (fl : PureShimuraBounds.K.IsPolyDiscrFinrankExistsPred2) (matrix_linear_ne_zero_lem_198 : PureShimuraBounds.Z.IsMvpolyPolyTotDegExistsPred44) (matrix_linear_prop_of_prime_lem_14 : PureShimuraBounds.Z.IsValNeZeroPred6) {F : ℕ → ℕ} {S : WittSubspaceNs1120} (g : PolynomialRingsNs712 F)
    (nm : PureShimuraBounds.ExplicitInequalities F S) (red : PureShimuraBounds.IsArtinGaloisExistsPred504 F) : MixedShimuraBounds.IsValExistsPred28 (IsCombinatoricsGraphLePred60 F) S := fun D M R sd l y m k _ η matrix_linear_mem_lem_616 IsMatrixLinearExistsPred624 hη => by
  have CoreArithmeticNs1946 := artin_galois_eq_lem_9174 g nm red sd l
  obtain ⟨M0, LinearRecurrenceNs110, -⟩ := l
  have B : ContainsSpecialLinear (F (F R)) := le_trans sd.1 (PureShimuraBounds.Z.polynomial_rings_le_lem_860 g (j := 0) (k := 2) (by omega) R)
  have N : A 30 (F (F R)) ≤ IsCombinatoricsGraphLePred60 F R := (PureShimuraBounds.Z.artin_galois_le_lem_1810 g 4 2 R (by omega)).trans (PureShimuraBounds.Z.polynomial_rings_le_lem_860 g (by omega) R)
  generalize IsCombinatoricsGraphLePred60 F R = Z at N ⊢
  generalize F (F R) = b at CoreArithmeticNs1946 B N
  generalize S.C D = C at η matrix_linear_mem_lem_616 IsMatrixLinearExistsPred624 hη CoreArithmeticNs1946 ⊢
  have sz := CoreArithmeticNs1946.sz.1
  obtain ⟨-, -, ζ, -, IsPolynomialRingsIffPred36, e, -, W⟩ := fl (A 7 b) {z | PolynomialRingsNs410 (A 7 b) z} (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) fun _ => id
  rw [← e] at W
  haveI := adjoin.finiteDimensional (IsPolynomialRingsIffPred36.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace e : ∀ z : ℂ, PolynomialRingsNs410 (A 7 b) z → z ∈ ℚ⟮ζ⟯ := fun z h => e.ge (subset_adjoin _ _ h)
  refine ⟨?_, fun y' m' O v ⟨σ, s, sum_eq_lem_1098⟩ => ?_⟩
  · have u : ∀ i, IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y) i ∈ k := fun i => artin_galois_mem_lem_684 a.G k fun σ s => (congrFun (ideal_prime_eq_zero_lem C M0 LinearRecurrenceNs110 (s _ matrix_linear_mem_lem_616) (s _ IsMatrixLinearExistsPred624) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    obtain ⟨ξ, hξ⟩ : ∃ ξ : _ → k, ∀ i, (ξ i : ℂ) = IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y) i := ⟨fun i => ⟨_, u i⟩, fun _ => rfl⟩
    refine ⟨ξ, ⟨⟨m, inferInstance, matrix_linear_mem_lem_616, fun i j => u (i, j)⟩, hξ⟩, ?_⟩
    obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_3516 C).model.ne y m)
    obtain ⟨k', _, le, z⟩ : ∃ (k' : AlgClosureLoc10) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' := ⟨_, OptimalSubvarieties.MatrixLinearNs1842.artin_galois_prop_lem_2656 k (η := fun _ : Unit => ζ)
      fun _ => (IsPolynomialRingsIffPred36.tower_top (A := ℚ)).isAlgebraic, le_sup_left, OptimalSubvarieties.MatrixLinearNs1842.artin_galois_le_lem_1782 k (fun _ : Unit => ζ) ()⟩
    have h0 := log_height_le_lem_88 ξ
    have MatrixLinearNs1352 := PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 7) B
    have o : ∀ {j}, 1 ≤ A j (A 7 b) := IsAbelianHeightsLePred24 MatrixLinearNs1352 (by decide)
    have t : ∀ {j}, 2 ≤ A j (A 7 b) := IsAbelianHeightsLePred24 MatrixLinearNs1352 (by decide)
    have i : ∀ {j}, A 7 b ≤ A j (A 7 b) := IsIdealAbsExistsPred le_rfl
    have r : ∀ {j}, C.r M ≤ A j (A 7 b) := IsIdealAbsExistsPred (IsIdealAbsExistsPred (by omega))
    have n := (core_arithmetic_le_lem_90 (j := 9) MatrixLinearNs1352 (core_arithmetic_le_lem_90 (j := 8) MatrixLinearNs1352 r r) (core_arithmetic_le_lem_90 (j := 8) MatrixLinearNs1352 i (ad (j := 7) MatrixLinearNs1352 o (core_arithmetic_le_lem_90 (j := 6) MatrixLinearNs1352 t (core_arithmetic_le_lem_90 (j := 5) MatrixLinearNs1352
      (tensorPower (j := 4) MatrixLinearNs1352 (ad (j := 3) MatrixLinearNs1352 i o) (ad (j := 3) MatrixLinearNs1352 i o)) (ad (j := 4) MatrixLinearNs1352 o (ad (j := 3) MatrixLinearNs1352 (core_arithmetic_le_lem_90 (j := 2) MatrixLinearNs1352 i (ad (j := 1) MatrixLinearNs1352 o
        (core_arithmetic_le_lem_90 (j := 0) MatrixLinearNs1352 t i))) i))))))).trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans ((PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)).trans N))
    have hw : ∀ i, absSumDef_22 (⟨_, le (ξ (i, c₁)).2⟩ : k') ≤ ht ξ := fun i =>
      (artin_galois_eq_lem_4484 a.h0 (x := (⟨_, le (ξ (i, c₁)).2⟩ : k')) (x' := ξ (i, c₁)) rfl).trans_le (artin_galois_le_lem_400 ξ (i, c₁))
    have rr : ∀ j, ArtinGaloisNs2632 ℂ (A 7 b) (fun i => (ξ (i, c₁) : ℂ)) (η j : ℂ) := fun j => by
      simp only [hη, hξ]
      exact (matrix_linear_ne_zero_lem_198 D C b M _ _ B CoreArithmeticNs1946 c₁).2 y m n₁ j.2 (.inl j.1)
    have := fun j => (artin_galois_eq_lem_4484 a.h0 (x := η j) (x' := (⟨_, le (η j).2⟩ : k')) rfl).trans_le (artin_galois_le_of_card_lem_4
      (fun t h => adjoin_simple_le_iff.2 z (e t h)) ((Fintype.card_fin _).trans_le (IsIdealAbsExistsPred (by omega))) h0 hw (rr j))
    refine (OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796.finrank_lt_lem_86 η).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun j _ => this j).trans ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 n) (by linarith)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ p : ℕ, p.Prime → O.valuation (p : ℂ) < 1 → A 30 b < p := fun p q u =>
    not_le.1 fun l => u.ne (val_eq_lem_110 O (Nat.dvd_factorial q.pos (l.trans N)) v)
  have fx : ∀ z ∈ ℚ⟮ζ⟯, σ z = z := by
    by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
    · obtain ⟨p, q, u⟩ := h
      exact fun z w => by_contra fun n => (matrix_linear_mem_of_mvpoly_poly_lem_134 p q u).not_ge ((Nat.cast_le.1 ((Int.le_of_dvd (abs_pos.2 (NumberField.discr_ne_zero _))
        ((dvd_abs _ _).2 (r2 _ p O σ q u s ⟨z, w, n⟩))).trans W.2)).trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))))
    · obtain ⟨N', WittSubspaceWeightNs10, polynomial_rings_eventually_lem_36⟩ := OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs88.polynomial_rings_eventually_lem_36 ℚ⟮ζ⟯
      exact polynomial_rings_eventually_lem_36 O σ (tensor_liouville_eq_zero_lem_2 h WittSubspaceWeightNs10) s
  refine ⟨⟨σ, s, ideal_prime_eq_zero_lem C M0 LinearRecurrenceNs110 (fx _ (e _ (PureShimuraBounds.Z.matrix_linear_le_lem_554 CoreArithmeticNs1946.sz.2.2 (IsIdealAbsExistsPred le_rfl)))) (fx _ (e _ (PureShimuraBounds.Z.matrix_linear_le_lem_554 CoreArithmeticNs1946.sz.2.1 (IsIdealAbsExistsPred le_rfl)))) m m' sum_eq_lem_1098⟩, ?_⟩
  rintro nb ⟨γ, hγ, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := combinatorics_graph_exists_lem_178 O ((C.base M M0 LinearRecurrenceNs110).1.model.ne x m)
  have matrix_linear_le_lem_2088 : C.θ M (arithmeticAction γ x) t ≠ 0 := fun u => by simpa [IsMvpolyPolyCoeffNeZeroPred, u, t1] using congrFun sum_eq_lem_1098 (t, t)
  have matrix_linear_lt_lem_352 : ∀ i, linear_recurrence_le_lem (C.θ M) t x i ∈ O ∧ O.valuation (linear_recurrence_le_lem (C.θ M) t (arithmeticAction γ x) i - linear_recurrence_le_lem (C.θ M) t x i) < 1 := fun i => ⟨t2 i, by
    rw [show linear_recurrence_le_lem (C.θ M) t (arithmeticAction γ x) i = _ from congrFun sum_eq_lem_1098 (i, t)]
    exact s _ (hη (i, t) ▸ isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)⟩
  refine ⟨γ, ?_, x, rfl, rfl⟩
  by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, q, u⟩ := h
    exact matrix_linear_prop_of_prime_lem_14 D C b M _ _ B CoreArithmeticNs1946 p q (matrix_linear_mem_of_mvpoly_poly_lem_134 p q u) O u x m γ hγ t nb t1 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352
  · obtain ⟨N', WittSubspaceWeightNs10, hN⟩ := deriv_eq_of_has_deriv_lem D C M M0 LinearRecurrenceNs110
    exact hN x m γ hγ O t (tensor_liouville_eq_zero_lem_2 h WittSubspaceWeightNs10) nb t1 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352
end MixedShimura.ArtinGaloisNs1916
