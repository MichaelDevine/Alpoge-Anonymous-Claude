import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.PolynomialRings.ConvexMeasureSitesNsEq110
import Proofs.TensorLiouville.MatrixLinearNs466WittSubspaceEq
import Proofs.ArtinGalois.MatrixLinearNs1842Mono
import Proofs.ArtinGalois.MatrixLinearNs796ProdEqSum
import Proofs.AbelianHeights.KCoeffDvd14
import Proofs.MatrixLinear.Count2AbelianHeightsNs112

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ArtinGaloisNs1916
open Filter MvPolynomial Height PureShimura PureShimura.Z.ConvexMeasureSitesNs PureShimura.Z.MatrixLinearNs466
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht IsAbelianHeightsExistsPred94 CardStruct artin_galois_eq_lem_1958 artin_galois_iff_lem_850 matrix_linear_eq_lem_8806 log_height_le_lem_88)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796 (absSumDef_22 log_height_le_lem_46 artin_galois_eq_lem_4484 artin_galois_le_lem_400)
variable {κ : Type} [Fintype κ]

section
variable {k : AlgClosureLoc10} [NumberField k] (x y : k)
theorem convex_measure_eq_zero_lem_18 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem matrix_linear_eq_lem_4358 : absSumDef_22 (x * y) ≤ absSumDef_22 x + absSumDef_22 y := (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) convex_measure_eq_zero_lem_18.le).trans_eq (add_div _ _ _)
theorem log_height_log_le_lem_14 : absSumDef_22 (x / y) ≤ absSumDef_22 x + absSumDef_22 y := by
  rw [div_eq_mul_inv]
  exact (matrix_linear_eq_lem_4358 _ _).trans_eq (by simp only [absSumDef_22, logHeight₁_inv])
theorem mvpoly_poly_log_height_exists_lem_2 : absSumDef_22 (x + y) ≤ Real.log 2 + absSumDef_22 x + absSumDef_22 y := (div_le_div_of_nonneg_right (logHeight₁_add_le x y) convex_measure_eq_zero_lem_18.le).trans_eq (by
  rw [NumberField.totalWeight_eq_finrank, add_div, add_div, mul_div_cancel_left₀ _ convex_measure_eq_zero_lem_18.ne']; rfl)
end
theorem card_le_of_mvpoly_poly_lem_32 (h0 : CardStruct) (P : MvPolynomial κ ℚ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : AlgClosureLoc10) [NumberField k] (w : κ → k),
    absSumDef_22 (aeval w P) ≤ c * (ht w + 1) := by
  have l := Real.log_nonneg one_le_two
  induction P using MvPolynomial.induction_on with
  | C q =>
    haveI : NumberField (⊥ : AlgClosureLoc10) := {}
    refine ⟨absSumDef_22 (q : (⊥ : AlgClosureLoc10)), log_height_le_lem_46 _, fun k _ w => (artin_galois_eq_lem_4484 h0 (by simp)).trans_le (le_mul_of_one_le_right (log_height_le_lem_46 _) ?_)⟩
    linarith [log_height_le_lem_88 w]
  | add p q hp hq =>
    obtain ⟨⟨c, c0, hp⟩, c', c1, hq⟩ := And.intro hp hq
    refine ⟨Real.log 2 + c + c', by linarith, fun k _ w => ?_⟩
    rw [map_add]
    nlinarith [mvpoly_poly_log_height_exists_lem_2 (aeval w p) (aeval w q), hp k w, hq k w, log_height_le_lem_88 w]
  | mul_X p i hp =>
    obtain ⟨c, c0, hp⟩ := hp
    refine ⟨c + 1, by linarith, fun k _ w => ?_⟩
    rw [map_mul, aeval_X]
    linarith [matrix_linear_eq_lem_4358 (aeval w p) (w i), hp k w, artin_galois_le_lem_400 w i]
theorem sum_ne_zero_of_mvpoly_poly_lem (h0 : CardStruct) (A : ℕ → MvPolynomial κ ℚ) (n : ℕ) : ∃ c : ℝ, ∀ (k : AlgClosureLoc10) [NumberField k] (w : κ → k) (x : k),
    aeval w (A n) ≠ 0 → ∑ i ∈ Finset.range (n + 1), aeval w (A i) * x ^ i = 0 → absSumDef_22 x ≤ c * (ht w + 1) := by
  choose c c0 hc using fun i => card_le_of_mvpoly_poly_lem_32 h0 (A i)
  cases n with
  | zero => exact ⟨0, fun k _ w x a b => (a (by simpa using b)).elim⟩
  | succ n =>
    refine ⟨n * Real.log 2 + ∑ i ∈ Finset.range (n + 1), (c i + c (n + 1)), fun k _ w x a b => ?_⟩
    have := div_le_div_of_nonneg_right (OptimalSubvarieties.MatrixLinearNs1842.K.log_height_finrank_le_of_sum_lem_4 (x := x) (n := n) (c := fun i => aeval w (A i) / aeval w (A (n + 1))) (by
      rw [Finset.sum_range_succ] at b
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left b, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (convex_measure_eq_zero_lem_18 (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ convex_measure_eq_zero_lem_18.ne', Finset.sum_div] at this
    rw [add_mul, Finset.sum_mul]
    exact this.trans (add_le_add (le_mul_of_one_le_right (mul_nonneg n.cast_nonneg (Real.log_nonneg one_le_two))
      (by linarith [log_height_le_lem_88 w])) (Finset.sum_le_sum fun i _ => (log_height_log_le_lem_14 _ _).trans
        ((add_le_add (hc i k w) (hc _ k w)).trans_eq (add_mul _ _ _).symm)))

theorem artin_galois_mem_lem_684 (G : OptimalSubvarieties.PolynomialRingsStruct232) (k : AlgClosureLoc10) [NumberField k] {t : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → σ t = t) : t ∈ k := by
  have al : ∀ a ∈ k, IsAlgebraic ℚ a := fun a m => IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : k))
  have a1 : IsAlgebraic k t := (G.f.val_fld_6430 k.toSubfield (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_1080 _ al)).2.1 t
    ((Set.countable_singleton t).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have a2 : ∀ _ : Unit, IsAlgebraic ℚ t := fun _ => a1.restrictScalars ℚ
  have := OptimalSubvarieties.MatrixLinearNs1842.artin_galois_prop_lem_2656 k a2
  have a3 := OptimalSubvarieties.MatrixLinearNs1842.mvpoly_poly_tot_deg_iff_lem_8 (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_3544 G.f.val_fld_3218) k a2 (c := 1) ((Set.ncard_le_ncard (t := {fun _ => t})
    (by rintro _ ⟨σ, s, e⟩; exact e.trans (funext fun _ => h σ s))).trans_eq (Set.ncard_singleton _))
  exact (IntermediateField.eq_of_le_of_finrank_le le_sup_left (a3.trans_eq (one_mul _))).ge (OptimalSubvarieties.MatrixLinearNs1842.artin_galois_le_lem_1782 k _ ())

variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {M : ℕ} (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M)
include LinearRecurrenceNs110 in
theorem core_arithmetic_le_lem_6248 : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 := fun _ g => core_arithmetic_exists_lem_1084 g fun i j => (Int.natCast_dvd_natCast.2 LinearRecurrenceNs110).trans (core_arithmetic_mem_lem_1012 g i j)
include M0 LinearRecurrenceNs110
theorem ideal_prime_eq_zero_lem {σ : ℂ ≃+* ℂ} (matrix_linear_mem_lem_616 : σ (C.ζ 3) = C.ζ 3) (IsMatrixLinearExistsPred624 : σ (C.ζ M) = C.ζ M) {y y' : IsPolynomialRingsEqPred490 D.n ℝ} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (e : IsMvpolyPolyCoeffNeZeroPred (C.θ M y') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (C.θ M y) i)) : IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y) i) := by
  obtain ⟨x, u, a, b⟩ := (C.ex M σ M0 LinearRecurrenceNs110 IsMatrixLinearExistsPred624).1 y m
  have c := (C.ex M σ M0 LinearRecurrenceNs110 IsMatrixLinearExistsPred624).2 _ _ _ a b
  have B := (C.base M M0 LinearRecurrenceNs110).1
  obtain ⟨γ, g, rfl⟩ := (B.sep x c.2.1 y' m').1 (artin_galois_iff_lem_850 (B.model.ne x c.2.1) (e.trans (matrix_linear_eq_lem_8806 c).symm))
  rw [artin_galois_eq_lem_1958 (core_arithmetic_prop_lem_226 (polynomial_rings_eq_lem_3516 C) (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 g) c.2.1), matrix_linear_eq_lem_8806 ((C.ex 3 σ three_pos dvd_rfl matrix_linear_mem_lem_616).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1)]

theorem artin_galois_le_lem_898 (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) (core_arithmetic_eq_of_matrix_lem_476 : Z.CoreArithmeticNs2850) : ∃ c : ℝ, ∀ y (k : AlgClosureLoc10) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k) ξ,
    (∀ i, (η i : ℂ) = IsMvpolyPolyCoeffNeZeroPred (C.θ M y) i) → IsArtinGaloisEqPred1890 C y k ξ → ht η ≤ c * (ht ξ + 1) := by
  classical
  by_contra h
  simp only [not_exists, not_forall] at h
  choose y k sum_exists_of_lin_indep_lem η ξ hη hξ h using fun m : ℕ => h m
  have B := (C.base M M0 LinearRecurrenceNs110).1
  have m := fun m => (hξ m).1.1
  obtain ⟨⟨c₀, c₁, T⟩, n⟩ := Ultrafilter.eventually_exists_iff.1 (show ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      ∃ p : _ × _ × _, C.θ M (y j) p.1 ≠ 0 ∧ C.θ 3 (y j) p.2.1 ≠ 0 ∧ p.2.2 ∈ C.𝒯 M ∧ ∏ i ∈ p.2.2, C.θ M (y j) i ≠ 0 from
    .of_forall fun j =>
      let ⟨c₀, u⟩ := Function.ne_iff.1 (B.model.ne _ (m j))
      let ⟨c₁, v⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_3516 C).model.ne _ (m j))
      let ⟨T, w⟩ := B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (m j)
      ⟨(c₀, c₁, T), u, v, w⟩)
  obtain ⟨s, Q, hQ⟩ := MatrixLinearNs2372.Count2.mvpoly_poly_iff_lem_98 {P : MvPolynomial (Fin (C.r M) ⊕ Fin (C.r 3)) ℂ | ∀ e, (∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧
    e ∘ .inl = linear_recurrence_le_lem (C.θ M) c₀ x ∧ e ∘ .inr = linear_recurrence_le_lem (C.θ 3) c₁ (H.matrix_linear_eq_lem_120 D 1 x)) → eval e P = 0}
  obtain ⟨z, l⟩ := (a.k.val_fld_2644 _ (Subfield.closure (Set.range fun p : _ × _ => (Q p.1).coeff p.2)) (hyperfilter ℕ)
    (fun j => Sum.elim (linear_recurrence_le_lem (C.θ M) c₀ (y j)) (linear_recurrence_le_lem (C.θ 3) c₁ (y j))) (Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.countable_range _).le_aleph0 le_rfl)))).1
  have zc := (hQ z).1 fun i => (l _ fun d => Subfield.subset_closure ⟨(i, d), rfl⟩).2 (n.mono fun j u =>
    (hQ _).2 (fun P v => v _ ⟨_, m j, u.1, rfl, by rw [submodule_eq_lem_66]; rfl⟩) i)
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := artin_galois_exists_of_abs_prod_lem B (c₀ := c₀) (MatrixLinearNs332.map zc .inl fun e ⟨x, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, _⟩ => ⟨x, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩)
    ⟨T, n.exists.elim fun _ u => u.2.2.1, (prod_le_of_card_lem_2 l T .inl).2 (n.mono fun j u => Finset.prod_ne_zero_iff.2 fun i hi =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 u.2.2.2 i hi) u.1)⟩
  have matrix_linear_le_lem_512 := artin_galois_eq_of_abs_lem_20 b.cone (b.norm_exists_lem_134 D).choose core_arithmetic_eq_lem_15778 (fun γ g => ⟨γ, core_arithmetic_le_lem_6248 LinearRecurrenceNs110 g, by rw [one_mul, mul_one]⟩) C M0 LinearRecurrenceNs110 zc p1 p2 core_arithmetic_ne_zero_lem_70
  rw [submodule_eq_lem_66] at matrix_linear_le_lem_512
  have core_arithmetic_iff_lem_736 : C.θ 3 p c₁ ≠ 0 := fun e => by
    simpa [linear_recurrence_le_lem, e] using (congrFun matrix_linear_le_lem_512 c₁).symm.trans ((mvpoly_poly_iff_lem_86 l (.inr c₁)).2 (n.mono fun j u => div_self u.2.1))
  choose c hc using fun j => show ∃ c : ℝ, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), absSumDef_22 (η i (j, c₀)) ≤ c * (ht (ξ i) + 1) by
    obtain ⟨P, P0, e⟩ := (core_arithmetic_eq_of_matrix_lem_476 D C M 0 Fin.elim0 c₀ ⟨M0, ⟨1, by simpa using LinearRecurrenceNs110, fun i => i.elim0⟩, fun i => i.elim0⟩ p p1 p2).2
      c₁ (.inl j) core_arithmetic_iff_lem_736
    choose A hA using fun i => (Algebra.adjoin_range_eq_range_aeval ℚ _).le (P.coeff i).2
    replace hA : ∀ i, aeval (z ∘ .inr) (A i) = P.coeff i := fun i => (congrArg (aeval · _) matrix_linear_le_lem_512).trans (hA i)
    have l' := fun R : MvPolynomial _ ℚ => polynomial_rings_iff_lem_248.1 l (map (algebraMap ℚ _) R)
    simp only [aeval_map_algebraMap] at l'
    obtain ⟨c, hc⟩ := sum_ne_zero_of_mvpoly_poly_lem a.h0 (fun i => rename (·, c₁) (A i)) P.natDegree
    have ev : ∀ i t, ((aeval (ξ i) (rename (·, c₁) (A t)) : k i) : ℂ) = aeval (linear_recurrence_le_lem (C.θ 3) c₁ (y i)) (A t) := fun i t => by
      rw [aeval_rename]
      exact (comp_aeval_apply _ (k i).val _).trans (congrArg (aeval · _) (funext fun u => (hξ i).2 _))
    refine ⟨c, ?_⟩
    filter_upwards [Ultrafilter.eventually_not.2 (mt (l' (rename .inr (A P.natDegree))).2 (by
      rw [aeval_rename, hA]; exact fun u => P0 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext u)))),
      (l' (∑ t ∈ Finset.range (P.natDegree + 1), rename .inr (A t) * X (.inl j) ^ t)).1 (by
        simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, hA]
        rw [Polynomial.aeval_eq_sum_range] at e
        exact (congrFun core_arithmetic_ne_zero_lem_70 j).symm.subst (motive := fun u => ∑ t ∈ _, (P.coeff t : ℂ) * u ^ t = 0) e)] with i u v
    refine hc _ _ _ (fun w => u ?_) (Subtype.ext ?_)
    · rw [aeval_rename, Sum.elim_comp_inr, ← ev, w]
      rfl
    · simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_comp_inr, ← ev, Sum.elim_inl,
        show linear_recurrence_le_lem (C.θ M) c₀ (y i) j = IsMvpolyPolyCoeffNeZeroPred (C.θ M (y i)) (j, c₀) from rfl] at v
      push_cast
      simpa only [hη, aeval_rename] using v
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ e : Fin (C.r M) × Fin (C.r M), (c e.1 + c e.2))
  obtain ⟨i, u, v, w⟩ := ((eventually_all.2 hc).and (n.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop N)))).exists
  refine h i (le_trans ?_ (mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.2 w)) (by linarith [log_height_le_lem_88 (ξ i)])))
  rw [OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796.finrank_lt_lem_86, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [show η i e = η i (e.1, c₀) / η i (e.2, c₀) from Subtype.ext (by
    push_cast; rw [hη, hη, hη]; exact (div_div_div_cancel_right₀ v.1 _ _).symm), add_mul]
  exact (log_height_log_le_lem_14 _ _).trans (add_le_add (u _) (u _))

omit M0 LinearRecurrenceNs110 in
theorem polynomial_rings_le_lem_124 (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) (core_arithmetic_eq_of_matrix_lem_476 : Z.CoreArithmeticNs2850) (deriv_eq_of_has_deriv_lem : Z.IsPrimeValLtPred) : IsValExistsPred26 := fun D C M M0 LinearRecurrenceNs110 => by
  obtain ⟨c, hc⟩ := artin_galois_le_lem_898 C M0 LinearRecurrenceNs110 a b core_arithmetic_eq_of_matrix_lem_476
  obtain ⟨N, MatrixLinearNs996, hN⟩ := deriv_eq_of_has_deriv_lem D C M M0 LinearRecurrenceNs110
  haveI : NumberField (⊥ : AlgClosureLoc10) := {}
  have := OptimalSubvarieties.MatrixLinearNs1842.artin_galois_prop_lem_2656 ⊥ (η := ![C.ζ 3, C.ζ M]) (Fin.forall_fin_two.2 ⟨(C.base 3 three_pos dvd_rfl).2, (C.base M M0 LinearRecurrenceNs110).2⟩)
  obtain ⟨N', WittSubspaceWeightNs10, polynomial_rings_eventually_lem_36⟩ := OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs88.polynomial_rings_eventually_lem_36 (⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ![C.ζ 3, C.ζ M]))
  refine ⟨c, N * N', Nat.mul_pos MatrixLinearNs996 WittSubspaceWeightNs10, fun y m k _ η matrix_linear_mem_lem_616 IsMatrixLinearExistsPred624 hη => ⟨?_, fun y' m' O v ⟨σ, s, e⟩ => ⟨⟨σ, s, ideal_prime_eq_zero_lem C M0 LinearRecurrenceNs110
    (polynomial_rings_eventually_lem_36 O σ (val_eq_lem_110 O (dvd_mul_left _ _) v) s _ (OptimalSubvarieties.MatrixLinearNs1842.artin_galois_le_lem_1782 _ _ 0))
    (polynomial_rings_eventually_lem_36 O σ (val_eq_lem_110 O (dvd_mul_left _ _) v) s _ (OptimalSubvarieties.MatrixLinearNs1842.artin_galois_le_lem_1782 _ _ 1)) m m' e⟩, ?_⟩⟩⟩
  · have u : ∀ i, IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y) i ∈ k := fun i => artin_galois_mem_lem_684 a.G k fun σ s => (congrFun (ideal_prime_eq_zero_lem C M0 LinearRecurrenceNs110 (s _ matrix_linear_mem_lem_616) (s _ IsMatrixLinearExistsPred624) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    have w : IsArtinGaloisEqPred1890 C y k fun i => ⟨_, u i⟩ := ⟨⟨m, inferInstance, matrix_linear_mem_lem_616, fun i j => u (i, j)⟩, fun _ => rfl⟩
    exact ⟨_, w, hc y k η _ hη w⟩
  rintro nb ⟨γ, g, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := combinatorics_graph_exists_lem_178 O ((C.base M M0 LinearRecurrenceNs110).1.model.ne x m)
  refine ⟨γ, hN x m γ g O t (val_eq_lem_110 O (dvd_mul_right _ _) v) nb t1 (fun u => ?_) fun i => ⟨t2 i, ?_⟩, x, rfl, rfl⟩
  · simpa [IsMvpolyPolyCoeffNeZeroPred, u, t1] using congrFun e (t, t)
  · rw [show linear_recurrence_le_lem (C.θ M) t (arithmeticAction γ x) i = _ from congrFun e (i, t)]
    exact s _ (hη (i, t) ▸ IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)

end MixedShimura.ArtinGaloisNs1916
