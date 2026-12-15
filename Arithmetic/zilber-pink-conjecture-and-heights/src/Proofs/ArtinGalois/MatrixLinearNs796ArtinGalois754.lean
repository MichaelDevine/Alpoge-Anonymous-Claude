import Proofs.PolynomialRings.MatrixLinearNs796LogExistsPred24
import Proofs.ArtinGalois.MatrixLinearNs796ProdEqSum
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open Matrix Complex MatrixLinearNs2372 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem artin_galois_prop_lem_754 {k G : Type} [Field k] [NumberField k] [Field G] (K : Subfield G) (φ : k →+* G) (a : k) :
    IsAlgebraic K (φ a) := by
  haveI : CharZero G := (RingHom.charZero_iff φ.injective).1 inferInstance
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom φ.toRatAlgHom).tower_top K

theorem tendsto_iff_lem_14 {S : ArtinGaloisNs1188} {z : PolynomialRingsNs1248 S} :
    matrixLinearDef_1192 S z ∈ S.o ↔ Tendsto (fun m => @absSumDef_22 _ (S.sum_exists_of_lin_indep_lem m) (z m) / S.h m) S.𝒰 (𝓝 0) := tendsto_iff_lem_4
theorem artin_galois_mem_lem_816 {S : ArtinGaloisNs1188} {z : PolynomialRingsNs1248 S} {C : ℝ} (h : ∀ m, @absSumDef_22 _ (S.sum_exists_of_lin_indep_lem m) (z m) ≤ C * S.h m) : matrixLinearDef_1192 S z ∈ S.CoreArithmeticNs16 :=
  ⟨z, C, rfl, .of_forall fun m => (div_le_iff₀ (S.pos m)).2 (h m)⟩

theorem artin_galois_exists_lem_376 (good : IsAbelianHeightsLtPred4) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (par : MatrixLinearNs1244) (polynomial_rings_prop_of_mvpoly_poly_lem_412 : IsPolyExistsPred18) : IsArtinGaloisEqPred734 := by
  classical
  intro h0 sz u1 h_step_hyp_46592 flow mvpoly_poly_ideal_eq_zero_lem_10 matrix_exp_sum_le_lem tan val_fld_4624 matrix_linear_dvd_of_ideal_prime_lem _ g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (sz g) (tan g)) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (val_fld_4624 g) (good g))
    (show ConvexMeasureNs412 fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨LinearRecurrenceNs138, sz⟩, tan⟩, ⟨val_fld_4624, c, 𝒯, hg⟩, h4⟩ r 𝔲 D E _ V hV
  suffices H : ∀ θ, ∃ C : ℝ, ∀ p : MatrixLinearNs1610 D E V θ, ht p.y ≤ C * (discrFinrankLogDef_6 p.k + p.t + Module.finrank ℚ p.k) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun T hT k k₁ _ _ y t a1 a2 a3 polynomial_rings_le_lem_1128 ⟨s, c, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 => ?_⟩
    choose c' hc' using ((coreArithmeticDef_2492 g r M _ 𝒯 hg).off T polynomial_rings_le_lem_1128.1).2
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := det_lt_of_coprime_lem k polynomial_rings_exists_lem_148
    refine (hC (s, fun o => if OptimalSubvarieties.co M T (o, c o) = 0 then c' o else c o, {j | OptimalSubvarieties.co M T j = 0})
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, mvpoly_poly_eq_lem_1986, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg polynomial_rings_eq_lem_4406, if_neg ((polynomial_rings_eq_lem_3516 μ hμ).trans_ne polynomial_rings_eq_lem_4406), polynomial_rings_eq_lem_3516 μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  choose p hp using fun m : ℕ => not_forall.1 (not_exists.1 hn ((m : ℝ) + 1))
  clear hn
  have matrix_linear_ne_zero_lem_334 := fun m => det_lt_of_coprime_lem _ (p m).wt
  have q0 : ∀ m, 0 < discrFinrankLogDef_6 (p m).k + (p m).t + Module.finrank ℚ (p m).k := fun m => by
    linarith [(matrix_linear_ne_zero_lem_334 m).1, (matrix_linear_ne_zero_lem_334 m).2.1, (matrix_linear_ne_zero_lem_334 m).2.2]
  have mvpolyPolyIdealDef_142 := fun a C a0 ha => tendsto_eq_lem_376 (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : ArtinGaloisNs1188 := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).sum_exists_of_lin_indep_lem, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    mvpolyPolyIdealDef_142 _ 1 (fun m => add_nonneg (matrix_linear_ne_zero_lem_334 m).1 (matrix_linear_ne_zero_lem_334 m).2.2.le) fun m => by linarith [(matrix_linear_ne_zero_lem_334 m).2.1]⟩
  obtain ⟨k₀, k₁, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 r 𝔲 s (p 0).bij
  obtain ⟨e₂, 𝒢, he₂, h𝒢⟩ := par g r M 𝔲 D E V c₀ hV
  have pp : ∀ χ, MatrixLinearNs2128 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ absDef_574 g r := fun m => (p m).matrix_linear_nonempty_lem_12.1
  have integrable_deriv_eq_of_cont_lem := fun m c => artin_galois_mem_of_sum_prod_lem (fun e => (val_fld_4624 r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => matrix_linear_eq_lem_7618 (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : tensorLiouvilleDef_74 g r M ⊕ (CombinatoricsGraphNs978 r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = mvpolyPolySuppDef_90 c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, integrable_deriv_eq_of_cont_lem m c₀ j⟩, fun _ _ => rfl⟩
  have polynomial_rings_eq_lem_4492 : ∀ o c m, (z (.inl (o, c)) m : ℂ) = OptimalSubvarieties.co M (p m).T (o, c) / OptimalSubvarieties.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, mvpolyPolySuppDef_90, Sum.elim_inl]
  have mvpolyPolyDef_1280 : ∀ c m, (z (.inl (none, c)) m : ℂ) = artin_galois_eq_lem_56 M (c₀ none) (tau_2 (p m).T) c := fun c m => by
    rw [polynomial_rings_eq_lem_4492, cn, cn, artin_galois_eq_lem_56]
  have mvpoly_poly_ideal_mem_lem_34 : ∀ c, matrixLinearDef_1192 S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (tendsto_iff_lem_14.2 (mvpolyPolyIdealDef_142 (fun m => absSumDef_22 (z (.inl (none, c)) m)) |LinearRecurrenceNs138| (fun m => log_height_le_lem_46 _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : MatrixLinearNs1568 g M × MatrixLinearNs1568 g M → (p m).k,
        ∀ c, (y c : ℂ) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (p m).T) c.1 / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (p m).T) c.2 :=
      ⟨fun c => ⟨matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (p m).T) c.1 / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (p m).T) c.2, by
        have := integrable_deriv_eq_of_cont_lem m (fun _ => c.2) (.inl (none, c.1))
        rwa [mvpolyPolySuppDef_90, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [mvpolyPolyDef_1280, hy, artin_galois_eq_lem_56])]
    exact (artin_galois_le_lem_400 y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(matrix_linear_ne_zero_lem_334 m).2.1]) (add_nonneg (matrix_linear_ne_zero_lem_334 m).1 (matrix_linear_ne_zero_lem_334 m).2.2.le) (abs_nonneg _)))
  have IsAbelianHeightsLePred24 : ∀ a (h : ∀ m, a ∈ (p m).k), matrixLinearDef_1192 S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (artin_galois_prop_lem_754 k₀ (((absSumAbsDef S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have mkPlacedTensor : ∀ m o, MatrixLinearSizeNs M (tau_2 (p m).T) (c₀ o) (coeff_exists_lem_24 (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (complex_analytic_eq_lem_226 (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := matrix_exp_sum_le_lem g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (tau_2 (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (coeff_exists_lem_24 (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (mkPlacedTensor m o)
    (fun c => ⟨mvpolyPolyDef_1280 c m, by rw [polynomial_rings_eq_lem_4492, complex_analytic_eq_lem_226 (hT m).1, complex_analytic_eq_lem_226 (hT m).1, mul_div_mul_right _ _ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W matrix_eq_zero_lem_168 using mvpoly_poly_ideal_eq_zero_lem_10 g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let PolynomialRingsNs280 : ArtinGaloisNs2300 S (complexAnalyticDef_96 r) (MatrixLinearNs1568 g M) (CombinatoricsGraphNs978 r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => WittSubspaceNs24 M 𝔲 (p m).T,
    fun m => (p m).t, fun m => IsLogExistsPred24 (c₀ none) (p m).T (p m).k⟩
  have L : PolynomialRingsNs1332 PolynomialRingsNs280 (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, mvpolyPolyDef_1280, hA, fun m c₁ => matrix_eq_zero_lem_168 c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).polynomial_rings_eq_lem_776 (none, c) :))
      fun h => (p m).ne none (((p m).polynomial_rings_eq_lem_776 _).2 h), IsAbelianHeightsLePred24 _ fun m => (p m).ζ, mvpoly_poly_ideal_mem_lem_34⟩
  have hg := fun m => sum_exists_lem_144 (c₀ := c₀) h0 (p m).matrix_linear_nonempty_lem_12.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, PolynomialRingsNs280.gen j = matrixLinearDef_1192 S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (MatrixLinearNs1568 g M) := ⟨c₀ none⟩
  refine L.fin (L.IsAnalyticLtPred tan matrix_exp_sum_le_lem h4 hM u1 u4 (fun a ha => core_arithmetic_eq_lem_20322.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => wittMvpolyPolyDef_84 x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, mvpolyPolyIdealDef_142 _ 1 (fun m => (matrix_linear_ne_zero_lem_334 m).2.1) fun m => by linarith [(matrix_linear_ne_zero_lem_334 m).1, (matrix_linear_ne_zero_lem_334 m).2.2]⟩
    (fun j m m' h h' => h (((p m).polynomial_rings_eq_lem_776 j).2 (((p m').polynomial_rings_eq_lem_776 j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 h_step_hyp_46592 matrix_linear_dvd_of_ideal_prime_lem flow tan
    E.toSubfield (fun a ha => IsAbelianHeightsLePred24 a fun m => (p m).le ha) fun m Δ Y a1 a2 a3 polynomial_rings_le_lem_1128 =>
      (h𝒢 _ (p m).mem (p m).ne).2 Δ Y a1 a2 a3 (p m).abs_ne_zero_of_mvpoly_poly_lem_22 (fun f hf => ?_) _ _ pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact core_arithmetic_eq_lem_20322.ge (artin_galois_mem_lem_816 fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => absSumDef_22 (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : PolynomialRingsNs280.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (tendsto_iff_lem_14 (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, finrank_lt_lem_86 (z · m), Finset.sum_div]
  · have e : ∀ T : ArtinGaloisNs1088 (g + r), mvpolyPolySuppDef_90 c₀ (Sum.elim e₁ e₂) T ∘ Sum.map id .inr = mvpolyPolySuppDef_90 c₀ e₂ T := fun T =>
      funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
    refine (polynomial_rings_le_lem_1128 (MvPolynomial.rename (Sum.map id .inr) f) fun m => ?_).mono fun s h => ?_
    · exact (MvPolynomial.aeval_rename _ _ _).trans ((congrArg (aeval · f) (e _)).trans
        ((h𝒢 _ (p m).mem (p m).ne).1 f hf))
    · exact (congrArg (aeval · f) (e _)).symm.trans ((MvPolynomial.aeval_rename _ _ _).symm.trans h)

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
