import Proofs.PolynomialRings.ENormProdLe
import Proofs.CoreArithmetic.REqZero8

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem mvpoly_poly_le_lem_312 poly_exp_le_lem PolynomialRingsStruct390)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open MatrixLinearNs2372.ComplexAnalyticNs108.R (polynomial_rings_eq_of_lin_indep_lem complex_analytic_eq_lem_678 complex_analytic_eq_lem_548 tendsto_eq_lem_426 convexMeasureDef_898 core_arithmetic_eventually_lem_48 core_arithmetic_exists_lem_6 val_lt_of_tendsto_lem)
open MatrixLinearNs2372.CoreArithmeticNs4000 (torus_fourier_ne_zero_lem_4 artin_galois_eq_lem_10166)

section
variable {n : ℕ} {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem polynomial_rings_eq_of_mvpoly_poly_lem_752 {κ : Type} {F : ℂ → κ → ℂ} (h : ∀ k, IsMvpolyPolyAnalyticExistsPred4 r y (F · k)) (P : MvPolynomial κ ℤ) :
    IsMvpolyPolyAnalyticExistsPred4 r y fun u => aeval (F u) P := by
  refine polynomial_rings_eq_of_lin_indep_lem.2 ⟨?_, fun u hu => MatrixLinearNs2372.CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ (fun k => (polynomial_rings_eq_of_lin_indep_lem.1 (h k)).2 u hu) P⟩
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using analyticOnNhd_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p k a => simp only [map_mul, aeval_X]; exact a.mul (h k).1
theorem polynomial_rings_mem_lem_264 (e : ℤ) {u : ℂ} (h : u ∈ MatrixLinearNs4) : u + e ∈ MatrixLinearNs4 := by simpa [MatrixLinearNs4] using h
theorem polynomial_rings_eq_lem_6990 (h : IsMvpolyPolyAnalyticExistsPred4 r y f) (e : ℤ) : IsMvpolyPolyAnalyticExistsPred4 r y fun u => f (u + e) := polynomial_rings_eq_of_lin_indep_lem.2
  ⟨fun u hu => AnalyticAt.comp (g := f) (h.1 _ (polynomial_rings_mem_lem_264 e hu)) (by fun_prop), fun u hu => by
    have := (polynomial_rings_eq_of_lin_indep_lem.1 h).2 _ (polynomial_rings_mem_lem_264 e hu)
    rwa [show convex_measure_eq_lem_4730 r y (u + e) = convex_measure_eq_lem_4730 r y u by unfold convex_measure_eq_lem_4730; rw [MatrixLinearNs2372.CoreArithmeticNs4000.complex_analytic_exists_lem_2 e rfl]] at this⟩
theorem polynomial_rings_eventually_lem_40 {q : ℚ} (h : IsTendstoExistsPred4 f q) : ∀ᶠ u in comap im atTop, f u ≠ 0 :=
  let ⟨_, a, b⟩ := h; (b.eventually_ne a).mono fun _ k => left_ne_zero_of_mul k

variable (pu : PolynomialRingsStruct390) (o : CoreArithmeticNs28 r y u₀ O) (h : IsMvpolyPolyAnalyticExistsPred4 r y f)
include pu o h
theorem val_iff_of_tendsto_lem {c : ℂ} (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c)) : O.valuation (f u₀) < 1 ↔ c = 0 := by
  refine ⟨fun a => ?_, fun a => val_lt_of_tendsto_lem pu o h (a ▸ z)⟩
  by_cases h0 : f u₀ = 0
  · exact tendsto_nhds_unique_of_eventuallyEq z tendsto_const_nhds ((convexMeasureDef_898.eventually core_arithmetic_eventually_lem_48).mono fun _ => o.2.1 f h h0 _)
  obtain ⟨q, -, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  exact tendsto_nhds_unique z (tendsto_eq_lem_426 b (not_le.1 fun k => a.not_ge
    ((map_one _).ge.trans ((o.2.2 _ _ _ _ (poly_exp_le_lem r y).1 h (poly_exp_le_lem r y).2 b).2 k))))
theorem abelian_heights_eventually_lem_10 (h0 : f u₀ ≠ 0) : ∀ᶠ u in comap im atTop, f u ≠ 0 := let ⟨_, _, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩; polynomial_rings_eventually_lem_40 b
variable (h' : IsMvpolyPolyAnalyticExistsPred4 r y f') (h0 : f' u₀ ≠ 0)
include h' h0
theorem conv (l : O.valuation (f u₀) ≤ O.valuation (f' u₀)) :
    ∃ c, Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 c) := by
  by_cases h1 : f u₀ = 0
  · exact ⟨0, tendsto_const_nhds.congr' (core_arithmetic_eventually_lem_48.mono fun u k => by simp [o.2.1 f h h1 u k])⟩
  obtain ⟨q, -, a⟩ := pu _ r y f h ⟨u₀, o.1, h1⟩
  obtain ⟨q', -, a'⟩ := pu _ r y f' h' ⟨u₀, o.1, h0⟩
  obtain ⟨s, rfl, s0⟩ : ∃ s, q = q' + s ∧ 0 ≤ s :=
    ⟨_, (add_sub_cancel _ _).symm, sub_nonneg.2 ((o.2.2 _ _ _ _ h h' a a').1 l)⟩
  obtain ⟨c, e⟩ : ∃ c, Tendsto (fun u => MatrixLinearNs2372.ex (s * u)) (comap im atTop) (𝓝 c) := by
    rcases s0.eq_or_lt with rfl | s0
    · exact ⟨MatrixLinearNs2372.ex 0, by simpa only [Rat.cast_zero, zero_mul] using tendsto_const_nhds⟩
    refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.2 ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_comap.const_mul_atTop (r := 2 * Real.pi * s) (by positivity))).congr fun t => ?_)⟩
    simp [MatrixLinearNs2372.CoreArithmeticNs4000.exp_norm_eq_lem_4, mul_assoc]
  obtain ⟨_, -, a⟩ := a
  obtain ⟨_, b, a'⟩ := a'
  refine ⟨_, ((a.mul e).div a' b).congr fun u => ?_⟩
  rw [Pi.div_apply, Rat.cast_add, add_mul, artin_galois_eq_lem_10166, ← div_div, div_mul_cancel₀ _ (torus_fourier_ne_zero_lem_4 _), div_div_div_cancel_right₀ (torus_fourier_ne_zero_lem_4 _)]
theorem core_arithmetic_le_lem_5768 (z : Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 0)) : O.valuation (f u₀ / f' u₀) < 1 := by
  rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.2 h0)]
  by_contra! l
  have h1 := O.valuation.pos_iff.1 ((O.valuation.pos_iff.2 h0).trans_le l)
  obtain ⟨c, a⟩ := conv pu o h' h h1 l
  have := core_arithmetic_exists_lem_6
  exact zero_ne_one ((zero_mul c).symm.trans (tendsto_nhds_unique_of_eventuallyEq (z.mul a) tendsto_const_nhds
    (((abelian_heights_eventually_lem_10 pu o h h1).and (abelian_heights_eventually_lem_10 pu o h' h0)).mono fun u k => (div_mul_div_cancel₀ k.2).trans (div_self k.1))))
omit h0 in
theorem shift (e : ℤ) : (f u₀ = 0 ↔ f (u₀ + e) = 0) ∧
    (f u₀ / f' u₀ ∈ O → O.valuation (f (u₀ + e) / f' (u₀ + e) - f u₀ / f' u₀) < 1) := by
  have z : ∀ {f}, IsMvpolyPolyAnalyticExistsPred4 r y f → (f u₀ = 0 ↔ f (u₀ + e) = 0) := fun h => ⟨fun a => o.2.1 _ h a _ (polynomial_rings_mem_lem_264 e o.1),
    fun a => by simpa using o.2.1 _ (polynomial_rings_eq_lem_6990 h e) a _ (polynomial_rings_mem_lem_264 (-e) o.1)⟩
  refine ⟨z h, fun a => ?_⟩
  by_cases h0 : f' u₀ = 0
  · simp [h0, (z h').1 h0]
  have h1 := mt (z h').2 h0
  obtain ⟨c, b⟩ := conv pu o h h' h0 (by rwa [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h0)] at a)
  have := (b.comp (show Tendsto (· + (e : ℂ)) (comap im atTop) (comap im atTop) from tendsto_comap_iff.2
    (tendsto_comap.congr fun u => by simp))).sub b
  rw [sub_self c] at this
  rw [div_sub_div _ _ h1 h0]
  refine (core_arithmetic_le_lem_5768 pu o (complex_analytic_eq_lem_548 (complex_analytic_eq_lem_678 (polynomial_rings_eq_lem_6990 h e) h') (complex_analytic_eq_lem_678 (polynomial_rings_eq_lem_6990 h' e) h)) (complex_analytic_eq_lem_678 (polynomial_rings_eq_lem_6990 h' e) h')
    (mul_ne_zero h1 h0) (this.congr' ?_) :)
  filter_upwards [abelian_heights_eventually_lem_10 pu o (polynomial_rings_eq_lem_6990 h' e) h1, abelian_heights_eventually_lem_10 pu o h' h0] with u k k' using div_sub_div (f (u + e)) (f u) k k'
end

theorem threeSiteGhzOrWittVar {n l : ℕ} (hl : l.Prime) {A : CoreArithmeticNs1920 n ℤ} (h : IsNilpotent (A - 1)) : ∃ k, matrix_linear_exists_lem_470 l A ^ l ^ k = 1 := by
  obtain ⟨k, e⟩ := h.map (Int.castRingHom (ZMod l)).mapMatrix
  have := Fact.mk hl
  rcases n with _ | n
  · exact ⟨0, Subsingleton.elim _ _⟩
  replace e := pow_eq_zero_of_le (Nat.lt_pow_self hl.one_lt).le e
  rw [map_sub, map_one, sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at e
  exact ⟨k, e⟩

theorem core_arithmetic_eq_lem_12530 (hX : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (pu : PolynomialRingsStruct390) : IsPrimeNeZeroPred16 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ r y β e M γ κ u₀ O m₀ l Y' Λ v v' h B o lp convex_measure_exists_lem_240 nil li => ?_⟩
  have polynomial_rings_eq_lem_3548 := polynomial_rings_eq_lem_336 hX h B Λ
  rw [show (fun j => Λ.U I.c₀ (R.pt j (IsAbsEqPred26 γ.1 (β u₀)).1)) = _ from funext (polynomial_rings_eq_lem_7112 h (B.2 _ o.1) γ.1)]
  intro U
  cases t : I.t
  · refine ⟨nofun, fun p => ?_⟩
    have k := convex_measure_exists_lem_240 _ (polynomial_rings_mem_lem_264 (-e) o.1)
    rw [show u₀ + (-e : ℤ) + e = u₀ by simp] at k
    obtain ⟨E, a, b⟩ := p (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) fun P Q => by
      have F := polynomial_rings_eq_of_mvpoly_poly_lem_752 (F := fun u => Sum.elim (β u).2 (Λ.absDef_436 (Λ.ι (R.ρ false γ))⁻¹ (Λ.U I.c₀ (R.pt false (β u).1))))
        (Sum.forall.2 ⟨polynomial_rings_eq_lem_4528 h B, fun a => polynomial_rings_eq_lem_3548 _ _⟩)
      have := shift pu o (F P) (F Q) (-e)
      rwa [show (β (u₀ + _)).2 = _ from (congrArg Prod.snd k).symm, show Λ.absDef_436 _ (Λ.U I.c₀ (R.pt false (β (u₀ + _)).1)) =
        Λ.absDef_436 (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) (U false) from funext fun a => .symm ((congrFun ((congrArg
          (fun q : TensorLiouvilleUltraNs g (Fin m) => Λ.U I.c₀ (R.pt false q.1)) k).trans (polynomial_rings_eq_lem_7112 h (B.2 _ (polynomial_rings_mem_lem_264 (-e) o.1)) M false)) _).trans
            (by simp [CoreArithmeticNs428.absDef_436]))] at this
    obtain ⟨k, c⟩ := threeSiteGhzOrWittVar lp nil
    obtain ⟨i, c⟩ := exists_pow_eq_self_of_coprime (((lp.coprime_iff_not_dvd.2 a).symm.pow_right k).coprime_dvd_right
      (orderOf_dvd_of_pow_eq_one (x := Λ.red (Λ.ι (R.ρ false (γ * M * γ.1⁻¹)))) (by
        rw [← map_pow, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, conj_pow, map_mul, map_mul, map_pow, Λ.core_arithmetic_eq_of_matrix_lem_476 (R.ρ false M),
          c, mul_one, ← map_mul, mul_inv_cancel, map_one])))
    exact (congrArg (Commute · v) (c.trans (Λ.core_arithmetic_eq_of_matrix_lem_476 _))).mp (b.pow_left i)
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := li t
  have lm : ∀ {j b}, MatrixLinearNs2860 D (fun u => R.pt j (β u).1) b → C.θ 3 b I.c₀ ≠ 0 → ∀ a, Tendsto (fun t : ℝ =>
      Λ.U I.c₀ (R.pt j (β (t * Complex.I)).1) a) atTop (𝓝 (Λ.U I.c₀ b a)) := fun k z a =>
    (tendsto_eq_lem_434 hX h B k (Λ.artin_galois_prop_lem_1672 a)).div ((tendsto_eq_lem_434 hX h B k ((IsIdealAbsExistsPred C).artin_galois_prop_lem_1672 _)).pow _) (pow_ne_zero _ z)
  have key : ∀ g, MatrixLinearNs100 Λ U O g ↔ g = Λ.ι (R.ρ true γ * κ * (R.ρ false γ)⁻¹) := fun g => by
    refine (forall_congr' fun a => val_iff_of_tendsto_lem pu o (complex_analytic_eq_lem_548 (polynomial_rings_eq_lem_3548 false _) (polynomial_rings_eq_lem_3548 true _))
      ((lm mvpoly_poly_eq_lem_1986 matrix_linear_eq_lem_4104 _).sub (lm polynomial_rings_eq_lem_4406 (core_arithmetic_eq_lem_21138 κ mvpoly_poly_eq_lem_1986.1 matrix_linear_eq_lem_4104).1 _))).trans ?_
    rw [val_iff_lem_426 κ mvpoly_poly_eq_lem_1986.1 matrix_linear_eq_lem_4104, map_mul, map_mul, map_inv, mul_assoc, ← inv_mul_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul, eq_comm]
    exact ⟨fun k => Subtype.ext (Equiv.ext fun ω => Λ.sep b mvpoly_poly_eq_lem_1986.1 _ _ fun a => (div_left_inj' (pow_ne_zero _ matrix_linear_eq_lem_4104)).1
      (sub_eq_zero.1 (k (a, ω)))), fun k a => sub_eq_zero.2 (congrArg (Λ.absDef_436 · (Λ.U I.c₀ b) a) k)⟩
  exact ⟨fun _ => ⟨_, (key _).2 rfl⟩, fun ⟨g, a, b⟩ => by rwa [(key g).1 a, Λ.core_arithmetic_eq_of_matrix_lem_476] at b⟩

end PureShimura.H.E
