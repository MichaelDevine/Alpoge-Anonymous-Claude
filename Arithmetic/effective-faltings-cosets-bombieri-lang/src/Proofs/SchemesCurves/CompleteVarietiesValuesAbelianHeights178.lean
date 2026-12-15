module
public import Proofs.SchemesCurves.CompleteVarietiesLogStruct14
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module TopologicalSpace Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace SchemesCurvesValuesNs

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} {ι F : Type} [CommRing F] {t : ι → F} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem mvpoly_poly_abs_eq_lem_76 (n e : ℕ) : {H : MvPolynomial (Fin n) ℤ | Bounded2 e H}.Finite := by
  classical
  let S : Finset (Fin n →₀ ℕ) := (Finset.univ : Finset (Fin n → Fin (e + 1))).image
    fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have hS : ∀ H : MvPolynomial (Fin n) ℤ, Bounded2 e H → ∀ m ∈ H.support, m ∈ S := by
    intro H hH m hm
    refine Finset.mem_image.2 ⟨fun i => ⟨m i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact ((MvPolynomial.le_degreeOf_of_mem_support i hm).trans
        (MvPolynomial.degreeOf_le_totalDegree H i)).trans hH.1
    · ext i
      simp
  have hc : ∀ H : MvPolynomial (Fin n) ℤ, Bounded2 e H → ∀ m, |H.coeff m| ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · have h1 : (H.coeff m).natAbs ≤ 2 ^ e :=
        (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hH.2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [MvPolynomial.notMem_support_iff.1 hm, abs_zero]
      positivity
  let φ : MvPolynomial (Fin n) ℤ → S → ℤ := fun H m => H.coeff m
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : S => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩
    exact Set.mem_univ_pi.2 fun m => abs_le.1 (hc H hH m)
  · intro H hH H' h_lt_hyp_1960 h
    ext m
    by_cases hm : m ∈ S
    · exact congrFun h ⟨m, hm⟩
    · rw [MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H hH m h'),
        MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H' h_lt_hyp_1960 m h')]

private theorem schemes_curves_exists_lem_136 (h_step_hyp_40508 : AbelianHeightsStruct226) {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ}
    (𝒜 : V.MatrixLinearNs52 q s) : ∃ g, 𝒜.PolynomialRingsNs10 g := by
  choose e he using fun i j => (h_step_hyp_40508 k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
  refine ⟨q + s + ∑ i, ∑ j, e i j, by omega, fun i j => abelian_heights_prop_lem_178 (he i j) ?_⟩
  calc e i j ≤ ∑ j, e i j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, e i j :=
      Finset.single_le_sum (f := fun i => ∑ j, e i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ _ := by omega

private theorem mvpoly_poly_ne_zero_lem_248 (h_det_ne_zero_hyp_60 : SchemesCurvesNs120) {k : Type} [Field k] [NumberField k] (V : SchemesCurvesPointsNs k)
    {n : ℕ} (τ : Fin n → V.K) (hτ : AlgebraicIndependent ℚ τ) (e : ℕ) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ x ∉ Z, ∀ H : MvPolynomial (Fin n) ℤ, H ≠ 0 → Bounded2 e H → IsUnitAt x (MvPolynomial.aeval τ H) := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, h⟩ := (h_det_ne_zero_hyp_60 k V).1 ((fun H => MvPolynomial.aeval τ H) '' {H | H ≠ 0 ∧ Bounded2 e H})
    (((mvpoly_poly_abs_eq_lem_76 n e).subset fun H hH => hH.2).image _) (by
      rintro ⟨H, ⟨hH, -⟩, h0⟩
      apply hH
      have h1 : MvPolynomial.aeval τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
        rw [MvPolynomial.aeval_map_algebraMap]
        exact h0
      exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
        ((hτ.eq_zero_of_aeval_eq_zero _ h1).trans (map_zero _).symm))
  exact ⟨Z, IsConvexMeasureExistsPred82, fun x hx H hH he => h x hx _ ⟨H, ⟨hH, he⟩, rfl⟩⟩

private theorem sum_mem_lem_528 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {ι : Type} [Fintype ι] (g : ι → X.functionField) (hg : ∀ j, ∀ x ∈ U, PolynomialRingsNs314 x (g j))
    (hu : ∀ x ∈ U, ∃ j, g j ≠ 0 ∧ PolynomialRingsNs314 x (g j)⁻¹) :
    ∃ c : ι → X.functionField, (∀ j, ∀ x ∈ U, PolynomialRingsNs314 x (c j)) ∧ ∑ j, c j * g j = 1 := by
  choose s hs using fun j => (schemes_curves_iff_lem_226 hU (g j)).2 (hg j)
  by_cases hI : Ideal.span (Set.range s) = ⊤
  · have h1 : (1 : Γ(X, U)) ∈ Ideal.span (Set.range s) := hI ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    refine ⟨fun j => X.germToFunctionField U (c j),
      fun j => (schemes_curves_iff_lem_226 hU _).1 ⟨c j, rfl⟩, ?_⟩
    have h2 := congrArg (X.germToFunctionField U) hc
    simpa [map_sum, map_mul, hs] using h2
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨j, hj0, hj⟩ := hu _ (ideal_prime_iff_lem_22 hU ⟨m, hm.isPrime⟩)
    obtain ⟨a, ha, b, hb⟩ := (ideal_iff_of_prime_lem_6 hU ⟨m, hm.isPrime⟩ _).1 hj
    exfalso
    apply ha
    have hab : a = b * s j := by
      apply Scheme.germToFunctionField_injective X U
      rw [map_mul, hb, hs j, inv_mul_cancel_right₀ hj0]
    rw [hab]
    exact m.mul_mem_left _ (hIm (Ideal.subset_span ⟨j, rfl⟩))

section Values
variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {F : Type} [Field F] [Algebra k F] (P : V.CoreArithmeticNs62 F)

private theorem mvpoly_poly_supp_exists_lem_4 {ι : Type} (y : ι → V.K) (hy : ∀ i, PolynomialRingsNs314 P.pt (y i))
    (H : MvPolynomial ι ℤ) : PolynomialRingsNs314 P.pt (MvPolynomial.aeval y H) ∧
      P.value_2 (MvPolynomial.aeval y H) = MvPolynomial.aeval (P.value_2 ∘ y) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : (MvPolynomial.aeval y (MvPolynomial.C a) : V.K) = algebraMap k V.K (a : k) := by simp
    refine ⟨h ▸ schemes_curves_eq_lem_3922 _ _, ?_⟩
    rw [h, P.polynomial_rings_eq_zero_lem_12]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.schemes_curves_eq_lem_556 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRing P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.core_arithmetic_ne_zero_lem_250 hp.1 (hy i), hp.2]
    exact ⟨(localRing P.pt).mul_mem hp.1 (hy i), rfl⟩

private theorem schemes_curves_eq_lem_3934 : P.value_2 1 = 1 := by
  have h := P.polynomial_rings_eq_zero_lem_12 1
  rwa [map_one, map_one] at h

private theorem sum_eq_lem_2572 {ι : Type} (s : Finset ι) (f : ι → V.K) (hf : ∀ j, PolynomialRingsNs314 P.pt (f j)) :
    PolynomialRingsNs314 P.pt (∑ j ∈ s, f j) ∧ P.value_2 (∑ j ∈ s, f j) = ∑ j ∈ s, P.value_2 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := P.polynomial_rings_eq_zero_lem_12 0
    rw [map_zero, map_zero] at h
    exact ⟨(localRing P.pt).zero_mem, by simpa using h⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, P.schemes_curves_eq_lem_556 (hf j) ih.1, ih.2]
    exact ⟨(localRing P.pt).add_mem (hf j) ih.1, rfl⟩

end Values

section Norms
variable (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F]
include hPL

private theorem core_arithmetic_eq_lem_222 (w : Place F) : w.norm 1 = 1 := by
  have h := (hPL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
  have h1 := h.1
  rw [mul_one] at h1
  exact mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)

private theorem card_sum_eq_zero_lem (w : Place F) : w.norm 0 = 0 := ((hPL F).1 w 0 0).2.2.2.1.2 rfl

private theorem coeff_deg_norm_le_lem (w : Place F) {ι : Type} (s : Finset ι) (z : ι → F) (T : ℝ)
    (hz : ∀ j ∈ s, w.norm (z j) ≤ T) (hT : 0 ≤ T) : w.norm (∑ j ∈ s, z j) ≤ w.bound 2 ^ s.card * T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [card_sum_eq_zero_lem hPL w] using hT
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    have hb : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 2).1
    have h1 := ((hPL F).1 w (z j) (∑ i ∈ s, z i)).2.2.2.2
    have ih' := ih fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have h_step_hyp_364 := hz j (Finset.mem_insert_self j s)
    have hp : 1 ≤ w.bound 2 ^ s.card := one_le_pow₀ hb
    calc _ ≤ w.bound 2 * max (w.norm (z j)) (w.norm (∑ i ∈ s, z i)) := h1
      _ ≤ w.bound 2 * (w.bound 2 ^ s.card * T) := by
        gcongr
        exact max_le (h_step_hyp_364.trans (le_mul_of_one_le_left hT hp)) ih'
      _ = _ := by ring

private theorem schemes_curves_eq_lem_2352 (w : Place F) : w.bound 1 = 1 := by
  have h := ((hPL F).2.1 w 1 1)
  rw [mul_one] at h
  have h0 : w.bound 1 ≠ 0 := by linarith [h.1]
  exact mul_right_cancel₀ h0 (h.2.1.symm.trans (one_mul _).symm)

private theorem abs_prod_le_lem_16 (w : Place F) (N : ℕ+) (m : ℕ) : w.bound (N ^ m) = w.bound N ^ m := by
  induction m with
  | zero => simpa using schemes_curves_eq_lem_2352 hPL w
  | succ m ih => rw [pow_succ, ((hPL F).2.1 w _ _).2.1, ih, pow_succ]

private theorem witt_subspace_le_lem_860 (w : Place F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, rfl⟩ := h
  rw [((hPL F).2.1 w N c).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hPL F).2.1 w N c).1) ((hPL F).2.1 w c N).1

end Norms

private theorem log_abs_le_lem_64 {L y S β β₂ : ℝ} {M : ℕ} (hy : 0 < y) (hβ : 1 ≤ β) (h_step_hyp_50378 : 1 ≤ β₂)
    (hl : |L + Real.log y| ≤ Real.log β) (mvpoly_poly_ideal_exists_lem_42 : S * y ≤ β) (polynomial_rings_le_of_mvpoly_poly_lem_152 : 1 ≤ β₂ ^ M * (β * (S * y))) :
    0 < S ∧ |L - Real.log S| ≤ Real.log (β₂ ^ M * β ^ 3) := by
  have h_le_hyp_5732 : 1 ≤ β₂ ^ M := one_le_pow₀ h_step_hyp_50378
  have h_step_hyp_3070 : 0 < S * y := by
    by_contra h
    push_neg at h
    have : β₂ ^ M * (β * (S * y)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (by linarith) h)
    linarith
  have hS : 0 < S := pos_of_mul_pos_left h_step_hyp_3070 hy.le
  refine ⟨hS, ?_⟩
  have diff_on_diff_exists_lem_8 : Real.log S = Real.log (S * y) - Real.log y := by
    rw [Real.log_mul hS.ne' hy.ne']
    ring
  have hu : Real.log (S * y) ≤ Real.log β := Real.log_le_log h_step_hyp_3070 mvpoly_poly_ideal_exists_lem_42
  have hd : 0 < β₂ ^ M * β := by positivity
  have hl' : 0 ≤ Real.log (β₂ ^ M * β) + Real.log (S * y) := by
    rw [← Real.log_mul hd.ne' h_step_hyp_3070.ne']
    exact Real.log_nonneg (by rw [mul_assoc]; exact polynomial_rings_le_of_mvpoly_poly_lem_152)
  have h_log_le_hyp_752 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have h_log_hyp_324 : 0 ≤ (M : ℝ) * Real.log β₂ := mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg h_step_hyp_50378)
  have e1 : Real.log (β₂ ^ M * β ^ 3) = M * Real.log β₂ + 3 * Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (β₂ ^ M * β) = M * Real.log β₂ + Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [e2] at hl'
  rw [e1, diff_on_diff_exists_lem_8]
  rw [abs_le] at hl ⊢
  constructor <;> linarith [hl.1, hl.2]

private theorem convex_measure_exists_lem_402 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F)
    (hP : ∀ i, P.pt ∈ (𝒜.U i).1) : ∃ i, 𝒜.IsCoprimeLePred18 P w i := by
  let m : Fin (q + 1) → ℝ := fun i => max 1 (⨆ j, w.norm (P.value_2 (𝒜.t i j)))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB hB' j => ?_⟩
  have h1 : m i' ≤ B := max_le hB (Real.iSup_le hB' (zero_le_one.trans hB))
  exact (le_ciSup (f := fun j => w.norm (P.value_2 (𝒜.t i j))) (Set.finite_range _).bddAbove j).trans
    ((le_max_right _ _).trans ((hi i' (Finset.mem_univ _)).trans h1))

private theorem schemes_curves_prop_of_log_abs_lem (hPL : WittSubspaceNs188) {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (l : V.SchemesCurvesNs790) {M : ℕ} (σ : Fin M → V.K) (P : V.CoreArithmeticNs62 F) (w : Place F)
    (a : V.K) (c : Fin M → V.K) (CoreArithmeticNs1070 : ℕ+) (hσ : ∀ j, PolynomialRingsNs314 P.pt (σ j)) (ha : IsUnitAt P.pt a)
    (hc : ∀ j, PolynomialRingsNs314 P.pt (c j)) (hsum : ∑ j, c j * (σ j * a) = 1)
    (hl : |l F P w + Real.log (w.norm (P.value_2 a))| ≤ Real.log (w.bound CoreArithmeticNs1070))
    (mvpoly_poly_ideal_exists_lem_42 : ∀ j, w.norm (P.value_2 (σ j * a)) ≤ w.bound CoreArithmeticNs1070) (hcb : ∀ j, w.norm (P.value_2 (c j)) ≤ w.bound CoreArithmeticNs1070) :
    0 < ⨆ j, w.norm (P.value_2 (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.value_2 (σ j)))| ≤ Real.log (w.bound (2 ^ M * CoreArithmeticNs1070 ^ 3)) := by
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := (hPL F).1 w
  have hβ : 1 ≤ w.bound CoreArithmeticNs1070 := ((hPL F).2.1 w CoreArithmeticNs1070 1).1
  have h_step_hyp_50378 : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 1).1
  have hy0 : P.value_2 a ≠ 0 := P.schemes_curves_iff_lem_154.2 ha
  have hy : 0 < w.norm (P.value_2 a) :=
    lt_of_le_of_ne (witt_subspace_eq_of_mvpoly_poly_lem_350 (P.value_2 a) 0).2.2.1 (fun h => hy0 ((witt_subspace_eq_of_mvpoly_poly_lem_350 (P.value_2 a) 0).2.2.2.1.1 h.symm))
  have hnorm : ∀ j, w.norm (P.value_2 (σ j * a)) = w.norm (P.value_2 (σ j)) * w.norm (P.value_2 a) := fun j => by
    rw [P.core_arithmetic_ne_zero_lem_250 (hσ j) ha.2.1, (witt_subspace_eq_of_mvpoly_poly_lem_350 _ _).1]
  have h_le_hyp_4488 : ∀ j, w.norm (P.value_2 (σ j)) ≤ ⨆ j, w.norm (P.value_2 (σ j)) :=
    fun j => le_ciSup (f := fun j => w.norm (P.value_2 (σ j))) (Set.finite_range _).bddAbove j
  have hS0 : 0 ≤ ⨆ j, w.norm (P.value_2 (σ j)) := Real.iSup_nonneg fun j => (witt_subspace_eq_of_mvpoly_poly_lem_350 _ 0).2.2.1
  have h_eq_hyp_8056 : (⨆ j, w.norm (P.value_2 (σ j))) * w.norm (P.value_2 a) ≤ w.bound CoreArithmeticNs1070 :=
    (le_div_iff₀ hy).1 (Real.iSup_le (fun j => (le_div_iff₀ hy).2 (hnorm j ▸ mvpoly_poly_ideal_exists_lem_42 j))
      (div_nonneg (zero_le_one.trans hβ) hy.le))
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 1 ≤ w.bound 2 ^ M * (w.bound CoreArithmeticNs1070 * ((⨆ j, w.norm (P.value_2 (σ j))) * w.norm (P.value_2 a))) := by
    have hreg : ∀ j, PolynomialRingsNs314 P.pt (c j * (σ j * a)) :=
      fun j => (localRing P.pt).mul_mem (hc j) ((localRing P.pt).mul_mem (hσ j) ha.2.1)
    have h1 := (sum_eq_lem_2572 P Finset.univ _ hreg).2
    rw [hsum, schemes_curves_eq_lem_3934] at h1
    have h2 := coeff_deg_norm_le_lem hPL w Finset.univ (fun j => P.value_2 (c j * (σ j * a)))
      (w.bound CoreArithmeticNs1070 * ((⨆ j, w.norm (P.value_2 (σ j))) * w.norm (P.value_2 a))) (fun j _ => by
        rw [P.core_arithmetic_ne_zero_lem_250 (hc j) ((localRing P.pt).mul_mem (hσ j) ha.2.1), (witt_subspace_eq_of_mvpoly_poly_lem_350 _ _).1, hnorm j]
        exact mul_le_mul (hcb j) (mul_le_mul_of_nonneg_right (h_le_hyp_4488 j) hy.le)
          (mul_nonneg (witt_subspace_eq_of_mvpoly_poly_lem_350 _ 0).2.2.1 hy.le) (zero_le_one.trans hβ)) (by positivity)
    rw [← h1, core_arithmetic_eq_lem_222 hPL w, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  have h := log_abs_le_lem_64 hy hβ h_step_hyp_50378 hl h_eq_hyp_8056 polynomial_rings_le_of_mvpoly_poly_lem_152
  rw [((hPL F).2.1 w _ _).2.1, abs_prod_le_lem_16 hPL w, abs_prod_le_lem_16 hPL w]
  exact h

private theorem log_height_finrank_le_of_abs_lem (hPL : WittSubspaceNs188) {k : Type} [Field k] [NumberField k] {F : Type} [Field F]
    [NumberField F] [Algebra k F] {M : ℕ} (x : Fin M → F) (lam : Place F → ℝ) (N : ℕ+)
    (h : ∀ w, 0 < ⨆ j, w.norm (x j) ∧ |lam w - Real.log (⨆ j, w.norm (x j))| ≤ Real.log (w.bound N)) :
    |(∑ᶠ w, lam w) / finrank k F - Height.logHeight x / finrank k F| ≤ 2 * finrank ℚ k * Real.log (N : ℕ) := by
  classical
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := hPL F
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ j, x j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have w : Place F := Sum.inl (Classical.arbitrary _)
    have h0 : (⨆ j, w.norm (x j)) ≤ 0 :=
      Real.iSup_le (fun j => by rw [hcon j, card_sum_eq_zero_lem hPL w]) le_rfl
    linarith [(h w).1]
  have hx : x ≠ 0 := fun h0 => hj0 (congrFun h0 ideal_zmod_eventually_lem)
  have h_finite_hyp_166 : (Function.support fun w : Place F => Real.log (⨆ j, w.norm (x j))).Finite := by
    have hE : ∀ j, {w : Place F | x j ≠ 0 ∧ w.norm (x j) ≠ 1}.Finite := fun j => by
      by_cases hj : x j = 0
      · simp [hj]
      · exact (witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.1 (x j) hj).1.subset fun w hw => hw.2
    refine (Set.finite_iUnion hE).subset fun w hw => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
    have hle : ∀ j, w.norm (x j) ≤ 1 := fun j => by
      by_cases hj : x j = 0
      · rw [hj, card_sum_eq_zero_lem hPL w]
        exact zero_le_one
      · exact (hno j hj).le
    have h1 : (⨆ j, w.norm (x j)) = 1 := le_antisymm (Real.iSup_le hle zero_le_one)
      (le_ciSup_of_le (f := fun j => w.norm (x j)) (Set.finite_range _).bddAbove ideal_zmod_eventually_lem (hno ideal_zmod_eventually_lem hj0).ge)
    exact hw (by simp only [h1, Real.log_one])
  have val_fld_4070 : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hB := (witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.1 _ val_fld_4070).1
  have h_step_hyp_42790 : ∀ w : Place F, w ∉ {w : Place F | w.norm ((N : ℕ) : F) ≠ 1} → Real.log (w.bound N) = 0 := by
    intro w hw
    simp only [Set.mem_setOf_eq, not_not] at hw
    simp [Place.bound, hw]
  set d : Place F → ℝ := fun w => lam w - Real.log (⨆ j, w.norm (x j)) with hd
  have h_step_hyp_38314 : Function.support d ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    have := (h w).2
    rw [h_step_hyp_42790 w hno] at this
    exact hw (abs_nonpos_iff.1 this)
  have h_le_hyp_3448 : (Function.support fun w : Place F => Real.log (w.bound N)) ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    exact hw (h_step_hyp_42790 w hno)
  have hsplit : (∑ᶠ w, lam w) = (∑ᶠ w, d w) + ∑ᶠ w : Place F, Real.log (⨆ j, w.norm (x j)) := by
    rw [← finsum_add_distrib ((hB.toFinset.finite_toSet).subset h_step_hyp_38314) h_finite_hyp_166]
    exact finsum_congr fun w => by simp [hd]
  have hsum : |∑ᶠ w, d w| ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.1 N, finsum_eq_sum_of_support_subset _ h_step_hyp_38314, finsum_eq_sum_of_support_subset _ h_le_hyp_3448]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => (h w).2)
  rw [witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2 (Fin M) x hx, hsplit, ← sub_div, add_sub_cancel_right, abs_div, Nat.abs_cast]
  have h_log_le_hyp_632 : 0 ≤ Real.log (N : ℕ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    refine hsum.trans (le_of_eq ?_)
    rw [← Module.finrank_mul_finrank ℚ k F]
    push_cast
    ring

end SchemesCurvesValuesNs

open SchemesCurvesValuesNs in
theorem schemes_curves_eq_lem_2282 : SchemesCurvesValuesNs := by
  intro hPL h_step_hyp_7626 h_step_hyp_40508 h_le_hyp_15198 h_le_hyp_7960 h_det_ne_zero_hyp_60 G hBC k _ _ V A l M σ hl hσ h_step_hyp_3184
  obtain ⟨q, s, 𝒜, coeff_ne_zero_of_val_lem, hA⟩ := h_step_hyp_7626 k V Unit fun _ => A
  choose a ha using hA ()
  obtain ⟨g, hg⟩ := schemes_curves_exists_lem_136 h_step_hyp_40508 𝒜
  have h_step_hyp_28896 : ∀ x, x ∉ A.supp_eventually_lem → IsUnitAt x (A.eqn x) := fun x hx => not_not.1 hx
  have h_eq_hyp_322 : ∀ i j x, σ j * a i = σ j * A.eqn x * (a i / A.eqn x) := fun i j x => by
    have he := A.schemes_curves_ne_zero_lem_142 x
    field_simp
  have h_step_hyp_40506 : ∀ i j, ∀ x ∈ (𝒜.U i).1, PolynomialRingsNs314 x (σ j * a i) := fun i j x hx => by
    rw [h_eq_hyp_322 i j x]
    have h := hσ j x
    rw [pow_one] at h
    exact (localRing x).mul_mem h (ha i x hx).2.1
  have hunit : ∀ i, ∀ x ∈ (𝒜.U i).1, ∃ j, σ j * a i ≠ 0 ∧ PolynomialRingsNs314 x (σ j * a i)⁻¹ := fun i x hx => by
    obtain ⟨j, hj⟩ := h_step_hyp_3184 x
    have h := hj.mul (ha i x hx)
    rw [← h_eq_hyp_322 i j x] at h
    exact ⟨j, h.1, h.2.2⟩
  have core_arithmetic_le_lem_6836 : ∀ i, ∃ c : Fin M → V.K, (∀ j, ∀ x ∈ (𝒜.U i).1, PolynomialRingsNs314 x (c j)) ∧
      ∑ j, c j * (σ j * a i) = 1 := fun i => by
    obtain ⟨x, hx⟩ := coeff_ne_zero_of_val_lem i
    have : Nonempty (𝒜.U i).1 := ⟨⟨x, hx⟩⟩
    exact sum_mem_lem_528 (𝒜.U i).2 (fun j => σ j * a i) (h_step_hyp_40506 i) (hunit i)
  choose c hc h_step_hyp_54984 using core_arithmetic_le_lem_6836
  choose WittSubspaceWeightNs10 hN1 using fun i => h_le_hyp_7960 k V A l (𝒜.U i) (a i) s (𝒜.t i) hl (ha i) (𝒜.mvpolyPolyDef_1202 i)
    (factorial_2 (G g))
  choose N2 hN2 using fun i j => h_le_hyp_15198 k V (Fin s) (𝒜.t i) (σ j * a i) ((𝒜.mvpolyPolyDef_1202 i _).1 (h_step_hyp_40506 i j))
    (factorial_2 (G g))
  choose MatrixLinearNs1366 prop_fld_854 using fun i j => h_le_hyp_15198 k V (Fin s) (𝒜.t i) (c i j) ((𝒜.mvpolyPolyDef_1202 i _).1 (hc i j))
    (factorial_2 (G g))
  obtain ⟨CoreArithmeticNs1070, h_le_hyp_4398⟩ : ∃ CoreArithmeticNs1070 : ℕ+, CoreArithmeticNs1070 = ∏ i, (WittSubspaceWeightNs10 i * ∏ j, (N2 i j * MatrixLinearNs1366 i j)) := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_3242 : ∀ i, WittSubspaceWeightNs10 i ∣ CoreArithmeticNs1070 := fun i => h_le_hyp_4398 ▸
    (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem (fun i => WittSubspaceWeightNs10 i * ∏ j, (N2 i j * MatrixLinearNs1366 i j)) (Finset.mem_univ i))
  have h_dvd_hyp_76 : ∀ i j, N2 i j * MatrixLinearNs1366 i j ∣ CoreArithmeticNs1070 := fun i j => h_le_hyp_4398 ▸
    (Finset.dvd_prod_of_mem (fun j => N2 i j * MatrixLinearNs1366 i j) (Finset.mem_univ j)).trans ((dvd_mul_left _ _).trans
      (Finset.dvd_prod_of_mem (fun i => WittSubspaceWeightNs10 i * ∏ j, (N2 i j * MatrixLinearNs1366 i j)) (Finset.mem_univ i)))
  obtain ⟨MatrixLinearSysNs, val_fld_588, h_step_hyp_52184⟩ := (h_det_ne_zero_hyp_60 k V).2.1 A
  obtain ⟨TensorLiouvilleNs172, h_le_hyp_14548, h_step_hyp_3570⟩ := mvpoly_poly_ne_zero_lem_248 h_det_ne_zero_hyp_60 V 𝒜.τ 𝒜.independent (G g)
  let ArtinGaloisNs2428 : Fin (q + 1) → Closeds V.X := fun i => ⟨((𝒜.U i).1 : Set V.X)ᶜ, (𝒜.U i).1.isOpen.isClosed_compl⟩
  have hZ2 : ∀ i, ArtinGaloisNs2428 i ≠ ⊤ := fun i h => by
    obtain ⟨x, hx⟩ := coeff_ne_zero_of_val_lem i
    have hx' : x ∈ (ArtinGaloisNs2428 i : Set V.X) := by
      rw [h, Closeds.coe_top]
      trivial
    exact hx' hx
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_prod_le_hyp_14⟩ := (h_det_ne_zero_hyp_60 k V).2.2 (Option (Option (Fin (q + 1))))
    (fun o => o.elim MatrixLinearSysNs fun o' => o'.elim TensorLiouvilleNs172 ArtinGaloisNs2428) (by rintro (_ | _ | i); exacts [val_fld_588, h_le_hyp_14548, hZ2 i])
  refine ⟨Z, 2 ^ M * CoreArithmeticNs1070 ^ 3, 2 * finrank ℚ k * Real.log ((2 ^ M * CoreArithmeticNs1070 ^ 3 : ℕ+) : ℕ), IsConvexMeasureExistsPred82, ?_⟩
  intro F _ _ _ P h_le_hyp_2190
  have hmem : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact h_le_hyp_2190 (h_prod_le_hyp_14 (some (some i)) h)
  have hsupp : P.pt ∉ A.supp_eventually_lem := fun h => h_le_hyp_2190 (h_prod_le_hyp_14 none (h_step_hyp_52184 h))
  have hgen : ¬ Exceptional (G g) (P.value_2 ∘ 𝒜.τ) := by
    rintro ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩
    have hu := h_step_hyp_3570 P.pt (fun h => h_le_hyp_2190 (h_prod_le_hyp_14 (some none) h)) H h_ne_zero_hyp_280 h_step_hyp_60686
    have hτ : ∀ b, PolynomialRingsNs314 P.pt (𝒜.τ b) :=
      fun b => (𝒜.mvpolyPolyDef_1202 0 _).2 (Algebra.subset_adjoin ⟨_, rfl⟩) _ (hmem 0)
    exact (P.schemes_curves_iff_lem_154.2 hu) ((mvpoly_poly_supp_exists_lem_4 P 𝒜.τ hτ H).2.trans hH)
  have h_step_hyp_7160 := (hBC g k V q s 𝒜 hg F P hmem).resolve_left hgen
  have hE := h_step_hyp_28896 _ hsupp
  have h_step_hyp_59072 : ∀ j, PolynomialRingsNs314 P.pt (σ j) := fun j => by
    have h := (localRing P.pt).mul_mem (hσ j P.pt) hE.2.2
    rwa [pow_one, mul_inv_cancel_right₀ (A.schemes_curves_ne_zero_lem_142 _)] at h
  have h_step_hyp_14294 : ∀ w : Place F, 0 < ⨆ j, w.norm (P.value_2 (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.value_2 (σ j)))| ≤ Real.log (w.bound (2 ^ M * CoreArithmeticNs1070 ^ 3)) := by
    intro w
    obtain ⟨i, hi⟩ := convex_measure_exists_lem_402 𝒜 P w hmem
    have hti := h_step_hyp_7160 w i hi
    have h_step_hyp_33672 : ∀ j, PolynomialRingsNs314 P.pt (𝒜.t i j) :=
      fun j => (𝒜.mvpolyPolyDef_1202 i _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hmem i)
    have hau : IsUnitAt P.pt (a i) := by
      have h := (ha i _ (hmem i)).mul hE
      rwa [div_mul_cancel₀ _ (A.schemes_curves_ne_zero_lem_142 _)] at h
    have hpos : 0 < w.bound CoreArithmeticNs1070 := zero_lt_one.trans_le ((hPL F).2.1 w CoreArithmeticNs1070 1).1
    refine schemes_curves_prop_of_log_abs_lem hPL l σ P w (a i) (c i) CoreArithmeticNs1070 h_step_hyp_59072 hau (fun j => hc i j _ (hmem i)) (h_step_hyp_54984 i) ?_
      (fun j => ?_) (fun j => ?_)
    · exact (hN1 i F P w (hmem i) hsupp hti).trans
        (Real.log_le_log (zero_lt_one.trans_le ((hPL F).2.1 w _ 1).1) (witt_subspace_le_lem_860 hPL w (core_arithmetic_eq_lem_3242 i)))
    · exact (hN2 i j F P w h_step_hyp_33672 hti).2.trans
        (witt_subspace_le_lem_860 hPL w ((dvd_mul_right _ _).trans (h_dvd_hyp_76 i j)))
    · exact (prop_fld_854 i j F P w h_step_hyp_33672 hti).2.trans
        (witt_subspace_le_lem_860 hPL w ((dvd_mul_left _ _).trans (h_dvd_hyp_76 i j)))
  exact ⟨fun w => (h_step_hyp_14294 w).2, log_height_finrank_le_of_abs_lem hPL (P.value_2 ∘ σ) (l F P) _ h_step_hyp_14294⟩

end Arithmetic2.CompleteVarieties
