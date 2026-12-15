import Mathlib
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.MatrixLinearNs1600
open MvPowerSeries Finset
open Ideal (span)

theorem tendsto_eq_lem_400 {B : Type} [CommRing B] {I J : Ideal B} (c : IsAdicComplete I B) (l : I ≤ J) {n : ℕ} (h : J ^ (n + 1) ≤ I) :
    IsAdicComplete J B := by
  have m : ∀ k, J ^ ((n + 1) * k) • (⊤ : Submodule B B) ≤ I ^ k • ⊤ := fun k =>
    Submodule.smul_mono_left (by rw [pow_mul]; exact Ideal.pow_right_mono h k)
  refine { haus' := fun x e => IsHausdorff.haus c.toIsHausdorff x fun k => (e _).mono (m k), prec' := fun f e => ?_ }
  obtain ⟨L, hL⟩ := IsPrecomplete.prec c.toIsPrecomplete (f := fun k => f ((n + 1) * k)) fun l => (e (Nat.mul_le_mul_left _ l)).mono (m _)
  exact ⟨L, fun k => (e (Nat.le_mul_of_pos_left k n.succ_pos)).trans ((hL k).mono (Submodule.smul_mono_left (Ideal.pow_right_mono l k)))⟩

theorem mvpoly_poly_eq_lem_4 {A : Type} [CommRing A] (g : PowerSeries A) (N : ℕ) : ∃ r, g = ∑ n ∈ range N, .C (g.coeff n) * .X ^ n + .X ^ N * r :=
  (PowerSeries.X_pow_dvd_iff.2 fun m h => by simp [PowerSeries.coeff_X_pow, h]).imp fun _ => eq_add_of_sub_eq'

variable {F : Type} [Field F] {ν : AbsoluteValue F ℝ} {V : ValuationSubring F} (matrixDetDef_36 : ∀ x, x ∈ V ↔ ν x ≤ 1)
theorem convex_measure_prop_lem_8 [IsAlgClosed F] : Infinite (IsLocalRing.ResidueField V) :=
  have : IsAlgClosed (IsLocalRing.ResidueField V) := .of_exists_root _ fun q m i => by
    obtain ⟨Q, rfl, d, M⟩ := Polynomial.lifts_and_degree_eq_and_monic
      ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective _ IsLocalRing.residue_surjective q)) m
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero F Q (d ▸ (Polynomial.degree_pos_of_irreducible i).ne')
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨Q, M, ha⟩ : IsIntegral V a)
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at ha
    exact ⟨IsLocalRing.residue V a, by rw [Polynomial.eval_map, Polynomial.eval₂_hom, show Q.eval a = 0 from Subtype.ext ha, map_zero]⟩
  inferInstance

include matrixDetDef_36
theorem val_iff_lem_160 {a b : V} : a ∣ b ↔ ν b ≤ ν a := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨c, rfl⟩
    exact (map_mul ν a.1 c.1).trans_le (mul_le_of_le_one_right (ν.nonneg _) ((matrixDetDef_36 _).1 c.2))
  by_cases z : a.1 = 0
  · rw [z, map_zero] at h
    rw [show b = 0 from Subtype.ext (ν.eq_zero.1 (h.antisymm (ν.nonneg _)))]; exact dvd_zero _
  · exact ⟨⟨b / a, (matrixDetDef_36 _).2 ((map_div₀ ν _ _).trans_le (div_le_one_of_le₀ h (ν.nonneg _)))⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
theorem subsetEqualIndicator {a : V} : IsUnit a ↔ 1 ≤ ν a := isUnit_iff_dvd_one.trans ((val_iff_lem_160 matrixDetDef_36).trans (by simp))
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {ι : Type} [Finite ι] (a : V) (τ : ι → V) : ∃ π : V, (π = a ∨ ∃ i, π = τ i) ∧ π ∣ a ∧ ∀ i, π ∣ τ i := by
  obtain ⟨o, h⟩ := Finite.exists_max fun o : Option ι => ν (o.elim a τ : V)
  exact ⟨_, by cases o; exacts [.inl rfl, .inr ⟨_, rfl⟩], (val_iff_lem_160 matrixDetDef_36).2 (h none), fun i => (val_iff_lem_160 matrixDetDef_36).2 (h (some i))⟩
theorem mvpoly_poly_val_lt_lem_4 {σ W : Type} [CommRing W] (ev : MvPowerSeries σ W →+* V) (h : ∀ x : V, ∃ a, ν (x - ev (C a) : V) < 1) (i : σ) :
    ν (ev (X i)) < 1 := not_le.1 fun k => by
  obtain ⟨y, e⟩ := ((subsetEqualIndicator matrixDetDef_36).2 k).exists_right_inv
  obtain ⟨a, l⟩ := h y
  have u := (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 - X i * C a : MvPowerSeries σ W)).map ev
  rw [map_sub, map_one, map_mul, ← e, ← mul_sub] at u
  exact l.not_ge ((subsetEqualIndicator matrixDetDef_36).1 (isUnit_of_mul_isUnit_right u))

variable {ϖ : V} (c : IsAdicComplete (span {ϖ}) V) (h0 : 0 < ν ϖ) (h1 : ν ϖ < 1)
include c h0 h1
theorem computable_eq_lem_48 {ι : Type} [Finite ι] {τ : ι → V} (h : ∀ i, ν (τ i) < 1) : ∃ I : Ideal V, IsAdicComplete I V ∧ ∀ i, τ i ∈ I := by
  obtain ⟨π, a, b, d⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 matrixDetDef_36 ϖ τ
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one h0 (y := ν π) (by rcases a with rfl | ⟨i, rfl⟩; exacts [h1, h i])
  refine ⟨span {π}, tendsto_eq_lem_400 c (Ideal.span_singleton_le_span_singleton.2 b) (n := n) ?_, fun i => Ideal.mem_span_singleton.2 (d i)⟩
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, pow_succ]
  exact ((val_iff_lem_160 matrixDetDef_36).2 ((map_pow ν π.1 n).trans_le l.le)).mul_right _

omit c in
theorem IsMatrixLinearLePred76 [IsAlgClosed F] (sum_le_lem_288 : IsNonarchimedean ν) (g : PowerSeries V) {T : ℝ} (MatrixLinearNs2180 : 0 < T)
    (h : ∀ a, ∃ e : PowerSeries V →+* V, (∀ x, e (.C x) = x) ∧ e .X = ϖ * a ∧ ν (e g) ≤ T) (n : ℕ) : ν (g.coeff n : V) * ν ϖ ^ n ≤ T :=
  not_lt.1 fun l => by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one MatrixLinearNs2180 h1
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := exists_max_image (range (N + (n + 1))) (fun n => ν (g.coeff n * ϖ ^ n : V)) ⟨n, mem_range.2 (by omega)⟩
  have l' : T < ν (g.coeff k * ϖ ^ k : V) := l.trans_le (by simpa using linear_recurrence_eq_lem_500 n (mem_range.2 (by omega)))
  choose! u hu using fun n m => (val_iff_lem_160 matrixDetDef_36).2 (linear_recurrence_eq_lem_500 n m)
  have := convex_measure_prop_lem_8 (V := V)
  obtain ⟨a, ha⟩ := not_forall.1 fun e => one_ne_zero (α := IsLocalRing.ResidueField V) (by
    have z := congrArg (Polynomial.coeff · k) (Polynomial.funext (q := 0)
      (p := ∑ n ∈ range (N + (n + 1)), Polynomial.monomial n (IsLocalRing.residue V (u n))) e)
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, sum_ite_eq', linear_recurrence_eq_lem_486, if_true, Polynomial.coeff_zero] at z
    rw [← z, ← mul_left_cancel₀ (fun e => (MatrixLinearNs2180.trans l').ne' (by rw [e]; exact map_zero ν)) ((mul_one _).trans (hu k linear_recurrence_eq_lem_486)), map_one])
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  have U : IsUnit (∑ n ∈ range (N + (n + 1)), u n * a ^ n) := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
    simpa [Polynomial.eval_finset_sum] using ha)
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ := h a
  obtain ⟨r, hr⟩ := mvpoly_poly_eq_lem_4 g (N + (n + 1))
  have E : g.coeff k * ϖ ^ k * ∑ n ∈ range (N + (n + 1)), u n * a ^ n = e g + ϖ ^ N * -(ϖ ^ (n + 1) * a ^ (N + (n + 1)) * e r) := by
    rw [congrArg e hr, map_add, map_sum, mul_sum, map_mul, map_pow, e2, sum_congr rfl (g := fun n => e (.C (g.coeff n) * .X ^ n)) fun n m => by
      rw [map_mul, map_pow, e1, e2, ← mul_assoc, ← hu n m, mul_pow, mul_assoc]]
    ring
  refine l'.not_ge (((val_iff_lem_160 matrixDetDef_36).1 (U.mul_right_dvd.2 dvd_rfl)).trans ?_)
  rw [E]
  exact (sum_le_lem_288 _ _).trans (max_le matrix_linear_eq_lem_9940 (((val_iff_lem_160 matrixDetDef_36).1 (dvd_mul_right _ _)).trans ((map_pow ν ϖ.1 N).trans_le hN.le)))

variable (ex : ∀ (σ A B : Type) [Fintype σ] [CommRing A] [CommRing B] (I : Ideal B), IsAdicComplete I B → ∀ (j : A →+* B) (τ : σ → B),
    (∀ i, τ i ∈ I) → ∃ f : MvPowerSeries σ A →+* B, (∀ c, f (C c) = j c) ∧ ∀ i, f (X i) = τ i)
  (coreArithmeticDef_1672 : ∀ (σ A : Type) [Fintype σ] [CommRing A] (I : Ideal V), IsAdicComplete I V → ∀ f g : MvPowerSeries σ A →+* V, (∀ i, f (X i) ∈ I) →
    (∀ c, f (C c) = g (C c)) → (∀ i, f (X i) = g (X i)) → f = g) {σ : Type} [Fintype σ]
include ex coreArithmeticDef_1672
theorem matrix_linear_prop_of_mvpoly_poly_lem_276 (τ : σ → V) (h : ∀ i, ν (τ i) < 1) : ∃! ev : MvPowerSeries σ V →ₐ[V] V, ∀ i, ev (X i) = τ i := by
  obtain ⟨I, a, b⟩ := computable_eq_lem_48 matrixDetDef_36 c h0 h1 h
  obtain ⟨f, f1, f2⟩ := ex σ V V I a (.id V) τ b
  exact ⟨⟨f, f1⟩, f2, fun g k => AlgHom.coe_ringHom_injective (coreArithmeticDef_1672 σ V I a _ _ (fun i => (k i).symm ▸ b i)
    (fun x => (g.commutes x).trans (f1 x).symm) fun i => (k i).trans (f2 i).symm)⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_288 {W : Type} [CommRing W] (ι : W →+* V) (h : ∀ x : V, ∃ a, ν (x - ι a : V) < 1) (e : MvPowerSeries σ W →+* V)
    (k : ∀ x, e (C x) = ι x) : ∃ ev : MvPowerSeries σ V →ₐ[V] V, ev.toRingHom.comp (MvPowerSeries.map ι) = e := by
  have l := mvpoly_poly_val_lt_lem_4 matrixDetDef_36 e (by simpa only [k] using h)
  obtain ⟨I, a, b⟩ := computable_eq_lem_48 matrixDetDef_36 c h0 h1 l
  obtain ⟨f, hf, -⟩ := matrix_linear_prop_of_mvpoly_poly_lem_276 matrixDetDef_36 c h0 h1 ex coreArithmeticDef_1672 _ l
  exact ⟨f, (coreArithmeticDef_1672 σ W I a _ _ b (fun x => (k x).trans ((congrArg f (map_C ι x)).trans (f.commutes _)).symm)
    fun i => ((congrArg f (map_X ι i)).trans (hf i)).symm).symm⟩
theorem ideal_lt_lem_4 [IsAlgClosed F] (sum_le_lem_288 : IsNonarchimedean ν) (cs : ∀ I : Ideal V, IsAdicComplete I V →
      IsAdicComplete (I.map C ⊔ span (Set.range (X : Unit → MvPowerSeries Unit V))) (MvPowerSeries Unit V))
    (G : MvPowerSeries σ V) (ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : MvPowerSeries σ V →ₐ[V] V) (A ρ : ℝ) (B : ℕ) (constantZero : 0 < B) (r1 : ν ϖ ^ B ≤ ρ) (r2 : ρ < 1)
    (d : ∀ i, ν (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (X i) - ev (X i) : V) ≤ ρ)
    (h : ∀ e : MvPowerSeries σ V →ₐ[V] V, (∀ i, ν (e (X i) - ev (X i) : V) ≤ ν ϖ ^ B) → ν (e G) ≤ ν ϖ ^ A) : ν (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 G) ≤ ρ ^ (A / B) := by
  have l : ∀ (e : MvPowerSeries σ V →ₐ[V] V) i, ν (e (X i)) < 1 := fun e => mvpoly_poly_val_lt_lem_4 matrixDetDef_36 e.toRingHom fun x =>
    ⟨x, by rw [show e.toRingHom (C x) = x from e.commutes x]; simp⟩
  have pB : ν (ϖ ^ B : V) = ν ϖ ^ B := map_pow ν ϖ.1 B
  have t0 := pow_pos h0 B
  have IsCoreArithmeticExistsPred468 := t0.trans_le r1
  obtain ⟨π, a, -, b⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 matrixDetDef_36 (ϖ ^ B) fun i => matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (X i) - ev (X i)
  have h_le_hyp_14584 : ν π ≤ ρ := by rcases a with rfl | ⟨i, rfl⟩; exacts [pB.trans_le r1, d i]
  choose u hu using b
  obtain ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := computable_eq_lem_48 matrixDetDef_36 c h0 h1 (l ev)
  obtain ⟨ℓ, l1, sqrtNormIntegralDef⟩ := ex σ V _ _ (cs I core_arithmetic_le_lem_4728) C (fun i => C (ev (X i)) + X () * C (u i)) fun i => add_mem
    (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (core_arithmetic_le_lem_2850 i))) (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩)))
  have s : ∀ s : V, ν s < 1 → ∃ e : PowerSeries V →ₐ[V] V, e .X = s ∧ ∀ i, e.comp ⟨ℓ, l1⟩ (X i) - ev (X i) = s * u i := fun s k => by
    obtain ⟨e, he, -⟩ := matrix_linear_prop_of_mvpoly_poly_lem_276 matrixDetDef_36 c h0 h1 ex coreArithmeticDef_1672 (fun _ : Unit => s) fun _ => k
    refine ⟨e, he (), fun i => ?_⟩
    show e (ℓ (X i)) - _ = _
    rw [sqrtNormIntegralDef, map_add, map_mul, he, show e (C (u i)) = _ from e.commutes _, show e (C (ev (X i))) = _ from e.commutes _]
    exact add_sub_cancel_left _ _
  have m := IsMatrixLinearLePred76 matrixDetDef_36 (ϖ := ϖ ^ B) (pB ▸ t0) (pB.trans_lt (r1.trans_lt r2)) sum_le_lem_288 (ℓ G) (Real.rpow_pos_of_pos h0 A) fun a => by
    obtain ⟨e, e1, e2⟩ := s (ϖ ^ B * a) (((val_iff_lem_160 matrixDetDef_36).1 (dvd_mul_right _ _)).trans_lt (pB.trans_lt (r1.trans_lt r2)))
    exact ⟨e, e.commutes, e1, h _ fun i => by rw [e2, mul_assoc]; exact ((val_iff_lem_160 matrixDetDef_36).1 (dvd_mul_right _ _)).trans_eq pB⟩
  obtain ⟨e, e1, e2⟩ := s π (h_le_hyp_14584.trans_lt r2)
  rw [(matrix_linear_prop_of_mvpoly_poly_lem_276 matrixDetDef_36 c h0 h1 ex coreArithmeticDef_1672 _ (l matrix_linear_ne_zero_of_mvpoly_poly_lem_16)).unique (fun _ => rfl) (y₂ := e.comp ⟨ℓ, l1⟩) fun i => sub_left_injective ((e2 i).trans (hu i).symm)]
  have q : ∀ (n : ℕ) (x : V), ν x ≤ ρ ^ (A / B - n) → ν (x * π ^ n : V) ≤ ρ ^ (A / B) := fun n x k => by
    rw [← sub_add_cancel (A / B) n, Real.rpow_add_natCast IsCoreArithmeticExistsPred468.ne']
    exact ((map_mul ν x.1 _).trans (congrArg _ (map_pow ν π.1 n))).trans_le (by have := ν.nonneg π; gcongr)
  have q' : ∀ (n : ℕ) (x : V), A / B ≤ n → ν x ≤ ρ ^ (A / B - n) := fun n x k =>
    ((matrixDetDef_36 _).1 x.2).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos IsCoreArithmeticExistsPred468 r2.le (sub_nonpos.2 k))
  obtain ⟨r, hr⟩ := mvpoly_poly_eq_lem_4 (ℓ G) ⌈A / B⌉₊
  show ν (e (ℓ G)) ≤ _
  rw [congrArg e hr, map_add, map_mul, map_pow, e1, mul_comm, map_sum]
  refine (sum_le_lem_288 _ _).trans (max_le (sum_induction _ (fun x : V => ν x ≤ _) (fun _ _ a b => (sum_le_lem_288 _ _).trans (max_le a b))
    ((map_zero ν).trans_le (by positivity)) fun n k => ?_) (q _ _ (q' _ _ (Nat.le_ceil _))))
  rw [map_mul, map_pow, e1, show e (.C _) = _ from e.commutes _]
  refine q _ _ (.trans ?_ (Real.rpow_le_rpow t0.le r1 (sub_nonneg.2 (Nat.lt_ceil.1 (mem_range.1 k)).le)))
  rw [Real.rpow_sub_natCast t0.ne', le_div_iff₀ (pow_pos t0 n), ← Real.rpow_natCast_mul h0.le, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 constantZero.ne'), ← pB]
  exact m n
end PureShimura.CoreArithmeticNs1968.MatrixLinearNs1600
