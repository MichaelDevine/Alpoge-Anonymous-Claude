import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExists
import Proofs.MatrixLinear.CoreArithmeticNs2522SubmoduleAbsMem
import Proofs.AbelianHeights.CoreArithmeticNs2522SubmoduleMem432

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g k q n r s : ℕ} {F F' : V (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {σ : Γ} {a a' : PolynomialRingsStruct384 (Fin g)}

private theorem artin_galois_eq_lem_3670 (hq : Even q) (h' : MatrixLinearNs1424 X.Ω X.lattice q F')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (h : ConvexMeasureNs1152 (X.action σ) n a a') :
    σ.1 (F (linear_recurrence_eq_of_computable_lem a)) = F' (linear_recurrence_eq_of_computable_lem a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.polynomial_rings_exists_lem_268 σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.core_arithmetic_mem_of_norm_lem (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.core_arithmetic_eq_lem_9014 hl (h.core_arithmetic_mem_lem_36 n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.core_arithmetic_eq_lem_3816 h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (linear_recurrence_eq_of_computable_lem a'), mvpoly_poly_eq_lem_4, matrix_linear_eq_zero_lem_906, core_arithmetic_eq_lem_15624, core_arithmetic_eq_lem_14402,
    ← core_arithmetic_eq_lem_11608, hz, PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) (q * z) (by push_cast; ring), PolynomialRingsNs1402.torus_fourier_ne_zero_lem, one_mul]

private theorem artin_galois_eq_zero_of_cont_lem (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (linear_recurrence_eq_of_computable_lem a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ => ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • coreArithmeticDef_1954 (fun i => ⌊r ^ j / k * x.1 i⌋, fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [core_arithmetic_eq_lem_6752 (by positivity)]; exact X.exponent _ (inj_mem_lem_12 _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by simpa [linear_recurrence_eq_of_computable_lem, coreArithmeticDef_1954] using key _

end

variable {K : AlgClosureLoc10} [NumberField K] {e : AlgebraicNumbers →+* ℂ} {X : PolynomialRingsNs1366 g k (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : AlgebraicNumbers →+* PadicAlgCl p}

private theorem submodule_exists_lem_74 (s₀ : s ≠ 0) (hs : Even s) (cont : X.IsPolynomialRingsExistsPred4 e) {κ : ℂ} (inf_place_fld_8 : κ ≠ 0)
    (hκ : ∀ a, κ * CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a) ∈ (valPrimeDef ι).toSubring.map e) : ∃ (n : ℕ) (Φ : Fin n → V (Fin g) → ℂ),
      (∀ i, MatrixLinearNs1424 X.Ω X.lattice (s ^ 2) (Φ i) ∧ (∀ σ, CoreArithmeticNs1308 σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (linear_recurrence_eq_of_computable_lem a) ∈ (valPrimeDef ι).toSubring.map e) ∧
      submoduleMatrixDef_4 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, mvpoly_poly_eq_lem_416⟩ := X.matrix_linear_eq_lem_12966 s₀ hs
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  let G (b : {b : MatrixLinearNs1568 (Fin g) (s * k) // IsSubmoduleMatrixExistsPred2 X.lattice s (polynomialRingsDef_1072 b)}) : submoduleMatrixDef_4 X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.matrix_linear_prop_lem_704 hs b.2⟩
  have span : submoduleMatrixDef_4 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) := fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.sum_eq_lem_1220 s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : IsSubmoduleMatrixExistsPred2 X.lattice s (polynomialRingsDef_1072 b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ inf_place_fld_8).1 (Submodule.subset_span ⟨⟨b, d⟩, rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ valPrimeDef ι := ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← matrix_exists_lem_124, PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), PolynomialRingsNs1402.torus_fourier_ne_zero_lem]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (linear_recurrence_eq_of_computable_lem a) ∈ (valPrimeDef ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_, root (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b.1) (s • a)), rfl⟩) (hκ (s • a + polynomialRingsDef_1072 b.1)) using 1
    rw [hε, mul_left_comm, matrix_linear_eq_zero_lem_906, ← Complex.ofReal_ratCast, ← core_arithmetic_eq_lem_15624, core_arithmetic_lt_lem_812]
    simp [G, wittSubspaceDef_16, mvpoly_poly_eq_lem_4]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧ (G b).1 (linear_recurrence_eq_of_computable_lem a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero inf_place_fld_8 (matrix_linear_ne_zero_lem_496 X.absDef_314 s₀ _) (X.matrix_linear_eq_zero_lem_1394 s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set AlgebraicNumbers)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ := artin_galois_eq_of_discr_finrank_lem (e.comp (algebraMap L AlgebraicNumbers)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := SubmoduleSumNcardStruct (Γ := SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by rw [map_mul]; rfl) mvpoly_poly_eq_lem_416 (G b) fun σ h => by
    have IsMatrixMatrixExistsPred12 := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.matrix_linear_ne_zero_lem_348 s₀ hs IsMatrixMatrixExistsPred12
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.core_arithmetic_eq_lem_19078 (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, inf_place_fld_8] using (hd _ b.2).smul κ))
    have v := X.core_arithmetic_eq_lem_3816 (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (IsMatrixMatrixExistsPred12 _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc, mul_nsmul,
        core_arithmetic_eq_lem_6752 (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : submoduleMatrixDef_4 X.Ω X.lattice (s ^ 2)) (h : ∀ a, IsAlgebraic ℚ (Ψ.1 (linear_recurrence_eq_of_computable_lem a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (linear_recurrence_eq_of_computable_lem a) ∈ (valPrimeDef ι).toSubring.map e := by
    choose z hz using fun a => matrix_linear_exists_lem_1038 e (h a)
    have : z ∈ Submodule.span AlgebraicNumbers (Set.range y) := by
      refine submodule_mem_lem_432 e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ linear_recurrence_eq_of_computable_lem Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (ArtinGaloisNs790.ArtinGaloisNs2322.measurable_lt_lem_8 (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a => ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ valPrimeDef ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (ideal_prime_norm_iff_lem.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, ArtinGaloisNs790.ArtinGaloisNs2322.norm_lt_lem_4, inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans ArtinGaloisNs790.ArtinGaloisNs2322.measurable_lt_lem_8) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m => scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).polynomial_rings_eq_lem_8.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.abs_ne_zero_of_finrank_lem a'
    obtain ⟨u, u₁, tensorLiouvilleDef_56⟩ := X.core_arithmetic_mem_lem_496 (t j) (n := 2 * n) (by positivity) a'
    rw [← X.core_arithmetic_eq_lem_3816 (ρ _ (G x.1)).2 (conj _ _) n₀ (tensorLiouvilleDef_56 n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘ (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ submoduleMatrixDef_4 X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [mvpoly_poly_eq_lem_416, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem artin_galois_ne_zero_lem_452 : IsIrredExistsPred2 := by
  rintro K _ e g k X w E r s π hr s₀ hs complex_analytic_eq_zero_of_mvpoly_poly_lem_12 polynomial_rings_eq_zero_of_inj_lem_4 cont ⟨κ, inf_place_fld_8, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : CoreArithmeticNs92 K) : ∃ σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (SchemesCurvesNs286.T.prime_spectrum_ideal_prop_lem e γ.1).elim fun σ h => ⟨⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : MatrixLinearNs1424 X.Ω X.lattice d F) (c : ∀ σ, CoreArithmeticNs1308 σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (linear_recurrence_eq_of_computable_lem a) = e z) (γ : CoreArithmeticNs92 K) (f : IsNormAbsPrimeLePred E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ artin_galois_eq_lem_3670 hd h (c σ) (r₀ j) ha (polynomial_rings_eq_zero_of_inj_lem_4 σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul, core_arithmetic_eq_lem_6752 (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := submodule_exists_lem_74 s₀ hs cont inf_place_fld_8 hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := matrix_linear_mem_of_matrix_lem_56 E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.polynomial_rings_exists_lem_268 σ (r₀ j) a
      exact ⟨⟨a', j, h.core_arithmetic_mem_lem_36 (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂, artin_galois_eq_lem_3670 ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ submoduleMatrixDef_4 X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (linear_recurrence_eq_of_computable_lem t) := by simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩, fun σ l =>
      Finset.sum_induction _ (fun F => CoreArithmeticNs1308 σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (artin_galois_eq_zero_of_cont_lem (X := X) hr (sub_mem (sum_mem fun l _ => Submodule.smul_mem _ _ (form l))
            (show _ ∈ submoduleMatrixDef_4 _ _ _ from (hΦ i).1)).1.cont_eq_lem_16 fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := ArtinGaloisNs790.ArtinGaloisNs2322.artin_galois_eq_lem_9026 K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ localRing w ↔ ‖E.e a‖ ≤ 1 := SchemesCurvesNs36.ArtinGaloisNs896.val_le_lem_2 ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show localRing w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := localRing w) complex_analytic_eq_zero_of_mvpoly_poly_lem_12]
    refine fun q => q.exists_right_inv.elim fun b hb => (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : AlgebraicNumbers) * _ = 1 from congrArg (fun x : localRing w => ((x : K) : AlgebraicNumbers)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), ideal_prime_norm_iff_lem.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : AlgebraicNumbers) = (π : K) * (b : K) from congrArg (fun x : localRing w => ((x : K) : AlgebraicNumbers)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end CoreArithmeticNs2522
