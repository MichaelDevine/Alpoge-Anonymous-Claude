import Proofs.ArtinGalois.LinearRecurrenceNs164PolynomialRingsNs1928
import Proofs.LinearRecurrence.TensorLiouvilleNs180LinearRecurrenceNs94
import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt
import Proofs.ArtinGalois.MatrixLinearNs790CoreArithmeticNs3878
import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10
import Proofs.PolynomialRings.PolynomialRingsEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimura.LinearRecurrenceNs164
open Module IntermediateField NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550)
open TensorLiouvilleNs180 (One LinearRecurrenceNs94)
open Top (CoreArithmeticNs2402)
variable {Y : Set ℂ} {M : ℕ}

theorem ext' (K : CoreArithmeticNs2402) [FiniteDimensional ℚ K] (ι : K →ₐ[ℚ] ℂ) : ∃ σ : LinearRecurrenceNs94, ∀ a : K, σ a = ι a :=
  (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 K.toSubfield (finBasis ℚ K).equivFun.injective.countable).1 ι.toRingHom
def MatrixLinearNs1204 (Y : Set ℂ) : Prop := ∀ σ : LinearRecurrenceNs94, ∀ a ∈ Y, σ a ∈ Y
def ArtinGaloisNs1938 (Y : Set ℂ) (M : ℕ) : Prop := 0 < M ∧ ∀ (l : ℕ) (O : ValuationSubring ℂ) σ, l.Prime → O.valuation l < 1 → MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1728 O σ →
  ¬ l ∣ M → ∀ a ∈ Y, σ a = a
theorem polynomial_rings_eq_lem_5384 {O σ} (h : MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1728 O σ) {a : ℂ} (i : IsIntegral ℤ a) : O.valuation (σ a - a) < 1 :=
  h a (i.tower_top (A := ℚ)).isAlgebraic (matrix_linear_mem_lem_264 O i)
theorem val_eq_of_galois_lem (f : Y.Finite) (s : MatrixLinearNs1204 Y) (h : ∀ a ∈ Y, IsAlgebraic ℚ a) : ∃ M, ArtinGaloisNs1938 Y M :=
  (matrix_linear_finite_of_matrix_lem f h).imp fun M e => ⟨e.1, fun l O σ p v i d a m => ((e.2 a m).2 _ (s σ a m) O (by
    simpa using polynomial_rings_eq_lem_5384 i (e.2 a m).1)).resolve_left fun t => d (p.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 (tensor_liouville_eq_zero_lem_2 O p v t)))⟩
theorem prod_mem_of_submodule_lem_12 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (core_arithmetic_eq_lem_10620 : MatrixLinearNs2372.ComplexAnalyticNs108.IsTotDegExistsPred4) (core_arithmetic_eq_lem_13686 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) (ch : E.PolynomialRingsMapsNs) (pl : ArtinGaloisNs1064.IsValIffPred16) (m : ℕ) : ∃ c : ℕ, ∀ Y M, Y.Finite →
    Y.ncard ≤ m → MatrixLinearNs1204 Y → ArtinGaloisNs1938 Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ r, 0 < r → ∃ p,
      (¬ p ∣ M ∧ ∃ v : ArtinGaloisNs2550 p, One v (adjoin ℚ Y)) ∧ 0 < p ∧ ¬ p ∣ r ∧ (p : ℝ) ≤ (Real.log M + Real.log r + 2) ^ c := by
  classical
  obtain ⟨c, ch⟩ := ch
  obtain ⟨c', core_arithmetic_eq_lem_10620⟩ := core_arithmetic_eq_lem_10620
  refine ⟨((m + 1) ^ m + ((m + 1) ^ m) ^ c' + 1 + 1) * c, fun Y M f hm s ⟨M0, u⟩ => ?_⟩
  have := f.fintype
  obtain ⟨k, _, -, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := f1 ⊥ Y Subtype.val (Fintype.piFinset fun _ => Y.toFinset) fun σ _ =>
    Fintype.mem_piFinset.2 fun a => Set.mem_toFinset.2 (s σ a a.2)
  have le : adjoin ℚ Y ≤ k := adjoin_le_iff.2 fun a m => linear_recurrence_eq_lem_500 ⟨a, m⟩
  have : FiniteDimensional ℚ (adjoin ℚ Y) := .of_injective (inclusion le).toLinearMap (inclusion_injective le)
  have dg : (finrank ℚ (adjoin ℚ Y) : ℝ) ≤ ((m + 1) ^ m : ℕ) := Nat.cast_le.2 ((finrank_le_of_le_right le).trans (linear_recurrence_eq_lem_486.trans (by
    rw [IntermediateField.finrank_bot, one_mul, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Set.toFinset_card,
      Set.fintypeCard_eq_ncard]
    exact (Nat.pow_le_pow_left (Nat.le_succ_of_le hm) _).trans (Nat.pow_le_pow_right m.succ_pos hm))))
  refine ⟨this, galois_finrank_bij_eq_lem_2 _ fun ι a => ?_, fun r abelianHeightsDef_526 => ?_⟩
  · obtain ⟨σ, e⟩ := ext' _ ι
    exact e a ▸ adjoin_le_iff (T := (adjoin ℚ Y).comap σ.toRingHom.toRatAlgHom).2 (fun b m => subset_adjoin ℚ Y (s σ b m)) a.2
  have : NumberField (adjoin ℚ Y) := {}
  have val_iff_lem_160 : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ discr (adjoin ℚ Y) → l ∣ M := fun l p d => by_contra fun z =>
    let ⟨O, σ, a, b, x, x1, core_arithmetic_le_lem_5742⟩ := core_arithmetic_eq_lem_13686 _ l p d
    core_arithmetic_le_lem_5742 (adjoin_le_iff (T := ((σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
      (u l O σ p a b z) x1)
  generalize adjoin ℚ Y = L at *
  obtain ⟨p, Q, p1, p2, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_ne_zero_lem_70⟩ := ch L L 1 (M * r) (mul_pos M0 abelianHeightsDef_526)
  obtain ⟨v, v1, -, -, v2⟩ := pl L L (algebraMap L ℂ) 1 p Q p1 (fun z => p2 ((val_iff_lem_160 p p1 z).mul_right r)) witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
  refine ⟨p, ⟨fun z => p2 (z.mul_right r), v, v1, fun a m => v2 ⟨a, m⟩⟩, p1.pos, fun z => p2 (z.mul_left M), core_arithmetic_ne_zero_lem_70.trans ?_⟩
  have d1 := core_arithmetic_eq_lem_10620 L
  rw [← Real.log_prod fun l a => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors a).ne', ← Nat.cast_prod] at d1
  have d2 := d1.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) dg c') (Real.log_le_log (Nat.cast_pos.2 (Finset.prod_pos
    fun l a => Nat.pos_of_mem_primeFactors a)) (Nat.cast_le.2 (Nat.le_of_dvd M0 (Finset.prod_primes_dvd M
      (fun l a => (Nat.prime_of_mem_primeFactors a).prime) fun l a => val_iff_lem_160 l (Nat.prime_of_mem_primeFactors a)
        (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors a)))))) (Real.log_natCast_nonneg _) (by positivity))
  have d3 : 0 ≤ Real.log |(discr L : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have l1 := Real.log_natCast_nonneg M
  have sqrtNormIntegralDef := Real.log_natCast_nonneg r
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 abelianHeightsDef_526.ne'), pow_mul, pow_succ _ (_ + 1)]
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right (artin_galois_le_lem_3698 (by linarith) _) (by linarith))) c
  generalize (m + 1) ^ m = e at *
  push_cast
  have : (0 : ℝ) ≤ e := e.cast_nonneg
  have : (0 : ℝ) ≤ e ^ c' := by positivity
  nlinarith
theorem IsCoreArithmeticEqPred2 (finrank_eq_lem_10 : MatrixLinearNs2372.MatrixLinearNs1854.MatrixLinearNs756) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (core_arithmetic_eq_lem_10620 : MatrixLinearNs2372.ComplexAnalyticNs108.IsTotDegExistsPred4) (core_arithmetic_eq_lem_13686 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) (ch : E.PolynomialRingsMapsNs) (pl : ArtinGaloisNs1064.IsValIffPred16) (m : ℕ) : ∃ c : ℕ, ∀ Y M,
    Y.Finite → Y.ncard ≤ m → MatrixLinearNs1204 Y → ArtinGaloisNs1938 Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ k : CoreArithmeticNs2402,
      FiniteDimensional ℚ k → ∃ (p p' : ℕ) (v : ArtinGaloisNs2550 p) (v' : ArtinGaloisNs2550 p'), p ≠ p' ∧ (¬ p ∣ M ∧ One v (adjoin ℚ Y)) ∧
        (¬ p' ∣ M ∧ One v' (adjoin ℚ Y)) ∧ (∀ a ∈ k, v.σ a = v'.σ a) ∧ p * p' ≤ (⌈Real.log M⌉₊ + finrank ℚ k + 2) ^ c := by
  obtain ⟨c, h⟩ := prod_mem_of_submodule_lem_12 f1 core_arithmetic_eq_lem_10620 core_arithmetic_eq_lem_13686 ch pl m
  obtain ⟨b, g⟩ := finrank_eq_lem_10.2 c
  refine ⟨b + b, fun Y M f hm s u => (h Y M f hm s u).imp_right (.imp_right fun h k _ => ?_)⟩
  obtain ⟨t, t1, t2⟩ := ideal_mem_of_mvpoly_poly_lem g (Real.log_natCast_nonneg M) h _ (le_refl (finrank ℚ k + 1))
  choose v core_arithmetic_eq_lem_15176 using fun p : t => (t2 p p.2).1.2
  obtain ⟨p, p', d, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun p : t => (v p).σ.toRingHom.toRatAlgHom.comp k.val)
    (by rw [AlgHom.card, Fintype.card_coe, t1]; exact Nat.lt_succ_self _)
  exact ⟨p, p', v p, v p', Subtype.coe_ne_coe.2 d, ⟨(t2 p p.2).1.1, core_arithmetic_eq_lem_15176 p⟩, ⟨(t2 p' p'.2).1.1, core_arithmetic_eq_lem_15176 p'⟩,
    fun a m => AlgHom.congr_fun e ⟨a, m⟩, (Nat.mul_le_mul (t2 p p.2).2.2 (t2 p' p'.2).2.2).trans_eq (pow_add _ _ _).symm⟩
end PureShimura.LinearRecurrenceNs164
