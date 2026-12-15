import Proofs.WittSubspace.MatrixLinearNs28WittSubspaceMem
import Proofs.ArtinGalois.CoreArithmeticNs2522AbsStruct18Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2522Matrix804Part2
import Proofs.ArtinGalois.CoreArithmeticNs2522NormIff38Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmetic52
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisExistsPart2
import Proofs.AbelianHeights.CoreArithmeticNs120LogHeightFinrankPart2

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.PolynomialRingsNs24
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open NumberField Module Finset CoreArithmeticNs120

variable {n : ℕ} {K : schemesCurvesDef_174} [NumberField K] {β : Basis (Fin n) ℚ K} {T : Fin n →
    Matrix (Fin n) (Fin n) ℤ}
  {δ : Fin n → ℚ} {b k H ν : ℕ} {out : Finset (ExplicitConstantsForm n)}

omit [NumberField K] in
private theorem ideal_abs_mem_of_fin_place_lem (int : IsIntegral ℤ (coreArithmeticDef_110 β δ)) :
    ∃ x : 𝓞 K, (x : K) = ∑ i, δ i • β i :=
  ⟨⟨_, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 int⟩, rfl⟩

theorem norm_iff_lem_18 (int : IsIntegral ℤ (coreArithmeticDef_110 β δ)) {g m : ℕ} {c : ArtinGaloisNs2698 g k m}
    (v : c.CoreArithmeticModelNs K ν) (nine : 9 ∣ k)
    {A : SchemesCurvesStruct128 K} (d : c.ArtinGaloisNs138 A) :
      c.AbsStruct18 K (2 * coreArithmeticDef_110 β δ) ∧ c.AbsStruct46 K (3 * coreArithmeticDef_110 β δ) ↔
      ∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), ‖E.e (coreArithmeticDef_110 β δ)‖ = 1 → IsSchemesCurvesPropPred20 A w := by
  obtain ⟨x, hx⟩ := ideal_abs_mem_of_fin_place_lem int
  rw [coreArithmeticDef_110, ← hx]
  exact (and_congr (v.core_arithmetic_iff_lem_972 d x) (v.norm_iff_lem_74 nine (fun B _ _ => artin_galois_prop_of_discr_finrank_lem B) d x)).trans
    (norm_iff_lem_38 x).symm

variable (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem discr_sum_le_lem : (discr K).natAbs ≤ detSumDef_2 T δ b := by
  refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
  generalize hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M
  let c := (RingOfIntegers.basis K).reindex ((integralBasis K).indexEquiv β)
  let a (i) : 𝓞 K := ⟨β i, MatrixLinearNs28.witt_subspace_eq_lem_2706 table i⟩
  have t (i j) : (Algebra.traceMatrix ℤ a i j : ℚ) = Algebra.trace ℚ K (β i * β j) :=
    Algebra.coe_trace_int _
  have e := Algebra.discr_of_matrix_vecMul c (c.toMatrix a)
  rw [c.toMatrix_map_vecMul, discr_eq_discr] at e
  have z : Algebra.discr ℤ a ≠ 0 := Int.cast_ne_zero.1 ((((Int.castRingHom ℚ).map_det _).trans
    (congrArg Matrix.det (Matrix.ext t))).trans_ne (Algebra.discr_not_zero_of_basis ℚ β))
  have u := Matrix.det_le (abv := AbsoluteValue.abs) (A := Algebra.traceMatrix ℤ a)
    (x := n * M ^ 2) fun i j => by
    have := norm_sum_le_of_le univ (f := fun σ : K →ₐ[ℚ] ℂ => σ (β i * β j)) (n := fun _ =>
      (M ^ 2 : ℝ))
      fun σ _ => by
        rw [map_mul, norm_mul, sq]
        exact mul_le_mul (MatrixLinearNs28.norm_le_of_sum_lem_6 table hM σ i)
          (MatrixLinearNs28.norm_le_of_sum_lem_6 table hM σ j) (norm_nonneg _) (by positivity)
    rw [← trace_eq_sum_embeddings, ← t, sum_const, card_univ, AlgHom.card,
      finrank_eq_card_basis β] at this
    simp only [map_intCast, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    change |_| ≤ _
    exact_mod_cast this
  have := (Int.le_of_dvd (abs_pos.2 z) ((abs_dvd_abs _ _).2 (Dvd.intro_left _ e.symm))).trans u
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem discr_prime_norm_ne_zero_lem : ∀ z ∈ K, IsPrimeLtPred12 (detSumDef_2 T δ b) z :=
  (artin_galois_eq_lem_8414 K _).2 fun _ _ lt q =>
    lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K))
    (Int.natCast_dvd.1 q)).trans (discr_sum_le_lem table))

variable (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (coreArithmeticDef_110 β δ))
include δ₀ int

theorem norm_eq_of_prime_lem_40 (p : ℕ) [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p)
    (hp : detSumDef_2 T δ b < p) :
    ‖ι (coreArithmeticDef_110 β δ)‖ = 1 ∧ ‖ι (2 * coreArithmeticDef_110 β δ)‖ = 1 := by
  obtain ⟨x, hx⟩ := ideal_abs_mem_of_fin_place_lem int
  have x₀ : x ≠ 0 :=
    fun o => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ (by simp [← hx, o])))
  rw [detSumDef_2, MatrixLinearNs28.matrix_sum_eq_lem_18 table, ← Algebra.norm_eq_matrix_det, ← hx,
    ← Algebra.coe_norm_int, Rat.num_intCast] at hp
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {x}))
  rw [Ideal.absNorm_span_singleton] at hy
  have pos := Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 x₀ : Algebra.norm ℤ x ≠ 0)
  have unit {a : ℕ} (a₀ : 0 < a) (lt : a < p) : 1 ≤ ‖(a : PadicAlgCl p)‖ :=
    not_lt.1 fun o => (Nat.le_of_dvd a₀ (AbelianHeightsNs2.norm_iff_lem_4.1 o)).not_gt
      lt
  have one : ‖ι (coreArithmeticDef_110 β δ)‖ = 1 := by
    have e := congrArg (fun z : 𝓞 K => ‖ι.comp (algebraMap K ArtinGaloisStruct462) (algebraMap _ K z)‖) hy
    simp only [map_natCast, map_mul, norm_mul] at e
    rw [coreArithmeticDef_110, ← hx]
    exact le_antisymm (Place.prime_spectrum_norm_le_lem_2 (ι.comp (algebraMap K ArtinGaloisStruct462)) x)
      (((unit pos (by omega)).trans_eq e).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Place.prime_spectrum_norm_le_lem_2 _ y)))
  rw [map_mul, norm_mul, one, mul_one, map_ofNat]
  exact ⟨rfl, le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 2) (unit (a := 2) (by decide) (by
    omega))⟩

omit table δ₀ in
theorem matrix_linear_prop_lem_2414 (nine : 9 ∣ k) (h : ∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : ArtinGaloisNs2698 g k m,
    c.CoreArithmeticModelNs K ν ∧
    c.AbsStruct18 K (2 * coreArithmeticDef_110 β δ) ∧ c.AbsStruct46 K (3 * coreArithmeticDef_110 β δ) ∧
      ∀ A : SchemesCurvesStruct128 K, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) :
    ∀ x ∈ out, ∃ A : SchemesCurvesStruct128 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A ∧ CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A :=
      fun x hx =>
  have ⟨_, hg, _, _, valid, two, three, polynomialRingsDef_824⟩ := h x hx
  have ⟨A, dim, d, _⟩ := valid.core_arithmetic_exists_of_discr_finrank_lem
  ⟨A, ⟨dim.trans_le hg, (norm_iff_lem_18 int valid nine d).1 ⟨two, three⟩⟩, polynomialRingsDef_824 A d⟩

theorem matrix_linear_prop_lem_2096 {S : ℕ} (bound : Bounded2 (b + n) (detSumDef_2 T δ b) S)
    (hk : (abelianHeightsDef_578 (b + n) S).factorial = k)
    (hH : abelianHeightsDef_838 (b + n) (detSumDef_2 T δ b) S + 2 * artinGaloisDef_112 b k ^ 2 = H)
    (h : ∀ g ≤ b, ∀ m (c : ArtinGaloisNs2698 g k m), c.CoreArithmeticModelNs K (detSumDef_2 T δ b) →
      c.AbsStruct18 K (2 * coreArithmeticDef_110 β δ) →
      c.AbsStruct46 K (3 * coreArithmeticDef_110 β δ) → c.ConvexMeasurePermNs H → 2 * artinGaloisDef_112 g k ^ 2 ≤ H →
        ∃ x ∈ out, ∀ A : SchemesCurvesStruct128 K, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A)
    (A : SchemesCurvesStruct128 K) (good : AbsStruct18 b (coreArithmeticDef_110 β δ) A) : ∃ x ∈ out, CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A := by
  have := bound.matrixLinearDef_288 K A (Nat.le_add_left 2 _) (by
    rw [finrank_eq_card_basis β, Fintype.card_fin, detSumDef_2]
    omega) (discr_sum_le_lem table)
    ⟨good.1.trans le_self_add, fun w E l => good.2 w E (norm_eq_of_prime_lem_40 table δ₀ int _ E.e l).1⟩
  rw [hk] at this
  obtain ⟨m, c, valid, small, d⟩ := this
  have le := le_self_add.trans hH.le
  obtain ⟨two, three⟩ := (norm_iff_lem_18 int valid (hk ▸ core_arithmetic_lt_lem_824 _ _) d).2 good.2
  exact (h _ good.1 m c valid two three ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P q =>
    ⟨q.1, q.2.1.trans le, fun i => (q.2.2.1 i).trans le,
      q.2.2.2⟩⟩ ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (abelian_heights_le_lem_1034 (mul_ne_zero (by
        decide) valid.ne_zero) good.1)) 2)).trans
        (le_add_self.trans hH.le))).imp fun x q => ⟨q.1, q.2 A d⟩

end CoreArithmeticNs2522.CoreArithmeticNs1526
