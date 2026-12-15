import Proofs.CoreArithmetic.KCoreArithmeticStruct478
import Proofs.MatrixLinear.MatrixLinearNs1886Fin
set_option autoImplicit false
set_option linter.deprecated false

open IntermediateField Set UniformBounds MatrixLinearNs2160.MatrixLinearNs718.J
namespace ProjectiveVarieties.K.ArtinGaloisNs1026
variable {k E K σ : Type} [Field k] [Field E] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K}
theorem matrixLinearDef_510 {D : σ → Derivation k K K} {u : σ → K} (s : σ → K) (h : ∀ a b, ∃ t ∈ O, D a (u b) = s b * t) : O.valuation (IsDerivExistsPred14 D u) ≤ O.valuation (∏ b, s b) := by
  choose t m e using h
  rw [IsDerivExistsPred14, show (Matrix.of fun a b => D a (u b)) = Matrix.of fun a b => s b * Matrix.of t a b from Matrix.ext e, Matrix.det_mul_row, map_mul]
  refine mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 ?_)
  rw [Matrix.det_apply']
  exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ => m _ _)
theorem den (A : Subalgebra k K) [IsFractionRing A K] (fg : A.FG) (D : σ → Derivation k K K) : ∃ c ≠ (0 : K), ∀ i, ∀ a ∈ A, (c • D i) a ∈ A := by
  obtain ⟨S, hS⟩ := fg
  obtain ⟨c, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) fun q : σ × S => D q.1 q.2
  refine ⟨(c : A), fun z => nonZeroDivisors.ne_zero c.2 (Subtype.ext z), fun i a m => ?_⟩
  rw [← hS] at m
  induction m using Algebra.adjoin_induction with
  | mem a m =>
    obtain ⟨b, e⟩ := h (i, ⟨a, m⟩)
    exact (show (b : K) = (((c : A) : K) • D i) a from e) ▸ b.2
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | mul a b u v p q => rw [Derivation.leibniz]; exact add_mem (mul_mem (hS ▸ u) q) (mul_mem (hS ▸ v) p)
theorem artin_galois_exists_lem_586 [CharZero k] (val_iff_lem_160 : IsMatrixLinearExistsPred654) {z : σ → K} {D : σ → Derivation k K K} (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) (IsConvexMeasureLePred102 : MatrixLinearRingNs4 k O) {c : K} (c0 : c ≠ 0)
    (h : ∀ i, ∀ a ∈ O, (c • D i) a ∈ O) : ∃ (u : σ → K) (i : σ), IsMvpolyPolyValNeZeroPred k O u i ∧ MatrixLinearNs1134 O (u i) := by
  refine (val_iff_lem_160 k K polynomial_rings_iff_lem_218.fg σ z D polynomial_rings_iff_lem_218 O IsConvexMeasureLePred102).resolve_left fun a => ?_
  have := IsConvexMeasureLePred102.1
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨u, m, l⟩ := a ((∏ _b : σ, c⁻¹) * (π : K)⁻¹)
  rw [one_mul, pow_one, map_mul] at l
  have l' := l.trans (matrixLinearDef_510 (fun _ => c⁻¹) fun a b => ⟨_, h a _ (m b), (inv_mul_cancel_left₀ c0 _).symm⟩)
  rw [mul_le_iff_le_one_right (zero_lt_iff.2 ((map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun _ _ => inv_ne_zero c0))), O.valuation_le_one_iff] at l'
  exact ir.not_isUnit (IsUnit.of_mul_eq_one (⟨_, l'⟩ : O) (Subtype.ext (mul_inv_cancel₀ fun z => ir.ne_zero (Subtype.ext z))))
theorem drop {δ : Derivation k K K} (h : ∀ a ∈ O, δ a ∈ O) {π a : K} (m : π ∈ O) {e : ℕ} (l : O.valuation a ≤ O.valuation π ^ (e + 1)) :
    ∃ t ∈ O, δ a = π ^ e * t := by
  obtain ⟨ε, rfl⟩ := (O.valuation_le_iff a (π ^ (e + 1))).1 (by rwa [map_pow])
  refine ⟨(e + 1 : ℕ) * ε * δ π + π * δ ε, add_mem (mul_mem (mul_mem (natCast_mem O _) ε.2) (h _ m)) (mul_mem m (h _ ε.2)), ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  ring
theorem up (φ : E →+* K) {a b : E} (h : (O.comap φ).valuation a ≤ (O.comap φ).valuation b) : O.valuation (φ a) ≤ O.valuation (φ b) := by
  obtain ⟨t, rfl⟩ := ((O.comap φ).valuation_le_iff a b).1 h
  exact (O.valuation_le_iff _ _).2 ⟨⟨φ t, t.2⟩, (map_mul φ _ _).symm⟩
theorem abelian_heights_le_lem_14 {μ e M : ℕ} (p : 0 < μ) (l : μ ≤ e + 1) : (e + 1) * (M - M ⌈/⌉ μ) ≤ e * M := by
  have h : M ≤ μ * (M ⌈/⌉ μ) := le_smul_ceilDiv p
  have := Nat.mul_le_mul_right (M ⌈/⌉ μ) l
  rw [Nat.mul_sub, Nat.succ_mul e M]
  omega
theorem matrix_linear_prop_of_matrix_lem (o : CoreArithmeticStruct478) (fin : ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] [IsNoetherianRing R] [IsFractionRing R K] (g : R), g ≠ 0 →
    {O : ValuationSubring K | (IsDiscreteValuationRing O ∧ ∀ z, z ∈ O ↔ ∃ u v : R, O.valuation (algebraMap R K v) = 1 ∧
      z * algebraMap R K v = algebraMap R K u) ∧ O.valuation (algebraMap R K g) ≠ 1}.Finite) : CombinatoricsGraphNs168 := by
  intro k E K _ _ _ _ _ _ _ _ fg p r _ tr q τ D y A _ polynomial_rings_iff_lem_218 coreArithmeticDef_1330
  have artin_galois_mem_lem_526 := o.val_fld_3980 k K A coreArithmeticDef_1330
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 coreArithmeticDef_1330
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (integralClosure A K) := IsNoetherianRing.of_finite A _
  have : IsFractionRing (integralClosure A K) K := integralClosure.isFractionRing_of_finite_extension K K
  obtain ⟨w, hw⟩ : ∃ w : Fin r → K, IsTranscendenceBasis E w := by
    obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' E K
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hx.cardinalMk_eq_trdeg.trans tr)
    exact ⟨_, (isTranscendenceBasis_equiv e.symm).2 hx⟩
  obtain ⟨L, hL⟩ : ∃ L : ValuationSubring K → Prop, ∀ O, L O ↔ IsDiscreteValuationRing O ∧ ∀ z, z ∈ O ↔ ∃ u v : integralClosure A K,
    O.valuation (algebraMap _ K v) = 1 ∧ z * algebraMap _ K v = algebraMap _ K u := ⟨_, fun _ => Iff.rfl⟩
  have abs_ne_zero_lem_140 : ∀ O, L O → ∀ δ : Derivation k K K, (∀ a ∈ A, δ a ∈ A) → ∀ a ∈ O, δ a ∈ O := fun O l δ h =>
    (MatrixLinearNs1886.core_arithmetic_eq_lem_236 A δ (o.val_fld_6650 k K A coreArithmeticDef_1330 δ h) O ((hL O).1 l).2).2
  have IsConvexMeasureLePred102 : ∀ O, L O → MatrixLinearRingNs4 k O := fun O l => ⟨((hL O).1 l).1, (MatrixLinearNs1886.core_arithmetic_eq_lem_236 A 0 (fun _ _ => isIntegral_zero) O ((hL O).1 l).2).1⟩
  have val_iff_lem_160 : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (_ : σ ≃ Fin r ⊕ Fin p) O, L O → ∃ (u : σ → K) (i : σ), IsMvpolyPolyValNeZeroPred k O u i ∧ MatrixLinearNs1134 O (u i) := fun σ _ _ e O l => by
    obtain ⟨D', f, -⟩ := (o.matrixLinearDef_1116 k K fg σ _ ((isTranscendenceBasis_equiv e).2 (polynomial_rings_iff_lem_218.tb.sumElim_comp hw))).1
    obtain ⟨c, c0, h⟩ := den A coreArithmeticDef_1330 D'
    exact artin_galois_exists_lem_586 o.val_iff_lem_404 f (IsConvexMeasureLePred102 O l) c0 fun i => abs_ne_zero_lem_140 O l _ (h i)
  refine ⟨{O | L O ∧ ¬ ∀ i, algebraMap E K (y i) ∈ O}, ?_, fun O m => ⟨fun a h => (((hL O).1 m.1).2 a).2 ⟨algebraMap A _ ⟨a, h⟩, 1, by simp, mul_one _⟩,
    ⟨_, (val_iff_lem_160 _ finSumFinEquiv.symm O m.1).imp fun _ => Exists.imp fun _ h => h.1⟩, m.2⟩, fun μ M g δ IsNormAbsLtPred core_arithmetic_eq_lem_13686 artinGaloisDef_1108 hδ => ?_⟩
  · choose s hs using fun i => IsLocalization.surj (nonZeroDivisors (integralClosure A K)) (algebraMap E K (y i))
    refine (finite_iUnion fun i => fin _ K _ (nonZeroDivisors.ne_zero (s i).2.2)).subset fun O m => ?_
    obtain ⟨i, n⟩ := not_forall.1 m.2
    exact mem_iUnion.2 ⟨i, (hL O).1 m.1, fun v => n ((((hL O).1 m.1).2 _).2 ⟨_, _, v, hs i⟩)⟩
  refine MatrixLinearNs1886.artin_galois_prop_lem_1672 A coreArithmeticDef_1330 artin_galois_mem_lem_526 _ fun _ _ _ => o.matrix_linear_mem_of_val_lem (integralClosure A K) K _ fun O d h => (O.valuation_le_one_iff _).1 ?_
  have l := (hL O).2 ⟨d, h⟩
  have abs_mem_lem_220 := fun i => abs_ne_zero_lem_140 O l _ (hδ i)
  obtain ⟨u, i, du, un⟩ := val_iff_lem_160 _ (Equiv.sumComm _ _) O l
  rw [map_mul, map_pow]
  rcases o.core_arithmetic_eq_lem_10920 k E K fg (Fin p) (Fin r) τ u O i polynomial_rings_iff_lem_218.tb du with v | ⟨u₀, -, i₀, -, d₀, n₀, -⟩
  · exact mul_le_one' ((O.valuation_le_one_iff _).2 (v g)) (pow_le_one' ((matrixLinearDef_510 (fun _ => 1) fun a b => ⟨_, abs_mem_lem_220 a _ (v _), (one_mul _).symm⟩).trans_eq (by simp)) M)
  obtain ⟨r₀, m₀, -⟩ := o.val_abs_ne_zero_lem_4 k E polynomial_rings_iff_lem_218.fg _ _ u₀ i₀ d₀
  have a := ((o.val_exists_lem_172 k E polynomial_rings_iff_lem_218.fg _ τ D polynomial_rings_iff_lem_218 _ r₀).2.1 u₀ i₀ M _ 1 d₀ n₀).1 (artinGaloisDef_1108 _ r₀ _ n₀)
  rw [one_mul, ← map_pow] at a
  replace a := up _ a
  have : Algebra.IsAlgebraic (adjoin k (range τ)) E := polynomial_rings_iff_lem_218.tb.isAlgebraic_field
  have ch : IsDerivExistsPred14 δ (algebraMap E K ∘ u₀) = IsDerivExistsPred14 δ (algebraMap E K ∘ τ) * algebraMap E K (IsDerivExistsPred14 D u₀) := matrix_det_eq_lem_118 polynomial_rings_iff_lem_218.dual (IsScalarTower.toAlgHom k E K) δ u₀
  obtain ⟨s, s1, s2⟩ : ∃ s : K, (∀ a, ∃ t ∈ O, δ a (algebraMap E K (u₀ i₀)) = s * t) ∧
      O.valuation s ^ M ≤ O.valuation (algebraMap E K (u₀ i₀)) ^ (M - M ⌈/⌉ μ (O.comap (algebraMap E K))) := by
    by_cases b : ∀ i, algebraMap E K (y i) ∈ O
    · exact ⟨1, fun a => ⟨_, abs_mem_lem_220 a _ (m₀ i₀), (one_mul _).symm⟩, by simp [IsNormAbsLtPred.2.1 (O.comap (algebraMap E K)) b]⟩
    obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ := core_arithmetic_eq_lem_13686 O ⟨l, b⟩
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    refine ⟨u i ^ e, fun a => drop (abs_mem_lem_220 a) ((O.valuation_le_one_iff _).1 un.2.1.le) (e1 _ _ n₀ un).le, ?_⟩
    rw [e1 _ _ n₀ un, map_pow, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right_of_le_one' un.2.1.le (abelian_heights_le_lem_14 e2 matrix_linear_eq_lem_9940)
  have b := matrixLinearDef_510 (O := O) (D := δ) (u := algebraMap E K ∘ u₀) (fun b => if b = i₀ then s else 1) fun a b => by
    split_ifs with e
    exacts [e ▸ s1 a, ⟨_, abs_mem_lem_220 a _ (m₀ b), (one_mul _).symm⟩]
  rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ _), ch, map_mul] at b
  simp only [map_mul, map_pow] at a
  have c := (pow_le_pow_left' b M).trans s2
  rw [mul_pow] at c
  refine (mul_le_iff_le_one_left (zero_lt_iff.2 (pow_ne_zero (M - M ⌈/⌉ μ (O.comap (algebraMap E K))) ((map_ne_zero O.valuation).2
    ((map_ne_zero (algebraMap E K)).2 n₀.1))))).1 (le_trans ?_ c)
  rw [mul_right_comm, mul_comm]
  exact mul_le_mul_right a _
end ProjectiveVarieties.K.ArtinGaloisNs1026
