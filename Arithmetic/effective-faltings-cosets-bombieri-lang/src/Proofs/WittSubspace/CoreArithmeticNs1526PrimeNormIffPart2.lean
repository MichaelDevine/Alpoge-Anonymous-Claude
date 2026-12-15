import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmetic2130Part2
import Proofs.ArtinGalois.CoreArithmeticNs1526NormEqCoeffPart2

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

variable {s n : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (CoreArithmeticNs2216 f)} {φ : CoreArithmeticNs2216 f →+* ArtinGaloisStruct462}

private theorem prime_norm_iff_lem_4 {z : ArtinGaloisStruct462} :
    IsIntegral ℤ z ↔ ∀ (p : ℕ) [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p), ‖ι z‖ ≤ 1 := by
  refine ⟨fun h p _ ι => (Valuation.integer.integers (PadicAlgCl.valued p).v).mem_of_integral
    (h.map ι.toIntAlgHom).tower_top, fun h => ?_⟩
  have alg := AlgebraicClosure.isAlgebraic ℚ
  have monic := minpoly.monic (alg.isAlgebraic z).isIntegral
  have lift : minpoly ℚ z ∈ Polynomial.lifts (algebraMap ℤ ℚ) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun k => by
    by_contra hk
    have den : ((minpoly ℚ z).coeff k).den ≠ 1 := fun e => hk ⟨_, (Rat.den_eq_one_iff _).1 e⟩
    obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd den
    have := Fact.mk hp
    let ι : ArtinGaloisStruct462 →+* PadicAlgCl p := (IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] PadicAlgCl p)
    let S := (PadicAlgCl.valued p).v.integer.comap ι
    have mem := (IsAlgClosed.splits
      ((minpoly ℚ z).map (algebraMap ℚ ArtinGaloisStruct462))).mem_lift_of_roots_mem_range (monic.map _)
      S.subtype fun a ha => by
        obtain ⟨σ, rfl⟩ :=
          minpoly.exists_algEquiv_of_root' (alg.isAlgebraic z) (Polynomial.mem_aroots.1 ha).2
        exact ⟨⟨σ z, h p (ι.comp σ)⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 mem k
    have le : ‖ι c‖ ≤ 1 := c.2
    rw [show (c : ArtinGaloisStruct462) = _ from hc, Polynomial.coeff_map, eq_ratCast, map_ratCast,
      ← map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
      Padic.norm_rat_le_one_iff_padicValuation_le_one, Rat.padicValuation_le_one_iff] at le
    exact le dvd
  obtain ⟨P, hP, -, hm⟩ := Polynomial.lifts_and_degree_eq_and_monic lift monic
  exact ⟨P, hm, by
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ, hP, minpoly.aeval]⟩

private theorem witt_subspace_eq_of_discr_lem {L κ : Type} [Field L] [Algebra ℚ L] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℚ L)
    (hb : ∀ i, IsIntegral ℤ (b i)) : ∃ D : ℤ, D ≠ 0 ∧ Algebra.discr ℚ b = D ∧
      ∀ z, IsIntegral ℤ z → ∀ i, ∃ m : ℤ, D * b.repr z i = m := by
  have := Module.Finite.of_basis b
  have int : ∀ {x : L}, IsIntegral ℤ x → ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ L x := fun h =>
    IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace h)
  choose A hA using fun i j => int ((hb i).mul (hb j))
  have e : Algebra.traceMatrix ℚ b = (Int.castRingHom ℚ).mapMatrix (Matrix.of A) :=
    Matrix.ext fun i j => (hA i j).symm
  have det : Algebra.discr ℚ b = (Matrix.of A).det := by
    rw [Algebra.discr_def, e, ← RingHom.map_det, eq_intCast]
  refine ⟨_, Int.cast_ne_zero.1 (det ▸ Algebra.discr_not_zero_of_basis ℚ b), det, fun z hz i => ?_⟩
  choose t ht using fun j => int (hz.mul (hb j))
  refine ⟨(Matrix.of A).adjugate.mulVec t i, ?_⟩
  have k := congrArg (fun v => (Algebra.traceMatrix ℚ b).adjugate.mulVec v i)
    (Algebra.traceMatrix_of_basis_mulVec b z)
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← ht] at k
  rw [← det, Algebra.discr_def]
  refine k.trans ?_
  rw [e, ← RingHom.map_adjugate]
  exact ((Int.castRingHom ℚ).map_mulVec _ t i).symm

open Polynomial in
private theorem sum_eq_lem_2074 : IsIntegral ℤ (matrix_linear_exists_of_poly_lem f) := by
  have monic : (X ^ (s + 1) - ∑ i : Fin (s + 1), C (f i) * X ^ (i : ℕ) : ℤ[X]).Monic :=
    monic_X_pow_sub (degree_sum_fin_lt f)
  refine ⟨_, monic, ?_⟩
  rw [← aeval_def]
  simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, sum_eq_lem_270, Algebra.smul_def,
    sub_self]

theorem ArtinGaloisNs766.witt_subspace_iff_lem (h : ArtinGaloisNs766 Z φ) {x : CoreArithmeticNs2216 f} :
    IsIntegral ℤ (φ x) ↔ x ∈ AddSubgroup.closure (Set.range (coreArithmeticDef_2522 Z)) := by
  have int : ∀ {y}, IsIntegral ℤ (φ y) ↔ IsIntegral ℤ y :=
    isIntegral_algHom_iff φ.toIntAlgHom h.injective
  have below : ∀ y, Below Z (fun _ : Unit => 0) (fun _ => 1) y ↔ IsIntegral ℤ y := fun y => by
    rw [h.artin_galois_iff_of_inj_lem_2 (Function.injective_of_subsingleton _), ← int, prime_norm_iff_lem_4]
    simp [IsPrimeNormExistsPred2]
  rw [int]
  refine ⟨fun hx => ?_, fun hx => AddSubgroup.closure_induction ?_ isIntegral_zero (fun _ _ _ _ =>
    .add)
    (fun _ _ => .neg) hx⟩
  swap
  · rintro _ ⟨v, rfl⟩
    rw [coreArithmeticDef_2522]
    split_ifs with core_arithmetic_eq_lem_15176
    exacts [(below _).1 core_arithmetic_eq_lem_15176, isIntegral_zero]
  obtain ⟨b, hb, matrix⟩ := sum_exists_lem (f := f)
  have := h.injective.isDomain
  have := Module.Finite.of_basis b
  obtain ⟨D, D₀, hD, coord⟩ :=
    @witt_subspace_eq_of_discr_lem _ _ (IsField.of_isDomain_of_finite ℚ (CoreArithmeticNs2216 f)).toField _ _ _ b
    fun i => hb i ▸ sum_eq_lem_2074.pow _
  replace hD : Algebra.discr ℚ b = D := hD
  have den : mvpolyPolyDerivDef_4 f = D.natAbs := by
    rw [mvpolyPolyDerivDef_4, ← Rat.num_intCast D, ← hD, Algebra.discr_def]
    congr 3
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.trace_eq_matrix_trace b, matrix,
      hb, hb, ← pow_add]
    rfl
  have d₀ : (mvpolyPolyDerivDef_4 f : ℤ) ≠ 0 := by rw [den]; positivity
  have d₁ : (mvpolyPolyDerivDef_4 f : ℚ) ≠ 0 := by exact_mod_cast d₀
  have measurableDef_6 : ∀ (v : Fin (s + 1) → Fin (mvpolyPolyDerivDef_4 f + 1)) y, y = ∑ i,
    ((v i : ℕ) / mvpolyPolyDerivDef_4 f : ℚ) • matrix_linear_exists_of_poly_lem f ^ i.1 →
      IsIntegral ℤ y → y ∈ AddSubgroup.closure (Set.range (coreArithmeticDef_2522 Z)) := fun v y e hy =>
    AddSubgroup.subset_closure ⟨v, by rw [coreArithmeticDef_2522, ← e, ite_eq_left ((below y).2 hy)]⟩
  choose m hm using fun i => show ∃ m : ℤ, mvpolyPolyDerivDef_4 f * b.repr x i = m by
    obtain ⟨m, hm⟩ := coord x hx i
    refine ⟨D.sign * m, ?_⟩
    rw [den, ← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, mul_assoc, hm,
      Int.cast_mul]
  have lt : ∀ i, (m i % mvpolyPolyDerivDef_4 f).toNat < mvpolyPolyDerivDef_4 f + 1 := fun i => by
    have := Int.emod_lt_of_pos (m i) (Int.natCast_nonneg _ |>.lt_of_ne' d₀)
    omega
  rw [← sub_add_cancel x (∑ i, (m i / mvpolyPolyDerivDef_4 f) • matrix_linear_exists_of_poly_lem f ^ i.1)]
  refine add_mem (measurableDef_6 (fun i => ⟨_, lt i⟩) _ ?_ (hx.sub (IsIntegral.sum _ fun i _ =>
    (sum_eq_lem_2074.pow _).zsmul _)))
    (sum_mem fun i _ => zsmul_mem (measurableDef_6 (Pi.single i (Fin.last _)) _ ?_ (sum_eq_lem_2074.pow _)) _)
  · rw [← b.sum_repr x]
    refine (Finset.sum_sub_distrib _ _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    have sub (q : ℚ) (k : ℤ) (y : CoreArithmeticNs2216 f) : q • y - k • y = (q - k) • y :=
      Subtype.ext (show q • y.1 - k • y.1 = (q - k) • y.1 by rw [sub_smul, Int.cast_smul_eq_zsmul])
    rw [hb, sub, Fin.val_mk, ← Int.cast_natCast (Int.toNat _),
      Int.toNat_of_nonneg (Int.emod_nonneg _ d₀),
      Int.emod_def, Int.cast_sub, ← hm, Int.cast_mul, Int.cast_natCast, ← mul_sub,
        mul_div_cancel_left₀ _ d₁]
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [d₁]

end CoreArithmeticNs2522.CoreArithmeticNs1526
