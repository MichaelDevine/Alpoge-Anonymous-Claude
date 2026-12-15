import Proofs.MatrixLinear.PolynomialRingsNs1370MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs762CountMvpolyPolySum
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial IntermediateField PolynomialRingsNs Matrix
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4 polyIdealPrimeDef Over IsMvpolyPolyPropPred34)
noncomputable section
open ArtinGaloisNs3042.MatrixLinearNs126 (artinGaloisDef poly_eq_of_mvpoly_lem_36 coeff_nat_deg_le_of_mvpoly_poly_lem_26)
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {O : ValuationSubring Ω} {a a' : Ω} {c c' : κ}

def ArtinGaloisNs2082 (O : ValuationSubring Ω) (a : Ω) (c : κ) : Prop := O.valuation (a - algebraMap κ Ω c) < 1

theorem val_iff_lem_142 (O : ValuationSubring Ω) (c : κ) : ArtinGaloisNs2082 O (algebraMap κ Ω c) c := by simp [ArtinGaloisNs2082]
theorem val_iff_lem_474 : ArtinGaloisNs2082 O a (0 : κ) ↔ O.valuation a < 1 := by simp [ArtinGaloisNs2082]
theorem ArtinGaloisNs2082.add (h : ArtinGaloisNs2082 O a c) (h' : ArtinGaloisNs2082 O a' c') : ArtinGaloisNs2082 O (a + a') (c + c') := by
  rw [ArtinGaloisNs2082, map_add (algebraMap κ Ω), add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem ArtinGaloisNs2082.core_arithmetic_prop_lem_12 (h : ArtinGaloisNs2082 O a c) (h' : ArtinGaloisNs2082 O a' c') : ArtinGaloisNs2082 O (a - a') (c - c') := by
  rw [ArtinGaloisNs2082, map_sub (algebraMap κ Ω), sub_sub_sub_comm]; exact O.valuation.map_sub_lt h h'
theorem ArtinGaloisNs2082.mul (hO : Over κ O) (h : ArtinGaloisNs2082 O a c) (h' : ArtinGaloisNs2082 O a' c') : ArtinGaloisNs2082 O (a * a') (c * c') := by
  have h1 := fun c => (O.valuation_le_one_iff _).2 (hO c)
  have h2 : O.valuation a ≤ 1 := by simpa using O.valuation.map_add_le h.le (h1 c)
  rw [ArtinGaloisNs2082, map_mul (algebraMap κ Ω), show a * a' - algebraMap κ Ω c * algebraMap κ Ω c' =
    a * (a' - algebraMap κ Ω c') + algebraMap κ Ω c' * (a - algebraMap κ Ω c) by ring]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' h2).trans_lt h', (mul_le_of_le_one_left' (h1 c')).trans_lt h]
theorem ArtinGaloisNs2082.tensor_liouville_prop_lem_2 (hO : Over κ O) (h : ArtinGaloisNs2082 O a c) (hc : c ≠ 0) : O.valuation a = 1 := by
  have h1 : O.valuation (algebraMap κ Ω c) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (hO c)) (by
    have := (O.valuation_le_one_iff _).2 (hO c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this)
  exact (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h h1.symm)).trans h1
theorem artin_galois_prop_of_mvpoly_poly_lem_216 {σ : Type} (hO : Over κ O) {Y : σ → Ω} {y : σ → κ} (h : ∀ i, ArtinGaloisNs2082 O (Y i) (y i)) (P : MvPolynomial σ κ) :
    ArtinGaloisNs2082 O (aeval Y P) (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact val_iff_lem_142 O c
  | add P Q hP hQ => rw [map_add, map_add]; exact hP.add hQ
  | mul_X P i hP => rw [map_mul, map_mul, aeval_X, aeval_X]; exact hP.mul hO (h i)
theorem deriv_sum_eq_of_mvpoly_poly_lem_24 {σ : Type} [Fintype σ] (hO : Over κ O) {Y Y' : σ → Ω} {y : σ → κ} (h : ∀ i, ArtinGaloisNs2082 O (Y i) (y i))
    (h' : ∀ i, ArtinGaloisNs2082 O (Y' i) (y i)) (P : MvPolynomial σ κ) : ∃ g : σ → Ω, aeval Y' P - aeval Y P = ∑ j, g j * (Y' j - Y j) ∧
      ∀ j, ArtinGaloisNs2082 O (g j) (aeval y (pderiv j P)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, fun j => by simp [ArtinGaloisNs2082]⟩
  | add P Q hP hQ =>
    obtain ⟨g, e, n⟩ := hP
    obtain ⟨g', e', n'⟩ := hQ
    refine ⟨g + g', ?_, fun j => by rw [map_add, map_add]; exact (n j).add (n' j)⟩
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← e, ← e']
    ring
  | mul_X P i hP =>
    obtain ⟨g, e, n⟩ := hP
    refine ⟨fun j => aeval Y P * aeval Y (pderiv j (X i : MvPolynomial σ κ)) + Y' i * g j, ?_, fun j => ?_⟩
    · simp only [map_mul, aeval_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← e]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne hj.symm, map_zero, zero_mul]) (by simp),
        pderiv_X_self, map_one]
      ring
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      exact ((artin_galois_prop_of_mvpoly_poly_lem_216 hO h P).mul hO (artin_galois_prop_of_mvpoly_poly_lem_216 hO h _)).add ((h' i).mul hO (n j))

theorem val_exists_of_poly_lem [IsAlgClosed Ω] (h : Polynomial Ω) {ζ : Ω} (hζ : O.valuation ζ ≤ 1)
    (h0 : O.valuation (h.eval 0) < O.valuation (h.eval ζ)) : ∃ z, O.valuation z < 1 ∧ h.eval z = 0 := by
  by_contra hn
  refine h0.not_ge ?_
  rw [(IsAlgClosed.splits h).eval_eq_prod_roots, (IsAlgClosed.splits h).eval_eq_prod_roots, map_mul, map_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine mul_le_mul_right (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) fun z hz => ?_) _
  have : 1 ≤ O.valuation z := not_lt.1 fun h' => hn ⟨z, h', Polynomial.isRoot_of_mem_roots hz⟩
  simpa using O.valuation.map_sub_le (hζ.trans this) le_rfl

theorem artin_galois_eq_lem_2656 {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem ValStruct62 (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra κ Ω) (_ : IsAlgClosed Ω)
    (O : ValuationSubring Ω) (ε : Ω), Over κ O ∧ O.valuation ε < 1 ∧ Transcendental κ ε := by
  have hi := (algebraicIndependent_X Unit κ).map' (f := (IsScalarTower.toAlgHom κ (FractionRing (MvPolynomial Unit κ))
    (AlgebraicClosure (FractionRing (MvPolynomial Unit κ)))).comp (IsScalarTower.toAlgHom κ (MvPolynomial Unit κ) _))
    ((RingHom.injective (algebraMap (FractionRing (MvPolynomial Unit κ)) _)).comp (IsFractionRing.injective _ _))
  obtain ⟨y, hi⟩ : ∃ y : Unit → AlgebraicClosure (FractionRing (MvPolynomial Unit κ)), AlgebraicIndependent κ y :=
    ⟨_, hi⟩
  obtain ⟨O, hO⟩ := ArtinGaloisNs3042.D.matrix_linear_eq_lem_3254 y (RingHom.ker_isPrime (eval (0 : Unit → κ)))
    fun P hP => hi.eq_zero_of_aeval_eq_zero P hP ▸ zero_mem _
  exact ⟨_, _, _, inferInstance, O, y (), hO.1, by simpa using (hO.2.2 (X ())).1 (by simp), hi.transcendental ()⟩

variable [IsAlgClosed κ] {m : ℕ} {ι : Fin 3 → MatrixLinearNs2040 κ 1} {q : MatrixLinearNs2040 κ 2}

theorem artin_galois_ne_zero_lem_746 [IsAlgClosed Ω] (hO : Over κ O) (f : ArtinGaloisNs82 κ 2) {Y Y' : Fin 3 → Ω} {y : Fin 3 → κ} (h : ∀ i, ArtinGaloisNs2082 O (Y i) (y i))
    (h' : ∀ i, ArtinGaloisNs2082 O (Y' i) (y i)) (sumDef_200 : y ≠ 0) (hj : eval y f.matrix_linear_eq_lem_128 ≠ 0) {l : Ω} (hl : f.matrix_linear_exists_lem_20 Y' = l • f.matrix_linear_exists_lem_20 Y) :
    ∃ μ : Ω, μ ≠ 0 ∧ Y' = μ • Y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (f.matrix_linear_ne_zero_lem_514 sumDef_200)
  have h1 := (artin_galois_prop_of_mvpoly_poly_lem_216 hO h' (f.F i)).core_arithmetic_prop_lem_12 (artin_galois_prop_of_mvpoly_poly_lem_216 hO h (f.F i))
  rw [sub_self, val_iff_lem_474, show aeval Y' (f.F i) = l * aeval Y (f.F i) from congrFun hl i, ← sub_one_mul, map_mul,
    (artin_galois_prop_of_mvpoly_poly_lem_216 hO h (f.F i)).tensor_liouville_prop_lem_2 hO hi, mul_one] at h1
  have h2 : O.valuation l = 1 := ArtinGaloisNs2082.tensor_liouville_prop_lem_2 (c := 1) hO (by rwa [ArtinGaloisNs2082, map_one]) one_ne_zero
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := val_exists_of_poly_lem (O := O) ((1 + Polynomial.X) ^ f.d - Polynomial.C l) (ζ := -1) (by simp) (by
    simpa [zero_pow f.d_pos.ne', h2, O.valuation.map_sub_swap 1 l] using h1)
  have h3 : ArtinGaloisNs2082 O (1 + z) (1 : κ) := by simpa [ArtinGaloisNs2082] using matrix_linear_mem_lem_1776
  have h4 : f.matrix_linear_exists_lem_20 ((1 + z) • Y) = f.matrix_linear_exists_lem_20 Y' := by
    rw [f.artin_galois_eq_lem_66, hl, show (1 + z) ^ f.d = l by simpa [sub_eq_zero] using matrix_linear_ne_zero_lem_38]
  choose g e n using fun i => deriv_sum_eq_of_mvpoly_poly_lem_24 hO (Y := (1 + z) • Y) (fun i => by simpa using h3.mul hO (h i)) h' (f.F i)
  have h5 : ArtinGaloisNs2082 O (Matrix.of g).det (eval y f.matrix_linear_eq_lem_128) := by
    rw [ArtinGaloisNs82.matrix_linear_eq_lem_128, RingHom.map_det, Matrix.det_fin_three, Matrix.det_fin_three]
    have abelian_heights_eq_lem_2914 := fun i j k => ((n 0 i).mul hO (n 1 j)).mul hO (n 2 k)
    exact (((((abelian_heights_eq_lem_2914 0 1 2).core_arithmetic_prop_lem_12 (abelian_heights_eq_lem_2914 0 2 1)).core_arithmetic_prop_lem_12 (abelian_heights_eq_lem_2914 1 0 2)).add (abelian_heights_eq_lem_2914 1 2 0)).add (abelian_heights_eq_lem_2914 2 0 1)).core_arithmetic_prop_lem_12 (abelian_heights_eq_lem_2914 2 1 0)
  exact ⟨1 + z, fun e => by simpa [e] using h3.tensor_liouville_prop_lem_2 hO one_ne_zero, sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero
    (show (Matrix.of g).det ≠ 0 from fun e => by simpa [e] using h5.tensor_liouville_prop_lem_2 hO hj) (funext fun i => (e i).symm.trans (sub_eq_zero.2 (congrFun h4 i).symm)))⟩

theorem CoreArithmeticInjNs2.artin_galois_eq_lem_34 (h : CoreArithmeticInjNs2 m ι q) (f : ArtinGaloisNs82 κ 2) (φ : ArtinGaloisNs82 κ 1) (ι' : Fin 3 → MatrixLinearNs2040 κ 1) (m' : ℕ) (c : κ)
    (hι : ∀ i, (ι' i).IsHomogeneous m') (hc : c ≠ 0) (hs : ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) (t t' : Fin 2 → κ)
    (a a' : κ) (h1 : φ.matrix_linear_exists_lem_20 t' = a • φ.matrix_linear_exists_lem_20 t) (h2 : IsConvexMeasureExistsPred2 ι t' = a' • IsConvexMeasureExistsPred2 ι t) (hj : eval (IsConvexMeasureExistsPred2 ι t) f.matrix_linear_eq_lem_128 ≠ 0) :
    ∃ a'' : κ, t' = a'' • t := by
  by_contra hn
  have p0 : IsConvexMeasureExistsPred2 ι t' ≠ 0 := fun e => hn ⟨0, (h.nz t' (congrFun e)).trans (zero_smul _ _).symm⟩
  obtain ⟨a0, sumDef_200⟩ := smul_ne_zero_iff.1 (h2.symm.trans_ne p0)
  have t0 : t ≠ 0 := fun e => sumDef_200 (funext fun j => by
    have := matrix_linear_eq_lem_5798 (h.hom.1 j) (0 : κ) t
    rwa [zero_smul, zero_pow h.nat_deg_exists_lem_2.ne', zero_mul, ← e] at this)
  have hD : t' 0 * t 1 - t' 1 * t 0 ≠ 0 := fun e => hn (artin_galois_eq_lem_2656 t0 e)
  obtain ⟨Ω, _, _, _, O, ε, hO, e1, e2⟩ := ValStruct62 κ
  have norm_sum_eq_lem_28 : ∀ (u v : Fin 2 → κ) (z : Ω) (ζ : κ), ArtinGaloisNs2082 O z ζ → ∀ i, ArtinGaloisNs2082 O (algebraMap κ Ω (u i) + algebraMap κ Ω (v i) * z)
      (u i + v i * ζ) := fun u v z ζ hz i => (val_iff_lem_142 O _).add ((val_iff_lem_142 O _).mul hO hz)
  obtain ⟨T, matrix_linear_mem_lem_2576, hT⟩ : ∃ T : Fin 2 → Ω, (∀ i, ArtinGaloisNs2082 O (T i) (t i)) ∧ ∀ (H : MatrixLinearNs2040 κ 1) e, H.IsHomogeneous e → aeval T H = 0 →
      H = 0 := ⟨_, fun i => by simpa using norm_sum_eq_lem_28 t t' ε 0 (val_iff_lem_474.2 e1) i, fun H e hH h0 => by_contra fun h_ne_zero_hyp_280 =>
    e2 ⟨artinGaloisDef t t' H, fun e => h_ne_zero_hyp_280 (matrix_linear_eq_zero_lem_1426 hH (fun e => hD (by linear_combination -e)) e), (poly_eq_of_mvpoly_lem_36 t t' ε H).trans h0⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial Ω, ∀ z, p.eval z =
      φ.matrix_linear_exists_lem_20 (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 0 * φ.matrix_linear_exists_lem_20 T 1 -
        φ.matrix_linear_exists_lem_20 (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 1 * φ.matrix_linear_exists_lem_20 T 0 :=
    ⟨(artinGaloisDef t' t (φ.F 0)).map (algebraMap κ Ω) * Polynomial.C (φ.matrix_linear_exists_lem_20 T 1) -
      (artinGaloisDef t' t (φ.F 1)).map (algebraMap κ Ω) * Polynomial.C (φ.matrix_linear_exists_lem_20 T 0), fun z => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, poly_eq_of_mvpoly_lem_36]
        rfl⟩
  have polynomial_rings_exists_of_coeff_lem_6 : ∀ ζ : κ, ArtinGaloisNs2082 O (p.eval (algebraMap κ Ω ζ)) (φ.matrix_linear_exists_lem_20 (fun i => t' i + t i * ζ) 0 * φ.matrix_linear_exists_lem_20 t 1 -
      φ.matrix_linear_exists_lem_20 (fun i => t' i + t i * ζ) 1 * φ.matrix_linear_exists_lem_20 t 0) := fun ζ => by
    have := fun i j => (artin_galois_prop_of_mvpoly_poly_lem_216 hO (norm_sum_eq_lem_28 t' t _ ζ (val_iff_lem_142 O ζ)) (φ.F i)).mul hO (artin_galois_prop_of_mvpoly_poly_lem_216 hO matrix_linear_mem_lem_2576 (φ.F j))
    rw [hp]
    exact (this 0 1).core_arithmetic_prop_lem_12 (this 1 0)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : κ, φ.matrix_linear_exists_lem_20 (fun i => t' i + t i * ζ) 0 * φ.matrix_linear_exists_lem_20 t 1 -
      φ.matrix_linear_exists_lem_20 (fun i => t' i + t i * ζ) 1 * φ.matrix_linear_exists_lem_20 t 0 ≠ 0 := by
    by_contra hc
    have h3 := matrix_linear_eq_zero_lem_1426 (φ.matrix_linear_eq_lem_4342 (((isHomogeneous_X κ 0).C_mul (φ.matrix_linear_exists_lem_20 t 1)).sub
      ((isHomogeneous_X κ 1).C_mul (φ.matrix_linear_exists_lem_20 t 0)))) hD (Polynomial.funext fun ζ => by
        refine (poly_eq_of_mvpoly_lem_36 t' t ζ _).trans ((φ.matrix_linear_eq_lem_7390 _ _).trans ?_)
        simpa [mul_comm] using not_not.1 fun h => hc ⟨ζ, h⟩)
    rw [map_eq_zero_iff _ φ.inj_eq_lem_200] at h3
    exact φ.matrix_linear_ne_zero_lem_514 t0 (funext (Fin.forall_fin_two.2 ⟨by simpa using congrArg (eval ![0, 1]) h3,
      by simpa using congrArg (eval ![1, 0]) h3⟩))
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := val_exists_of_poly_lem (O := O) p ((O.valuation_le_one_iff _).2 (hO ζ)) (by
    have := polynomial_rings_exists_of_coeff_lem_6 0
    simp only [mul_zero, add_zero, map_zero, h1, Pi.smul_apply, smul_eq_mul] at this
    rw [(polynomial_rings_exists_of_coeff_lem_6 ζ).tensor_liouville_prop_lem_2 hO hζ, ← val_iff_lem_474 (κ := κ)]
    convert this using 1
    ring)
  have h_step_hyp_17078 : ∀ i, ArtinGaloisNs2082 O (algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) (t' i) := fun i => by
    simpa using norm_sum_eq_lem_28 t' t z 0 (val_iff_lem_474.2 matrix_linear_mem_lem_1776) i
  rw [hp] at matrix_linear_ne_zero_lem_38
  replace h_step_hyp_17078 : ∀ i, ArtinGaloisNs2082 O ((fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) i) (t' i) := h_step_hyp_17078
  generalize (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) = T' at matrix_linear_ne_zero_lem_38 h_step_hyp_17078
  obtain ⟨ν, hν⟩ := artin_galois_eq_lem_2656 (φ.matrix_linear_ne_zero_lem_514 fun e : T = 0 => X_ne_zero _ (hT (X 0) 1 (isHomogeneous_X κ 0) (by simp [e]))) matrix_linear_ne_zero_lem_38
  have h4 : ∀ (U : Fin 2 → Ω) i, aeval (φ.matrix_linear_exists_lem_20 U) (ι' i) = algebraMap κ Ω c * f.matrix_linear_exists_lem_20 (IsConvexMeasureExistsPred2 ι U) i := fun U i => by
    rw [← φ.matrix_linear_eq_lem_7390, hs, map_mul, aeval_C, aeval_bind₁]
    rfl
  obtain ⟨μ, core_arithmetic_ne_zero_lem_264, hμ⟩ := artin_galois_ne_zero_lem_746 hO f (Y := IsConvexMeasureExistsPred2 ι T) (Y' := algebraMap κ Ω a'⁻¹ • IsConvexMeasureExistsPred2 ι T') (fun i => artin_galois_prop_of_mvpoly_poly_lem_216 hO matrix_linear_mem_lem_2576 (ι i))
    (fun i => by
      have := (val_iff_lem_142 O a'⁻¹).mul hO (artin_galois_prop_of_mvpoly_poly_lem_216 hO h_step_hyp_17078 (ι i))
      rwa [show aeval t' (ι i) = a' * IsConvexMeasureExistsPred2 ι t i from congrFun h2 i, inv_mul_cancel_left₀ a0] at this) sumDef_200 hj
    (l := algebraMap κ Ω a'⁻¹ ^ f.d * ν ^ m') (by
      rw [f.artin_galois_eq_lem_66, mul_smul]
      refine congrArg _ (funext fun i => mul_left_cancel₀ ((map_ne_zero (algebraMap κ Ω)).2 hc) ?_)
      rw [← h4, hν, matrix_linear_eq_lem_5798 (hι i), h4]
      exact mul_left_comm _ _ _)
  rw [map_inv₀, inv_smul_eq_iff₀ ((map_ne_zero _).2 a0), smul_smul] at hμ
  obtain ⟨A, B, n, hA, hB, h5, core_arithmetic_eq_lem_23628⟩ := h.core_arithmetic_eq_lem_90
  have h7 : ∀ U : Fin 2 → Ω, U 0 * aeval (IsConvexMeasureExistsPred2 ι U) A = U 1 * aeval (IsConvexMeasureExistsPred2 ι U) B := fun U => by
    have := congrArg (aeval U) core_arithmetic_eq_lem_23628
    rwa [map_mul, map_mul, aeval_X, aeval_X, aeval_bind₁, aeval_bind₁] at this
  have h_dvd_hyp_98 := h7 T'
  rw [hμ, matrix_linear_eq_lem_5798 hA, matrix_linear_eq_lem_5798 hB] at h_dvd_hyp_98
  have h_eq_hyp_32 : aeval (IsConvexMeasureExistsPred2 ι T) A ≠ 0 := fun e => h5 ((h.discr_finrank_dvd_lem hA).1 (hT _ _ (hA.aeval ι h.hom.1) ((aeval_bind₁ T ι A).trans e)))
  have := (((h_step_hyp_17078 0).mul hO (matrix_linear_mem_lem_2576 1)).core_arithmetic_prop_lem_12 ((h_step_hyp_17078 1).mul hO (matrix_linear_mem_lem_2576 0))).tensor_liouville_prop_lem_2 hO hD
  rw [show T' 0 * T 1 - T' 1 * T 0 = 0 from mul_right_cancel₀ (mul_ne_zero (pow_ne_zero n (mul_ne_zero
    ((map_ne_zero (algebraMap κ Ω)).2 a0) core_arithmetic_ne_zero_lem_264)) h_eq_hyp_32) (by
      linear_combination T 1 * h_dvd_hyp_98 - T' 1 * (algebraMap κ Ω a' * μ) ^ n * h7 T), map_zero] at this
  exact zero_ne_one this

theorem CoreArithmeticInjNs2.map (h : CoreArithmeticInjNs2 m ι q) (Ω : Type) [Field Ω] [Algebra κ Ω] :
    CoreArithmeticInjNs2 m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q) := by
  refine ⟨⟨fun i => (h.hom.1 i).map _, h.hom.2.map _⟩, fun t ht => funext fun s => ?_,
    (ArtinGaloisNs3042.PolynomialRingsNs762.irred_prop_of_mvpoly_poly_lem_2 h.prime.irreducible).prime, by rw [← map_bind₁, h.on, map_zero]⟩
  obtain ⟨N, r, -, hr⟩ := mvpoly_poly_sum_exists_lem ι m h.hom.1 h.nz
  have := congrArg (fun P => eval t (MvPolynomial.map (algebraMap κ Ω) P)) (hr s)
  simp only [map_sum, map_mul, ht, mul_zero, Finset.sum_const_zero, map_pow, map_X, eval_X] at this
  exact (pow_eq_zero_iff'.1 this.symm).1

theorem artin_galois_prop_of_mvpoly_poly_lem_186 : IsPolynomialRingsNeZeroPred12 := fun _ _ _ _ _ _ _ h => ⟨fun _ hG => h.discr_finrank_dvd_lem hG.2, fun _ _ _ _ ht => h.artin_galois_prop_of_mvpoly_poly_lem_186 ht, fun _ h' => h.matrix_linear_eq_of_mvpoly_poly_lem_8 h',
  fun Ω _ _ _ => h.map Ω, h.artin_galois_eq_lem_34⟩

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
