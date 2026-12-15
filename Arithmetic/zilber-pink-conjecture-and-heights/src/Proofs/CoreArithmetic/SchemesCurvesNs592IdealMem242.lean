import Proofs.MatrixLinear.MatrixLinearNs2294MatrixLinearNs1644
import Proofs.CoreArithmetic.SchemesCurvesNs592MatrixLinearEq
import Proofs.SchemesCurves.SchemesCurvesNs592CoreArithmeticEq
import Proofs.PolynomialRings.SchemesCurvesNs592PolynomialRingsNs62
import Proofs.MatrixLinear.AAbsPred2
import Proofs.CoreArithmetic.RArtinGaloisLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 MatrixLinearNs2294
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs1452.MatrixLinearNs2 (complex_analytic_eq_lem_4 artin_galois_eq_lem_1714)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)
open LT.A (LinearRecurrenceNs94)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem ideal_mem_lem_242 (w : IsNcardAbsExistsPred22) (e : Loc p) : polynomial_rings_eq_lem_4420 p e.W = IsLocalRing.maximalIdeal e.W := by
  obtain ⟨-, h, d⟩ := (w.2 p e).1
  exact (congrArg (fun a => Ideal.span {a}) (Subtype.ext e.hϖ.symm)).trans d.symm
theorem matrixLinearDef_38 (w : IsNcardAbsExistsPred22) (e : Loc p) : PolynomialRingsNs62 p e.ι := by
  obtain ⟨-, P, -, -, -, -, r, -⟩ := w.2 p e
  have loc : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a u => by
    obtain ⟨y, hy⟩ := u.exists_right_inv
    have t : (a.1.1 : ℂ) * y = 1 := congrArg Subtype.val hy
    exact .of_mul_eq_one ⟨a.1⁻¹, show (a.1.1 : ℂ)⁻¹ ∈ e.w.V from (inv_eq_of_mul_eq_one_right t).symm ▸ y.2⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => left_ne_zero_of_mul_eq_one t (congrArg Subtype.val z)))
  refine ⟨e.v.hp.1, P.2, fun a => ?_, loc, fun x => (r x).imp fun a h u => ?_, fun a b h =>
    Subtype.ext (Subtype.ext (congrArg Subtype.val h :))⟩
  · exact Ideal.mem_span_singleton.symm.trans ((SetLike.ext_iff.1 (ideal_mem_lem_242 w e) a).trans (not_congr ⟨fun u => u.map e.ι, loc a⟩))
  · obtain ⟨y, hy⟩ := u.exists_right_inv
    have := (e.v.ν.map_mul _ _).symm.trans ((congrArg (fun z : e.w.V => e.v.ν z.1) hy).trans e.v.ν.map_one)
    exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.matrixDetDef_36 _).1 y.2)).ne this
theorem prime_exists_lem_60 (w : IsNcardAbsExistsPred22) : IsMatrixLinearExistsPred364 := ⟨fun _ h => (PolynomialRingsStruct346 h).imp fun _ h p e o => h p _ _ _ (matrixLinearDef_38 w e) o, fun p e o =>
  ⟨fun x k f => schemes_curves_dvd_of_prime_lem e.v.hp.1 (w.2 p e).2.1.1 (w.2 p e).2.2.2.1 (.id _) (ideal_mem_lem_242 w e ▸ inferInstance : (polynomial_rings_eq_lem_4420 p e.W).IsPrime) k x
    (by rw [f, sub_self]; exact dvd_zero _), fun _ _ _ => (matrixLinearDef_38 w e).log_sqrt_eq_lem o, (matrixLinearDef_38 w e).zeta (w.2 p e).2.2.2.1⟩⟩

theorem linear_recurrence_le_lem (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) {g : CoreArithmeticNs1920 n ℂ} (h : ∀ σ : LinearRecurrenceNs94, g.map σ = g) : ∃ θ, coeff_deg_sum_mem_lem θ = g := by
  choose θ t using fun i j => LT.A.artin_galois_eq_lem_2448 a2 fun σ => congrFun₂ (h σ) i j
  exact ⟨of θ, Matrix.ext t⟩
theorem core_arithmetic_eq_of_inj_lem_58 {L : MatrixMatrixSumStruct n} {g : CoreArithmeticNs1920 n A} (τ : A →+* B) (i : Function.Injective τ) (h : PureShimura.L.MatrixLinearNs2814 L (g.map τ)) : PureShimura.L.MatrixLinearNs2814 L g := fun x => by
  have a : ∀ v, (ad L A v).map τ = ad L B (τ ∘ v) := fun v => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply]
  exact Matrix.map_injective i (show (g * _).map τ = (_ * g).map τ by rw [Matrix.map_mul, Matrix.map_mul, a, a, h, linear_recurrence_eq_lem_50])
theorem core_arithmetic_eq_lem_5364 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) : IsPrimeExistsPred38 := fun D p v g g' y hy hp hm e fx gy hV => by
  have t : ∀ θ θ' : CoreArithmeticNs1920 D.n ℚ, L.MatrixLinearNs2814 D.L (coeff_deg_sum_mem_lem θ) → θ * θ' = 1 → coeff_deg_sum_mem_lem θ *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y → D.Hom D θ ∧ mvpoly_poly_eq_lem_4 θ y = y := fun θ θ' a b c => by
    have q : (θ.map (Rat.castHom ℝ)).map Complex.ofRealHom = coeff_deg_sum_mem_lem θ := Matrix.ext fun _ _ => Complex.ofReal_ratCast _
    have f : mvpoly_poly_eq_lem_4 θ y = y := funext fun i => Complex.ofReal_injective
      (congrFun ((L.matrix_linear_eq_of_matrix_lem_1158 _ y).trans ((congrArg (· *ᵥ mvpoly_poly_eq_lem_10 y) q).trans c)) i)
    exact ⟨⟨core_arithmetic_eq_of_inj_lem_58 (Rat.castHom ℂ) Rat.cast_injective a, fun x hx => R.core_arithmetic_mem_lem_570 (g' := θ'.map (Rat.castHom ℝ))
      (core_arithmetic_eq_of_inj_lem_58 Complex.ofRealHom Complex.ofReal_injective (q ▸ a)) ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (by
        rw [b]; exact Matrix.map_one _ (map_zero _) (map_one _))) (connectedComponentIn_subset _ _ hy) (Set.mem_of_eq_of_mem f hy)
      ((connectedComponentIn_eq hy).le hx)⟩, f⟩
  obtain ⟨θ', rfl⟩ := linear_recurrence_le_lem a2 (g := g') fun σ => right_inv_eq_right_inv (A := g) (by
    rw [← fx σ, ← Matrix.map_mul, e]; exact Matrix.map_one _ (map_zero σ) (map_one σ)) e
  obtain ⟨θ, rfl⟩ := linear_recurrence_le_lem a2 fx
  have e' : θ * θ' = 1 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((Matrix.map_mul (f := Rat.castHom ℂ)).trans
    (e.trans (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have c : (∏ s : Fin D.n × Fin D.n, (θ s.1 s.2).den * (θ' s.2 s.1).den).Coprime p :=
    .prod_left fun s _ => (prime_coprime_eq_lem_6 hp v.lt (hV _ _).1).mul_left (prime_coprime_eq_lem_6 hp v.lt (hV _ _).2)
  have deriv_norm_integral_le_lem_2 : ∀ (q : ℚ) (d : ℕ), q.den ∣ d → (d * q).den = 1 := fun q d ⟨r, h⟩ => by
    rw [show d * q = (r * q.num : ℤ) by rw [h]; push_cast; rw [← q.mul_den_eq_num]; ring, Rat.den_intCast]
  have val_iff_lem_160 := fun i j => Finset.dvd_prod_of_mem (fun s : Fin D.n × Fin D.n => (θ s.1 s.2).den * (θ' s.2 s.1).den)
    (Finset.mem_univ (i, j))
  exact ⟨θ, rfl, ⟨_, c, Finset.prod_pos fun _ _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), (t θ θ' hm e' gy).1, θ',
    (t θ' θ (hm.core_arithmetic_eq_lem_90 e) (mul_eq_one_comm.1 e') (by rw [← gy, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, gy])).1,
    mul_eq_one_comm.1 e', e', fun i j => ⟨deriv_norm_integral_le_lem_2 _ _ (dvd_of_mul_right_dvd (val_iff_lem_160 i j)), deriv_norm_integral_le_lem_2 _ _ (dvd_of_mul_left_dvd (val_iff_lem_160 i j))⟩⟩, (t θ θ' hm e' gy).2⟩

theorem matrix_linear_ne_zero_lem_582 {P d : CoreArithmeticNs1920 n A} (u : IsUnit P.det) (τ : A →+* A) (h : P⁻¹ * P.map τ * d.map τ = d * (P⁻¹ * P.map τ)) :
    (P * d * P⁻¹).map τ = P * d * P⁻¹ := by
  rw [Matrix.map_mul, Matrix.map_mul, sum_iff_lem_76 u, ← mul_nonsing_inv_cancel_left P (P.map τ * _) u, ← mul_assoc P⁻¹, h,
    ← mul_assoc, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (τ.map_det P ▸ u.map τ)]
theorem core_arithmetic_eq_lem_17742 {τ : A →+* A} {P : CoreArithmeticNs1920 n A} {x : IsPolynomialRingsEqPred490 n A} (h : P.map τ = P) (h' : ∀ i, τ (x i) = x i) (i) : τ ((P *ᵥ x) i) = (P *ᵥ x) i :=
  (congrFun (linear_recurrence_eq_lem_50 τ P x) i).symm.trans (by rw [h, show τ ∘ x = x from funext h'])
def core_arithmetic_eq_lem_13294 (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem inj_eq_lem_362 (e : Loc p) : Function.Injective (core_arithmetic_eq_lem_13294 e) := fun _ _ h => Subtype.ext (Subtype.ext h)
theorem artin_galois_exists_lem_670 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (core_arithmetic_eq_lem_20546 : IsMatrixLinearExistsPred364) : CoreArithmeticNs1770 := fun D C g _ => by
  classical
  obtain ⟨-, u, al, -⟩ := g.artin_galois_exists_lem_806
  replace u := (isUnit_iff_isUnit_det _).1 u
  choose c hc using fun s : Fin D.n × Fin D.n => core_arithmetic_eq_lem_20546.1 _ (al s.1 s.2)
  obtain ⟨c₀, h₀⟩ := core_arithmetic_eq_lem_20546.1 g.P₀.det⁻¹ (mem_algebraicClosure_iff.1 (inv_mem (by
    rw [det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => mem_algebraicClosure_iff.2 (al _ _)))))
  refine ⟨∑ s, c s + c₀ + 2, by omega, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : CoreArithmeticNs1920 D.n e.W, P.map (core_arithmetic_eq_lem_13294 e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (inj_eq_lem_362 _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (sum_iff_lem_76 v (core_arithmetic_eq_lem_13294 e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.artinGaloisDef_1360 = P := Matrix.ext fun i j => inj_eq_lem_362 _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k matrix_eq_zero_lem_168 hx => ?_⟩
  choose z hz using fun i => (core_arithmetic_eq_lem_20546.2 p e.toLoc (by omega)).1 _ k (core_arithmetic_eq_lem_17742 f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := linear_recurrence_le_lem a2 (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => matrix_linear_ne_zero_lem_582 u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact matrix_linear_eq_lem_10736.2 fun i j h => by simp [matrix_eq_zero_lem_168 σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (θ *ᵥ fun i => z i)) = coeff_deg_sum_mem_lem θ *ᵥ fun i => z i from funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = core_arithmetic_eq_lem_13294 e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, linear_recurrence_eq_lem_50]
    by_cases h : i ∈ J <;> simp [h, core_arithmetic_eq_lem_13294]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨core_arithmetic_eq_lem_17742 ((sum_iff_lem_76 v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]

end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
