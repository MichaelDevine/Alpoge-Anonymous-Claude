import Proofs.PolynomialRings.MatrixLinearNs2568Den

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.MatrixLinearNs2568
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open Subring (inclusion closure)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : CoreArithmeticNs226 p} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l}
open IsLocalRing
theorem sum_eq_lem_12 (V : ValuationSubring ℂ) : IsAlgClosed (ResidueField V) := IsAlgClosed.of_exists_root _ fun P m ir => by
  obtain ⟨Q, e, d, mvpolyPolyMvpolyDef_106⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts P).2
    (Polynomial.map_surjective (residue V) residue_surjective P)) m
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective ℂ (R := V) Subtype.val_injective Q
    (d ▸ (Polynomial.degree_pos_of_irreducible ir).ne')
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨Q, mvpolyPolyMvpolyDef_106, hz⟩ : IsIntegral V z)
  refine ⟨residue V z, ?_⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective V ℂ), Polynomial.coe_aeval_eq_eval] at hz
  rw [← e, Polynomial.eval_map, Polynomial.eval₂_at_apply, hz, map_zero]
theorem poly_ideal_prime_mem_lem_2 (v : CoreArithmeticNs226 p) : (p : v.V) ∈ maximalIdeal v.V := (v.V.valuation_lt_one_iff p).2 v.lt
theorem schemes_curves_eq_zero_lem_178 (v : CoreArithmeticNs226 p) : (p : ResidueField v.V) = 0 := (map_natCast (residue v.V) p).symm.trans ((residue_eq_zero_iff _).2 (poly_ideal_prime_mem_lem_2 v))
theorem ideal_exists_lem_60 {ε ε' : S →+* v.V} (h : W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε)) (h' : W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε')) : ε = ε' :=
  RingHom.ext fun a => Subtype.ext ((h a).matrix_linear_eq_of_mvpoly_poly_lem_8 (h' a))
section
variable {S₀ S₁ : Type} [CommRing S₀] [CommRing S₁] (𝔪 : Ideal S₀) [𝔪.IsMaximal]
theorem polynomial_rings_eq_lem_2166 : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (x : S₀ →+* k), RingHom.ker x = 𝔪 := by
  let := Ideal.Quotient.field 𝔪
  exact ⟨_, _, inferInstance, (algebraMap (S₀ ⧸ 𝔪) (AlgebraicClosure (S₀ ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem IsCoreArithmeticEqPred10 [Algebra.FiniteType ℤ S₀] (hp : p.Prime) (m : (p : S₀) ∈ 𝔪) {k : Type} [Field k] [IsAlgClosed k] (e : (p : k) = 0) :
    ∃ x : S₀ →+* k, RingHom.ker x = 𝔪 := by
  have := Fact.mk hp
  let := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType ℤ (S₀ ⧸ 𝔪) := .of_surjective (Ideal.Quotient.mk 𝔪).toIntAlgHom Ideal.Quotient.mk_surjective
  have : CharP (S₀ ⧸ 𝔪) p := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (Ideal.Quotient.mk 𝔪) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 m))
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 e
  let := ZMod.algebra (S₀ ⧸ 𝔪) p
  let := ZMod.algebra k p
  have : Algebra.FiniteType (ZMod p) (S₀ ⧸ 𝔪) := .of_restrictScalars_finiteType ℤ _ _
  have := finite_of_finite_type_of_isJacobsonRing (ZMod p) (S₀ ⧸ 𝔪)
  exact ⟨(IsAlgClosed.lift (R := ZMod p) (S := S₀ ⧸ 𝔪) (M := k)).toRingHom.comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem polynomial_rings_eq_lem_1544 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (cmp : IsMatrixLinearEqPred1446) (schemes_curves_exists_lem_148 : SchemesCurvesStruct94) (abs_exists_lem_488 : SchemesCurvesStruct180) (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) {n : ℕ} {t : Fin n → S₀} (complexAnalyticDef_58 : MatrixLinearNs2828 t) {ψ : S₀ →+* S₁}
    (measurableDef_2 : ψ.Etale) (hp : p.Prime) (v : CoreArithmeticNs226 p) (CoreArithmeticInjNs2 : ∀ (R : Type) [CommRing R], (S₀ →+* R) → Prop)
    (mp : ∀ (R R' : Type) [CommRing R] [CommRing R'] φ (η : R →+* R'), CoreArithmeticInjNs2 R φ → CoreArithmeticInjNs2 R' (η.comp φ))
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S₀ →+* k), ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R) (y : R →+* k),
      φ.Etale ∧ CoreArithmeticInjNs2 R φ ∧ y.comp φ = x) : ∃ (ι : Type) (_ : Finite ι) (Q : ι → Type) (_ : ∀ a, CommRing (Q a)) (μ : ∀ a, S₁ →+* Q a),
      (∀ a, PolynomialRingsNs712 p ((μ a).comp ψ ∘ t) ∧ CoreArithmeticInjNs2 _ ((μ a).comp ψ)) ∧ ∀ ε : S₁ →+* v.V, ∃ (a : ι) (x : Q a →+* v.V), x.comp (μ a) = ε := by
  have : ∀ 𝔪 : MaximalSpectrum S₀, ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R), φ.Etale ∧ CoreArithmeticInjNs2 R φ ∧
      ∃ q : Ideal R, q.IsPrime ∧ q.comap φ = 𝔪.1 := fun 𝔪 => by
    have := 𝔪.2
    obtain ⟨k, _, _, x, e⟩ := polynomial_rings_eq_lem_2166 𝔪.1
    obtain ⟨R, _, φ, y, a, b, rfl⟩ := h k x
    exact ⟨R, _, φ, a, b, _, RingHom.ker_isPrime y, e⟩
  choose R _ φ h_step_hyp_38766 h_eq_hyp_5824 q using this
  obtain ⟨E, hE⟩ := (polynomial_rings_iff_lem_290 _ _ R φ h_step_hyp_38766).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, q _⟩
  choose Q _ η η' e1 _ matrix_linear_eq_lem_9940 _ matrix_linear_eq_lem_8308 _ using fun b => schemes_curves_exists_lem_148 S₀ (R b) S₁ (φ b) ψ
  choose F f1 f2 using fun b => cmp _ _ _ (((schemes_curves_eq_lem_1186 _ _ t complexAnalyticDef_58).2.2.2.1 _ _).1.2 (ideal_eq_zero_lem_50 (h_step_hyp_38766 b) (matrix_linear_eq_lem_9940 b measurableDef_2))) p (.inr hp)
  refine ⟨Σ b : E, F b, inferInstance, fun z => Localization.Away z.2.1, inferInstance, fun z => (algebraMap (Q z.1) _).comp (η' z.1),
    fun z => ?_, fun ε => ?_⟩
  · rw [RingHom.comp_assoc, ← e1]
    exact ⟨(f1 _ _ z.2.2).2, mp _ _ _ _ (mp _ _ _ _ (h_eq_hyp_5824 _))⟩
  have := sum_eq_lem_12 v.V
  obtain ⟨b, hb, x₀, e⟩ := hE _ ((residue v.V).comp (ε.comp ψ)) fun a m => by rw [Ideal.mem_bot.1 m, map_zero]
  obtain ⟨x, x1, -⟩ := ((abs_exists_lem_488 _ _ _ (h_step_hyp_38766 b)).1 v.V _ x₀ e).exists
  obtain ⟨ζ, -, rfl⟩ := matrix_linear_eq_lem_8308 b _ x ε x1
  obtain ⟨w, hw, h1⟩ := f2 b _ ((residue v.V).comp ζ) ((map_natCast _ p).trans (schemes_curves_eq_zero_lem_178 v))
  have u : IsUnit (ζ w) := (residue_ne_zero_iff_isUnit _).1 (h1.trans_ne one_ne_zero)
  exact ⟨⟨⟨b, hb⟩, w, hw⟩, IsLocalization.Away.lift w u, by rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp]⟩
end
variable (A : W.SchemesCurvesNs726 H N)
include A
theorem val_exists_lem (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) {R : Type} [CommRing R] (δ : W.ArtinGaloisNs2300 v M R) (e : j = δ.j) : ∃ φ : W.S j →+* R, φ.Etale ∧
    (∀ b, φ b = δ.φ ⟨b.1, e ▸ b.2⟩) ∧ ∀ x y, δ.ArtinGaloisNs1958 x y → W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v (RingHom.comp x φ)) := by
  subst e
  exact ⟨δ.φ, (schemes_curves_iff_lem_66 A schemes_curves_eq_lem_1186 _).1 δ.matrixLinearDef_1292.1, fun _ => rfl, fun _ _ h => h.tensor_liouville_le_lem_2 δ.primeDef_224.le⟩
variable (P : W.PolynomialRingsNs172 N v)
include P
theorem schemes_curves_eq_lem_518 (h : IsArtinGaloisExistsPred334 v C y) : ∃ j, ∃ ε : W.S j →+* v.V, W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε) := by
  obtain ⟨i, m, n, core_arithmetic_eq_lem_15176, T, hT, hu⟩ := h
  obtain ⟨ε, t⟩ := schemes_curves_le_lem_30 (S := W.MatrixLinearNs1510 y v.V.toSubring) v fun s => (schemes_curves_iff_lem_132 m).1
  have k := fun a => (schemes_curves_iff_lem_132 (O := v.V.toSubring) m).2 ⟨_, (matrix_linear_eventually_lem_148 A v.V a).2, A.convex_measure_eventually_lem_58 m a⟩
  have f := fun l => (schemes_curves_iff_lem_132 (O := v.V.toSubring) m).2 ⟨_, core_arithmetic_eq_lem_15176 l, A.schemes_curves_le_lem_308 m n l⟩
  have core_arithmetic_iff_lem_206 : ∀ a, IsUnit (ε a) → a.1⁻¹ ∈ W.MatrixLinearNs1510 y v.V.toSubring := fun a u => (schemes_curves_iff_lem_132 m).2 ⟨_, by
    obtain ⟨b, e⟩ := u.exists_right_inv
    exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val e) ▸ b.2 : (ε a).1⁻¹ ∈ v.V), A.core_arithmetic_eq_lem_90 (t a) (u.map v.V.subtype).ne_zero⟩
  have z := ((A.reg y m i).1 n).1
  have h_step_hyp_52252 : IsUnit (ε N) := (map_natCast ε N).symm ▸ (v.V.valuation_eq_one_iff N).2 (val_eq_lem_266 P)
  obtain ⟨a, r, b, e⟩ := A.polynomial_rings_iff_lem_290 T hT i z
  let F : _ → W.MatrixLinearNs1510 y v.V.toSubring := fun l => ⟨_, f l⟩
  let G : _ → W.MatrixLinearNs1510 y v.V.toSubring := fun Q => ⟨_, core_arithmetic_le_lem_10 k f Q⟩
  have e' : (N : W.MatrixLinearNs1510 y v.V.toSubring) ^ a * (∏ l ∈ T, F l) ^ r = ∑ j, G (b j) * G (W.U j) := (Subring.subtype_injective _) (by
    simp only [map_mul, map_pow, map_natCast, map_prod, map_sum]
    simp only [eval₂_mul] at e
    exact e)
  have u := (h_step_hyp_52252.pow a).mul (((IsUnit.prod_iff (s := T) (f := fun l => ε (F l))).2 fun l c => (v.V.valuation_eq_one_iff _).2
    ((congrArg _ ((t (F l)).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.schemes_curves_le_lem_308 m n l))).trans (hu l c))).pow r)
  rw [← map_prod, ← map_pow, ← map_pow, ← map_mul, e', map_sum] at u
  obtain ⟨j, -, u⟩ := exists_of_isUnit_sum u
  rw [map_mul] at u
  have le := A.schemes_curves_le_lem_312.ge.trans (A.schemes_curves_le_lem_126 (j' := j) complex_analytic_ne_zero_lem_18 z k (core_arithmetic_iff_lem_206 _ h_step_hyp_52252) f (core_arithmetic_iff_lem_206 _ (isUnit_of_mul_isUnit_right u)))
  exact ⟨j, ε.comp (inclusion le), t.tensor_liouville_le_lem_2 le⟩
theorem zmodZmodDef (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (abs_exists_lem_488 : SchemesCurvesStruct180) (pt : ArtinGaloisNs26) (𝔪 : Ideal (W.S j)) [𝔪.IsMaximal] (h : ∀ a, matrix_linear_eventually_lem_148 A v.V a ∈ maximalIdeal v.V → polynomialRingsDef_1050 A j a ∈ 𝔪) :
    ∃ (ε : W.S j →+* v.V) (y : _), W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε) ∧ RingHom.ker ((residue v.V).comp ε) = 𝔪 := by
  have := sum_eq_lem_12 v.V
  have := (schemes_curves_eq_lem_1186 _ _ _ (A.measurableDef_2 j).1).2.1
  obtain ⟨x, rfl⟩ := IsCoreArithmeticEqPred10 𝔪 P.pr.1 (map_natCast (polynomialRingsDef_1050 A j) p ▸ h p ((map_natCast (matrix_linear_eventually_lem_148 A v.V) p).symm ▸ poly_ideal_prime_mem_lem_2 v)) (schemes_curves_eq_zero_lem_178 v)
  choose τ hτ using fun b => residue_surjective (x ((W.P j).t b))
  have k : ∀ a, x (polynomialRingsDef_1050 A j a) = residue v.V (matrix_linear_eventually_lem_148 A v.V a) := fun a => by
    obtain ⟨z, m⟩ := P.pr.2.2.2 _ (a : K).2 (matrix_linear_eventually_lem_148 A v.V a).2
    have q : matrix_linear_eventually_lem_148 A v.V (a - z) ∈ maximalIdeal v.V := by
      rw [show matrix_linear_eventually_lem_148 A v.V (a - z) = p * ⟨_, m⟩ from Subtype.ext (by
        rw [map_sub, map_intCast]; exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)]
      exact Ideal.mul_mem_right _ _ (poly_ideal_prime_mem_lem_2 v)
    have witt_subspace_eq_lem_336 := RingHom.mem_ker.1 (h _ q)
    have core_arithmetic_exists_lem_182 := (residue_eq_zero_iff _).2 q
    rw [map_sub, map_sub, map_intCast, map_intCast, sub_eq_zero] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
    exact witt_subspace_eq_lem_336.trans core_arithmetic_exists_lem_182.symm
  obtain ⟨ε, e1, e2⟩ := ((abs_exists_lem_488 _ _ _ ((A.measurableDef_2 j).2.2.2.2 (polynomialRingsDef_1050 A j) fun _ => rfl)).1 v.V (eval₂Hom (matrix_linear_eventually_lem_148 A v.V) τ) x (ringHom_ext
    (fun a => by simp only [RingHom.comp_apply, eval₂Hom_C, k]) fun b => by simp only [RingHom.comp_apply, eval₂Hom_X', hτ])).exists
  obtain ⟨y, t⟩ := ((pt D C s K W l H N A j).2.1 (polynomialRingsDef_562 v ε)).1.2 fun b a e => by
    have := DFunLike.congr_fun e1 (.C a)
    rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C, ← show b = polynomialRingsDef_1050 A j a from Subtype.ext e] at this
    exact congrArg Subtype.val this
  exact ⟨ε, y, t, by rw [e2]⟩
end PureShimura.PolynomialRingsNs526.MatrixLinearNs2568
