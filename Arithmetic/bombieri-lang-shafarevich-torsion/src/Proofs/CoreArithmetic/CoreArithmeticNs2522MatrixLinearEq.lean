import Proofs.MatrixLinear.CoreArithmeticNs2522SchemesCurvesNs32
import Proofs.CoreArithmetic.CoreArithmeticNs2522InjExists
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearIff
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticIff
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEqPart5

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K SchemesCurvesGaloisNs4 CategoryTheory
open private artin_galois_eq_lem_14 from Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEqPart5

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k N m : ℕ}

section
variable {c δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

open Matrix in
private theorem MatrixLinearNs2426.matrix_linear_eq_lem_104 (h : MatrixLinearNs2426 Ω Ω' T) : Function.Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun a e => ?_
  have e' := h.form a (-a.2, a.1)
  rw [e] at e'
  simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
  have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

private theorem ArtinGaloisNs422.core_arithmetic_ne_zero_lem_54 {σ : K →+* ℂ} (X : ArtinGaloisNs422 A σ g k N m) (N₀ : N ≠ 0)
    (hN : Even N) (h : MatrixLinearNs2426 X.Ω Ω' T) (δ₀ : δ ≠ 0) (exponent : ∀ l, δ • polynomial_rings_ne_zero_of_matrix_abs_lem l ∈ IsMatrixLinearIffPred32 T) :
    ∃ f Λ, ComplexAnalyticNs28 f Λ ∧ (∀ a, convex_measure_exists_lem_240 Ω' a ∈ Λ ↔ X.SchemesCurvesNs32 (T a) = 0) ∧
      ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · (T a)) = κ • f (convex_measure_exists_lem_240 Ω' a) := by
  obtain ⟨f, Λ, E, mem, value⟩ := X.matrix_linear_ne_zero_lem_524 N₀ hN
  obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨Q, hQ⟩ := h.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨M, hM⟩ := h.linear
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := M.mulVecLin.toContinuousLinearMap
  have hB (a) : B (convex_measure_exists_lem_240 Ω' a) = convex_measure_exists_lem_240 X.Ω (T a) := (hM a).symm
  have mem' (a) : B (convex_measure_exists_lem_240 Ω' a) ∈ Λ ↔ X.SchemesCurvesNs32 (T a) = 0 := hB a ▸ mem _
  refine ⟨f ∘ B, Λ.comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ q => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (k * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem',
    fun a => by simpa only [Function.comp_apply, hB] using value (T a)⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at q
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.deriv_eq_zero_fld _ _ _ q
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, map_eq_zero_iff _ h.matrix_linear_eq_lem_104] at e
    rw [e, map_zero]
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < k * δ := by have := X.ne_zero; positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((k : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((k : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      refine mul_le_of_le_one_right p.le (norm_prod_le_iff.2 ⟨?_, ?_⟩) <;>
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le
    · obtain ⟨l, hl⟩ := matrix_linear_iff_lem_1070.1 (exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      have e : a - (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)) =
          polynomial_rings_ne_zero_of_matrix_abs_lem (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋) := by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
      rw [← map_sub, ← smul_sub, e, hQ]
      refine (mem' _).2 ?_
      rw [mul_smul, map_smul, Nat.cast_smul_eq_nsmul ℝ δ, hl, X.matrix_linear_eq_zero_lem_1328]

end

private theorem ArtinGaloisNs422.mvpoly_poly_ne_zero_lem_8 (X : ArtinGaloisNs422 A (e.comp (algebraMap K AlgebraicNumbers)) g k N m) {y : Fin m → AlgebraicNumbers} {x}
    (h : PolynomialRingsRepresentsNs e y (X.form · x)) : ∃ P : CoreArithmeticNs1034 A, X.artin_galois_iff_of_mvpoly_poly_lem_72.SchemesCurvesNs414 P.artinGaloisDef_16 y := by
  obtain ⟨u, u₀, q⟩ := h
  let c := X.artin_galois_iff_of_mvpoly_poly_lem_72
  let d : PolynomialRingsNs410.SchemesCurvesNs6 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  exact (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.core_arithmetic_prop_lem_28 d (algebraMap K AlgebraicNumbers) e (P := (X.SchemesCurvesNs32 x).hom) ((PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul d (X.mvpolyPolyDef_1202 x)).2
    ⟨Units.mk0 u⁻¹ (inv_ne_zero u₀), (eq_inv_smul_iff₀ u₀).2 q.symm⟩)).imp fun _ => And.left

theorem ArtinGaloisNs422.core_arithmetic_exists_lem_1180 [NumberField K] (X : ArtinGaloisNs422 A (e.comp (algebraMap K AlgebraicNumbers)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {p : V (Fin g) →ₗ[ℝ] V (Fin g)} {δ : ℕ} (hp : ComplexAnalyticNs156 X.Ω p) (ne : p ≠ LinearMap.id)
    (δ₀ : δ ≠ 0) (nat_deg_ne_zero_of_coeff_lem : ∀ l, ∃ l', δ • p (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l')
    (schemes_curves_eq_lem_248 : ∀ (τ : RingAut ℂ) h x, ∃ x', ArtinGaloisNs1088.map A (τ : ℂ →+* ℂ) h (X.SchemesCurvesNs32 (p x)) = X.SchemesCurvesNs32 (p x')) :
    ∃ (B : SchemesCurvesNs602 K) (φ : CoreArithmeticNs1034 B →+ CoreArithmeticNs1034 A), IsInjExistsPred φ ∧ dim B < g ∧
      ∀ (Q : CoreArithmeticNs1034 A) x, ArtinGaloisNs1088.map A e rfl Q = X.SchemesCurvesNs32 (p x) → Q ∈ φ.range := by
  obtain ⟨c, le, Ω', T, hT, range⟩ := hp.matrix_exists_lem_4 X.absDef_314 δ₀ nat_deg_ne_zero_of_coeff_lem
  have lt : c < g := le.lt_of_ne fun q => by
    subst q
    refine ne (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range p := range ▸ LinearMap.injective_iff_surjective.1 hT.matrix_linear_eq_lem_104 x
    exact hp.idempotent y
  obtain ⟨f, Λ, embeds, mem, value⟩ := X.core_arithmetic_ne_zero_lem_54 N₀ hN hT δ₀ (hT.matrix_linear_exists_lem_628 hp δ₀ nat_deg_ne_zero_of_coeff_lem range).1
  obtain ⟨W, hW⟩ := hT.absDef_314.polynomial_rings_prop_lem_1754
  rw [← hW] at mem value
  have rep {y : Fin m → AlgebraicNumbers} (a) : PolynomialRingsRepresentsNs e y (X.form · (T a)) ↔ PolynomialRingsRepresentsNs e y (f (W a)) := by
    obtain ⟨κ, inf_place_fld_8, q⟩ := value a
    exact ⟨fun ⟨u, u₀, r⟩ => ⟨κ⁻¹ * u, by positivity, by rw [mul_smul, ← r, q, inv_smul_smul₀ inf_place_fld_8]⟩,
      fun ⟨u, u₀, r⟩ => ⟨κ * u, by positivity, by rw [mul_smul, ← r, q]⟩⟩
  have point (P : CoreArithmeticNs1034 A) (a) (h : ArtinGaloisNs1088.map A e rfl P = X.SchemesCurvesNs32 (T a)) : ∃ y, PolynomialRingsRepresentsNs e y (f (W a)) :=
    (X.matrix_linear_exists_lem_1376 P).imp fun y k => (rep a).1 ((X.matrix_linear_iff_lem_490 e rfl k _).1 h)
  have conj {τ : RingAut ℂ} {h} {a a'} (q : ArtinGaloisNs1088.map A (τ : ℂ →+* ℂ) h (X.SchemesCurvesNs32 (T a)) = X.SchemesCurvesNs32 (T a')) :
      ∃ t : ℂ, τ ∘ f (W a) = t • f (W a') := by
    obtain ⟨u, u₀, r⟩ := (X.matrix_linear_iff_lem_490 _ h (P := X.SchemesCurvesNs32 (T a)) (X.mvpolyPolyDef_1202 (T a)) _).1 q
    obtain ⟨κ, inf_place_fld_8, s⟩ := value a
    obtain ⟨κ', -, s'⟩ := value a'
    have := (map_ne_zero τ).2 inf_place_fld_8
    refine ⟨κ' / (u * τ κ), funext fun i => ?_⟩
    have := congrFun (s'.symm.trans (r.trans (congrArg (u • τ ∘ ·) s))) i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul] at this ⊢
    rw [div_mul_eq_mul_div, this]
    field_simp
  obtain ⟨B, F, ch, S, ker, polynomial_rings_eq_lem_2166, coord, -⟩ := core_arithmetic_iff_lem_906 K (e := e) embeds (fun n z n₀ q => by
      obtain ⟨a, rfl⟩ := W.surjective z
      rw [← map_nsmul, mem, map_nsmul, map_nsmul] at q
      obtain ⟨P, hP⟩ := SchemesCurvesNs36.artin_galois_eq_lem_10586 (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) (SchemesCurvesNs36.schemes_curves_eq_lem_2082 PolynomialRingsNs410.sumDef_10) rfl n₀ q
      exact point P a hP) fun σ => by
    have h : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgebraicNumbers)) = e.comp (algebraMap K AlgebraicNumbers) :=
      RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩
    refine ⟨map_zero W ▸ conj (h := h) (by simp only [map_zero]), fun z => ?_⟩
    obtain ⟨a, rfl⟩ := W.surjective z
    obtain ⟨x, hx⟩ : T a ∈ LinearMap.range p := range ▸ ⟨a, rfl⟩
    obtain ⟨x', q⟩ := schemes_curves_eq_lem_248 σ.1 h x
    obtain ⟨a', ha'⟩ : p x' ∈ LinearMap.range T := range ▸ ⟨x', rfl⟩
    exact ⟨W a', conj (hx ▸ ha' ▸ q)⟩
  have inj (C : SchemesCurvesNs602 K) : Function.Injective (ArtinGaloisNs1088.map C (i := algebraMap K AlgebraicNumbers) e rfl) :=
    SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 C) e rfl
  have param (R : CoreArithmeticNs1034 B) : ∃ a, ArtinGaloisNs1088.map B e rfl R = F.exp (S (W a)) :=
    ((F.val_fld_6328.surj.comp (S.surjective.comp W.surjective)) _).imp fun _ => Eq.symm
  obtain ⟨u, hu⟩ := artin_galois_eq_lem_14 ch X.artin_galois_iff_of_mvpoly_poly_lem_72 fun y R k => (param R).elim fun a ha =>
    X.mvpoly_poly_ne_zero_lem_8 ((rep a).2 ((coord R y _ ha).1 k))
  let φ (R : CoreArithmeticNs1034 B) : CoreArithmeticNs1034 A := Additive.ofMul (R.hom ≫ u)
  have key {R : CoreArithmeticNs1034 B} {a} (h : ArtinGaloisNs1088.map B e rfl R = F.exp (S (W a))) : ArtinGaloisNs1088.map A e rfl (φ R) = X.SchemesCurvesNs32 (T a) := by
    obtain ⟨y, k⟩ : ∃ y, ch.SchemesCurvesNs414 R.artinGaloisDef_16 y :=
      PolynomialRingsNs410.SchemesCurvesNs6.schemes_curves_exists_lem_120 ⟨ch.1, ch.2, ch.3, ch.4, ch.5, ch.6, ch.7, ch.8⟩ R.artinGaloisDef_16
    have r := (rep a).2 ((coord R y _ h).1 k)
    obtain ⟨P, k'⟩ := X.mvpoly_poly_ne_zero_lem_8 r
    rw [show φ R = P from hu y R P k k']
    exact (X.matrix_linear_iff_lem_490 e rfl k' _).2 r
  refine ⟨B, .mk' φ fun R R' => inj A ?_, ⟨(injective_iff_map_eq_zero _).2 fun R q => inj B ?_, u, fun _ => rfl⟩,
    F.dim_eq ▸ lt, fun P x h => ?_⟩
  · obtain ⟨a, ha⟩ := param R
    obtain ⟨a', ha'⟩ := param R'
    rw [map_add, key ha, key ha', key (a := a + a') (by simp only [map_add, ha, ha']), map_add, map_add]
  · obtain ⟨a, ha⟩ := param R
    rw [ha, map_zero, ker, mem, ← key ha]
    exact (congrArg _ q).trans (map_zero _)
  · obtain ⟨a, ha⟩ : p x ∈ LinearMap.range T := range ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := point P a (ha ▸ h)
    obtain ⟨R, hR⟩ := polynomial_rings_eq_lem_2166 y _ hy
    exact ⟨R, inj A ((key hR).trans (ha ▸ h.symm))⟩

end CoreArithmeticNs2522
