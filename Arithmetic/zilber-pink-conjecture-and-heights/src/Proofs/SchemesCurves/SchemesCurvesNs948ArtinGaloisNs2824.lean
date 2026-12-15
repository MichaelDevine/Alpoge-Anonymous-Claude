import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurvesExists
import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurves280
import Proofs.SchemesCurves.SchemesCurvesNs948CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.SchemesCurvesNs948
open MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {l N p M : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {v : CoreArithmeticNs226 p} {y : IsPolynomialRingsEqPred490 D.n ℝ}
  {R R' Q Q' B : Type} [CommRing R] [CommRing R'] [CommRing Q] [CommRing Q'] [CommRing B] {δ : W.ArtinGaloisNs2300 v M R} {δ' : W.ArtinGaloisNs2300 v M R'}
  {δ₁ : W.ArtinGaloisNs2300 v M Q} {η : R →+* Q} {η' : R' →+* Q} {S S' : Subring W.F} {i i' : Fin (C.r 3)} {j j' : Fin W.n}

abbrev ArtinGaloisNs2824 (δ₁ : W.ArtinGaloisNs2300 v M Q) (δ' : W.ArtinGaloisNs2300 v M R') (η' : R' →+* Q) : Prop :=
  W.S δ'.j ≤ δ₁.S ∧ ∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b
theorem deriv_norm_integral_le_lem_2 (c : ArtinGaloisNs2824 δ₁ δ' η') {x} (t : δ₁.ArtinGaloisNs1958 x y) : W.ArtinGaloisNs1088 y ((polynomialRingsDef_562 v (x.comp η')).comp δ'.φ) := fun a =>
  (congrArg (polynomialRingsDef_562 v x) (c.2 a ⟨a, c.1 a.2⟩ rfl)).symm ▸ t ⟨a, c.1 a.2⟩
variable (A : W.SchemesCurvesNs726 H N)
def linear_recurrence_eq_lem_96 (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨_, A.schemes_curves_mem_lem_286 l⟩
def linear_recurrence_eq_lem_476 (j : Fin W.n) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.schemes_curves_mem_lem_20
theorem linear_recurrence_eq_lem_6 : linear_recurrence_eq_lem_96 A j (W.i j) = 1 := Subtype.ext (div_self (A.prod_ne_zero_lem_6 j))
include A
theorem measurableDef_2 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (δ : W.ArtinGaloisNs2300 v M R) : δ.φ.Etale := ((schemes_curves_eq_lem_1186 _ _ _ (A.measurableDef_2 δ.j).1).2.2.2.1 R δ.φ).1.1 δ.matrixLinearDef_1292.1
theorem schemes_curves_eq_lem_3140 (l : W.S j ≤ S) (e : S' = S ⊔ W.S j') {ε : S' →+* ℂ} (t : ∀ a : S', a.1 ∈ S → W.PolynomialRingsNs1928 y a (ε a)) : W.ArtinGaloisNs1088 y ε := fun a => by
  have m := l (A.schemes_curves_mem_lem_284 j')
  have n := A.schemes_curves_ne_zero_lem_90 (j' := j') complex_analytic_ne_zero_lem_18 (A.prod_ne_zero_lem_6 j)
  obtain rfl := e.trans (A.schemes_curves_eq_lem_3494 l j')
  obtain ⟨k, u⟩ := a.2
  let h : matrix_linear_iff_lem_906 S _ m := ⟨_, schemes_curves_le_lem_84 m m⟩
  have z := pow_ne_zero k ((IsUnit.of_mul_eq_one (a := h) ⟨_, abs_ne_zero_lem_48 m⟩ (Subtype.ext (mul_inv_cancel₀ n))).map ε).ne_zero
  have := A.core_arithmetic_eq_lem_300 (t (h ^ k * a) u) ((t h m).pow k) z
  rwa [map_mul, map_pow, mul_div_cancel_left₀ _ z, show (h ^ k * a).1 / h.1 ^ k = a from mul_div_cancel_left₀ _ (pow_ne_zero k n)] at this
theorem cen [IsLocalRing B] (χ : S →+* B) (h : ∀ a : S, IsUnit (χ a) → a.1⁻¹ ∈ S) (k : ∀ a, W.κ a ∈ S) (w : ∀ l, W.f i l ∈ S)
    (n : W.ζ 1 i ≠ 0) (u : IsUnit (N : B)) {T} (m : T ∈ C.𝒯 3) (t : ∀ l ∈ T, IsUnit (χ ⟨_, w l⟩)) : ∃ j, W.S j ≤ S := by
  obtain ⟨a, b, c, e⟩ := A.polynomial_rings_iff_lem_290 T m i n
  have := congrArg χ (Subtype.ext (by simpa [eval₂_mul] using e) : (N : S) ^ a * (∏ l ∈ T, ⟨_, w l⟩) ^ b =
    ∑ j, ⟨_, core_arithmetic_le_lem_10 k w (c j)⟩ * ⟨_, core_arithmetic_le_lem_10 k w (W.U j)⟩)
  simp only [map_mul, map_pow, map_prod, map_sum, map_natCast] at this
  obtain ⟨j, -, q⟩ := IsLocalRing.exists_of_isUnit_sum (this ▸ (u.pow a).mul ((IsUnit.prod_iff.2 t).pow b))
  exact ⟨j, A.schemes_curves_le_lem_312.ge.trans (A.schemes_curves_le_lem_126 complex_analytic_ne_zero_lem_18 n k (h N ((map_natCast χ N).symm ▸ u)) w (h _ (isUnit_of_mul_isUnit_right q)))⟩
theorem matrix_linear_mem_lem_2370 (hp : p.Prime) (δ : W.ArtinGaloisNs2300 v M R) {a : 𝓞 K} (h : v.V.valuation (a : K) < 1) : (p : R) ∣ δ.φ (linear_recurrence_eq_lem_476 A _ a) := by
  have := A.fin.1
  have : NumberField K := ⟨⟩
  obtain ⟨x, y, t⟩ := δ.pt
  have := (Ideal.Quotient.isDomain_iff_prime _).1 δ.matrixLinearDef_1292.2.2
  refine mem_span_singleton.1 (((Ring.DimensionLEOne.maximalOfPrime (fun z => Nat.cast_ne_zero.2 hp.ne_zero (z.le (x := (p : 𝓞 K)) (by simp)))
    (Ideal.comap_isPrime (δ.φ.comp (linear_recurrence_eq_lem_476 A _)) (span {(p : R)}))).eq_of_le (Ideal.comap_ne_top _ (Ideal.comap_ne_top x
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top)) (Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 ?_))).ge (x := a) ?_)
  · exact (v.V.valuation_lt_one_iff _).2 (by simpa using v.lt)
  · exact (v.V.valuation_lt_one_iff _).2 ((congrArg _ ((t _).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.convex_measure_eventually_lem_58 t.convex_measure_mem_lem_12 a))).trans_lt h)
variable [Fact p.Prime] {a b : ComplexAnalyticNs64 v C s M} {ι : R →+* a.R} {ι' : R' →+* b.R}
omit A in
theorem up (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (h : ConvexMeasureNs74 a δ ι) (f : R →+* B) (c : CoreArithmeticNs782 p B) : ∃! f' : a.R →+* B, f'.comp ι = f :=
  ((tendsto_eq_lem_400 p _ R _ Fact.out δ.matrixLinearDef_1292).2 a.R ι h.cp).2.2.2.2.1 B f c
omit A in
theorem polynomial_rings_exists_lem_14 (h : ConvexMeasureNs74 a δ ι) : LinearRecurrenceNs14 a.d (ι ∘ δ.φ ∘ (W.P δ.j).t) := fun i j => (congrArg _ (h.t j).1.symm).trans (a.dt i j)
variable (P : W.PolynomialRingsNs172 N v)
include P
theorem co (sat : IsMatrixLinearEventuallyPred20) (h : ConvexMeasureNs74 a δ ι) {f} (c : SchemesCurvesNs6 a i f) (l) : ι (δ.φ (linear_recurrence_eq_lem_96 A _ l)) = ι (δ.φ (linear_recurrence_eq_lem_96 A _ i)) * f l :=
  ((((sat _ _ _ _ W _ H N A p v P M R δ a ι h).2.2.1 _ fun _ => rfl).2 i f c l).symm.trans (mul_comm _ _))
theorem matrix_linear_prop_of_matrix_lem (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (polynomial_rings_eq_lem_3886 : LinIndepAbsStruct) (fb : MvpolyPolyIdealStruct148) (mk : IsPrimeExistsPred118) (matrix_linear_eventually_lem_124 : IsSchemesCurvesExistsPred64) (h : ConvexMeasureNs74 a δ ι) (h' : ConvexMeasureNs74 b δ' ι') (m : δ₁.ArtinGaloisNs82 δ 1 η) (c : ArtinGaloisNs2824 δ₁ δ' η')
    {γ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {x} (t : δ₁.ArtinGaloisNs1958 x y) (t' : δ'.ArtinGaloisNs1958 (x.comp η') (arithmeticAction γ y)) {ι₁ : Q →+* Q'} (cp : LinearRecurrenceNatNs8 p ι₁) (IsCoreArithmeticLtPred24 : CoreArithmeticNs782 p B)
    {ζ : Q' →+* B} {ξ val_fld_48} (z : (ζ.comp ι₁).comp η = RingHom.comp ξ ι) (z' : (ζ.comp ι₁).comp η' = RingHom.comp val_fld_48 ι') :
    ∃ (c : ComplexAnalyticNs64 v C s M) (e : Q' ≃+* c.R) (δ₂ : W.ArtinGaloisNs2300 v M Q), ConvexMeasureNs74 c δ₂ (e.toRingHom.comp ι₁) ∧ δ₂.ArtinGaloisNs1958 x y ∧ ∃ θ θ' k k', Over c a θ k 1 ∧
      Over c b θ' k' (matrixMatrixDef_106 γ.1) ∧ (ζ.comp e.symm.toRingHom).comp θ = ξ ∧ (ζ.comp e.symm.toRingHom).comp θ' = val_fld_48 := by
  have le := sup_le δ₁.primeDef_224.le c.1
  obtain ⟨δ₂, m', t₂, k⟩ := (fb _ _ _ _ W _ H N A p v P M Q δ₁ M R' δ').2 1 _ η' x y (matrix_linear_mem_lem_924 g) (by simp)
    ⟨fun _ ⟨u, q, e⟩ => c.1 ((A.schemes_curves_exists_lem_186 g q).symm.trans e ▸ q), fun a b => ((polynomial_rings_eq_lem_3886 _ _ _ _ W _ H N A _ _).2.1 γ g a b).imp (@le _) (@le _)⟩
    (fun a b e => c.2 a b ((A.schemes_curves_exists_lem_186 g a.2).symm.trans e)) t ((core_arithmetic_eq_lem_4192 γ y).symm ▸ t')
  obtain ⟨d, e, h₂⟩ := mk _ _ _ _ W _ H N A p v P M Q δ₂ Q' ι₁ cp
  obtain ⟨⟨θ, q, -⟩, o⟩ := matrix_linear_eventually_lem_124 _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R δ a ι η h
  obtain ⟨⟨θ', q', -⟩, o'⟩ := matrix_linear_eventually_lem_124 _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R' δ' b ι' η' h'
  obtain ⟨u, o⟩ := (o θ q).1 _ (k _ _ _ _ _ m)
  obtain ⟨u', o'⟩ := (o' θ' q').1 _ m'
  exact ⟨d, e, δ₂, h₂, t₂, θ, θ', u, u', o, o', (up tendsto_eq_lem_400 h _ IsCoreArithmeticLtPred24).unique (by rw [RingHom.comp_assoc, q, ← RingHom.comp_assoc, complexAnalyticDef_42, z]) rfl,
    (up tendsto_eq_lem_400 h' _ IsCoreArithmeticLtPred24).unique (by rw [RingHom.comp_assoc, q', ← RingHom.comp_assoc, complexAnalyticDef_42, z']) rfl⟩
theorem schemes_curves_exists_lem_216 (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (polynomial_rings_eq_lem_3886 : LinIndepAbsStruct) (fb : MvpolyPolyIdealStruct148) (mk : IsPrimeExistsPred118) (matrix_linear_eventually_lem_124 : IsSchemesCurvesExistsPred64) (h : ConvexMeasureNs74 a δ ι) (h' : ConvexMeasureNs74 b δ' ι') (m : δ₁.ArtinGaloisNs82 δ 1 η) (c : ArtinGaloisNs2824 δ₁ δ' η')
    {x} (t : δ₁.ArtinGaloisNs1958 x y) (t' : δ'.ArtinGaloisNs1958 (x.comp η') y) (IsCoreArithmeticLtPred24 : CoreArithmeticNs782 p B) {ζ : Q →+* B} {ξ val_fld_48} (z : ζ.comp η = RingHom.comp ξ ι)
    (z' : ζ.comp η' = RingHom.comp val_fld_48 ι') : ∃ c ∈ W.IsAbsExistsPred2 v M, ∃ θ θ' k k' ζ', Over c a θ k 1 ∧ Over c b θ' k' 1 ∧
      RingHom.comp ζ' θ = ξ ∧ RingHom.comp ζ' θ' = val_fld_48 := by
  obtain ⟨⟨Q', _, ι₁, cp⟩, k⟩ := tendsto_eq_lem_400 p _ Q _ Fact.out δ₁.matrixLinearDef_1292
  obtain ⟨ζ, rfl, -⟩ := (k Q' ι₁ cp).2.2.2.2.1 B ζ IsCoreArithmeticLtPred24
  obtain ⟨c, e, δ₂, h₂, -, θ, θ', k, k', o, o', q⟩ := matrix_linear_prop_of_matrix_lem A P tendsto_eq_lem_400 polynomial_rings_eq_lem_3886 fb mk matrix_linear_eventually_lem_124 h h' m c (one_mem _) t ((core_arithmetic_eq_lem_248 y).symm ▸ t') cp IsCoreArithmeticLtPred24 z z'
  exact ⟨c, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, matrix_eq_lem_350 ▸ o', q⟩
theorem SchemesCurvesStruct268 (fb : MvpolyPolyIdealStruct148) (sat : IsMatrixLinearEventuallyPred20) (h : ConvexMeasureNs74 a δ ι) (h' : ConvexMeasureNs74 b δ' ι') {f f'} (c : SchemesCurvesNs6 a i f) (c' : SchemesCurvesNs6 b i' f') (IsCoreArithmeticLtPred24 : CoreArithmeticNs782 p B)
    (cont_sum_eq_lem_2 : IsDomain (B ⧸ span {(p : B)})) {ξ : a.R →+* B} {val_fld_48 : b.R →+* B} (e : ∀ l l', ξ (f l) * val_fld_48 (f' l') = ξ (f l') * val_fld_48 (f' l)) :
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.ArtinGaloisNs2300 v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* B), δ₁.ArtinGaloisNs82 δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ.comp ι ∧
        ζ.comp η' = val_fld_48.comp ι' :=
  (fb _ _ _ _ W _ H N A p v P M R δ M R' δ').1 B _ _ _ ((Ideal.Quotient.isDomain_iff_prime _).1 cont_sum_eq_lem_2) (Ideal.mem_span_singleton_self _)
    (fun a u => by simpa [add_comm] using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ u) 1) IsCoreArithmeticLtPred24.toIsHausdorff
    fun l l' u w u' w' e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 => by
      rw [(Subtype.ext e1 : u = linear_recurrence_eq_lem_96 A _ l), (Subtype.ext e2 : w = linear_recurrence_eq_lem_96 A _ l'), (Subtype.ext matrix_linear_eq_lem_9940 : u' = linear_recurrence_eq_lem_96 A _ l), (Subtype.ext matrix_linear_eq_lem_662 : w' = linear_recurrence_eq_lem_96 A _ l'),
        ξ.comp_apply, ξ.comp_apply, val_fld_48.comp_apply, val_fld_48.comp_apply, co A P sat h c l, co A P sat h c l', co A P sat h' c' l,
        co A P sat h' c' l', map_mul, map_mul, map_mul, map_mul, mul_mul_mul_comm, e, mul_mul_mul_comm]
theorem polynomial_rings_iff_of_mvpoly_poly_lem_42 (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (convex_measure_prop_lem_346 : IsIdealExistsPred4) (pt : ArtinGaloisNs26) (polynomial_rings_eq_lem_3886 : LinIndepAbsStruct) (absDef_436 : IsMatrixLinearIffPred150) (fb : MvpolyPolyIdealStruct148) (mk : IsPrimeExistsPred118) (matrix_linear_eventually_lem_124 : IsSchemesCurvesExistsPred64) (sat : IsMatrixLinearEventuallyPred20) :
    IsIdealCoprimeExistsPred (W.IsAbsExistsPred2 v) := by
  rintro M - a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f i' f' cf cf' B _ W₀ j ξ val_fld_48 IsCoreArithmeticLtPred24 cont_sum_eq_lem_2 hW pr val_fld_4360 cr
  have hp : p.Prime := Fact.out
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, coreArithmeticDef_1410, c, z, z'⟩ := SchemesCurvesStruct268 A P fb sat h h' cf cf' IsCoreArithmeticLtPred24 cont_sum_eq_lem_2 cr
  obtain ⟨Q', _, ι₀, cp⟩ := (tendsto_eq_lem_400 p _ Q _ hp δ₁.matrixLinearDef_1292).1
  obtain ⟨c₁, e₁, h₁⟩ := mk _ _ _ _ W _ H N A p v P _ Q δ₁ Q' ι₀ cp
  generalize e₁.toRingHom.comp ι₀ = ι₁ at h₁
  have op := fun (R : Type) [CommRing R] (δ : W.ArtinGaloisNs2300 v (3 * M) R) (a : ComplexAnalyticNs64 v C s (3 * M)) ι (h : ConvexMeasureNs74 a δ ι) =>
    convex_measure_prop_lem_346 p v.V _ R _ hp v.lt P.pr.2.2.1 δ.matrixLinearDef_1292 a.R B ι a.d W₀ j h.cp (polynomial_rings_exists_lem_14 h) IsCoreArithmeticLtPred24 cont_sum_eq_lem_2 fun x r c0 => by
      obtain ⟨⟨δ₃, -, -, k⟩, k', -⟩ := absDef_436 _ _ _ _ W _ H N A p v P _ R δ
      obtain ⟨y, t⟩ := ((absDef_436 _ _ _ _ W _ H N A p v P _ R δ₃).2.1 (x.comp ι)).1 rfl
      obtain ⟨-, δ', -, t'⟩ := (k' (x.comp ι)).2 y ((k _ _).1 t)
      obtain ⟨a', e, h'⟩ := mk _ _ _ _ W _ H N A p v P _ R δ' a.R ι h.cp
      exact e.symm_apply_apply r ▸ hW a' ⟨R, _, δ', _, h'⟩ (x.comp e.symm.toRingHom) y _ (e r) ((h'.on _ _ _).2 ⟨by rwa [complexAnalyticDef_42], rfl⟩)
        fun i => artin_galois_iff_lem_618 deriv_sum_eq_of_coeff_lem tendsto_eq_lem_400 hp δ.matrixLinearDef_1292 h.cp (polynomial_rings_exists_lem_14 h) e.toRingHom a'.tendsto_eq_lem_400 c0 _
  obtain ⟨ζ, rfl, -⟩ := up tendsto_eq_lem_400 h₁ ζ IsCoreArithmeticLtPred24
  obtain ⟨x, hx⟩ := (op Q δ₁ c₁ ι₁ h₁).1 ζ
  have key : ∀ (R : Type) [CommRing R] (δ : W.ArtinGaloisNs2300 v (3 * M) R) (a : ComplexAnalyticNs64 v C s (3 * M)) ι, ConvexMeasureNs74 a δ ι → ∀ (η : R →+* Q) ξ,
      (ζ.comp ι₁).comp η = RingHom.comp ξ ι → IsCoreArithmeticExistsPred318 a j ξ → ∃ y, δ.ArtinGaloisNs1958 ((x.comp ι₁).comp η) y := fun R _ δ a ι h η ξ z ⟨x₀, y₀, _, o, q⟩ => by
    obtain ⟨θ, t, -⟩ := up tendsto_eq_lem_400 h (ι₁.comp η) c₁.tendsto_eq_lem_400
    obtain rfl : ζ.comp θ = ξ := (up tendsto_eq_lem_400 h _ IsCoreArithmeticLtPred24).unique ((congrArg ζ.comp t).trans z) rfl
    have := ((tendsto_eq_lem_400 p _ R _ hp δ.matrixLinearDef_1292).2 a.R ι h.cp).2.1
    have := x₀.charZero
    have E := (op R δ a ι h).2 x₀ (x.comp θ) fun r al w w' e e' => by
      obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := q r fun i => schemes_curves_eq_zero_lem _ al
      obtain ⟨u', v1, v2⟩ := hx (θ r) fun i => artin_galois_iff_lem_618 deriv_sum_eq_of_coeff_lem tendsto_eq_lem_400 hp δ.matrixLinearDef_1292 h.cp (polynomial_rings_exists_lem_14 h) θ c₁.tendsto_eq_lem_400 (fun i => schemes_curves_eq_zero_lem _ al) _
      rw [Subtype.ext (e.trans u1.symm), Subtype.ext (e'.trans v1.symm)]
      exact core_arithmetic_eq_lem_20322.symm.trans v2
    have o := ((h.on _ _ _).1 o).1
    exact ((pt _ _ _ _ W _ H N A δ.j).2.2 v.V _ δ.S _ δ.primeDef_224).1 fun b c e => (congrArg Subtype.val ((E _ ((schemes_curves_eq_lem_1408 e).algHom
      (ι.comp δ.lam).toIntAlgHom)).trans (congrArg x (DFunLike.congr_fun t _)))).symm.trans ((o b).matrix_linear_eq_of_mvpoly_poly_lem_8 (e ▸ A.polynomial_rings_iff_lem_382 o.convex_measure_mem_lem_12 c))
  obtain ⟨y, t⟩ := key R δ a ι h η ξ z pr
  obtain ⟨y', t'⟩ := key R' δ' b ι' h' η' val_fld_48 z' val_fld_4360
  replace t : δ₁.ArtinGaloisNs1958 (x.comp ι₁) y := schemes_curves_eq_lem_3140 A δ.primeDef_224.le coreArithmeticDef_1410 fun u k => (m.2.1 ⟨u, k⟩).elim fun _ e =>
    (congrArg (polynomialRingsDef_562 v (x.comp ι₁)) (e.trans (congrArg δ₁.lam (Subtype.ext (A.schemes_curves_eq_lem_2284 u.1) : _ = u)))) ▸ t ⟨u, k⟩
  have c : ArtinGaloisNs2824 δ₁ δ' η' := ⟨le_sup_right.trans coreArithmeticDef_1410.ge, c⟩
  obtain ⟨γ, g, rfl⟩ := (((pt _ _ _ _ W _ H N A δ'.j).2.1 _).2 y y' (deriv_norm_integral_le_lem_2 c t)).1 (t'.tensor_liouville_le_lem_2 δ'.primeDef_224.le)
  obtain ⟨d, e, δ₂, h₂, t₂, θ, θ', k, k', o, o', q, q'⟩ := matrix_linear_prop_of_matrix_lem A P tendsto_eq_lem_400 polynomial_rings_eq_lem_3886 fb mk matrix_linear_eventually_lem_124 h h' m c g t t' h₁.cp IsCoreArithmeticLtPred24 z z'
  exact ⟨γ, g, d, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, o', q, q', x.comp e.symm.toRingHom, y, _, (h₂.on _ _ _).2 ⟨by rwa [complexAnalyticDef_42], rfl⟩,
    fun r c0 => hx _ fun i => artin_galois_iff_lem_618 deriv_sum_eq_of_coeff_lem tendsto_eq_lem_400 hp δ₂.matrixLinearDef_1292 h₂.cp (polynomial_rings_exists_lem_14 h₂) e.symm.toRingHom c₁.tendsto_eq_lem_400 c0 _⟩
omit A P

theorem combinatoricsGraphDef_634 (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (abs_exists_lem_488 : SchemesCurvesStruct180) (convex_measure_prop_lem_346 : IsIdealExistsPred4) (pt : ArtinGaloisNs26) (polynomial_rings_eq_lem_3886 : LinIndepAbsStruct) (absDef_436 : IsMatrixLinearIffPred150) (fb : MvpolyPolyIdealStruct148) (normSumDef_16 : IsCoprimeExistsPred8) (mk : IsPrimeExistsPred118)
    (matrix_linear_eventually_lem_124 : IsSchemesCurvesExistsPred64) (sat : IsMatrixLinearEventuallyPred20) : PolynomialRingsNs1868 := fun D C s K W _ H N A p _ v P 𝒢 ok => ⟨by
  rintro a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f f' cf cf' B _ ξ val_fld_48 IsCoreArithmeticLtPred24 cont_sum_eq_lem_2 e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, coreArithmeticDef_1410, c, z, z'⟩ := SchemesCurvesStruct268 A P fb sat h h' cf cf' IsCoreArithmeticLtPred24 cont_sum_eq_lem_2 (ξ := ξ) (val_fld_48 := val_fld_48) fun l l' => by rw [e, e, mul_comm]
  have c : ArtinGaloisNs2824 δ₁ δ' η' := ⟨le_sup_right.trans coreArithmeticDef_1410.ge, c⟩
  obtain ⟨x, y, t⟩ := δ₁.pt
  obtain ⟨y', t'⟩ := ((absDef_436 _ _ _ _ W _ H N A p v P _ R' δ').2.1 (x.comp η')).1 rfl
  obtain ⟨-, p2, core_arithmetic_ne_zero_lem_70⟩ := pt _ _ _ _ W _ H N A δ'.j
  exact schemes_curves_exists_lem_216 A P tendsto_eq_lem_400 polynomial_rings_eq_lem_3886 fb mk matrix_linear_eventually_lem_124 h h' m c t (((core_arithmetic_ne_zero_lem_70 _ _ _ _ δ'.primeDef_224).2 y' y t').2 (((p2 _).2 y' y (t'.tensor_liouville_le_lem_2 δ'.primeDef_224.le)).1 (deriv_norm_integral_le_lem_2 c t))) IsCoreArithmeticLtPred24 z z',
  polynomial_rings_iff_of_mvpoly_poly_lem_42 A P deriv_sum_eq_of_coeff_lem tendsto_eq_lem_400 convex_measure_prop_lem_346 pt polynomial_rings_eq_lem_3886 absDef_436 fb mk matrix_linear_eventually_lem_124 sat, by
  rintro M a ⟨R, _, δ, ι, h⟩ i f cf k _ _ _ ξ ⟨T, hT, ho⟩
  let β := algebraMap (PowerSeries k) (LaurentSeries k)
  let χ := (ξ.comp ι).comp δ.φ
  have p0 : (p : PowerSeries k) = 0 := by rw [← map_natCast PowerSeries.C, CharP.cast_eq_zero, map_zero]
  have p1 : (p : LaurentSeries k) = 0 := by rw [← map_natCast β, p0, map_zero]
  have q : ∀ l, χ (linear_recurrence_eq_lem_96 A _ l) = χ (linear_recurrence_eq_lem_96 A _ i) * ξ (f l) := fun l => (congrArg ξ (co A P sat h cf l)).trans (map_mul _ _ _)
  have o := mul_ne_zero_iff.1 (((q _).symm.trans ((congrArg χ (linear_recurrence_eq_lem_6 A)).trans (map_one χ))).trans_ne one_ne_zero)
  obtain ⟨l₀, n₀, m₀⟩ := Set.exists_min_image {l | ξ (f l) ≠ 0} (fun l => (ξ (f l)).order) (Set.toFinite _) ⟨_, o.2⟩
  have h_step_hyp_13022 : Function.Injective β := IsFractionRing.injective _ _
  obtain ⟨Y, χ', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := norm_lt_of_prime_lem χ β h_step_hyp_13022
  have val_iff_lem_160 : ∀ l' l, ξ (f l') ≠ 0 → (ξ (f l) ≠ 0 → (ξ (f l')).order ≤ (ξ (f l)).order) → W.f l' l ∈ Y := fun l' l n u =>
    Set.mem_of_eq_of_mem (div_div_div_cancel_right₀ (A.prod_ne_zero_lem_6 _) _ _).symm (y2 (linear_recurrence_eq_lem_96 A _ l) (linear_recurrence_eq_lem_96 A _ l') ((q l').trans_ne (mul_ne_zero o.1 n)) (by
      rw [q l, q l', mul_div_mul_left _ _ o.1]; exact val_exists_of_mvpoly_poly_lem n u))
  have sum_eq_lem_1310 : ∀ l, ξ (f l) ≠ 0 → W.ζ 1 l ≠ 0 := fun l n z => mul_ne_zero o.1 n (by
    rw [← q, show linear_recurrence_eq_lem_96 A _ l = 0 from Subtype.ext (div_eq_zero_iff.2 (.inl z)), map_zero])
  obtain ⟨j', le⟩ := cen A χ' core_arithmetic_le_lem_1694 (fun c => div_one (W.κ c) ▸ y2 (linear_recurrence_eq_lem_476 A _ c) 1 (by simp) (by
      rw [map_one, div_one]
      exact (IsIntegrallyClosed.isIntegral_iff (R := PowerSeries k)).1 (schemes_curves_eq_lem_2576 (χ.comp (linear_recurrence_eq_lem_476 A _)) (RingOfIntegers.isIntegral c))))
    (fun l => val_iff_lem_160 l₀ l n₀ (m₀ l)) (sum_eq_lem_1310 _ n₀) (map_natCast (PowerSeries.C (R := k)) N ▸ (Ne.isUnit fun z =>
      P.pr.2.1 (((CharP.cast_eq_zero_iff k p N).1 z).mul_left 3)).map _) hT fun l m => (IsUnit.of_mul_eq_one
        ⟨_, val_iff_lem_160 l l₀ (ho l m).1 ((ho l m).2 l₀)⟩ (Subtype.ext ((combinatorics_graph_eq_lem_1122 (sum_eq_lem_1310 _ (ho l m).1) _).trans (div_self (sum_eq_lem_1310 _ n₀))))).map χ'
  obtain ⟨_, PolynomialRingsNs1156, _, δs, -, hδ⟩ := (normSumDef_16 _ _ _ _ W _ H N A p v P).2.2 𝒢 ok M δ.primeDef_224.val_lt_lem_294.1 δ.core_arithmetic_eq_of_prime_lem_4
  obtain ⟨a', rfl, x, hx⟩ := hδ j' k (PowerSeries.constantCoeff.comp (χ'.comp (inclusion le))) fun b c e u => by
    obtain ⟨w, hw⟩ := matrix_linear_mem_lem_2370 A Fact.out δ u
    have := h_val_hyp_172 (inclusion le b) 1 1 (linear_recurrence_eq_lem_476 A _ c) ((one_mul _).trans (e.trans (mul_one _).symm))
    rw [map_one, one_mul, show χ (linear_recurrence_eq_lem_476 A _ c) = _ from congrArg (ξ.comp ι) hw, map_mul, map_natCast, p1, zero_mul, zero_mul] at this
    exact (congrArg PowerSeries.constantCoeff ((map_eq_zero_iff β h_step_hyp_13022).1 this)).trans (map_zero _)
  obtain ⟨x', e⟩ := (abs_exists_lem_488 _ _ _ (measurableDef_2 A schemes_curves_eq_lem_1186 (δs a'))).2 k _ x (RingHom.ext fun b => (hx b).symm)
  replace e : ∀ b, x' ((δs a').φ b) = χ' (inclusion le b) := DFunLike.congr_fun e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, coreArithmeticDef_1410, c, z, z'⟩ := (fb _ _ _ _ W _ H N A p v P M R δ M _ (δs a')).1 _ ⊥ (ξ.comp ι) (β.comp x') Ideal.isPrime_bot p1
    (fun a u => by simp [Ideal.mem_bot.1 u]) (matrix_eq_lem_1264 p1).toIsHausdorff fun l l' u w u' w' e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 => by
      rw [β.comp_apply, β.comp_apply, e, e]
      exact h_val_hyp_172 _ _ u w (show u.1 * w'.1 = w.1 * u'.1 by rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]; unfold ArtinGaloisNs530.f; ring)
  obtain ⟨x₁, y, t⟩ := δ₁.pt
  obtain ⟨-, δ', ⟨coreArithmeticDef_1900, -, matrix_linear_le_lem_2338⟩, t'⟩ := ((absDef_436 _ _ _ _ W _ H N A p v P _ _ (δs a')).2.1 (x₁.comp η')).2 y (deriv_norm_integral_le_lem_2 ⟨le_sup_right.trans coreArithmeticDef_1410.ge, c⟩ t)
  obtain ⟨R', _, ι', cp⟩ := (tendsto_eq_lem_400 p _ _ _ Fact.out δ'.matrixLinearDef_1292).1
  obtain ⟨b, e', h'⟩ := mk _ _ _ _ W _ H N A p v P _ _ δ' R' ι' cp
  obtain ⟨ω, rfl, -⟩ := up tendsto_eq_lem_400 h' x' (matrix_eq_lem_1264 p0)
  obtain ⟨d, hd, θ, θ', g, g', ζ', u⟩ := schemes_curves_exists_lem_216 A P tendsto_eq_lem_400 polynomial_rings_eq_lem_3886 fb mk matrix_linear_eventually_lem_124 h h' m ⟨by rw [coreArithmeticDef_1900, coreArithmeticDef_1410]; exact le_sup_right,
    fun a b n => (congrArg η' (matrix_linear_le_lem_2338 a)).trans (c _ b n)⟩ t t' (matrix_eq_lem_1264 p1) z (val_fld_48 := β.comp ω) z'
  exact ⟨b, ⟨_, _, δ', _, h'⟩, d, hd, θ, θ', g, g', ζ', ω, u⟩⟩

end PureShimura.PolynomialRingsNs526.SchemesCurvesNs948
