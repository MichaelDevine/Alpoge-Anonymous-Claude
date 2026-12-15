import Proofs.PolynomialRings.CoreArithmeticNs3748PolynomialRings1050
import Proofs.ArtinGalois.TMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs3748
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 Subring ArtinGaloisNs530 PolynomialRingsNs2190
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {p : ℕ} [hp : Fact p.Prime] {v : CoreArithmeticNs226 p} {𝓗 : Set (CoreArithmeticNs1920 D.n ℚ)}
  {l N e M M' : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {R R' U B Z : Type} [CommRing R] [CommRing R'] [CommRing U] [CommRing B] [CommRing Z]
  {δ : W.ArtinGaloisNs2300 v M R} {a : ComplexAnalyticNs64 v C s M} {ι₀ : R →+* a.R} {δ' : W.ArtinGaloisNs2300 v M' R'} {x : a.R →+* v.V} {y : IsPolynomialRingsEqPred490 D.n ℝ}
  {E : Matrix (Fin s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R}

theorem matrix_det_eq_lem {k : Type} [Field k] [CharZero k] : IsUnit (p : k) := (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit
theorem computable_dvd_lem_2 (h : ∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.ArtinGaloisNs2186 x y E ∧ IsUnit (x r)) (k : ℕ) (r)
    (u : ∀ x y E, a.ArtinGaloisNs2186 x y E → (x r : ℂ) / p ^ k ∈ v.V) : (p : a.R) ^ k ∣ r := by
  have p0 : (p : ℂ) ≠ 0 := matrix_det_eq_lem.ne_zero
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ : (p : a.R) ∣ r := by_contra fun n => by
      obtain ⟨x, y, E, o, i⟩ := h r n
      rw [show x r = p * (p ^ k * ⟨_, u x y E o⟩) from Subtype.ext (by simp; field_simp; ring)] at i
      exact v.lt.ne ((v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left i))
    exact pow_succ' (p : a.R) k ▸ mul_dvd_mul_left _ (ih r fun x y E o => by convert u x y E o using 1; simp; field_simp; ring)
omit hp in
theorem polynomial_rings_mem_lem_496 (b : 𝓞 K) : ((b : K) : ℂ) ∈ v.V :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((b.isIntegral_coe.map K.val.toRingHom.toIntAlgHom).tower_top (A := v.V))
  (show w.1 = (b : K) from e) ▸ w.2
theorem polynomial_rings_eq_lem_6012 (hs : ConvexMeasureNs74 a δ ι₀) (o : a.ArtinGaloisNs2186 x y E) : W.ArtinGaloisNs1088 y ((polynomialRingsDef_562 v (x.comp ι₀)).comp δ.φ) := ((hs.on x y E).1 o).1.tensor_liouville_le_lem_2 δ.primeDef_224.le
variable (A : W.SchemesCurvesNs726 H N)
theorem polynomial_rings_eq_lem_1184 (hs : ConvexMeasureNs74 a δ ι₀) (o : a.ArtinGaloisNs2186 x y E) (b : 𝓞 K) : (x (ι₀ (δ.φ (polynomialRingsDef_1050 A _ b))) : ℂ) = (b : K) :=
  (polynomial_rings_eq_lem_6012 hs o _).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.convex_measure_eventually_lem_58 (polynomial_rings_eq_lem_6012 hs o).convex_measure_mem_lem_12 b)
theorem combinatorics_graph_eq_lem_3320 (hf : ∀ l, f l * ι₀ (δ.φ (IsCoreArithmeticEqPred1338 A _ i)) = ι₀ (δ.φ (IsCoreArithmeticEqPred1338 A _ l))) : f (W.i δ.j) * ι₀ (δ.φ (IsCoreArithmeticEqPred1338 A _ i)) = 1 := by
  rw [hf, polynomial_rings_exists_lem_708, map_one, map_one]
theorem polynomial_rings_prop_lem_966 {b : ComplexAnalyticNs64 v C s 3} {ι : R →+* b.R} {f : Fin (C.r 3) → b.R} (hf : ∀ l, f l * ι (δ.φ (IsCoreArithmeticEqPred1338 A _ i)) = ι (δ.φ (IsCoreArithmeticEqPred1338 A _ l))) (r : R) :
    AbsStruct20 b f (ι r) := fun F _ _ z => by
  set L := Subring.closure (z '' (Set.range f ∪ {c | ∀ i, b.d i c = 0}))
  let k : Subfield F := { (Subalgebra.algebraicClosure L F).toSubring with inv_mem' := fun _ h => IsAlgebraic.inv h }
  have core_arithmetic_iff_lem_206 : ∀ a c, a * c = 1 → z c ∈ k → z a ∈ k := fun a c u w =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, u, map_one] : z a * z c = 1) ▸ inv_mem w
  have matrix_linear_le_lem_842 : ∀ l, z (f l) ∈ k := fun l => isAlgebraic_algebraMap (⟨_, subset_closure ⟨_, .inl ⟨l, rfl⟩, rfl⟩⟩ : L)
  have m := polynomial_rings_mem_lem_396 A (T := k.toSubring.comap ((z.comp ι).comp δ.φ)) (fun a c u => core_arithmetic_iff_lem_206 _ _ (by rw [← map_mul, ← map_mul, u, map_one, map_one]))
    (fun a => (a.isIntegral.map_of_comp_eq (Int.castRingHom L) (((z.comp ι).comp δ.φ).comp (polynomialRingsDef_1050 A _)) (RingHom.ext_int _ _)).isAlgebraic)
    fun l => show z _ ∈ k from hf l ▸ map_mul z _ _ ▸ mul_mem (matrix_linear_le_lem_842 l) (core_arithmetic_iff_lem_206 _ _ (by rw [mul_comm, hf, polynomial_rings_exists_lem_708, map_one, map_one]) (matrix_linear_le_lem_842 _))
  have : Algebra.IsAlgebraic L (Subalgebra.algebraicClosure L F) := ⟨fun x => (isAlgebraic_algHom_iff (Subalgebra.val _) Subtype.val_injective).1 x.2⟩
  exact IsIntegral.trans_isAlgebraic L (S := Subalgebra.algebraicClosure L F) (artin_galois_eq_lem_4128 δ.matrixLinearDef_1292.1 (z.comp ι) k
    (fun _ => eval₂_mem (s := k.toSubring.comap (z.comp ι)) (fun _ _ => intCast_mem _ _) fun _ => m _) r)
variable (V : W.PolynomialRingsNs172 N v) (sat : IsMatrixLinearEventuallyPred20) (hs : ConvexMeasureNs74 a δ ι₀)
include V sat hs
theorem polynomial_rings_eq_of_val_lem {b : 𝓞 K} (h : v.V.valuation (b : K) = 1) : IsUnit (ι₀ (δ.φ (polynomialRingsDef_1050 A _ b))) := by
  have := a.tendsto_eq_lem_400
  have n : ((b : K) : ℂ) ≠ 0 := fun e => by simp [e] at h
  obtain ⟨z, u⟩ := V.pr.2.2.2 _ (inv_mem (b : K).2) ((v.V.valuation_le_one_iff _).1 (by simp [h]))
  refine isUnit_of_mul_isUnit_left (y := z) (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot
    (Ideal.span {(p : a.R)}) (Ideal.mem_span_singleton.2 (pow_one (p : a.R) ▸ computable_dvd_lem_2 (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 1 _
      fun x y E o => ?_))))
  convert neg_mem (mul_mem (polynomial_rings_mem_lem_496 b) u) using 1
  simp [-RingHom.coe_comp, polynomial_rings_eq_lem_1184 A hs o]; field_simp; ring
theorem polynomial_rings_dvd_lem_28 {b : 𝓞 K} {z : ℤ} {k : ℕ} (u : (((b : K) : ℂ) - z) / p ^ k ∈ v.V) (ξ : a.R →+* Z) :
    (p : Z) ^ k ∣ ξ (ι₀ (δ.φ (polynomialRingsDef_1050 A _ b))) - z := by
  simpa using map_dvd ξ (computable_dvd_lem_2 (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 k (ι₀ (δ.φ (polynomialRingsDef_1050 A _ b)) - z) fun x y E o => by
    simpa [-RingHom.coe_comp, polynomial_rings_eq_lem_1184 A hs o] using u)
omit V sat hs

variable [Algebra B U] [IsLocalization.Away (p : B) U] {Q : Subring (𝓗 → W.F)} {μ : ↥(W.S δ.j ⊔ IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v)) →+* Q} {G : Fin (C.r 3) → Q}
  {ι : a.R →+* B} {η : Q →+* U} {g : Fin (C.r 3) → B} {w : U}
omit hp in
variable (U) in
theorem mvpoly_poly_le_of_submodule_lem (x : B →+* Z) (u : IsUnit (p : Z)) : ∃ z : U →+* Z, ∀ b, z (algebraMap B U b) = x b :=
  ⟨_, IsLocalization.Away.lift_eq (p : B) (map_natCast x p ▸ u)⟩
variable (ι η) in
def ArtinGaloisNs2186 (x : B →+* v.V) (y : IsPolynomialRingsEqPred490 D.n ℝ) (β : CoreArithmeticNs1920 D.n ℚ) : Prop := (∃ E, a.ArtinGaloisNs2186 (x.comp ι) y E) ∧ ∃ (h : β ∈ 𝓗) (z : U →+* ℂ),
  (∀ b, z (algebraMap B U b) = x b) ∧ ∀ q : Q, W.PolynomialRingsNs1928 y (q.1 ⟨β, h⟩) (z (η q))
variable (T : IdealIdealStruct Q μ G) (sq : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))))
  (hg : ∀ l, algebraMap B U (g l) = w * η (G l))
include T sq hg
theorem polynomial_rings_prop_lem_1154 {Y o m e₀} (abs_exists_lem_148 : W.PolynomialRingsNs1332 (T := Y) o m e₀) (hf : ∀ l, f l * ι₀ (δ.φ (IsCoreArithmeticEqPred1338 A _ i)) = ι₀ (δ.φ (IsCoreArithmeticEqPred1338 A _ l))) :
    IsArtinGaloisEqPred730 a ι (ArtinGaloisNs2186 ι η) g o m e₀ f := by
  rintro x y β I τ ϑ ⟨-, b, z, hz, ev⟩ matrix_linear_le_lem_368 cc h j l
  obtain ⟨τ', t1, t2⟩ := abs_exists_lem_148 y τ matrix_linear_le_lem_368.2.2.1
  have := NoZeroDivisors.to_isDomain (SchemesCurvesNs.PolynomialRingsNs8 Y ℂ)
  obtain ⟨z0, matrix_linear_le_lem_2088⟩ := t2 _ (A.complex_analytic_ne_zero_lem_72 (j := δ.j) (ev 1).1 fun r u => (T.mu (inclusion le_sup_left ⟨r, u⟩) _ ▸ ev _ :).convex_measure_mem_lem_12)
  obtain ⟨θ, k⟩ := mvpoly_poly_le_of_submodule_lem U ϑ (map_natCast (algebraMap ℂ (SchemesCurvesNs.PolynomialRingsNs8 Y ℂ)) p ▸ matrix_det_eq_lem.map _)
  let χ : Q →+* W.L (o.pr y) := ((Pi.evalRingHom _ (⟨_, b⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (ev q).convex_measure_mem_lem_12
  have c : ∀ q, MvPowerSeries.constantCoeff (θ.comp η q) = MvPowerSeries.constantCoeff (τ'.comp χ q) := fun q =>
    (RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : B)) (j := MvPowerSeries.constantCoeff.comp θ) (k := z)
      (RingHom.ext fun r => ((congrArg _ (k r)).trans (cc r)).trans (hz r).symm)) _).trans ((t1 _).trans (ev q).2.2).symm
  have al : ∀ r O, r.1 ∈ IsAbelianHeightsLePred24 W.F O → (θ.comp η).comp μ r = (τ'.comp χ).comp μ r := fun r O u => artin_galois_eq_lem_5530 (ε := MvPowerSeries.constantCoeff)
    (fun _ => rfl) (polynomial_rings_eq_lem_4648 u) (c _)
  have key := RingHom.congr_fun (TensorLiouvilleNs16.T.artin_galois_eq_of_ideal_lem_34 T.measurableDef_2.1 _ (RingHom.ker_ne_top MvPowerSeries.constantCoeff) (θ.comp η) (τ'.comp χ)
    (convex_measure_eq_lem_4948 (polynomial_rings_eq_lem_6628 A (fun r => al _ _ (A.schemes_curves_mem_lem_334 ⊤ r)) fun l => mul_right_cancel₀ (b := τ (m.z (e₀ (W.i δ.j))))
      (fun e => z0 ((matrix_linear_le_lem_368.2.2.1 _).symm.trans (e ▸ map_zero _))) ?_) (RingHom.ext fun r => al _ _ r.2))
    fun q => (RingHom.sub_mem_ker_iff _).2 (c q))
  · rw [← k, ← k, hg, hg, map_mul, map_mul, ← matrix_linear_le_lem_2088 β l (χ (G l)) (T.g l _), ← matrix_linear_le_lem_2088 β j (χ (G j)) (T.g j _), show θ (η (G j)) = τ' _ from key _,
      show θ (η (G l)) = τ' _ from key _]
    ring
  refine Eq.trans ?_ (matrix_linear_le_lem_2088 1 l _ ((T.mu _ _).trans (by rw [map_one]; rfl))).symm
  rw [show ((θ.comp η).comp μ).comp _ _ = _ from (congrArg θ (sq _)).trans (k _), ← hf, map_mul, map_mul, mul_right_comm, h, mul_right_comm,
    ← map_mul, ← map_mul, combinatorics_graph_eq_lem_3320 A hf]
  simp
variable (t : Stab v C e 𝓗) (abs_lt_lem_228 : IsUnit w)
include V sat hs t abs_lt_lem_228
include A in
theorem polynomial_rings_exists_lem_674 (matrix_linear_le_lem_1346 : IsValExistsPred40) (k : Type) [Field k] [CharZero k] (O : ValuationSubring k) (x : B →+* O) :
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x (g l) ≠ 0 ∧ ∀ l', x (g l) ∣ x (g l') := by
  obtain ⟨z, hz⟩ := mvpoly_poly_le_of_submodule_lem (p := p) U (O.subtype.comp x) matrix_det_eq_lem
  obtain ⟨β, b⟩ := T.pr _ (RingHom.ker_isPrime (z.comp η))
  let pr := ((Pi.evalRingHom _ β).comp Q.subtype).rangeRestrict
  obtain ⟨ζ, k⟩ : ∃ ζ : _ →+* k, ∀ q, ζ (pr q) = z (η q) := ⟨pr.liftOfSurjective (RingHom.rangeRestrict_surjective _)
    ⟨z.comp η, fun q u => b q (congrArg Subtype.val u)⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have r : ∀ c (r : W.S δ.j), c.1 = r.1 → ζ c = x (ι (ι₀ (δ.φ r))) := fun c r u => (congrArg ζ (show c = pr (μ (inclusion le_sup_left r)) from
    Subtype.ext (u.trans (T.mu (inclusion le_sup_left r) β).symm))).trans ((k _).trans ((congrArg z (sq r)).trans (hz _)))
  obtain ⟨S, m, h⟩ := matrix_linear_le_lem_1346 _ _ _ _ W _ H N A p v V δ.j _ β _ (pr ∘ G) _ (t _ β.2).1 (fun c u => ⟨_, T.mu (inclusion le_sup_left ⟨c, u⟩) β⟩)
    (fun l => (T.g l β).trans (div_eq_inv_mul _ _)) _ O ζ (fun c u => r c ⟨_, u⟩ rfl ▸ Subtype.prop _)
    (fun c b u n => r c (polynomialRingsDef_1050 A _ b) u ▸ (O.valuation_eq_one_iff _).1 (((polynomial_rings_eq_of_val_lem A V sat hs n).map ι).map x)) (by_contra fun n =>
      RingHom.ker_ne_top (ζ.comp pr) (top_le_iff.1 (T.sp.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => by_contra fun u => n ⟨l, u⟩)))))
  have e : ∀ l, (x (g l) : _) = z w * ζ ((pr ∘ G) l) := fun l => (hz _).symm.trans (by rw [hg, map_mul, ← k]; rfl)
  refine ⟨S, m, fun l u => ⟨fun n => mul_ne_zero (abs_lt_lem_228.map z).ne_zero (h l u).1 ((e l).symm.trans (congrArg _ n)),
    fun l' => ⟨⟨_, (h l u).2 l'⟩, Subtype.ext ((e l').trans (Eq.trans ?_ (congrArg (· * _) (e l).symm)))⟩⟩⟩
  rw [mul_assoc, mul_div_cancel₀ _ (h l u).1]
theorem core_arithmetic_prop_lem_270 (schemes_curves_exists_lem_148 : SchemesCurvesStruct94) {δ' : W.ArtinGaloisNs2300 v 3 R'} {b : ComplexAnalyticNs64 v C s 3} {ι₁ : R' →+* b.R} (hb : ConvexMeasureNs74 b δ' ι₁) {f : Fin (C.r 3) → b.R}
    (hf : ∀ l, f l * ι₁ (δ'.φ (IsCoreArithmeticEqPred1338 A _ i)) = ι₁ (δ'.φ (IsCoreArithmeticEqPred1338 A _ l))) : IsIdealSumExistsPred2 a b ι (ArtinGaloisNs2186 ι η) g i f := by
  obtain ⟨Y, _, lam, φ', d, c, h⟩ := coeff_sum_mem_lem_80 (j' := δ'.j) A t T
  obtain ⟨Z, _, i₁, i₂, -, top, -, -, un, -⟩ := schemes_curves_exists_lem_148 ℤ U R' (Int.castRingHom U) (Int.castRingHom R')
  obtain ⟨m, hm⟩ := h.ext Z (i₁.comp η) (i₂.comp δ'.φ)
  obtain ⟨n, u, o, eq⟩ := convexMeasureDef_624 top (δ'.g.map i₂ * m * δ.g⁻¹.map (((i₁.comp (algebraMap B U)).comp ι).comp ι₀))
  obtain ⟨⟨_, k, rfl⟩, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) u
  choose u' hu using hu
  replace hu : ∀ i, algebraMap B U (u' i) = p ^ k * u i := fun i => (hu i).trans (by simp [Algebra.smul_def])
  have core : ∀ (S : Type) [CommRing S] (x : B →+* S) (z : U →+* S) (ψ : R' →+* S), (∀ b, z (algebraMap B U b) = x b) →
      (∀ l, z (η (G l)) = z (η (G (W.i δ'.j))) * ψ (δ'.φ (IsCoreArithmeticEqPred1338 A _ l))) → (∀ c, x (ι (ι₀ (δ.φ (polynomialRingsDef_1050 A _ c)))) = ψ (δ'.φ (polynomialRingsDef_1050 A _ c))) →
      ∃ β : Y →+* S, β.comp lam = z.comp η ∧ β.comp φ' = ψ.comp δ'.φ ∧ ∑ i, x (u' i) • (o i).map ψ =
        (p : S) ^ k • (δ'.g.map ψ * c.map β * (δ.g.map ((x.comp ι).comp ι₀))⁻¹) := fun S _ x z ψ hz h1 h2 => by
    obtain ⟨Λ, rfl, rfl⟩ := un S z ψ (RingHom.ext_int _ _)
    obtain rfl : (Λ.comp i₁).comp (algebraMap B U) = x := RingHom.ext hz
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := hm _ Λ h1 fun c => (congrArg (Λ.comp i₁) (sq _)).trans (h2 c)
    refine ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, ?_⟩
    have := congrArg (·.map Λ) eq
    simp only [Matrix.map_mul] at this
    rw [polynomial_rings_eq_lem_3516, ← sum_iff_lem_76 _ δ.iso.1.1]
    exact Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply, hu, Finset.mul_sum, mul_assoc]) (congrArg _ this.symm)
  refine ⟨k, n, u', fun i => (o i).map ι₁, ⟨fun _ _ _ => polynomial_rings_prop_lem_966 A hf _, fun j => (hb.t j).1 ▸ polynomial_rings_prop_lem_966 A hf _⟩, ?_, ?_⟩
  · rintro x ψ y β E E' ⟨-, hβ, z, hz, ev⟩ on val_fld_6358
    have p1 := polynomial_rings_eq_lem_6012 hs on
    have p2 := polynomial_rings_eq_lem_6012 hb val_fld_6358
    obtain ⟨c₀, c1, c2⟩ := (A.hk _ _ _ _ (t _ hβ).1).2 y p1.convex_measure_mem_lem_12 p1.le p2.le
    obtain ⟨γ, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516⟩ := core ℂ (polynomialRingsDef_562 v x) z (polynomialRingsDef_562 v (ψ.comp ι₁)) hz (fun l => (ev _).matrix_linear_eq_of_mvpoly_poly_lem_8 (polynomial_rings_eq_of_separable_lem_4 (j' := δ'.j) A t T ⟨β, hβ⟩ l ▸
      (ev _).mul ((A.pull _ _ (t _ hβ).1 y p1.convex_measure_mem_lem_12 _ _).2 (p2 _)))) fun c => (polynomial_rings_eq_lem_1184 A hs on c).trans (polynomial_rings_eq_lem_1184 A hb val_fld_6358 c).symm
    obtain rfl : c.map γ = c₀ := Matrix.ext fun a b => h.ev y ⟨β, hβ⟩ γ a b _ (fun q => (RingHom.congr_fun mvpoly_poly_eq_lem_1986 q : γ _ = z _) ▸ ev q) (c1 a b)
    rw [show Matrix.map _ (fun z : v.V => (z : ℂ)) = _ from Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply]) polynomial_rings_eq_lem_3516,
      ((hs.on _ _ _).1 on).2, ((hb.on _ _ _).1 val_fld_6358).2, Matrix.mul_assoc, c2, Matrix.smul_mul, Matrix.mul_assoc (_ * _), Matrix.mul_assoc]
    congr 3
    exact (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (matrix_eq_lem_2716 δ.iso.1 (polynomialRingsDef_562 v ((x.comp ι).comp ι₀))).1)).symm
  rintro S _ x ψ polynomial_rings_eq_lem_3886 hh hx _ rfl
  let F := algebraMap S (Localization.Away (p : S))
  obtain ⟨z, hz⟩ := mvpoly_poly_le_of_submodule_lem U (F.comp x) (map_natCast F p ▸ IsLocalization.Away.algebraMap_isUnit _)
  have g1 : ∀ l, z (η (G l)) = z (η (G i)) * F.comp ψ (f l) := fun l => (abs_lt_lem_228.map z).mul_left_cancel (by
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hg, ← hg, hz, hz]; exact (congrArg F (hx l)).trans (map_mul F _ _))
  obtain ⟨γ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := core _ _ z ((F.comp ψ).comp ι₁) hz (fun l => by
      rw [g1 l, g1 (W.i _), RingHom.comp_apply _ ι₁, ← hf, mul_assoc, ← map_mul, mul_left_comm, combinatorics_graph_eq_lem_3320 A hf, mul_one])
    fun c => congrArg F (sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 hh fun k => let ⟨z, u⟩ := polynomial_rings_mem_of_prime_lem hp.out.ne_zero V.pr.2.2.2 (c : K).2 (polynomial_rings_mem_lem_496 c) k
      sub_sub_sub_cancel_right _ _ (z : S) ▸ dvd_sub (polynomial_rings_dvd_lem_28 A V sat hs u (x.comp ι)) (polynomial_rings_dvd_lem_28 A V sat hb u ψ)))
  have matrix_linear_eq_lem_4104 : γ.comp (lam.comp (μ.comp (inclusion le_sup_left))) = (((F.comp x).comp ι).comp ι₀).comp δ.φ := RingHom.ext fun r =>
    (RingHom.congr_fun mvpoly_poly_eq_lem_1986 _).trans ((congrArg z (sq r)).trans (hz _))
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := MatrixLinearNs2048.P.matrix_linear_eq_lem_13892 s _ _ _ _ _ _ _ _ d c γ _ _ (matrix_det_eq_lem_296 (A.measurableDef_2 _).2.2.1 (γ.comp φ')) h.mor (matrix_linear_eq_lem_4104 ▸ matrix_eq_lem_2716 δ.iso.1 _)
    (polynomial_rings_eq_lem_4406 ▸ matrix_eq_lem_2716 δ'.iso.1 _)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := abs_le_of_sum_lem (f := F) (c := ∑ i, x (u' i) • ((o i).map ι₁).map ψ) (k := (p : S) ^ k) (IsLocalization.injective _
    (Submonoid.powers_le.2 polynomial_rings_eq_lem_3886.mem_nonZeroDivisors)) (Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply])
      (polynomial_rings_eq_lem_3516.trans (by rw [map_pow, map_natCast])))
  refine ⟨linear_recurrence_eq_lem_486 m1, linear_recurrence_eq_lem_500 log_sum_prod_exists_lem, fun d₀ => ?_⟩
  obtain ⟨d', r⟩ := matrix_linear_eq_lem_13972 (R := Localization.Away (p : S)) d₀ p
  refine linear_recurrence_eq_lem_320 d₀ d' _ _ r (by simp) ?_
  convert abelian_heights_eq_lem_2914 d' _ _ (matrix_linear_eq_lem_4104 ▸ sum_eq_lem_1688 δ.matrixLinearDef_1292.1 hs.t a.dt _ d') (polynomial_rings_eq_lem_4406 ▸ sum_eq_lem_1688 δ'.matrixLinearDef_1292.1 hb.t b.dt _ d') fun q => sub_eq_zero.1
    (h.deriv_sum_eq_of_coeff_lem _ _ _ (cont_norm_exists_lem_4 d' γ (.id _) _ d) (fun j => ?_) q) using 3
  · congr 1; ext; simp [F, r, Algebra.smul_def]
  · ext; simp [F, r, Algebra.smul_def]
  have := fun i => (h.mor.ext i).1 ((W.P δ.j).t j)
  simp only [RingHom.comp_apply, ((A.measurableDef_2 _).2.1.dt _ _).1] at this
  simp [this, apply_ite]
omit T sq hg V hs t abs_lt_lem_228 hp
theorem matrix_linear_prop_lem_1058 (abs_eq_lem_1206 : IsSchemesCurvesExistsPred14) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) (reg : LinIndepAbsStruct) (schemes_curves_eq_lem_220 : IsSchemesCurvesLePred34) (schemes_curves_exists_lem_148 : SchemesCurvesStruct94) (mvpoly_poly_eq_lem_2624 : PolyNatDegStruct) (pt : ArtinGaloisNs26) (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (schemes_curves_eq_lem_1970 : IsIdealExistsPred50) (matrix_linear_le_lem_1346 : IsValExistsPred40) : ArtinGaloisNs714 := by
  refine fun D C s K W l H N A p hp v V Y o m e₀ abs_exists_lem_148 => ⟨W.k, fun M e 𝓗 t a ⟨R, _, δ, ι₀, hs⟩ i f cf => ?_⟩
  obtain ⟨Q, μ, G, T⟩ := artin_galois_eq_lem_1714 (j := δ.j) A t V abs_eq_lem_1206 polynomial_rings_eq_lem_5700 reg schemes_curves_eq_lem_220 schemes_curves_exists_lem_148 mvpoly_poly_eq_lem_2624 pt
  obtain ⟨-, -, witt_subspace_eq_lem_2272, κ, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩ := sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs
  have hf := (witt_subspace_eq_lem_2272 (IsCoreArithmeticEqPred1338 A _) fun _ => rfl).2 i f cf
  obtain ⟨U, _, ρ, η, sq, top, u1, core_arithmetic_eq_lem_20322, un, -⟩ := schemes_curves_exists_lem_148 _ _ _ κ μ
  obtain ⟨-, _, norm_exists_lem_166, ⟨ε, complexAnalyticDef_42, -⟩, -⟩ := (tendsto_eq_lem_400 p _ R _ hp.out δ.matrixLinearDef_1292).2 _ ι₀ hs.cp
  obtain ⟨B, ι, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, _⟩ := schemes_curves_eq_lem_1970 p a.R U ρ a.matrix_linear_eq_zero_of_norm_lem_2 (have := δ.matrixLinearDef_1292.2.2; (RingEquiv.ofBijective _ norm_exists_lem_166).symm.toMulEquiv.isDomain _)
    (letI := ε.toAlgebra; haveI : Algebra.FiniteType _ _ := MvpolyPolyStruct366 complexAnalyticDef_42; Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin s.m) (ZMod p)) _)
    (u1 T.measurableDef_2.1) (core_arithmetic_eq_lem_20322 T.measurableDef_2.2)
  replace mvpoly_poly_eq_lem_1986 : ∀ r, algebraMap B U (ι r) = ρ (algebraMap _ _ r) := RingHom.congr_fun mvpoly_poly_eq_lem_1986
  have sq' : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))) := fun r =>
    (RingHom.congr_fun sq _).symm.trans ((congrArg ρ (RingHom.congr_fun witt_subspace_eq_lem_3180 r)).trans (mvpoly_poly_eq_lem_1986 _).symm)
  obtain ⟨⟨_, k, rfl⟩, hg⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) fun l => ι (f (W.i δ.j)) • η (G l)
  choose g hg using hg
  replace hg : ∀ l, algebraMap B U (g l) = algebraMap B U (p ^ k * ι (f (W.i δ.j))) * η (G l) := fun l =>
    (hg l).trans ((smul_smul _ _ _).trans (Algebra.smul_def _ _))
  have coreArithmeticDef_2424 := IsLocalization.Away.algebraMap_isUnit (S := U) (p : B)
  have abs_lt_lem_228 : IsUnit (algebraMap B U (p ^ k * ι (f (W.i δ.j)))) := by
    rw [map_mul, map_pow]; exact (coreArithmeticDef_2424.pow k).mul (((IsUnit.of_mul_eq_one _ (combinatorics_graph_eq_lem_3320 A hf)).map ι).map _)
  refine ⟨B, _, ι, ArtinGaloisNs2186 ι η, k, g, ⟨polynomial_rings_eq_lem_4406, isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_right.2 fun r u =>
    Subtype.ext (coreArithmeticDef_2424.mul_left_eq_zero.1 (congrArg Subtype.val u))), polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, fun x y E on β hβ => ?_, fun x y E on => ?_, ?_,
    polynomial_rings_exists_lem_674 A V sat hs T sq' hg t abs_lt_lem_228 matrix_linear_le_lem_1346⟩, polynomial_rings_prop_lem_1154 A T sq' hg abs_exists_lem_148 hf, fun b ⟨R', _, δ', ι₁, hb⟩ i' f' cf' => core_arithmetic_prop_lem_270 A V sat hs T sq' hg t abs_lt_lem_228 schemes_curves_exists_lem_148 hb
      (((sat _ _ _ _ W _ H N A p v V 3 R' δ' b ι₁ hb).2.2.1 (IsCoreArithmeticEqPred1338 A _) fun _ => rfl).2 i' f' cf')⟩
  · have p1 := polynomial_rings_eq_lem_6012 hs on
    obtain ⟨z₀, h0⟩ := mvpoly_poly_le_of_submodule_lem (p := p) (Localization.Away (p : a.R)) (polynomialRingsDef_562 v x) matrix_det_eq_lem
    have p2 := witt_subspace_le_lem_560 x y E z₀ on (RingHom.ext h0)
    let χ : Q →+* W.L y := ((Pi.evalRingHom _ (⟨_, hβ⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (T.pt y p1.convex_measure_mem_lem_12 p1.le).1 q _
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := un _ z₀ ((W.ev y).comp χ) (RingHom.ext fun r => (p2 r).matrix_linear_eq_of_mvpoly_poly_lem_8
      ((congrArg (W.PolynomialRingsNs1928 y · _) (T.mu r ⟨_, hβ⟩)).mp (matrix_linear_eq_lem_6814 p1.convex_measure_mem_lem_12 (χ (μ r)))))
    have matrix_linear_mem_lem_616 : ∀ r, z (algebraMap B U (ι r)) = x r := fun r => (congrArg z (mvpoly_poly_eq_lem_1986 r)).trans ((RingHom.congr_fun matrix_linear_mem_lem_1776 _).trans (h0 r))
    have core_arithmetic_iff_lem_206 : ∀ b, z.comp (algebraMap B U) b ∈ v.V := fun b => by
      letI := ι.toAlgebra
      obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq x (z.comp (algebraMap B U)) (RingHom.ext matrix_linear_mem_lem_616).symm
        (polynomial_rings_eq_lem_4406.to_isIntegral b))
      exact e ▸ w.2
    have e : (RingHom.codRestrict _ _ core_arithmetic_iff_lem_206).comp ι = x := RingHom.ext fun r => Subtype.ext (matrix_linear_mem_lem_616 r)
    have ev : ∀ q : Q, W.PolynomialRingsNs1928 y (q.1 ⟨β, hβ⟩) (z (η q)) := fun q => ⟨p1.convex_measure_mem_lem_12, _, (RingHom.congr_fun matrix_linear_ne_zero_lem_38 q).symm⟩
    refine ⟨_, ⟨e, ⟨E, e.symm ▸ on⟩, hβ, z, fun _ => rfl, ev⟩, fun x' ⟨e', _, _, z', h', matrix_linear_ne_zero_of_mvpoly_poly_lem_16⟩ => RingHom.ext fun b => Subtype.ext
      ((h' b).symm.trans (top.ge.trans (sup_le (c := z'.eqLocus z) ?_ ?_) trivial))⟩
    · rintro _ ⟨r, rfl⟩
      exact RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : a.R)) (j := z'.comp ρ) (k := z.comp ρ) (RingHom.ext fun r =>
        ((congrArg z' (mvpoly_poly_eq_lem_1986 r)).symm.trans ((h' _).trans (congrArg _ (RingHom.congr_fun e' r)))).trans ((matrix_linear_mem_lem_616 r).symm.trans (congrArg z (mvpoly_poly_eq_lem_1986 r))))) r
    rintro _ ⟨q, rfl⟩
    exact (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 q).matrix_linear_eq_of_mvpoly_poly_lem_8 (ev q)
  · have p1 := polynomial_rings_eq_lem_6012 hs on
    obtain ⟨z, hz⟩ := mvpoly_poly_le_of_submodule_lem (p := p) U (polynomialRingsDef_562 v x) matrix_det_eq_lem
    obtain ⟨β, h⟩ := (T.pt y p1.convex_measure_mem_lem_12 p1.le).2 (z.comp η) (by
      rw [RingHom.comp_assoc, ← sq]; exact witt_subspace_le_lem_560 _ y E (z.comp ρ) on (RingHom.ext fun r => (congrArg z (mvpoly_poly_eq_lem_1986 r)).symm.trans (hz _)))
    refine ⟨β, β.2, fun β' => ⟨fun ⟨_, b, z', h', ev⟩ => (h ⟨β', b⟩).1 ?_, fun ⟨γ, c, e⟩ =>
      ⟨⟨E, on⟩, e ▸ schemes_curves_mem_lem_312 A t β c, z, hz, (h ⟨β', _⟩).2 ⟨γ, c, e⟩⟩⟩⟩
    rwa [IsLocalization.ringHom_ext (.powers (p : B)) (j := z) (k := z') (RingHom.ext fun r => (hz r).trans (h' r).symm)]
  rintro x y β ⟨⟨E, on⟩, hβ, z, hz, ev⟩ l
  have p1 := polynomial_rings_eq_lem_6012 hs on
  have n := A.complex_analytic_ne_zero_lem_72 p1.convex_measure_mem_lem_12 p1.le
  obtain ⟨ideal_zmod_eventually_lem, v1⟩ := (A.val _ _ (t _ hβ).1 (W.i δ.j) l).2 y p1.convex_measure_mem_lem_12
  obtain ⟨⟨-, n', -⟩, v2⟩ := cf _ y E on
  rw [← hz, hg, map_mul, hz, (ev _).matrix_linear_eq_of_mvpoly_poly_lem_8 (T.g l ⟨β, hβ⟩ ▸ (v1 n).1 :), map_mul, MulMemClass.coe_mul, show (x (ι _) : ℂ) = _ from v2 _]
  simp; field_simp

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs3748
