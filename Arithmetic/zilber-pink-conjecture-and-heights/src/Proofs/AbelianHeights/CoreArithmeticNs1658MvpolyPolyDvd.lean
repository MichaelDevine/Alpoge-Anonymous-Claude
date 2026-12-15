import Proofs.SchemesCurves.MatrixLinearNs2568IdealEqZero
import Proofs.PolynomialRings.CoreArithmeticNs1658MatrixLinearRing
import Proofs.PolynomialRings.TPolynomialRingsIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs1658
open NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 MatrixLinearNs2568 Subring PureShimura.TensorLiouvilleNs16.T IsLocalRing

theorem mvpoly_poly_dvd_lem_36 {K : Type} [Field K] [NumberField K] (U : ValuationSubring K) (h : U ≠ ⊤) {x : K} (m : x ∈ U) :
    ∃ a s : 𝓞 K, (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ U ∧ x = a / s := by
  set f : 𝓞 K →+* U := (algebraMap _ K).codRestrict U.toSubring fun a => core_arithmetic_mem_lem_168 (R := ℤ) a.2 U fun n => by simp
  have val_iff_lem_160 : ∀ s, s ∉ (maximalIdeal U).comap f → (algebraMap _ K s)⁻¹ ∈ U := fun s hs => (U.valuation_le_one_iff _).mp (by
    rw [map_inv₀, show U.valuation (algebraMap _ K s) = 1 from (U.valuation_eq_one_iff (f s)).mp (of_not_not hs), inv_one])
  have ne : (maximalIdeal U).comap f ≠ ⊥ := fun e => h <| eq_top_iff.mpr fun x _ => by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    rw [div_eq_mul_inv]; exact mul_mem (f a).2 (val_iff_lem_160 s fun m => nonZeroDivisors.ne_zero hs (e.le m))
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨_, inferInstance, ne⟩
  obtain ⟨a, s, hs, rfl⟩ := (ValuationSubring.eq_of_le_of_ne_top (P.valuationSubringAtPrime K)
    (by rintro x ⟨a, s, hs, rfl⟩; exact mul_mem (f a).2 (val_iff_lem_160 s hs)) h).ge m
  exact ⟨a, s, fun e => hs (by rw [show s = 0 from Subtype.ext e]; exact zero_mem _), val_iff_lem_160 s hs, (div_eq_mul_inv _ _).symm⟩
theorem artin_galois_prop_lem_2418 {O A : Type} (K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra K ℂ] (V : ValuationSubring ℂ) [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A] {g : O →+* ℂ}
    (j : Function.Injective g) (u : ∀ a, g a ∈ V) (w : ∀ a ∈ maximalIdeal O, V.valuation (g a) < 1) (i : Function.Injective (algebraMap O A))
    {I : Ideal A} (n : I ≠ ⊤) : ∃ x : A →+* ℂ, (∀ a ∈ I, x a = 0) ∨
      (∀ o, x (algebraMap O A o) = g o) ∧ ∀ a, x a ∈ V ∧ (a ∈ I → V.valuation (x a) < 1) := by
  obtain ⟨m, hm, l⟩ := I.exists_le_maximal n
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  by_cases c : algebraMap O A π ∈ m
  · let _ := g.toAlgebra
    have : FaithfulSMul O ℂ := (faithfulSMul_iff_algebraMap_injective ..).mpr j
    obtain ⟨x, -, hx⟩ := TensorLiouvilleNs16.T.lift V u w hπ m c ⊥ bot_le fun h => hπ.ne_zero (i (h.trans (map_zero _).symm))
    exact ⟨x, .inr ⟨x.commutes, fun a => ⟨(hx a).1, fun h => (hx a).2.2.2 (l h)⟩⟩⟩
  obtain ⟨x, h⟩ := zmodZmodDef_76 (O := O) K m fun o h => by_contra fun z => by
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible z hπ
    rw [map_mul, map_pow, Ideal.unit_mul_mem_iff_mem _ (u.isUnit.map _)] at h
    exact c (hm.isPrime.mem_of_pow_mem _ h)
  exact ⟨x, .inl fun a u => h a (l u)⟩

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {y : IsPolynomialRingsEqPred490 D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {i i' : Fin (C.r 3)} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l}
theorem abelian_heights_ne_zero_lem_336 (o : W.CoreArithmeticNs112 O M i S) : ∃ h, ∃ m : h ∈ W.artinGaloisDef_822 (W.Z ⊤ i), h ∈ W.ConvexMeasureSitesNs M ∧ h ≠ 0 ∧ h⁻¹ ∈ W.artinGaloisDef_822 (S ⊔ IsAbelianHeightsLePred24 W.F ⊤) ∧ S ≤ matrix_linear_iff_lem_906 _ h m := by
  obtain ⟨-, -, h, a, b, c, e⟩ := o
  obtain ⟨n, u⟩ := e 1 (one_mem _)
  exact ⟨h, schemes_curves_le_lem_360 (schemes_curves_ne_zero_lem_72 le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ u)), a, b,
    schemes_curves_le_lem_360 (sup_le_sup_left (schemes_curves_le_lem_304 le_top) _) c, fun x m => let ⟨n, u⟩ := e x m; ⟨_, schemes_curves_le_lem_360 (schemes_curves_ne_zero_lem_72 le_top) u⟩⟩
theorem abelian_heights_ne_zero_lem_108 (h : IsAbelianHeightsLePred24 W.F O ≤ T) : IsAbelianHeightsLePred24 W.F O ≤ T.comap (W.π α : W.F →+* W.F) :=
  abelian_heights_le_lem_778 fun c m => h (((W.π α).commutes c).symm ▸ matrix_linear_mem_lem_932 m :)
variable (A : W.SchemesCurvesNs726 H N)
include A
theorem abelian_heights_prop_lem_690 (k : ArtinGaloisNs3002 D D d α) (o : W.CoreArithmeticNs112 O M i S) (o' : W.CoreArithmeticNs112 O' M' i' S') (n : W.ζ 1 i ≠ 0) (n' : W.ζ 1 i' ≠ 0) (f' : ∀ l, W.f i' l ∈ S')
    (hL : ConvexMeasureNs412 L) (e : M ∣ L) (e' : M' * d ^ 2 ∣ L) (r : S ≤ T) (r' : W.pS α S' ≤ T) (v : T ≤ W.ConvexMeasureSitesNs L)
    (w : T ≤ W.artinGaloisDef_822 (S ⊔ W.pS α S' ⊔ IsAbelianHeightsLePred24 W.F ⊤)) : W.CoreArithmeticNs112 ⊤ L i T := by
  obtain ⟨h, m, hl, h0, hi, ha⟩ := abelian_heights_ne_zero_lem_336 o
  obtain ⟨g, m', convexMeasureDef_662, matrixLinearDef_936, gi, ga⟩ := abelian_heights_ne_zero_lem_336 o'
  have z := A.schemes_curves_ne_zero_lem_82 k n'
  have prop_fld_754 := div_ne_zero z n
  have h_step_hyp_58240 := (A.val d α k i i').1
  have core_arithmetic_eq_lem_18426 := schemes_curves_le_lem_42 ((mul_dvd_mul_right o'.1.2 _).trans e') (A.schemes_curves_mem_lem_154 k i i')
  have mvpolyPolyIdealDef_138 : ∀ a ∈ W.artinGaloisDef_822 (S' ⊔ IsAbelianHeightsLePred24 W.F ⊤), W.π α a ∈ W.artinGaloisDef_822 (T ⊔ IsAbelianHeightsLePred24 W.F ⊤) := fun a => schemes_curves_le_lem_248 (W.π α : W.F →+* W.F) fun _ t => schemes_curves_le_lem_326
    (sup_le (map_le_iff_le_comap.1 (r'.trans le_sup_left)) (abelian_heights_ne_zero_lem_108 le_sup_right) t)
  have h_eq_hyp_2636 := mvpolyPolyIdealDef_138 _ (schemes_curves_le_lem_360 (schemes_curves_le_lem_160 le_sup_right fun l => le_sup_left (a := S') (f' l)) (A.val d _ (core_arithmetic_eq_lem_25606 k) i' i).1)
  rw [(A.IsAbsPropPred42 d α d _ k (core_arithmetic_eq_lem_25606 k)).1, core_arithmetic_eq_lem_21856 k, ← inv_div] at h_eq_hyp_2636
  have core_arithmetic_eq_zero_lem_70 : ∀ a ∈ W.artinGaloisDef_822 (W.Z ⊤ i'), W.π α a ∈ matrix_linear_iff_lem_906 _ _ h_step_hyp_58240 := fun a u => schemes_curves_le_lem_72 h_step_hyp_58240 le_rfl (schemes_curves_le_lem_248 (W.π α : W.F →+* W.F) (fun _ t => schemes_curves_le_lem_326
    (schemes_curves_le_lem_160 (abelian_heights_ne_zero_lem_108 ((le_sup_left.trans schemes_curves_le_lem_326).trans (schemes_curves_le_lem_84 h_step_hyp_58240))) (fun l => ⟨1, by
      convert (A.val d α k i l).1 using 1
      rw [RingHom.coe_coe, A.schemes_curves_mem_lem_142 k]; field_simp⟩) t)) u)
  generalize W.ζ α i' / W.ζ 1 i = ω at *
  obtain ⟨t, artinGaloisDef_1108⟩ := core_arithmetic_eq_zero_lem_70 g m'
  have MatrixLinearNs1222 : W.π α g ≠ 0 := (map_ne_zero _).2 matrixLinearDef_936
  have MatrixLinearNs2814 := mul_mem m (mul_mem h_step_hyp_58240 artinGaloisDef_1108)
  have core_arithmetic_iff_lem_206 : ∀ x, x ≠ 0 → ∀ b ∈ W.artinGaloisDef_822 (W.Z ⊤ i), h * (ω * (ω ^ t * W.π α g)) = b * x → x⁻¹ ∈ matrix_linear_iff_lem_906 _ _ MatrixLinearNs2814 := fun x x0 b u q =>
    ⟨1, by rwa [pow_one, q, mul_inv_cancel_right₀ x0]⟩
  refine ⟨hL, v, _, mul_mem (schemes_curves_le_lem_42 e hl) (mul_mem core_arithmetic_eq_lem_18426 (mul_mem (pow_mem core_arithmetic_eq_lem_18426 t) (schemes_curves_le_lem_42 e' (A.schemes_curves_mem_lem_222 k convexMeasureDef_662)))), by simp [*], ?_, fun a u => ?_⟩
  · rw [mul_inv, mul_inv, mul_inv, ← inv_pow, ← map_inv₀]
    exact mul_mem (schemes_curves_le_lem_360 (sup_le_sup_right r _) hi) (mul_mem h_eq_hyp_2636 (mul_mem (pow_mem h_eq_hyp_2636 t) (mvpolyPolyIdealDef_138 _ gi)))
  obtain ⟨q, u⟩ := schemes_curves_le_lem_72 MatrixLinearNs2814 (sup_le (sup_le (ha.trans (schemes_curves_ne_zero_lem_34 m h0 (schemes_curves_le_lem_84 MatrixLinearNs2814) (core_arithmetic_iff_lem_206 h h0 _ (mul_mem h_step_hyp_58240 artinGaloisDef_1108) (mul_comm _ _)))) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨q, u⟩ := ga u
    convert mul_mem (pow_mem (core_arithmetic_iff_lem_206 _ MatrixLinearNs1222 _ (mul_mem m (mul_mem h_step_hyp_58240 (pow_mem h_step_hyp_58240 t))) (by ring)) q)
      (schemes_curves_ne_zero_lem_34 h_step_hyp_58240 prop_fld_754 (schemes_curves_le_lem_84 MatrixLinearNs2814) (core_arithmetic_iff_lem_206 ω prop_fld_754 _ (mul_mem m artinGaloisDef_1108) (by ring)) (core_arithmetic_eq_zero_lem_70 _ u)) using 1
    rw [map_mul, map_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ MatrixLinearNs1222), RingHom.coe_coe]))
    ((le_sup_left.trans schemes_curves_le_lem_326).trans (schemes_curves_le_lem_84 MatrixLinearNs2814))) (w u)
  exact ⟨q, by rw [pow_succ', mul_assoc]; exact mul_mem MatrixLinearNs2814 u⟩
theorem artin_galois_ne_zero_lem_420 (m : y ∈ D.X) (n : W.ζ 1 i ≠ 0) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 := fun e => by
  obtain ⟨j, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  exact (A.schemes_curves_le_lem_308 m z i).matrix_linear_ne_zero_of_matrix_lem_2 (div_ne_zero n ((A.reg y m j).1 z).1) (by rw [ArtinGaloisNs530.f, inv_div]; exact h j) (by rw [e, zero_div])
omit A

theorem matrix_linear_le_lem_1346 (pt : ArtinGaloisNs26) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) : IsValExistsPred40 := fun D C s K W _ H N A p _ v P j d α Q G w k le hG F _ O z h_step_hyp_63352 h_eq_hyp_3806 ⟨l₁, n₁⟩ => by
  have := Nonempty.intro l₁
  obtain ⟨l₀, IsMatrixLinearLePred76⟩ := Finite.exists_max fun l => O.valuation (z (G l))
  have n₀ : z (G l₀) ≠ 0 := fun e => n₁ (by simpa [e] using IsMatrixLinearLePred76 l₁)
  have i0 : ∀ l, O.valuation (z (G l) / z (G l₀)) ≤ 1 := fun l => by rw [map_div₀]; exact div_le_one_of_le₀ (IsMatrixLinearLePred76 l) zero_le
  suffices h : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, ¬ O.valuation (z (G l) / z (G l₀)) < 1 from h.imp fun T h => ⟨h.1, fun l m =>
    have e := (i0 l).eq_of_not_lt (h.2 l m)
    ⟨fun u => by simp [u] at e, fun l' => (O.valuation_le_one_iff _).1 (by
      rw [← div_div_div_cancel_right₀ n₀, map_div₀, e, div_one]; exact i0 l')⟩⟩
  obtain ⟨Q', z', hz⟩ := polynomial_rings_mem_lem_576 z
  have mem : ∀ b c : Q, z c ≠ 0 → z b / z c ∈ O → b.1 / c.1 ∈ (O.toSubring.comap z').map Q'.subtype := fun b c n u =>
    let ⟨h, e⟩ := hz b c n; ⟨⟨_, h⟩, mem_comap.2 (e ▸ u), rfl⟩
  have := A.fin.1
  have : NumberField K := {}
  let q : K →+* AlgebraicNumbers := (algebraMap K ℂ).codRestrict AlgebraicNumbers fun a => mem_algebraicClosure_iff.2 (schemes_curves_eq_lem_592 A a.2)
  let κ := (algebraMap AlgebraicNumbers W.F).comp q
  have hκ : ∀ a : 𝓞 K, κ a = W.κ a := fun a => (A.fin.2.2.2 a _ rfl).symm
  let U := v.V.comap (algebraMap K ℂ)
  have iU : ∀ a : 𝓞 K, (a : K) ∈ U := fun a => core_arithmetic_mem_lem_168 (R := ℤ) a.2 U fun n => by simp
  have wittSubspaceDef_592 : U ≠ ⊤ := fun e => (U.mem_nonunits_iff_or.mp ((val_iff_lem_68 v.V _ (p : K)).mpr (by simpa using v.lt))).elim
    (Nat.cast_ne_zero.mpr P.pr.1.ne_zero) (· (e.ge trivial))
  have := val_exists_of_mvpoly_poly_lem U wittSubspaceDef_592
  let _ : Algebra U W.F := (κ.comp U.subtype).toAlgebra
  let E : Option (_ ⊕ _) → W.F := fun o => o.elim (W.h (W.i j) j 1)⁻¹ (Sum.elim (W.f (W.i j)) fun l => W.π α (W.f l₀ l))
  let B := Algebra.adjoin U (Set.range E)
  have : Algebra.FiniteType U B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range E, rfl⟩)
  have eB : ∀ o, E o ∈ B.toSubring := fun o => Algebra.subset_adjoin ⟨o, rfl⟩
  have IsCoreArithmeticEqPred2670 : ∀ T, (∀ o : U, κ o ∈ T) → W.S j ≤ T → (∀ l, W.π α (W.f l₀ l) ∈ T) → B.toSubring ≤ T := fun T a b c => by
    rw [Algebra.adjoin_eq_ring_closure]
    refine closure_le.2 (Set.union_subset (Set.range_subset_iff.2 a) ?_)
    rintro _ ⟨_ | l | l, rfl⟩
    exacts [b (A.convex_measure_le_lem_3748.1 le_rfl).2.2, b (A.schemes_curves_mem_lem_286 l), c l]
  have MatrixLinearNs1958 : W.S j ≤ B.toSubring := A.convex_measure_le_lem_3748.2 ⟨⟨fun a => hκ a ▸ B.algebraMap_mem ⟨a, iU a⟩, fun l => eB (some (.inl l))⟩, by
    have := B.algebraMap_mem ⟨(N : K)⁻¹, (v.V.valuation_le_one_iff _).1 (by simp [val_eq_lem_266 P])⟩
    rwa [show algebraMap U W.F _ = κ (N : K)⁻¹ from rfl, map_inv₀, map_natCast] at this, eB none⟩
  have MatrixLinearNs1222 : (G l₀).1 ≠ 0 := fun e => n₀ (by rw [show G l₀ = 0 from Subtype.ext e, map_zero])
  have g : ∀ l, W.π α (W.f l₀ l) = (G l).1 / (G l₀).1 := fun l => by
    rw [A.schemes_curves_mem_lem_142 k, hG, hG, mul_div_mul_left _ _ (left_ne_zero_of_mul (hG l₀ ▸ MatrixLinearNs1222))]
  have h_step_hyp_4124 : W.ζ 1 l₀ ≠ 0 := fun e => by simpa [ArtinGaloisNs530.f, e, MatrixLinearNs1222] using g l₀
  have h_mem_hyp_196 := IsCoreArithmeticEqPred2670 _ (fun o => by
    obtain ⟨a, b, matrix_linear_eq_lem_4104, bi, e⟩ := mvpoly_poly_dvd_lem_36 U wittSubspaceDef_592 o.2
    have u := h_eq_hyp_3806 ⟨_, le (A.schemes_curves_mem_lem_20 b)⟩ b rfl ((v.V.valuation_eq_one_iff ⟨_, iU b⟩).1 (.of_mul_eq_one ⟨_, bi⟩ (Subtype.ext
      ((map_mul (algebraMap K ℂ) _ _).symm.trans (by rw [mul_inv_cancel₀ matrix_linear_eq_lem_4104]; rfl)))))
    rw [e, map_div₀, hκ, hκ]
    exact mem ⟨_, le (A.schemes_curves_mem_lem_20 a)⟩ ⟨_, le (A.schemes_curves_mem_lem_20 b)⟩ (fun e => by simp [e] at u) ((O.valuation_le_one_iff _).1 (by
      rw [map_div₀, u, div_one]; exact (O.valuation_le_one_iff _).2 (h_step_hyp_63352 _ (A.schemes_curves_mem_lem_20 a)))))
    (fun a m => div_one a ▸ mem ⟨a, le m⟩ 1 (by simp) (by simpa using h_step_hyp_63352 ⟨a, le m⟩ m))
    fun l => g l ▸ mem _ _ n₀ ((O.valuation_le_one_iff _).1 (i0 l))
  have h_step_hyp_41918 : B.toSubring ≤ Q' := fun a m => let ⟨b, _, e⟩ := h_mem_hyp_196 m; e ▸ b.2
  let r : B →+* O := (z'.comp (inclusion h_step_hyp_41918)).codRestrict O fun a =>
    let ⟨b, u, e⟩ := h_mem_hyp_196 a.2; (congrArg z' (Subtype.ext e : b = inclusion h_step_hyp_41918 a) ▸ mem_comap.1 u :)
  have h_val_hyp_42 : ∀ l, O.valuation (z (G l) / z (G l₀)) < 1 → (⟨_, eB (some (.inr l))⟩ : B) ∈ (maximalIdeal O).comap r := fun l h =>
    (O.valuation_lt_one_iff _).2 ((congrArg O.valuation ((congrArg z' (Subtype.ext (g l))).trans (hz _ _ n₀).snd)).trans_lt h)
  obtain ⟨x, hx⟩ := artin_galois_prop_lem_2418 (O := U) (A := B) K v.V (g := (algebraMap K ℂ).comp U.subtype) ((algebraMap K ℂ).injective.comp Subtype.val_injective)
    (fun a => a.2) (fun a h => (val_iff_lem_68 v.V _ a.1).mp ((U.valuation_lt_one_iff a).mp h)) (fun _ _ h => Subtype.ext (κ.injective (congrArg Subtype.val h)))
    (Ideal.comap_ne_top r (maximalIdeal.isMaximal O).ne_top)
  obtain ⟨σ, y, hy⟩ := (pt D C s K W _ H N A j).1 ⊤ (3 * d ^ 2) B.toSubring x MatrixLinearNs1958 (abelian_heights_prop_lem_690 A k (schemes_curves_eq_lem_2274 A P).val_lt_lem_294 (O' := ⊤)
    (S' := closure (Set.range (W.f l₀))) ⟨val_le_lem_48, closure_le.2 (Set.range_subset_iff.2 (A.schemes_curves_le_lem_124 dvd_rfl _)), 1, one_mem _, one_ne_zero,
      by rw [inv_one]; exact one_mem _, fun a m => ⟨0, by rw [one_pow, one_mul]; exact schemes_curves_le_lem_326 (le_sup_right (a := IsAbelianHeightsLePred24 W.F ⊤) m)⟩⟩ (A.prod_ne_zero_lem_6 j) h_step_hyp_4124
    (fun l => Subring.subset_closure ⟨l, rfl⟩) ⟨by have := k.1; positivity, dvd_mul_right _ _⟩ (dvd_mul_right _ _) dvd_rfl MatrixLinearNs1958
    (map_le_iff_le_comap.2 (closure_le.2 (Set.range_subset_iff.2 fun l => eB (some (.inr l)))))
    (IsCoreArithmeticEqPred2670 _ (fun o => schemes_curves_le_lem_362 (matrix_linear_mem_lem_932 (O := ⊤) trivial)) (A.schemes_curves_le_lem_446 (dvd_mul_right _ _)) fun l => A.schemes_curves_mem_lem_222 k (A.schemes_curves_le_lem_124 dvd_rfl _ l))
    ((IsCoreArithmeticEqPred2670 _ (fun o => le_sup_right (b := IsAbelianHeightsLePred24 W.F ⊤) (matrix_linear_mem_lem_932 trivial)) (le_sup_left.trans le_sup_left) fun l =>
      (le_sup_right.trans le_sup_left : W.pS α _ ≤ _) ⟨_, Subring.subset_closure (Set.mem_range_self l), rfl⟩).trans schemes_curves_le_lem_326))
  have m := core_arithmetic_mem_lem_966 k hy.convex_measure_mem_lem_12
  have ev := fun l => (A.pull d α k y hy.convex_measure_mem_lem_12 _ _).1 (hy ⟨_, eB (some (.inr l))⟩)
  have t0 := artin_galois_ne_zero_lem_420 A m h_step_hyp_4124 fun l => (ev l).convex_measure_mem_lem_12
  have coreArithmeticDef_134 : ∀ l, x ⟨_, eB (some (.inr l))⟩ = σ (_ / _) := fun l => σ.symm_apply_eq.1 ((ev l).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.schemes_curves_le_lem_308 m t0 l))
  obtain hx | ⟨schemesCurvesDef_372, hx⟩ := hx
  · obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ m
    exact ⟨T, hT, fun l a b => u (Finset.prod_eq_zero a (by simpa [t0] using (coreArithmeticDef_134 l).symm.trans (hx _ (h_val_hyp_42 l b))))⟩
  have fx : ∀ o : U, σ o.1 = o.1 := fun o =>
    (σ.symm_apply_eq.1 ((hy ⟨_, B.algebraMap_mem o⟩).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.polynomial_rings_iff_lem_382 hy.convex_measure_mem_lem_12 (q o)))).symm.trans (schemesCurvesDef_372 o)
  have fx : ConvexMeasureConeNs2 K σ := fun a u => (U.mem_or_inv_mem ⟨a, u⟩).elim (fun h => fx ⟨_, h⟩) fun h =>
    inv_injective ((map_inv₀ σ a).symm.trans (fx ⟨_, h⟩))
  obtain ⟨y', u, mk, -⟩ := matrix_linear_exists_lem_880 A fx hy.convex_measure_mem_lem_12
  obtain ⟨Ψ, t⟩ := A.act σ y y' u fx mk
  obtain ⟨ε, hε⟩ := schemes_curves_le_lem_30 (S := W.S j) (y := y') v fun a b => ⟨_, (hx ⟨a, MatrixLinearNs1958 b⟩).1, by
    have := (t.lv 3 val_le_lem_48 a).2 (A.schemes_curves_le_lem_446 dvd_rfl b) y y' u _ mk artin_galois_eq_lem_6518 (hy ⟨a, MatrixLinearNs1958 b⟩)
    rw [show Ψ a = a from schemes_curves_le_lem_462 A fx t b] at this
    exact σ.apply_symm_apply (x _) ▸ this⟩
  obtain ⟨_, u', mk', cg⟩ := matrix_linear_exists_lem_880 A fx m
  obtain ⟨β, h_eq_hyp_3810, -, rfl⟩ := (polynomial_rings_eq_lem_5700 D C σ d α y y' u k mk).1 _ u' mk'
  obtain ⟨i, -, -, core_arithmetic_eq_lem_15176, T, hT, hu⟩ := P.IsMvpolyPolyCardExistsPred10 d β y' h_eq_hyp_3810 ⟨_, A.complex_analytic_eq_lem_4 hε⟩
  obtain ⟨-, -, c, c0, e⟩ := (C.ex 3 σ three_pos dvd_rfl (fx _ A.fin.2.1)).2 _ _ _ mk' cg
  refine ⟨T, hT, fun l a b => (hu l a).not_lt (((map_mul _ _ _).trans_le (mul_le_of_le_one_right'
    ((v.V.valuation_le_one_iff _).2 (core_arithmetic_eq_lem_15176 l₀)))).trans_lt ((hx _).2 (h_val_hyp_42 l b)) |>.trans_eq' (congrArg _ ?_))⟩
  have := (map_ne_zero σ).2 t0
  rw [coreArithmeticDef_134, congrFun e l, congrFun e l₀, map_div₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs1658
