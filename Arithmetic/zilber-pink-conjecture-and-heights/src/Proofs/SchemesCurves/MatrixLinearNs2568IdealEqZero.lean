import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurvesExists
import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurves280
import Proofs.CoreArithmetic.PSumEqDeriv

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.MatrixLinearNs2568
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open Subring (inclusion closure)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : CoreArithmeticNs226 p} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l}
section
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
theorem ideal_eq_zero_lem_50 {f : R →+* R'} {g : R' →+* R''} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale :=
  RingHom.Etale.stableUnderComposition f g a b
theorem witt_subspace_eq_zero_lem_8 (h : IsHausdorff (Ideal.span {(p : R)}) R) {a : R} (f : ∀ k, (p : R) ^ k ∣ a) : a = 0 := h.haus a fun k => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact f k
theorem core_arithmetic_exists_lem_2 {n : ℕ} {P : MatrixLinearNs2048.MatrixLinearNs1610 R s.N n} {𝒬} {φ : R →+* R'} {g} (h : MatrixLinearNs2048.MatrixLinearNs62 P 𝒬 φ g) (η : R' →+* R'') :
    MatrixLinearNs2048.MatrixLinearNs62 P 𝒬 (η.comp φ) (g.map η) := by
  refine ⟨⟨h.1.1.map η.mapMatrix, fun x => (MatrixLinearNs2048.P.core_arithmetic_eq_of_matrix_lem_398 (c' := fun i => (s.L.c i).map Int.cast) h.1.2.1 η x).trans ?_, ?_⟩, fun Q m => ?_⟩
  · congr 1; ext; simp [MatrixLinearNs2048.cont_eq_lem_14, ad, Matrix.sum_apply]
  · have := congrArg (·.map η) h.1.2.2
    simp only [Matrix.map_mul, MatrixLinearNs2048.P.core_arithmetic_eq_lem_13930, MatrixLinearNs2048.MatrixLinearNs1610.ad, MatrixLinearNs2048.P.matrix_eq_lem_374] at this
    exact this
  · rw [← MvPolynomial.map_map, ← h.2 Q m, MatrixLinearNs2048.artin_galois_le_lem_2234, MatrixLinearNs2048.artin_galois_le_lem_2234, eval₂_comp_left]
    congr 1
    · exact Subsingleton.elim _ _
    · funext i; simp [mulVec, dotProduct]
theorem artin_galois_eq_zero_lem_558 {n : ℕ} {P : MatrixLinearNs2048.MatrixLinearNs1610 R N n} (ok : P.ConvexMeasureSitesNs2) (u : IsUnit (2 : R)) : ∃ r : Matrix (Fin N) (Fin n) R, P.l * r = 1 := by
  have hh : MatrixLinearNs2048.cont_eq_lem_14 P.c P.h *ᵥ P.h = 0 := funext fun k => u.mul_right_eq_zero.1 (by
    have e : (MatrixLinearNs2048.cont_eq_lem_14 P.c P.h *ᵥ P.h) k = ∑ j, ∑ i, P.h i * P.c i k j * P.h j := by
      simp [MatrixLinearNs2048.cont_eq_lem_14, mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [two_mul, e]
    nth_rw 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring)
  have logHeightFinrankDef_2 : P.l *ᵥ P.h = 0 := by rw [← neg_eq_zero, ← neg_mulVec, ← ok.matrixLinearDef_1292.2, ← mulVec_mulVec, hh, mulVec_zero]
  refine ⟨of fun a i => P.d i (P.h a) - (P.Γ i *ᵥ P.h) a, Matrix.ext fun b i => ?_⟩
  have k : (P.d i ∘ P.l b + P.l b ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.sumDef_80 i b
  have e := congrArg (P.d i) (congrFun logHeightFinrankDef_2 b)
  rw [add_dotProduct, ← dotProduct_mulVec] at k
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Pi.zero_apply, map_zero,
    Function.comp_apply, mul_comm (P.h _) (P.d i _)] at e k
  simp only [Matrix.mul_apply, of_apply, mul_sub, Finset.sum_sub_distrib, mulVec, dotProduct, one_apply, eq_comm (a := b)]
  split_ifs at k ⊢ <;> linear_combination e - k
end
def IsCoreArithmeticEqPred (S : Subring W.F) (f : W.F →+* W.F) : S ≃+* S.map f := S.equivMapOfInjective f f.injective
theorem schemes_curves_le_lem_368 {f : W.F →+* W.F} (a : S.map f) : f ((IsCoreArithmeticEqPred S f).symm a) = a := congrArg Subtype.val ((IsCoreArithmeticEqPred S f).apply_symm_apply a)
theorem schemes_curves_eq_lem_2582 {f : W.F →+* W.F} {φ : S →+* T} (h : ∀ a, (φ a).1 = f a) (e : S.map f ≤ T) (t : φ.Etale) : (inclusion e).Etale := by
  rw [show inclusion e = φ.comp (IsCoreArithmeticEqPred S f).symm.toRingHom from RingHom.ext fun a => Subtype.ext ((h _).trans (schemes_curves_le_lem_368 a)).symm]
  exact ideal_eq_zero_lem_50 (.of_bijective (IsCoreArithmeticEqPred S f).symm.bijective) t

theorem schemes_curves_eq_lem_580 {n : ℕ} {a b c : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 M (a * b) 1) (h' : MatrixLinearNs774 M (b * c) 1) : MatrixLinearNs774 M a c := by
  have := core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (artin_galois_prop_lem_720 (artin_galois_eq_lem_6518 (A := a)) h')) (mul_assoc a b c ▸ artin_galois_prop_lem_720 h (artin_galois_eq_lem_6518 (A := c)))
  rwa [mul_one, one_mul] at this
theorem artin_galois_ne_zero_lem_100 (h : C.SchemesCurvesNs244 σ y y' u) (m : 0 < M) : ∃ u', C.SchemesCurvesNs244 σ.symm y' y u' ∧ MatrixLinearNs774 M (u' M * u M) 1 ∧ MatrixLinearNs774 M (u M * u' M) 1 := by
  obtain ⟨u', a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w, -, c⟩ := C.inv _ _ _ _ a
  exact ⟨u', a, b M m, core_arithmetic_dvd_lem_168 (artin_galois_prop_lem_720 (matrix_eq_lem_450 (schemes_curves_eq_lem_580 (c M m) (b M m))) artin_galois_eq_lem_6518) (c M m)⟩
theorem schemes_curves_exists_lem_62 (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) (k : ArtinGaloisNs3002 D D d α) (h : C.SchemesCurvesNs244 σ y y' u) (e : M' * d ^ 2 ∣ M) (L : ConvexMeasureNs412 M') (m : 0 < M) (c : MatrixLinearNs774 M (u M) 1) :
    ∃ u', C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 α y') u' ∧ CoreArithmeticNs2200 u u' α α ∧ MatrixLinearNs774 M' (u' M') 1 := by
  obtain ⟨B, hB⟩ := (complex_analytic_iff_lem_66.1 k).2.2.2.2.1
  have := artin_galois_prop_lem_720 (artin_galois_eq_lem_6518 (A := B)) (matrix_eq_lem_450 (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_17568 h m e) (core_arithmetic_eq_lem_21510 e c)))
  exact (polynomial_rings_eq_lem_5700 D C σ d α y y' u k h).2.2 α B B 1 M' k hB hB L artin_galois_eq_lem_6518 (by rwa [one_mul, ← mul_one B, mul_assoc, one_mul])
theorem schemes_curves_eq_lem_2354 (c : AlgebraicNumbers) : IsAlgebraic ℚ c.1 := mem_algebraicClosure_iff.1 c.2
theorem schemes_curves_eq_lem_1030 (h : ArtinGaloisNs78 V σ) : ArtinGaloisNs78 V σ.symm := fun x a => by
  rw [← h (σ.symm x) (a.algHom σ.symm.toRingHom.toRatAlgHom), σ.apply_symm_apply]
theorem schemes_curves_eq_lem_516 {τ} (h : ArtinGaloisNs78 V σ) (h' : ArtinGaloisNs78 V τ) : ArtinGaloisNs78 V (σ.trans τ) := fun x a =>
  (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
variable (W σ M) in
def PolynomialRingsNs1660 : Subring W.F := ⨅ (Ψ : W.F ≃+* W.F) (_ : ∃ y y' u, C.SchemesCurvesNs244 σ y y' u ∧ MatrixLinearNs774 M (u M) 1 ∧ W.ConvexMeasureNs1594 σ u Ψ), Ψ.toRingHom.eqLocus (.id _)
theorem schemes_curves_iff_lem_230 : a ∈ PolynomialRingsNs1660 W M σ ↔ ∀ Ψ y y' u, C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) 1 → W.ConvexMeasureNs1594 σ u Ψ → Ψ a = a := by
  simp only [PolynomialRingsNs1660, Subring.mem_iInf, forall_exists_index, and_imp]; rfl
theorem schemes_curves_exists_lem_56 (h : a ∈ PolynomialRingsNs1660 W M σ) : a⁻¹ ∈ PolynomialRingsNs1660 W M σ := schemes_curves_iff_lem_230.2 fun Ψ y y' u b c e => by rw [map_inv₀, schemes_curves_iff_lem_230.1 h Ψ y y' u b c e]
theorem approx (P : W.PolynomialRingsNs172 N v) (k : ℕ) : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ^ k ∈ v.V := by
  induction k with
  | zero => exact fun a _ h => ⟨0, by simpa using h⟩
  | succ k ih =>
    intro a m h
    obtain ⟨z, e⟩ := P.pr.2.2.2 a m h
    obtain ⟨w, e⟩ := ih _ (div_mem (sub_mem m (intCast_mem _ z)) (natCast_mem _ p)) e
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
    exact ⟨z + p * w, by convert e using 1; push_cast; field_simp; ring⟩
theorem core_arithmetic_eq_lem_2952 (o : W.CoreArithmeticNs112 O M i S) (ST : S ≤ T) (core_arithmetic_le_lem_1384 : T ≤ W.ConvexMeasureSitesNs M) (contDef_50 : b ∈ W.ConvexMeasureSitesNs M) (matrixLinearDef_936 : b ≠ 0) (h_step_hyp_1028 : b ∈ W.artinGaloisDef_822 (S ⊔ IsAbelianHeightsLePred24 W.F O))
    (gi : b⁻¹ ∈ W.artinGaloisDef_822 (T ⊔ IsAbelianHeightsLePred24 W.F O)) (hT : ∀ U, W.artinGaloisDef_822 (S ⊔ IsAbelianHeightsLePred24 W.F O) ≤ U → b⁻¹ ∈ U → T ≤ U) : W.CoreArithmeticNs112 O M i T := by
  obtain ⟨L, -, h, hL, h0, hi, hn⟩ := o
  have hI : h ∈ W.artinGaloisDef_822 (W.Z O i) := let ⟨n, e⟩ := hn 1 (one_mem _); schemes_curves_iff_lem_246.2 (.of_pow n.succ_pos (schemes_curves_iff_lem_246.1 (mul_one (h ^ _) ▸ e)))
  have sqrtNormIntegralDef := schemes_curves_le_lem_72 hI (sup_le (fun a m => let ⟨n, e⟩ := hn a m; ⟨n + 1, e⟩) ((le_sup_left.trans schemes_curves_le_lem_326).trans (schemes_curves_le_lem_84 hI)))
  obtain ⟨m, hm⟩ := sqrtNormIntegralDef h_step_hyp_1028
  have h1 := mul_mem hI hm
  have hi' := schemes_curves_le_lem_360 (sup_le_sup_right ST _) hi
  refine ⟨L, core_arithmetic_le_lem_1384, _, mul_mem hL (mul_mem (pow_mem hL m) contDef_50), mul_ne_zero h0 (mul_ne_zero (pow_ne_zero _ h0) matrixLinearDef_936), by
    rw [mul_inv, mul_inv, ← inv_pow]; exact mul_mem hi' (mul_mem (pow_mem hi' m) gi), fun a t => ?_⟩
  obtain ⟨n, e⟩ := hT (matrix_linear_iff_lem_906 _ _ h1) (sqrtNormIntegralDef.trans (schemes_curves_ne_zero_lem_34 hI h0 (schemes_curves_le_lem_84 h1) ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ h0]⟩))
    ⟨1, by rw [pow_one, ← mul_assoc, mul_inv_cancel_right₀ matrixLinearDef_936]; exact mul_mem hI (pow_mem hI m)⟩ t
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem h1 e⟩
theorem core_arithmetic_prop_of_tendsto_lem_2 (e : W.F →+* W.F) (c : ∀ a ∈ IsAbelianHeightsLePred24 W.F O, e a ∈ IsAbelianHeightsLePred24 W.F O) (f : ∀ i l, e (W.f i l) = W.f i l) (h : a ∈ W.artinGaloisDef_822 (W.Z O i)) :
    e a ∈ W.artinGaloisDef_822 (W.Z O i) := schemes_curves_le_lem_248 e (schemes_curves_le_lem_160 (S := (W.artinGaloisDef_822 (W.Z O i)).comap e) (fun a m => schemes_curves_le_lem_326 (le_sup_left (a := IsAbelianHeightsLePred24 _ _) (c a m)))
      fun l => Subring.mem_comap.2 (schemes_curves_le_lem_326 ((f i l).symm ▸ schemes_curves_le_lem_324 l))) h
theorem schemes_curves_mem_lem_128 (t : W.ConvexMeasureNs1594 σ u Ψ) (h : ArtinGaloisNs78 V σ) : ∀ a ∈ IsAbelianHeightsLePred24 W.F V.toSubring, Ψ a ∈ IsAbelianHeightsLePred24 W.F V.toSubring ∧ Ψ.symm a ∈ IsAbelianHeightsLePred24 W.F V.toSubring := by
  intro a n
  obtain ⟨c, m, rfl⟩ := artin_galois_le_lem_1544.1 n
  refine ⟨t.cs c (cont_measurable_norm_eq_lem σ c) rfl ▸ matrix_linear_mem_lem_932 ((h _ (schemes_curves_eq_lem_2354 c)).2 m), ?_⟩
  rw [← t.cs (cont_measurable_norm_eq_lem σ.symm c) c (σ.apply_symm_apply _).symm, Ψ.symm_apply_apply]
  exact matrix_linear_mem_lem_932 ((schemes_curves_eq_lem_1030 h _ (schemes_curves_eq_lem_2354 c)).2 m)

variable (A : W.SchemesCurvesNs726 H N)
include A
theorem schemes_curves_eq_lem_592 {a : ℂ} (h : a ∈ K) : IsAlgebraic ℚ a := have := A.fin.1; (Algebra.IsAlgebraic.isAlgebraic (⟨a, h⟩ : K)).algHom K.val
theorem schemes_curves_mem_lem_256 (P : W.PolynomialRingsNs172 N v) (h : ArtinGaloisNs78 v.V σ) : ConvexMeasureConeNs2 K σ := by
  have : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m n => sub_eq_zero.1 (congrArg Subtype.val (witt_subspace_eq_zero_lem_8 (R := v.V) (p := p) P.pr.2.2.1.toIsHausdorff
    (a := ⟨_, sub_mem ((h _ (schemes_curves_eq_lem_592 A m)).2 n) n⟩) fun k => by
      obtain ⟨z, e⟩ := approx P k a m n
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      exact ⟨⟨_, sub_mem ((h _ (schemes_curves_eq_lem_592 A (div_mem (sub_mem m (intCast_mem _ z)) (pow_mem (natCast_mem _ p) k)))).2 e) e⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (this a m) fun n => inv_injective ((map_inv₀ σ a).symm.trans (this _ (inv_mem m) n))
theorem schemes_curves_eq_lem_1420 (e : W.S j ≤ S) (h : W.mvpolyPolyDef_48 S σ) : ConvexMeasureConeNs2 K σ := fun a m => by
  have := A.fin.1
  have : NumberField K := {}
  have q : ∀ b : 𝓞 K, σ (b : K) = (b : K) := fun b => let ⟨c, x, _, z⟩ := A.ackermannBound b; x ▸ h c (z ▸ e (A.schemes_curves_mem_lem_20 b))
  obtain ⟨b, c, -, x⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = ((b : K) : ℂ) / (c : K) from (congrArg Subtype.val x).symm, map_div₀, q, q]
theorem matrix_linear_exists_lem_880 (h : ConvexMeasureConeNs2 K σ) (m : y ∈ D.X) : ∃ y' u, C.SchemesCurvesNs244 σ y y' u ∧ MatrixLinearNs774 3 (u 3) 1 := (C.ex 3 σ val_le_lem_48.1 val_le_lem_48.2 (h _ A.fin.2.1)).1 y m
theorem schemes_curves_eq_lem_1418 (h : ConvexMeasureConeNs2 K σ) (t : W.ConvexMeasureNs1594 σ u Ψ) (a : 𝓞 K) : Ψ (W.κ a) = W.κ a := by
  obtain ⟨c, x, -, z⟩ := A.ackermannBound a
  rw [z]; exact t.cs c c (by rw [x, h _ (a : K).2])
theorem schemes_curves_le_lem_462 (h : ConvexMeasureConeNs2 K σ) (t : W.ConvexMeasureNs1594 σ u Ψ) : W.S j ≤ Ψ.toRingHom.eqLocus (.id _) :=
  A.convex_measure_le_lem_3748.2 ⟨⟨schemes_curves_eq_lem_1418 A h t, t.fx _⟩, (map_inv₀ Ψ _).trans (congrArg _ (map_natCast Ψ N)), (map_inv₀ Ψ _).trans (congrArg _
    (core_arithmetic_le_lem_10 (S := Ψ.toRingHom.eqLocus (.id _)) (schemes_curves_eq_lem_1418 A h t) (t.fx _) _))⟩
theorem matrix_linear_exists_lem_382 (h : ConvexMeasureConeNs2 K σ) (L : ConvexMeasureNs412 M) (m : a ∈ W.ConvexMeasureSitesNs M) (r : a ∈ PolynomialRingsNs1660 W M σ) : W.CoreArithmeticNs3204 σ M 1 a a := fun y y' u z k c e => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u h k
  have := (t.lv M L a).2 m y y' u z k artin_galois_eq_lem_6518 e
  rwa [schemes_curves_iff_lem_230.1 r Ψ y y' u k c t] at this
theorem polynomial_rings_eq_lem_500 (L : ConvexMeasureNs412 M) (m : a ∈ W.ConvexMeasureSitesNs M) (r : W.CoreArithmeticNs3204 σ M 1 a a) : a ∈ PolynomialRingsNs1660 W M σ := schemes_curves_iff_lem_230.2 fun Ψ y y' u k c t => by
  obtain ⟨b, rfl⟩ := Ψ.surjective a
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => ?_)
  obtain ⟨x', w, k', c'⟩ := core_arithmetic_exists_lem_286 k L.1 L.2 e.1
  exact σ.injective ((r x x' w z k' (core_arithmetic_dvd_lem_168 c' c) e).matrix_linear_eq_of_mvpoly_poly_lem_8 ((t.lv M L b).2 ((t.lv M L b).1.1 m) x x' w z' k' c' e'))
variable (P : W.PolynomialRingsNs172 N v)
include P
theorem schemes_curves_le_lem_240 (e : W.S j ≤ S) (h : W.mvpolyPolyDef_48 S σ ∨ ArtinGaloisNs78 v.V σ) : ConvexMeasureConeNs2 K σ := h.elim (schemes_curves_eq_lem_1420 A e) (schemes_curves_mem_lem_256 A P)
theorem schemes_curves_prop_lem_1148 (r : W.IsSumExistsPred v.V M j S) (ST : S ≤ T) (measurableDef_2 : (inclusion ST).Etale) (o : W.CoreArithmeticNs112 v.V.toSubring M (W.i j) T)
    (g : ∀ σ, W.mvpolyPolyDef_48 T σ ∨ ArtinGaloisNs78 v.V σ → S ≤ PolynomialRingsNs1660 W M σ → T ≤ PolynomialRingsNs1660 W M σ) : W.IsSumExistsPred v.V M j T :=
  ⟨r.le.trans ST, ideal_eq_zero_lem_50 r.measurableDef_2 measurableDef_2, r.full.trans (sup_le_sup_right ST _), o, fun σ => ⟨fun h => (r.convex_measure_eq_lem_4656 σ).1 fun c m => h c (ST m),
    fun h _ m => matrix_linear_exists_lem_382 A (schemes_curves_le_lem_240 A P (r.le.trans ST) h) o.1 (o.2.1 m) (g σ h (fun a n => polynomial_rings_eq_lem_500 A o.1 (r.val_lt_lem_294.2.1 n)
      ((r.convex_measure_eq_lem_4656 σ).2 (h.imp_left fun h c m => h c (ST m)) a n)) m)⟩⟩
theorem schemes_curves_eq_lem_2486 (r : W.IsSumExistsPred v.V M j S) (m : b ∈ S) (n : b ≠ 0) : W.IsSumExistsPred v.V M j (matrix_linear_iff_lem_906 S b m) :=
  schemes_curves_prop_lem_1148 A P r (schemes_curves_le_lem_84 m) (schemes_curves_eq_lem_3726 m n rfl _) (core_arithmetic_eq_lem_2952 r.val_lt_lem_294 (schemes_curves_le_lem_84 m) (schemes_curves_ne_zero_lem_34 m n r.val_lt_lem_294.2.1 (schemes_curves_le_lem_386 (r.val_lt_lem_294.2.1 m))) (r.val_lt_lem_294.2.1 m) n
    (schemes_curves_le_lem_326 (le_sup_left (a := S) m)) (schemes_curves_le_lem_326 (le_sup_left (a := matrix_linear_iff_lem_906 S b m) (abs_ne_zero_lem_48 m))) fun _ e i => schemes_curves_ne_zero_lem_34 m n ((le_sup_left.trans schemes_curves_le_lem_326).trans e) i)
    fun _ _ e => schemes_curves_ne_zero_lem_34 m n e (schemes_curves_exists_lem_56 (e m))
omit A in
theorem val_eq_lem_266 : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := v.V) ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_left 3))
  exact (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left
    fun h => v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right h))))
theorem schemes_curves_eq_lem_2274 : W.IsSumExistsPred v.V 3 j (W.S j) :=
  ⟨le_rfl, .of_bijective Function.bijective_id, (P.norm_integral_eq_of_measurable_lem _).trans A.schemes_curves_le_lem_56, ⟨val_le_lem_48, A.schemes_curves_le_lem_446 dvd_rfl, _, A.schemes_curves_le_lem_446 dvd_rfl (A.schemes_curves_mem_lem_284 j), (A.gen j).2.1,
    schemes_curves_le_lem_326 (le_sup_left (a := W.S j) (A.convex_measure_le_lem_3748.1 le_rfl).2.2), fun a m => by
      obtain ⟨n, e⟩ := (le_sup_left.trans (A.schemes_curves_eq_of_val_lem v.V (val_eq_lem_266 P)).le) m
      exact ⟨n, by rw [pow_succ', mul_assoc]; exact schemes_curves_le_lem_326 (mul_mem (A.schemes_curves_le_lem_366 v.V) e)⟩⟩,
  fun σ => ⟨fun h => let ⟨y, m, _⟩ := A.den ∅; ⟨y, matrix_linear_exists_lem_880 A (schemes_curves_eq_lem_1420 A le_rfl h) m⟩, fun h _ m => matrix_linear_exists_lem_382 A (schemes_curves_le_lem_240 A P le_rfl h) val_le_lem_48
    (A.schemes_curves_le_lem_446 dvd_rfl m) (schemes_curves_iff_lem_230.2 fun _ _ _ _ _ _ t => schemes_curves_le_lem_462 A (schemes_curves_le_lem_240 A P le_rfl h) t m)⟩⟩
end PureShimura.PolynomialRingsNs526.MatrixLinearNs2568
