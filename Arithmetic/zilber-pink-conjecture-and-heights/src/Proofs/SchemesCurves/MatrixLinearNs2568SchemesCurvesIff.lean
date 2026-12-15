import Proofs.SchemesCurves.MatrixLinearNs2568IdealEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.MatrixLinearNs2568
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open Subring (inclusion closure)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : CoreArithmeticNs226 p} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l}
variable (A : W.SchemesCurvesNs726 H N)
include A
theorem schemes_curves_iff_lem_66 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) {R : Type} [CommRing R] (φ : W.S j →+* R) : MatrixLinearNs2828 (φ ∘ (W.P j).t) ↔ φ.Etale :=
  ((schemes_curves_eq_lem_1186 _ _ _ (A.measurableDef_2 j).1).2.2.2.1 R φ).1
theorem convex_measure_eq_lem_1376 {γ : matrixLinearDef_768 D.n} (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : ∃ y y' u, C.SchemesCurvesNs244 (.refl ℂ) y y' u ∧ W.ConvexMeasureNs1594 (.refl ℂ) u (W.π (matrixMatrixDef_106 γ.1)).toRingEquiv := by
  obtain ⟨y, k, -⟩ := A.den ∅
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) (core_arithmetic_mem_lem_414 (inv_mem m) k)
  refine ⟨_, _, _, core_arithmetic_mem_lem_414 (inv_mem m) k, ?_⟩
  rwa [show (W.π (matrixMatrixDef_106 γ.1)).toRingEquiv = Ψ from RingEquiv.ext fun a => A.ext fun x z e => by
    obtain ⟨M, L, h⟩ := A.polynomial_rings_prop_lem_952 a
    have := (t.lv M L a).2 h _ _ _ z (core_arithmetic_mem_lem_414 (inv_mem m) (polynomial_rings_mem_lem_578 m e.1)) artin_galois_eq_lem_6518 ((A.schemes_curves_iff_lem_96 m e.1).1 e)
    rwa [← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248] at this]
theorem schemes_curves_eq_lem_748 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (k : ArtinGaloisNs3002 D D d α) (h : LinearRecurrenceNs138 W j j' α S) (r : W.IsSumExistsPred V M j S) : (inclusion h.1).Etale := by
  have coreArithmeticDef_1410 := (schemes_curves_iff_lem_66 A schemes_curves_eq_lem_1186 _).2 r.measurableDef_2
  obtain ⟨⟨e, du⟩, q⟩ := deriv_sum_eq_of_coeff_lem _ _ _ coreArithmeticDef_1410
  have hd : ∀ b (a : S), W.d j b a = e b a := fun b a => by
    have := (q e du).2 W.F S.subtype ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom)
      (fun x y => ((W.d j b).leibniz x.1 y.1).trans (by rw [smul_eq_mul, smul_eq_mul, mul_comm y.1]; rfl)) a
    refine this.trans ((Finset.sum_congr rfl fun c _ => ?_).trans (Finset.sum_ite_eq_of_mem _ b (fun c => (e c a).1) (Finset.mem_univ b)))
    rw [show ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom) ((inclusion r.le ∘ (W.P j).t) c) = _ from
      ((A.measurableDef_2 j).2.2.2.1 b _).symm, ((A.measurableDef_2 j).2.1.dt b c).1]
    split_ifs <;> simp
  let φ : W.S j' →+* S := ((W.π α : W.F →+* W.F).comp (W.S j').subtype).codRestrict S fun a => h.1 ⟨a, a.2, rfl⟩
  obtain ⟨ρ, hρ⟩ := artin_galois_eq_zero_lem_558 (A.measurableDef_2 j').2.1 (A.measurableDef_2 j').2.2.1.1
  have m := (A.hk j j' d α k).1
  let ci : CoreArithmeticNs1920 s.N S := of fun a b => ⟨_, (h.2 a b).1⟩
  have J : (of fun b i => e i (φ ((W.P j').t b))) * ((W.P j).l.map (inclusion r.le) * (ci * ρ.map φ : Matrix _ _ S) : Matrix _ _ S) = 1 :=
    Matrix.map_injective S.subtype_injective (by
      dsimp only
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.map_one _ (map_zero _) (map_one _)]
      refine (congrArg₂ _ ((congrArg₂ _ (Matrix.ext fun b i => (hd i _).symm) rfl).trans m.jac.symm) rfl).trans ?_
      rw [Matrix.mul_assoc]
      refine (congrArg₂ _ rfl (mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 m.lie.1))).trans ?_
      exact Matrix.map_mul.symm.trans (by rw [hρ, Matrix.map_one _ (map_zero _) (map_one _)]))
  exact schemes_curves_eq_lem_2582 (φ := φ) (fun _ => rfl) _ ((schemes_curves_iff_lem_66 A schemes_curves_eq_lem_1186 φ).1 (((schemes_curves_eq_lem_1186 _ _ _ coreArithmeticDef_1410).2.2.2.2 inferInstance).2 e _ du
    ((isUnit_transpose _).1 (.of_mul_eq_one _ J))))
theorem schemes_curves_le_lem_262 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (r : W.IsSumExistsPred V M' j' S') : ∃ e : W.pS α (W.S j') ≤ W.pS α S', IsNoetherianRing (W.pS α (W.S j')) ∧
    IsIntegrallyClosed (W.pS α (W.S j')) ∧ (inclusion e).Etale :=
  have q := schemes_curves_eq_lem_1186 _ _ _ (A.measurableDef_2 j').1
  have := q.1
  have := (q.2.2.2.2 inferInstance).1
  ⟨Set.image_mono r.le, isNoetherianRing_of_ringEquiv _ (IsCoreArithmeticEqPred (W.S j') _), .of_equiv (IsCoreArithmeticEqPred (W.S j') _),
    schemes_curves_eq_lem_2582 (φ := (IsCoreArithmeticEqPred S' _).toRingHom.comp (inclusion r.le)) (fun _ => rfl) _ (ideal_eq_zero_lem_50 r.measurableDef_2 (.of_bijective (IsCoreArithmeticEqPred S' _).bijective))⟩
variable (P : W.PolynomialRingsNs172 N v)
include P
theorem schemes_curves_mem_lem_228 (r : W.IsSumExistsPred v.V M j S) (h : ArtinGaloisNs78 v.V σ) (k : C.SchemesCurvesNs244 σ y y' u) (t : W.ConvexMeasureNs1594 σ u Ψ) : W.IsSumExistsPred v.V M j (S.map Ψ.toRingHom) := by
  have fx : ∀ a ∈ W.S j, Ψ a = a := schemes_curves_le_lem_462 A (schemes_curves_mem_lem_256 A P h) t
  have le : W.S j ≤ S.map Ψ.toRingHom := fun a m => ⟨a, r.le m, fx a m⟩
  have cs : IsAbelianHeightsLePred24 W.F v.V.toSubring = (IsAbelianHeightsLePred24 W.F v.V.toSubring).map Ψ.toRingHom :=
    le_antisymm (fun a m => ⟨_, (schemes_curves_mem_lem_128 t h a m).2, Ψ.apply_symm_apply a⟩) (by rintro _ ⟨a, m, rfl⟩; exact (schemes_curves_mem_lem_128 t h a m).1)
  obtain ⟨L, SL, g, contDef_50, matrixLinearDef_936, gi, mvpolyPolySuppDef_90⟩ := r.val_lt_lem_294
  have lv := fun a => (t.lv M L a).1
  have fs : ∀ τ : ℂ ≃+* ℂ, W.mvpolyPolyDef_48 (S.map Ψ.toRingHom) τ → W.mvpolyPolyDef_48 S ((σ.trans τ).trans σ.symm) := fun τ f c m =>
    σ.symm_apply_eq.2 (f (cont_measurable_norm_eq_lem σ c) ⟨_, m, t.cs c _ rfl⟩)
  have core_arithmetic_le_lem_1384 : S.map Ψ.toRingHom ≤ W.ConvexMeasureSitesNs M := by rintro _ ⟨a, m, rfl⟩; exact (lv a).2 (SL m)
  refine ⟨le, ?_, fun b m => ?_, ⟨L, core_arithmetic_le_lem_1384, Ψ g, (lv g).2 contDef_50, (map_ne_zero Ψ).2 matrixLinearDef_936, ?_, ?_⟩, fun τ => ⟨fun f => ?_, fun f => ?_⟩⟩
  · rw [show inclusion le = (IsCoreArithmeticEqPred S Ψ.toRingHom).toRingHom.comp (inclusion r.le) from RingHom.ext fun a => Subtype.ext (fx a a.2).symm]
    exact ideal_eq_zero_lem_50 r.measurableDef_2 (.of_bijective (IsCoreArithmeticEqPred S _).bijective)
  · rw [cs, ← Subring.map_sup]
    exact ⟨Ψ.symm b, r.full ⟨(lv _).1 ((Ψ.apply_symm_apply b).symm ▸ m.1), core_arithmetic_prop_of_tendsto_lem_2 Ψ.symm.toRingHom (fun a n => (schemes_curves_mem_lem_128 t h a n).2)
      (fun i l => Ψ.symm_apply_eq.2 (t.fx i l).symm) m.2⟩, Ψ.apply_symm_apply b⟩
  · rw [cs, ← Subring.map_sup, ← map_inv₀]
    exact schemes_curves_le_lem_248 Ψ.toRingHom (fun a m => schemes_curves_le_lem_326 ⟨a, m, rfl⟩) gi
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, e⟩ := mvpolyPolySuppDef_90 a m
    exact ⟨n, by simpa using core_arithmetic_prop_of_tendsto_lem_2 Ψ.toRingHom (fun a n => (schemes_curves_mem_lem_128 t h a n).1) t.fx e⟩
  · obtain ⟨x, x', w, linear_recurrence_eq_lem_486, c1⟩ := (r.convex_measure_eq_lem_4656 _).1 (fs τ f)
    obtain ⟨x₁, u₁, linear_recurrence_eq_lem_500, c2⟩ := core_arithmetic_exists_lem_286 k L.1 L.2 (C.wf _ _ _ _ linear_recurrence_eq_lem_486).1
    obtain ⟨x₂, tensorLiouvilleDef_56, linear_recurrence_eq_lem_320, matrix_linear_eq_lem_12938⟩ := core_arithmetic_exists_lem_286 k L.1 L.2 (C.wf _ _ _ _ linear_recurrence_eq_lem_486).2.1
    obtain ⟨u', linear_recurrence_eq_lem_844, -, combinatoricsGraphDef_634⟩ := artin_galois_ne_zero_lem_100 linear_recurrence_eq_lem_500 L.1
    have := C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_486) linear_recurrence_eq_lem_320
    rw [show (σ.symm.trans ((σ.trans τ).trans σ.symm)).trans σ = τ from RingEquiv.ext fun x => by simp] at this
    exact ⟨_, _, _, this, core_arithmetic_dvd_lem_168 (artin_galois_prop_lem_720 (core_arithmetic_dvd_lem_168 matrix_linear_eq_lem_12938 (matrix_eq_lem_450 c2)) (artin_galois_prop_lem_720 c1 artin_galois_eq_lem_6518)) (by rwa [one_mul])⟩
  · rintro _ ⟨a, m, rfl⟩
    have val_lt_lem_128 := (r.convex_measure_eq_lem_4656 _).2 (f.imp (fs τ) fun e => schemes_curves_eq_lem_516 (schemes_curves_eq_lem_516 h e) (schemes_curves_eq_lem_1030 h)) a m
    refine matrix_linear_exists_lem_382 A (schemes_curves_le_lem_240 A P le f) L ((lv a).2 (SL m)) (schemes_curves_iff_lem_230.2 fun Θ z z' w linear_recurrence_eq_lem_486 c1 t1 => ?_)
    obtain ⟨b, e⟩ := (Ψ.trans Θ).surjective (Ψ a)
    have bL : Ψ b ∈ W.ConvexMeasureSitesNs M := (t1.lv M L _).1.1 (e.symm ▸ (lv a).2 (SL m) : (Ψ.trans Θ) b ∈ _)
    refine (congrArg (Ψ.trans Θ) (A.ext' ∅ fun x z z' _ e1 e2 => ?_)).trans e
    obtain ⟨x₁, u₁, linear_recurrence_eq_lem_500, c2⟩ := core_arithmetic_exists_lem_286 k L.1 L.2 e1.1
    obtain ⟨x₂, w₁, linear_recurrence_eq_lem_320, matrix_linear_eq_lem_12938⟩ := core_arithmetic_exists_lem_286 linear_recurrence_eq_lem_486 L.1 L.2 (C.wf _ _ _ _ linear_recurrence_eq_lem_500).2.1
    obtain ⟨u', linear_recurrence_eq_lem_844, combinatoricsGraphDef_634, -⟩ := artin_galois_ne_zero_lem_100 k L.1
    obtain ⟨x₃, tensorLiouvilleDef_56, linear_recurrence_eq_lem_372, combinatoricsGraphDef_290⟩ := core_arithmetic_exists_lem_286 linear_recurrence_eq_lem_844 L.1 L.2 (C.wf _ _ _ _ linear_recurrence_eq_lem_320).2.1
    obtain ⟨u₃, core_arithmetic_le_of_matrix_zmod_lem, polynomial_rings_prop_lem_1164, -⟩ := artin_galois_ne_zero_lem_100 linear_recurrence_eq_lem_372 L.1
    have f1 := (t1.lv M L _).2 bL _ _ _ _ linear_recurrence_eq_lem_320 matrix_linear_eq_lem_12938 ((t.lv M L b).2 ((lv b).1 bL) _ _ _ _ linear_recurrence_eq_lem_500 c2 e2)
    have f2 := (t.lv M L a).2 (SL m) _ _ _ _ core_arithmetic_le_of_matrix_zmod_lem (schemes_curves_eq_lem_580 polynomial_rings_prop_lem_1164 (core_arithmetic_dvd_lem_168 (artin_galois_prop_lem_720 combinatoricsGraphDef_290 artin_galois_eq_lem_6518) combinatoricsGraphDef_634)) (val_lt_lem_128 _ _ _ _
      (C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320) linear_recurrence_eq_lem_372) (core_arithmetic_dvd_lem_168 (artin_galois_prop_lem_720 combinatoricsGraphDef_290 (artin_galois_prop_lem_720 (core_arithmetic_dvd_lem_168 matrix_linear_eq_lem_12938 c1) c2)) (by rwa [one_mul])) e1)
    rw [← e] at f2
    simpa using f2.matrix_linear_eq_of_mvpoly_poly_lem_8 f1
theorem schemes_curves_eq_lem_3012 (r : W.IsSumExistsPred v.V M j S) {γ : matrixLinearDef_768 D.n} (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : W.IsSumExistsPred v.V M j (W.pS (matrixMatrixDef_106 γ.1) S) :=
  let ⟨_, _, _, k, t⟩ := convex_measure_eq_lem_1376 A m; schemes_curves_mem_lem_228 A P r (fun _ _ => Iff.rfl) k t
theorem schemes_curves_dvd_lem_22 (r : W.IsSumExistsPred v.V M j S) (j') : W.IsSumExistsPred v.V M j (S ⊔ W.S j') := A.schemes_curves_eq_lem_3494 r.le j' ▸ schemes_curves_eq_lem_2486 A P r _ (A.schemes_curves_ne_zero_lem_90 complex_analytic_ne_zero_lem_18 (A.prod_ne_zero_lem_6 j))
theorem schemes_curves_prop_lem_974 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (glue : IsMeasurableAbsEqZeroPred) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) (k : ArtinGaloisNs3002 D D d α) (h : LinearRecurrenceNs138 W j j' α S) (r : W.IsSumExistsPred v.V M j S)
    (e : M' * d ^ 2 ∣ M) (r' : W.IsSumExistsPred v.V M' j' S') : W.IsSumExistsPred v.V M j (S ⊔ W.pS α S') := by
  obtain ⟨le, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := schemes_curves_le_lem_262 (α := α) A schemes_curves_eq_lem_1186 r'
  obtain ⟨L, SL, g, contDef_50, matrixLinearDef_936, gi, mvpolyPolySuppDef_90⟩ := r'.val_lt_lem_294
  have lv : ∀ {a}, a ∈ W.ConvexMeasureSitesNs M' → W.π α a ∈ W.ConvexMeasureSitesNs M := fun m => schemes_curves_le_lem_42 e (A.schemes_curves_mem_lem_222 k m)
  have matrix_linear_eq_of_matrix_lem_1332 : ∀ {T U : Subring W.F} {a}, W.pS α T ≤ U → a ∈ W.artinGaloisDef_822 (T ⊔ IsAbelianHeightsLePred24 W.F v.V.toSubring) → W.π α a ∈ W.artinGaloisDef_822 (U ⊔ IsAbelianHeightsLePred24 W.F v.V.toSubring) :=
    fun {T U _} q => schemes_curves_le_lem_248 (W.π α : W.F →+* W.F) (sup_le (α := Subring W.F) (c := (W.artinGaloisDef_822 _).comap _)
      (fun a m => schemes_curves_le_lem_326 (le_sup_left (a := U) (q ⟨a, m, rfl⟩)))
      (abelian_heights_le_lem_778 fun c m => Subring.mem_comap.2 (schemes_curves_le_lem_326 (le_sup_right (a := U) (((W.π α).commutes c).symm ▸ matrix_linear_mem_lem_932 m : W.π α _ ∈ _)))))
  have artinGaloisDef_1108 : ∀ a ∈ S', ∃ n, W.π α g ^ (n + 1) * W.π α a ∈ W.artinGaloisDef_822 (S ⊔ IsAbelianHeightsLePred24 W.F v.V.toSubring) := fun a m =>
    (mvpolyPolySuppDef_90 a m).imp fun n f => by rw [← map_pow, ← map_mul]; exact matrix_linear_eq_of_matrix_lem_1332 h.1 (schemes_curves_le_lem_360 A.schemes_curves_le_lem_56 f)
  have g1 := (map_ne_zero (W.π α)).2 matrixLinearDef_936
  refine schemes_curves_prop_lem_1148 A P r le_sup_left (glue _ _ _ _ h.1 le n1 polynomial_rings_not_lem_24 (schemes_curves_eq_lem_748 A schemes_curves_eq_lem_1186 deriv_sum_eq_of_coeff_lem k h r) convexMeasureDef_106).1 (core_arithmetic_eq_lem_2952 r.val_lt_lem_294 le_sup_left
    (sup_le r.val_lt_lem_294.2.1 (by rintro _ ⟨a, m, rfl⟩; exact lv (SL m))) (lv contDef_50) g1 ?_ (map_inv₀ (W.π α) g ▸ matrix_linear_eq_of_matrix_lem_1332 le_sup_right gi)
    fun U q i => sup_le ((le_sup_left.trans schemes_curves_le_lem_326).trans q) ?_) fun σ f q => sup_le q ?_
  · obtain ⟨n, f⟩ := artinGaloisDef_1108 1 (one_mem _)
    rw [map_one, mul_one] at f
    exact schemes_curves_iff_lem_246.2 (.of_pow n.succ_pos (schemes_curves_iff_lem_246.1 f))
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, f⟩ := artinGaloisDef_1108 a m
    have := mul_mem (pow_mem i (n + 1)) (q f)
    rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ g1)] at this
  · rintro _ ⟨a, m, rfl⟩
    refine polynomial_rings_eq_lem_500 A r.val_lt_lem_294.1 (lv (SL m)) fun y y' u z linear_recurrence_eq_lem_486 c ev => ?_
    obtain ⟨u', linear_recurrence_eq_lem_500, -, c'⟩ := schemes_curves_exists_lem_62 polynomial_rings_eq_lem_5700 k linear_recurrence_eq_lem_486 e L r.val_lt_lem_294.1.1 c
    exact (A.pull d α k y' (C.wf _ _ _ _ linear_recurrence_eq_lem_486).2.1 a _).2 ((r'.convex_measure_eq_lem_4656 σ).2 (f.imp_left fun f c n => f c (le_sup_right (a := S)
      ⟨_, n, (W.π α).commutes c⟩)) a m _ _ _ _ linear_recurrence_eq_lem_500 c' ((A.pull d α k y ev.1 a z).1 ev))
theorem schemes_curves_exists_of_prime_coprime_lem [Fact p.Prime] (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) (reg : LinIndepAbsStruct) (schemes_curves_eq_lem_220 : IsSchemesCurvesLePred34) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) (k : ArtinGaloisNs3002 D D d α) (c : M.Coprime p) (e : 3 * d ^ 2 ∣ M) :
    ∃ S, W.IsSumExistsPred v.V M j S ∧ LinearRecurrenceNs138 W j j' α S ∧ S ≤ W.artinGaloisDef_822 (W.S j ⊔ W.pS α (W.S j') ⊔ IsAbelianHeightsLePred24 W.F v.V.toSubring) := by
  classical
  have L : ConvexMeasureNs412 M := ⟨Nat.pos_of_ne_zero fun z => P.pr.1.one_lt.ne' (by simpa [z] using c), (dvd_mul_right _ _).trans e⟩
  have hi := P.iso d (c.coprime_dvd_left (((dvd_pow_self d two_ne_zero).mul_left 3).trans e))
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -, core_arithmetic_exists_lem_1208⟩ := ((reg D C s K W l H N A j j').2.2 d α k).2 _ hi
  have w : ∀ σ, ArtinGaloisNs78 v.V σ → (∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ PolynomialRingsNs1660 W M σ) ∧ ∀ a b, W.c j j' α a b ∈ PolynomialRingsNs1660 W M σ := fun σ h =>
    ⟨fun l => schemes_curves_iff_lem_230.2 fun Ψ y y' u linear_recurrence_eq_lem_486 c1 t => let ⟨_, linear_recurrence_eq_lem_500, c2, _⟩ := schemes_curves_exists_lem_62 polynomial_rings_eq_lem_5700 k linear_recurrence_eq_lem_486 e val_le_lem_48 L.1 c1; t.hk d α α _ _ _ k k linear_recurrence_eq_lem_500 c2 _ l,
    fun a b => polynomial_rings_eq_lem_500 A L (schemes_curves_le_lem_42 e (witt_subspace_eq_lem_336 a b).2.1) fun y y' u z linear_recurrence_eq_lem_486 c1 => let ⟨_, linear_recurrence_eq_lem_500, c2, _⟩ := schemes_curves_exists_lem_62 polynomial_rings_eq_lem_5700 k linear_recurrence_eq_lem_486 e val_le_lem_48 L.1 c1
      (schemes_curves_eq_lem_220 D C s K W l H N A j j' σ d α α y y' u _ (schemes_curves_mem_lem_256 A P h) k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 c2).2.1 a b z⟩
  have un := (isUnit_iff_isUnit_det _).1 (A.hk j j' d α k).1.lie.1
  let x : Bool × Fin s.N × Fin s.N → W.F := fun t => (bif t.1 then (W.c j j' α)⁻¹ else W.c j j' α) t.2.1 t.2.2
  have matrixLinearDef_1328 : ∀ σ, ArtinGaloisNs78 v.V σ → ∀ t, x t ∈ PolynomialRingsNs1660 W M σ := by
    rintro σ h ⟨_ | _, a, b⟩
    · exact (w σ h).2 a b
    refine schemes_curves_iff_lem_230.2 fun Ψ y y' u linear_recurrence_eq_lem_486 c1 t => ?_
    have f : Ψ.toRingHom.mapMatrix (W.c j j' α) = W.c j j' α := Matrix.ext fun a b => schemes_curves_iff_lem_230.1 ((w σ h).2 a b) Ψ y y' u linear_recurrence_eq_lem_486 c1 t
    have := congrArg Ψ.toRingHom.mapMatrix (nonsing_inv_mul _ un)
    rw [map_mul, map_one, f] at this
    exact (congrFun (congrFun (inv_eq_left_inv this) a) b).symm
  choose n hn using fun t => core_arithmetic_exists_lem_1208 (x t) (by rcases t with ⟨_ | _, a, b⟩; exacts [(witt_subspace_eq_lem_336 a b).2, (witt_subspace_eq_lem_336 a b).1])
  have MatrixLinearStruct158 : W.S j ⊔ W.B v.V.toSubring M (W.i j) ≤ W.ConvexMeasureSitesNs M := sup_le (A.schemes_curves_le_lem_446 L.2) inf_le_left
  have mvpolyPolyDef_182 : W.S j ⊔ W.B v.V.toSubring (3 * d ^ 2) (W.i j) ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) :=
    sup_le_sup_left (inf_le_inf_right _ (schemes_curves_le_lem_42 e)) _
  obtain ⟨S, r, le, E⟩ := core_arithmetic_eq_of_matrix_lem_476 D C s K W l H N A p v P M j (Finset.univ.image (Sum.elim (fun l => W.ζ α l / W.ζ 1 (W.i j))
    fun t => W.h (W.i j) j' α ^ (n t + 1) * x t)) L c (by
      simp only [Finset.mem_image]
      rintro _ ⟨l | t, -, rfl⟩
      · have := mvpolyPolyDef_182 (le_sup_right (a := W.S j) ⟨A.schemes_curves_mem_lem_154 k _ l, hi.2 α k _ l⟩)
        exact ⟨this, fun σ h => matrix_linear_exists_lem_382 A (schemes_curves_mem_lem_256 A P h) L (MatrixLinearStruct158 this) ((w σ h).1 l)⟩
      · exact ⟨mvpolyPolyDef_182 (hn t), fun σ h => matrix_linear_exists_lem_382 A (schemes_curves_mem_lem_256 A P h) L (MatrixLinearStruct158 (mvpolyPolyDef_182 (hn t))) (mul_mem (pow_mem (core_arithmetic_le_lem_10 (fun a => schemes_curves_iff_lem_230.2
          fun _ _ _ _ _ _ t => schemes_curves_eq_lem_1418 A (schemes_curves_mem_lem_256 A P h) t a) (w σ h).1 _) _) (matrixLinearDef_1328 σ h t))⟩)
  have E' := fun t => E _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have m : W.h (W.i j) j' α ∈ S := core_arithmetic_le_lem_10 (fun a => r.le (A.schemes_curves_mem_lem_20 a)) (fun l => E' (.inl l)) _
  exact ⟨_, schemes_curves_eq_lem_2486 A P r m core_arithmetic_exists_lem_182, ⟨A.schemes_curves_le_lem_126 k (A.prod_ne_zero_lem_6 j) (fun a => schemes_curves_le_lem_84 m (r.le (A.schemes_curves_mem_lem_20 a))) (schemes_curves_le_lem_84 m (r.le (A.convex_measure_le_lem_3748.1 le_rfl).2.1))
    (fun l => schemes_curves_le_lem_84 m (E' (.inl l))) (abs_ne_zero_lem_48 m), fun a b => ⟨⟨_, E' (.inr (true, a, b))⟩, _, E' (.inr (false, a, b))⟩⟩,
    schemes_curves_ne_zero_lem_34 m core_arithmetic_exists_lem_182 (le.trans (sup_le ((le_sup_left.trans le_sup_left).trans schemes_curves_le_lem_326)
      (inf_le_right.trans (schemes_curves_le_lem_360 (A.schemes_curves_le_lem_56.trans (sup_le_sup_right le_sup_left _)))))) matrix_linear_ne_zero_lem_334.2⟩
omit A P in
theorem schemes_curves_eq_lem_1740 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (glue : IsMeasurableAbsEqZeroPred) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) (reg : LinIndepAbsStruct) (schemes_curves_eq_lem_220 : IsSchemesCurvesLePred34) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) : IsCoprimeExistsPred2 :=
  fun _ _ _ _ _ _ _ _ A _ _ _ P _ => ⟨schemes_curves_eq_lem_2274 A P, fun _ _ r => ⟨schemes_curves_dvd_lem_22 A P r, fun _ => schemes_curves_eq_lem_3012 A P r, fun _ _ _ _ _ => schemes_curves_mem_lem_228 A P r⟩,
    fun _ _ _ _ k c => ⟨schemes_curves_exists_of_prime_coprime_lem A P polynomial_rings_eq_lem_5700 reg schemes_curves_eq_lem_220 core_arithmetic_eq_of_matrix_lem_476 k c, fun _ h r => ⟨schemes_curves_eq_lem_748 A schemes_curves_eq_lem_1186 deriv_sum_eq_of_coeff_lem k h r, fun _ _ => schemes_curves_prop_lem_974 A P schemes_curves_eq_lem_1186 deriv_sum_eq_of_coeff_lem glue polynomial_rings_eq_lem_5700 k h r⟩⟩⟩
end PureShimura.PolynomialRingsNs526.MatrixLinearNs2568
