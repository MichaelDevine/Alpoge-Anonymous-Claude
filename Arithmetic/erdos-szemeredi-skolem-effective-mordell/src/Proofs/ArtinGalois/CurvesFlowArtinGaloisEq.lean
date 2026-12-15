module
public import Proofs.ArtinGalois.CurvesMvpolyPolyCoeff

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

private lemma artin_galois_eq_lem_10276 {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F) (a : z.A) :
    z.val a = z.φ a := by
  unfold CoreArithmeticNs62.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private lemma mvpoly_poly_eq_lem_254 {F L E σ : Type} [Field F] [Field L] [Field E]
    [Algebra F E] (z : CoreArithmeticNs62 L F) (v : σ → E) (p : MvPolynomial σ z.A) :
    MvPolynomial.aeval v (absZmodDef_42 z (MvPolynomial.map z.A.subtype p)) =
      MvPolynomial.eval₂ ((algebraMap F E).comp z.φ) v p := by
  rw [absZmodDef_42, MvPolynomial.support_map_of_injective _ Subtype.val_injective, map_sum,
    MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_map]
  erw [artin_galois_eq_lem_10276 z]
  rfl

private lemma deriv_eq_lem_346 {R R' : Type} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (g : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.derivative (R := R) g) =
      PowerSeries.derivative (R := R') (PowerSeries.map φ g) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

private lemma sum_mem_lem_2000 {k L ι : Type} [Field k] [Field L] [Algebra k L]
    (d : ι → Derivation k L L) (s : Finset ι) (f : L) :
    (∑ j ∈ s, d j) f = ∑ j ∈ s, d j f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]

section Flow
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K}
  {y : K} {H : ℝ} {q : 𝓑.WittSubspaceNs16 → points_2 F K} {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)}
  {z : CoreArithmeticNs62 P.L F}

private lemma matrix_linear_mem_lem_2630 {j : 𝓑.WittSubspaceNs16} (hq : WittSubspaceSystemNs 𝓑 y H (q j)) (b : 𝓑.WittSubspaceNs16) :
    𝓑.s b ∈ (q j).1 := by
  have ht := (hq.2.2 𝓑.t (Or.inl rfl)).1
  have hd := (hq.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private lemma matrix_linear_mem_lem_1344 (hq : ∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) (hn : SchemesCurvesNs390 𝓑 q)
    (hz : ArtinGaloisStruct94 P z (Sum.elim q Empty.elim)) (a : 𝓑.WittSubspaceNs16) {f : P.L} (hf : f ∈ z.A) :
    cont_has_deriv_mem_of_compact_lem P a f ∈ z.A := by
  have hmem : ∀ j b, P.x (.inl j) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inl j) (𝓑.s b)) = value_2 (q j) (𝓑.s b) :=
    fun j b => hz.mem (.inl j) _ (matrix_linear_mem_lem_2630 (hq j) b)
  let IsMatrixLinearSubsetPred4 : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 z.A := Matrix.of fun j b => ⟨_, (hmem j b).1⟩
  have hM : (Matrix.of fun j b => suppCoeffDef P (.inl j) b) = z.A.subtype.mapMatrix IsMatrixLinearSubsetPred4 := by
    ext j b
    rfl
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun j b => suppCoeffDef P (.inl j) b).det = (IsMatrixLinearSubsetPred4.det : P.L) := by
    rw [hM, ← RingHom.map_det]
    rfl
  have zmodDef_48 : z.val (IsMatrixLinearSubsetPred4.det : P.L) ≠ 0 := by
    rw [artin_galois_eq_lem_10276, RingHom.map_det]
    convert hn.2.2 using 2
    ext j b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, IsMatrixLinearSubsetPred4]
    rw [← artin_galois_eq_lem_10276 z]
    exact (hmem j b).2
  have hinv : ((IsMatrixLinearSubsetPred4.det : P.L))⁻¹ ∈ z.A := hz.inv _ IsMatrixLinearSubsetPred4.det.2 zmodDef_48
  have hentry : ∀ a' j, (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a' j ∈ z.A := by
    intro a' j
    rw [Matrix.inv_def, diff_det_eq_of_matrix_lem_6, Ring.inverse_eq_inv', hM, ← RingHom.map_adjugate]
    exact mul_mem hinv (IsMatrixLinearSubsetPred4.adjugate a' j).2
  rw [cont_has_deriv_mem_of_compact_lem, sum_mem_lem_2000]
  refine sum_mem fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  exact mul_mem (hentry a j) (hz.schemes_curves_eq_lem_248 _ f hf)

private abbrev mvpolyPolyDef_1258 (z : CoreArithmeticNs62 P.L F) : Subring (MvPolynomial 𝓑.WittSubspaceNs16 P.L) :=
  (MvPolynomial.map (σ := 𝓑.WittSubspaceNs16) z.A.subtype).range

omit [NumberField F] in
private lemma coeff_mem_of_mvpoly_poly_lem_18 {p : MvPolynomial 𝓑.WittSubspaceNs16 P.L} (hp : p ∈ mvpolyPolyDef_1258 z)
    (β : 𝓑.WittSubspaceNs16 →₀ ℕ) : p.coeff β ∈ z.A := by
  obtain ⟨r, rfl⟩ := hp
  rw [MvPolynomial.coeff_map]
  exact (r.coeff β).2

omit [NumberField F] in
private lemma mvpoly_poly_mem_lem_192 {c : P.L} (hc : c ∈ z.A) :
    (MvPolynomial.C c : MvPolynomial 𝓑.WittSubspaceNs16 P.L) ∈ mvpolyPolyDef_1258 z :=
  ⟨MvPolynomial.C ⟨c, hc⟩, by rw [MvPolynomial.map_C]; rfl⟩

private lemma matrix_linear_mem_of_mvpoly_poly_lem_192 (hq : ∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) (hn : SchemesCurvesNs390 𝓑 q)
    (hz : ArtinGaloisStruct94 P z (Sum.elim q Empty.elim)) {p : MvPolynomial 𝓑.WittSubspaceNs16 P.L}
    (hp : p ∈ mvpolyPolyDef_1258 z) : mvpolyPolySuppDef_22 P p ∈ mvpolyPolyDef_1258 z := by
  rw [mvpolyPolySuppDef_22]
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩ ?_
  refine sum_mem fun β _ => ?_
  have hc := matrix_linear_mem_lem_1344 hq hn hz a (coeff_mem_of_mvpoly_poly_lem_18 hp β)
  exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, by rw [MvPolynomial.map_monomial]; rfl⟩

private lemma witt_subspace_mem_of_supp_lem (hq : ∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) (hn : SchemesCurvesNs390 𝓑 q)
    (hz : ArtinGaloisStruct94 P z (Sum.elim q Empty.elim)) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    absDef_358 P f m ∈ mvpolyPolyDef_1258 z := by
  have h_step_hyp_28920 : ∀ n, (mvpolyPolySuppDef_22 P)^[n] (MvPolynomial.C f) ∈ mvpolyPolyDef_1258 z := by
    intro n
    induction n with
    | zero => exact mvpoly_poly_mem_lem_192 hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact matrix_linear_mem_of_mvpoly_poly_lem_192 hq hn hz ih
  have hfac : ((m.factorial : P.L))⁻¹ ∈ z.A := by
    have h := (hz.const ((m.factorial : F))⁻¹).1
    rwa [map_inv₀, map_natCast] at h
  rw [absDef_358, MvPolynomial.smul_eq_C_mul]
  exact mul_mem (mvpoly_poly_mem_lem_192 hfac) (h_step_hyp_28920 m)

private lemma core_arithmetic_eq_of_inj_lem_68 (hq : ∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) (hn : SchemesCurvesNs390 𝓑 q)
    (hz : ArtinGaloisStruct94 P z (Sum.elim q Empty.elim))
    (T : P.L →+* PowerSeries (MvPolynomial 𝓑.WittSubspaceNs16 P.L))
    (hT : ∀ f m, PowerSeries.coeff m (T f) = absDef_358 P f m) :
    ∃ T' : z.A →+* PowerSeries (MvPolynomial 𝓑.WittSubspaceNs16 z.A), ∀ f : z.A,
      PowerSeries.map (MvPolynomial.map z.A.subtype) (T' f) = T f := by
  classical
  set Φ : PowerSeries (MvPolynomial 𝓑.WittSubspaceNs16 z.A) →+* PowerSeries (MvPolynomial 𝓑.WittSubspaceNs16 P.L) :=
    PowerSeries.map (MvPolynomial.map z.A.subtype)
  have hinj : Function.Injective Φ :=
    PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
  have hrange : ∀ f : z.A, (T.comp z.A.subtype) f ∈ Φ.range := by
    intro f
    have hm : ∀ m, absDef_358 P f m ∈ mvpolyPolyDef_1258 z := witt_subspace_mem_of_supp_lem hq hn hz f.2
    refine ⟨PowerSeries.mk fun m => (hm m).choose, ?_⟩
    ext m : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, (hm m).choose_spec]
    exact (hT f m).symm
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hinj)
  refine ⟨e.symm.toRingHom.comp ((T.comp z.A.subtype).codRestrict Φ.range hrange), fun f => ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply ⟨_, hrange f⟩)
  rw [RingEquiv.ofLeftInverse_apply] at h
  exact h

end Flow

theorem artin_galois_eq_lem_8090 : IsMvpolyPolyCoeffExistsPred14 := by
  intro hT F K _ _ _ _ 𝓑 y H q P z hq hn hz v
  obtain ⟨⟨T, h_mem_hyp_1064, h_step_hyp_26526⟩, -⟩ := hT F K 𝓑 Empty P
  obtain ⟨T', hT'⟩ := core_arithmetic_eq_of_inj_lem_68 hq hn hz T h_mem_hyp_1064
  set ev : MvPolynomial 𝓑.WittSubspaceNs16 z.A →+* AlgebraicClosure F :=
    MvPolynomial.eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp z.φ) v
  refine ⟨(PowerSeries.map ev).comp T', fun f m => ?_, fun f => ?_⟩
  · rw [RingHom.comp_apply, PowerSeries.coeff_map, ← h_mem_hyp_1064, ← hT', PowerSeries.coeff_map,
      mvpoly_poly_eq_lem_254]
    rfl
  · have hfl : ∀ a, cont_has_deriv_mem_of_compact_lem P a (f : P.L) ∈ z.A := fun a => matrix_linear_mem_lem_1344 hq hn hz a f.2
    refine ⟨hfl, ?_⟩
    have h_deriv_hyp_26 : ∀ g, PowerSeries.derivative (R := MvPolynomial 𝓑.WittSubspaceNs16 P.L) (T g) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T (cont_has_deriv_mem_of_compact_lem P a g) := h_step_hyp_26526
    have hinj : Function.Injective (PowerSeries.map
        (MvPolynomial.map (σ := 𝓑.WittSubspaceNs16) z.A.subtype)) :=
      PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
    have hpre : PowerSeries.derivative (R := MvPolynomial 𝓑.WittSubspaceNs16 z.A) (T' f) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T' ⟨_, hfl a⟩ := by
      apply hinj
      rw [deriv_eq_lem_346, hT', h_deriv_hyp_26, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, PowerSeries.map_C, MvPolynomial.map_X, hT']
    rw [RingHom.comp_apply, ← deriv_eq_lem_346, hpre, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, PowerSeries.map_C, RingHom.comp_apply]
    simp [ev]

end Corollaries.Curves
