module
public import Proofs.ArtinGalois.AbelianHeightsMatrix540
public import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

theorem diff_eq_of_mvpoly_poly_lem_4 {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ι → E → ℂ) (hf : ∀ c, Differentiable ℂ (f c)) (P : MvPolynomial ι ℂ) :
    Differentiable ℂ fun t => eval (fun c => f c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using differentiable_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p c hp => simp only [map_mul, eval_X]; exact hp.mul (hf c)

theorem schemes_curves_eq_zero_of_mvpoly_poly_lem_22 (h_step_hyp_45128 : IsDiffMatrixEqPred2)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ)
    {V : Set (Fin g → ℂ)} (hV : IsOpen V) (coeff_ne_zero_of_val_lem : V.Nonempty)
    (h0 : ∀ z ∈ V, eval (fun c => matrixDef_362 M τ z c) P = 0) (z : Fin g → ℂ) :
    eval (fun c => matrixDef_362 M τ z c) P = 0 := by
  obtain ⟨z₀, hz₀⟩ := coeff_ne_zero_of_val_lem
  set φ : ℂ → ℂ := fun t => eval (fun c => matrixDef_362 M τ (z₀ + t • (z - z₀)) c) P with hφ
  have hd : Differentiable ℂ φ :=
    diff_eq_of_mvpoly_poly_lem_4 (fun c t => matrixDef_362 M τ (z₀ + t • (z - z₀)) c)
      (fun c => h_step_hyp_45128 g M τ hτ c z₀ (z - z₀)) P
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : φ =ᶠ[nhds 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ nhds (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) matrix_linear_eq_of_mvpoly_poly_lem_12 (Set.mem_univ 1)
  simpa [hφ] using this

theorem schemes_curves_eq_of_mvpoly_poly_lem_86 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => matrixDef_362 M τ z c) P z =
      eval (fun c => matrixDef_362 M τ z c) (map i P) := by
  rw [eval_map]
  change Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z (eval₂Hom _ _ P) = _
  rw [MvPolynomial.map_eval₂Hom]
  rfl

theorem schemes_curves_iff_of_mvpoly_poly_lem_10 {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    P ∈ mvpolyPolyIdealDef_176 L i τ M ↔ ∀ z, eval (fun c => matrixDef_362 M τ z c) (map i P) = 0 := by
  rw [mvpolyPolyIdealDef_176, RingHom.mem_ker, funext_iff]
  simp only [schemes_curves_eq_of_mvpoly_poly_lem_86, Pi.zero_apply]

theorem schemes_curves_mem_of_mvpoly_poly_lem_20 (h_step_hyp_45128 : IsDiffMatrixEqPred2) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V)
    (coeff_ne_zero_of_val_lem : V.Nonempty) (h0 : ∀ z ∈ V, eval (fun c => matrixDef_362 M τ z c) (map i P) = 0) :
    P ∈ mvpolyPolyIdealDef_176 L i τ M :=
  (schemes_curves_iff_of_mvpoly_poly_lem_10 i τ P).2 (schemes_curves_eq_zero_of_mvpoly_poly_lem_22 h_step_hyp_45128 hτ _ hV coeff_ne_zero_of_val_lem h0)

section Cone

variable (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M)

abbrev MvpolyPolyPrimeStruct36 [(mvpolyPolyIdealDef_176 L i τ M).IsPrime] : Type :=
  FractionRing (MvPolynomial (CoreArithmeticNs3768 g M) L ⧸ mvpolyPolyIdealDef_176 L i τ M)

def mvpolyPolyPrimeDef_18 [(mvpolyPolyIdealDef_176 L i τ M).IsPrime] :
    MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] MvpolyPolyPrimeStruct36 M L i τ :=
  (IsScalarTower.toAlgHom L (MvPolynomial (CoreArithmeticNs3768 g M) L ⧸ mvpolyPolyIdealDef_176 L i τ M)
    (MvpolyPolyPrimeStruct36 M L i τ)).comp (Ideal.Quotient.mkₐ L (mvpolyPolyIdealDef_176 L i τ M))

theorem schemes_curves_prop_of_prime_lem_4 [(mvpolyPolyIdealDef_176 L i τ M).IsPrime] :
    IsMvpolyPolyPropPred40 L i τ M (MvpolyPolyPrimeStruct36 M L i τ) (mvpolyPolyPrimeDef_18 M L i τ) := by
  ext P
  simp only [RingHom.mem_ker, mvpolyPolyPrimeDef_18, AlgHom.coe_comp, Function.comp_apply,
    IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem schemes_curves_eq_of_mvpoly_poly_lem_56 [(mvpolyPolyIdealDef_176 L i τ M).IsPrime] (h_step_hyp_45128 : IsDiffMatrixEqPred2)
    (hτ : Siegel τ) (P Q : MvPolynomial (CoreArithmeticNs3768 g M) L) {V : Set (Fin g → ℂ)}
    (hV : IsOpen V) (coeff_ne_zero_of_val_lem : V.Nonempty)
    (h : ∀ z ∈ V, eval (fun c => matrixDef_362 M τ z c) (map i P) =
      eval (fun c => matrixDef_362 M τ z c) (map i Q)) :
    mvpolyPolyPrimeDef_18 M L i τ P = mvpolyPolyPrimeDef_18 M L i τ Q := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
  change P - Q ∈ RingHom.ker (mvpolyPolyPrimeDef_18 M L i τ).toRingHom
  rw [show RingHom.ker (mvpolyPolyPrimeDef_18 M L i τ).toRingHom = mvpolyPolyIdealDef_176 L i τ M from
    schemes_curves_prop_of_prime_lem_4 M L i τ]
  exact schemes_curves_mem_of_mvpoly_poly_lem_20 h_step_hyp_45128 i hτ _ hV coeff_ne_zero_of_val_lem fun z hz => by simp [h z hz]

end Cone


open CategoryTheory AlgebraicGeometry

namespace AbelianVariety

private lemma schemes_curves_eq_of_scheme_lem_626 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    sectionValue P U' (Y.presheaf.map (homOfLE hle).op s) = sectionValue P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  rw [sectionValue, sectionValue, dif_pos h, dif_pos h']
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma schemes_curves_eq_of_scheme_lem_878 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    sectionValue P U (s + s') = sectionValue P U s + sectionValue P U s' := by
  simp only [sectionValue, dif_pos h, map_add]

private lemma schemes_curves_eq_of_scheme_lem_534 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    sectionValue P U (s * s') = sectionValue P U s * sectionValue P U s' := by
  simp only [sectionValue, dif_pos h, map_mul]

variable {F : Type} [Field F] (A : AbelianVariety F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.points_2 σ)

private lemma schemes_curves_nonempty_lem {U U' : A.toOver.left.Opens} (hU : Nonempty (U : Set A.toOver.left))
    (hU' : Nonempty (U' : Set A.toOver.left)) :
    Nonempty ((U ⊓ U' : A.toOver.left.Opens) : Set A.toOver.left) := by
  obtain ⟨⟨x, hx⟩⟩ := hU
  obtain ⟨⟨x', hx'⟩⟩ := hU'
  obtain ⟨y, hy, hy'⟩ := nonempty_preirreducible_inter U.isOpen U'.isOpen ⟨x, hx⟩ ⟨x', hx'⟩
  exact ⟨⟨y, hy, hy'⟩⟩

theorem SchemesCurvesConeNs.mono {f : A.SchemesCurvesStruct8} {h : (Fin n → ℂ) → ℂ} {V V' : Set (Fin n → ℂ)}
    (hf : A.SchemesCurvesConeNs ψ f h V) (hV : V' ⊆ V) : A.SchemesCurvesConeNs ψ f h V' := by
  obtain ⟨U, hU, s, hs, core_arithmetic_eq_lem_15176⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => core_arithmetic_eq_lem_15176 z (hV hz)⟩

private lemma SchemesCurvesConeNs.schemes_curves_prop_lem_8 {f f' : A.SchemesCurvesStruct8} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.SchemesCurvesConeNs ψ f h V) (hf' : A.SchemesCurvesConeNs ψ f' h' V)
    (op : ∀ W : A.toOver.left.Opens, Γ(A.toOver.left, W) → Γ(A.toOver.left, W) →
      Γ(A.toOver.left, W))
    (convex_measure_prop_lem_346 : ℂ → ℂ → ℂ) (opf : A.SchemesCurvesStruct8 → A.SchemesCurvesStruct8 → A.SchemesCurvesStruct8)
    (h_step_hyp_46676 : ∀ (W : A.toOver.left.Opens) [Nonempty W] (s s' : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom (op W s s') =
        opf ((A.toOver.left.germToFunctionField W).hom s)
          ((A.toOver.left.germToFunctionField W).hom s'))
    (zmodDef_48 : ∀ (W : A.toOver.left.Opens) (P : Spec (.of ℂ) ⟶ A.toOver.left), ⊤ ≤ P ⁻¹ᵁ W →
      ∀ s s' : Γ(A.toOver.left, W),
        sectionValue P W (op W s s') = convex_measure_prop_lem_346 (sectionValue P W s) (sectionValue P W s')) :
    A.SchemesCurvesConeNs ψ (opf f f') (fun z => convex_measure_prop_lem_346 (h z) (h' z)) V := by
  obtain ⟨U, hU, s, hs, core_arithmetic_eq_lem_15176⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  obtain ⟨x⟩ := A.schemes_curves_nonempty_lem hU hU'
  refine ⟨U ⊓ U', ⟨⟨x.1, x.2⟩⟩, op _ (A.toOver.left.presheaf.map (homOfLE inf_le_left).op s)
    (A.toOver.left.presheaf.map (homOfLE inf_le_right).op s'), ?_, fun z hz => ?_⟩
  · rw [h_step_hyp_46676, ← hs, ← hs']
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
  · have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(core_arithmetic_eq_lem_15176 z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨h3, ?_⟩
    show convex_measure_prop_lem_346 (h z) (h' z) = _
    rw [zmodDef_48 _ _ h3, schemes_curves_eq_of_scheme_lem_626 _ _ _ h3, schemes_curves_eq_of_scheme_lem_626 _ _ _ h3, (core_arithmetic_eq_lem_15176 z hz).2,
      (hv' z hz).2]

theorem SchemesCurvesConeNs.add {f f' : A.SchemesCurvesStruct8} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.SchemesCurvesConeNs ψ f h V) (hf' : A.SchemesCurvesConeNs ψ f' h' V) :
    A.SchemesCurvesConeNs ψ (f + f') (h + h') V :=
  hf.schemes_curves_prop_lem_8 A ψ hf' (fun _ => (· + ·)) (· + ·) (· + ·) (fun _ _ _ _ => map_add _ _ _)
    fun _ P hP s s' => schemes_curves_eq_of_scheme_lem_878 P hP s s'

theorem SchemesCurvesConeNs.mul {f f' : A.SchemesCurvesStruct8} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.SchemesCurvesConeNs ψ f h V) (hf' : A.SchemesCurvesConeNs ψ f' h' V) :
    A.SchemesCurvesConeNs ψ (f * f') (h * h') V :=
  hf.schemes_curves_prop_lem_8 A ψ hf' (fun _ => (· * ·)) (· * ·) (· * ·) (fun _ _ _ _ => map_mul _ _ _)
    fun _ P hP s s' => schemes_curves_eq_of_scheme_lem_534 P hP s s'

theorem schemes_curves_eq_lem_2124 (k : F) (V : Set (Fin n → ℂ)) :
    A.SchemesCurvesConeNs ψ (algebraMap F A.SchemesCurvesStruct8 k) (fun _ => σ k) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv k), rfl,
    fun z _ => ⟨fun _ _ => trivial, ?_⟩⟩
  have hw : (Additive.toMul (ψ z)).left ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ) :=
    Over.w (Additive.toMul (ψ z))
  have htop : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  rw [sectionValue, dif_pos htop]
  have key : ∀ (Q : Spec (.of ℂ) ⟶ Spec (.of F)) (e : ⊤ ≤ Q ⁻¹ᵁ ⊤),
      Q = Spec.map (CommRingCat.ofHom σ) →
      (Scheme.ΓSpecIso (.of ℂ)).hom (Q.appLE ⊤ ⊤ e ((Scheme.ΓSpecIso (.of F)).inv k)) = σ k := by
    rintro Q e rfl
    rw [show (Spec.map (CommRingCat.ofHom σ)).appLE ⊤ ⊤ e =
      (Spec.map (CommRingCat.ofHom σ)).appTop from Scheme.Hom.appLE_eq_app _]
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    simp
  show σ k = _
  rw [← key _ (fun _ _ => trivial) hw]
  congr 1

theorem SchemesCurvesConeNs.convex_measure_mem_lem_14 {f : A.SchemesCurvesStruct8} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.SchemesCurvesConeNs ψ f h V) (hf' : A.SchemesCurvesConeNs ψ f h' V) : ∀ z ∈ V, h z = h' z := by
  obtain ⟨U, hU, s, hs, core_arithmetic_eq_lem_15176⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  intro z hz
  obtain ⟨x⟩ := A.schemes_curves_nonempty_lem hU hU'
  have inj := @Scheme.germToFunctionField_injective _ _ (U ⊓ U') ⟨⟨x.1, x.2⟩⟩
  have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
    fun y hy => ⟨(core_arithmetic_eq_lem_15176 z hz).1 hy, (hv' z hz).1 hy⟩
  have hres : A.toOver.left.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op s =
      A.toOver.left.presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op s' := by
    apply inj
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
    exact hs.trans hs'.symm
  rw [(core_arithmetic_eq_lem_15176 z hz).2, (hv' z hz).2, ← schemes_curves_eq_of_scheme_lem_626 _ inf_le_left s h3,
    ← schemes_curves_eq_of_scheme_lem_626 _ inf_le_right s' h3, hres]

theorem SchemesCurvesConeNs.congr {f : A.SchemesCurvesStruct8} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.SchemesCurvesConeNs ψ f h V) (hh : ∀ z ∈ V, h z = h' z) : A.SchemesCurvesConeNs ψ f h' V := by
  obtain ⟨U, hU, s, hs, core_arithmetic_eq_lem_15176⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => ⟨(core_arithmetic_eq_lem_15176 z hz).1, (hh z hz).symm.trans (core_arithmetic_eq_lem_15176 z hz).2⟩⟩

theorem sum_eq_lem_2094 {m : ℕ} (c : Fin m → F) (f : Fin m → A.SchemesCurvesStruct8)
    (h : Fin m → (Fin n → ℂ) → ℂ) {V : Set (Fin n → ℂ)}
    (hf : ∀ k, A.SchemesCurvesConeNs ψ (f k) (h k) V) :
    A.SchemesCurvesConeNs ψ (∑ k, algebraMap F A.SchemesCurvesStruct8 (c k) * f k)
      (fun z => ∑ k, σ (c k) * h k z) V := by
  suffices ∀ s : Finset (Fin m), A.SchemesCurvesConeNs ψ (∑ k ∈ s, algebraMap F A.SchemesCurvesStruct8 (c k) * f k)
      (fun z => ∑ k ∈ s, σ (c k) * h k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using A.schemes_curves_eq_lem_2124 ψ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((A.schemes_curves_eq_lem_2124 ψ (c k) V).mul A ψ (hf k)).add A ψ ih).congr A ψ ?_
    intro z _
    simp [Finset.sum_insert hk]

end AbelianVariety

section h_step_hyp_51008

variable {L : Type} [Field L]

def mvpolyPolyDef_142 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) : ℂ :=
  eval (fun c => matrixDef_362 M τ z c) (map i P)

variable {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}

@[simp] theorem schemes_curves_eq_of_mvpoly_poly_lem_144 (P Q : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    mvpolyPolyDef_142 i τ M (P * Q) z = mvpolyPolyDef_142 i τ M P z * mvpolyPolyDef_142 i τ M Q z := by
  simp [mvpolyPolyDef_142]

@[simp] theorem schemes_curves_eq_of_mvpoly_poly_lem_124 (P Q : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    mvpolyPolyDef_142 i τ M (P + Q) z = mvpolyPolyDef_142 i τ M P z + mvpolyPolyDef_142 i τ M Q z := by
  simp [mvpolyPolyDef_142]

@[simp] theorem mvpoly_poly_eq_lem_1128 (a : L) (z : Fin g → ℂ) :
    mvpolyPolyDef_142 i τ M (C a : MvPolynomial (CoreArithmeticNs3768 g M) L) z = i a := by
  simp [mvpolyPolyDef_142]

@[simp] theorem mvpoly_poly_eq_lem_194 (z : Fin g → ℂ) :
    mvpolyPolyDef_142 i τ M (1 : MvPolynomial (CoreArithmeticNs3768 g M) L) z = 1 := by
  simp [mvpolyPolyDef_142]

@[simp] theorem mvpoly_poly_eq_lem_2434 (c : CoreArithmeticNs3768 g M) (z : Fin g → ℂ) :
    mvpolyPolyDef_142 i τ M (X c : MvPolynomial (CoreArithmeticNs3768 g M) L) z = matrixDef_362 M τ z c := by
  simp [mvpolyPolyDef_142]

variable [(mvpolyPolyIdealDef_176 L i τ M).IsPrime]

theorem schemes_curves_eq_lem_3860 :
    RingHom.ker (mvpolyPolyPrimeDef_18 M L i τ) = mvpolyPolyIdealDef_176 L i τ M :=
  schemes_curves_prop_of_prime_lem_4 M L i τ

theorem schemes_curves_ne_zero_of_mvpoly_poly_lem_4 {Q : MvPolynomial (CoreArithmeticNs3768 g M) L} {z : Fin g → ℂ}
    (hz : mvpolyPolyDef_142 i τ M Q z ≠ 0) : mvpolyPolyPrimeDef_18 M L i τ Q ≠ 0 := by
  intro h0
  have hmem : Q ∈ mvpolyPolyIdealDef_176 L i τ M := by
    rw [← schemes_curves_eq_lem_3860]
    exact RingHom.mem_ker.2 h0
  exact hz ((schemes_curves_iff_of_mvpoly_poly_lem_10 i τ Q).1 hmem z)

private lemma schemes_curves_eq_of_mvpoly_poly_lem_76 {P Q : MvPolynomial (CoreArithmeticNs3768 g M) L}
    (h : mvpolyPolyPrimeDef_18 M L i τ P = mvpolyPolyPrimeDef_18 M L i τ Q) (z : Fin g → ℂ) :
    mvpolyPolyDef_142 i τ M P z = mvpolyPolyDef_142 i τ M Q z := by
  have hmem : P - Q ∈ mvpolyPolyIdealDef_176 L i τ M := by
    rw [← schemes_curves_eq_lem_3860, RingHom.mem_ker, map_sub, h, sub_self]
  have := (schemes_curves_iff_of_mvpoly_poly_lem_10 i τ _).1 hmem z
  rw [map_sub, eval_sub, sub_eq_zero] at this
  exact this

variable (i τ M) in
def SchemesCurvesConeNs2 (x : MvpolyPolyPrimeStruct36 M L i τ) (w : (Fin g → ℂ) → ℂ) (V : Set (Fin g → ℂ)) :
    Prop :=
  ∃ P Q : MvPolynomial (CoreArithmeticNs3768 g M) L,
    x = mvpolyPolyPrimeDef_18 M L i τ P / mvpolyPolyPrimeDef_18 M L i τ Q ∧
      ∀ z ∈ V, mvpolyPolyDef_142 i τ M Q z ≠ 0 ∧ w z = mvpolyPolyDef_142 i τ M P z / mvpolyPolyDef_142 i τ M Q z

variable {x x' : MvpolyPolyPrimeStruct36 M L i τ} {w w' : (Fin g → ℂ) → ℂ} {V V' : Set (Fin g → ℂ)}

theorem SchemesCurvesConeNs2.mono (hx : SchemesCurvesConeNs2 M i τ x w V) (h : V' ⊆ V) :
    SchemesCurvesConeNs2 M i τ x w V' := by
  obtain ⟨P, Q, hx, core_arithmetic_eq_lem_15176⟩ := hx
  exact ⟨P, Q, hx, fun z hz => core_arithmetic_eq_lem_15176 z (h hz)⟩

theorem SchemesCurvesConeNs2.congr (hx : SchemesCurvesConeNs2 M i τ x w V) (h : ∀ z ∈ V, w z = w' z) :
    SchemesCurvesConeNs2 M i τ x w' V := by
  obtain ⟨P, Q, hx, core_arithmetic_eq_lem_15176⟩ := hx
  exact ⟨P, Q, hx, fun z hz => ⟨(core_arithmetic_eq_lem_15176 z hz).1, (h z hz).symm.trans (core_arithmetic_eq_lem_15176 z hz).2⟩⟩

theorem SchemesCurvesConeNs2.eq (h_step_hyp_45128 : IsDiffMatrixEqPred2) (hτ : Siegel τ) (hV : IsOpen V)
    (coeff_ne_zero_of_val_lem : V.Nonempty) (hx : SchemesCurvesConeNs2 M i τ x w V) (hx' : SchemesCurvesConeNs2 M i τ x' w V) :
    x = x' := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := coeff_ne_zero_of_val_lem
  have hQ := schemes_curves_ne_zero_of_mvpoly_poly_lem_4 (hPQ z₀ hz₀).1
  have hQ' := schemes_curves_ne_zero_of_mvpoly_poly_lem_4 (hPQ' z₀ hz₀).1
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul]
  refine schemes_curves_eq_of_mvpoly_poly_lem_56 M L i τ h_step_hyp_45128 hτ _ _ hV ⟨z₀, hz₀⟩ fun z hz => ?_
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_eq_hyp_8490, h2'⟩ := hPQ' z hz
  have := h2.symm.trans h2'
  rw [div_eq_div_iff h1 h_eq_hyp_8490] at this
  simpa [mvpolyPolyDef_142] using this

theorem SchemesCurvesConeNs2.schemes_curves_mem_lem_6 (hx : SchemesCurvesConeNs2 M i τ x w V)
    (hx' : SchemesCurvesConeNs2 M i τ x w' V) : ∀ z ∈ V, w z = w' z := by
  obtain ⟨P, Q, hx, hPQ⟩ := hx
  obtain ⟨P', Q', hx', hPQ'⟩ := hx'
  intro z hz
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_eq_hyp_8490, h2'⟩ := hPQ' z hz
  have hQ := schemes_curves_ne_zero_of_mvpoly_poly_lem_4 h1
  have hQ' := schemes_curves_ne_zero_of_mvpoly_poly_lem_4 h_eq_hyp_8490
  have heq : mvpolyPolyPrimeDef_18 M L i τ (P * Q') = mvpolyPolyPrimeDef_18 M L i τ (P' * Q) := by
    rw [map_mul, map_mul, ← div_eq_div_iff hQ hQ', ← hx, ← hx']
  have := schemes_curves_eq_of_mvpoly_poly_lem_76 heq z
  rw [schemes_curves_eq_of_mvpoly_poly_lem_144, schemes_curves_eq_of_mvpoly_poly_lem_144] at this
  rw [h2, h2', div_eq_div_iff h1 h_eq_hyp_8490, this]

variable (i τ M) in
theorem schemes_curves_eq_lem_2254 (a : L) (V : Set (Fin g → ℂ)) :
    SchemesCurvesConeNs2 M i τ (algebraMap L _ a) (fun _ => i a) V :=
  ⟨C a, 1, by rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes],
    fun z _ => by simp⟩

theorem SchemesCurvesConeNs2.add (coeff_ne_zero_of_val_lem : V.Nonempty) (hx : SchemesCurvesConeNs2 M i τ x w V)
    (hx' : SchemesCurvesConeNs2 M i τ x' w' V) : SchemesCurvesConeNs2 M i τ (x + x') (w + w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := coeff_ne_zero_of_val_lem
  have hQ := schemes_curves_ne_zero_of_mvpoly_poly_lem_4 (hPQ z₀ hz₀).1
  have hQ' := schemes_curves_ne_zero_of_mvpoly_poly_lem_4 (hPQ' z₀ hz₀).1
  refine ⟨P * Q' + Q * P', Q * Q', by rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul],
    fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_eq_hyp_8490, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, h_eq_hyp_8490], ?_⟩
  rw [Pi.add_apply, h2, h2', div_add_div _ _ h1 h_eq_hyp_8490]
  simp

theorem SchemesCurvesConeNs2.mul (hx : SchemesCurvesConeNs2 M i τ x w V)
    (hx' : SchemesCurvesConeNs2 M i τ x' w' V) : SchemesCurvesConeNs2 M i τ (x * x') (w * w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  refine ⟨P * P', Q * Q', by rw [div_mul_div_comm, map_mul, map_mul], fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_eq_hyp_8490, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, h_eq_hyp_8490], ?_⟩
  rw [Pi.mul_apply, h2, h2', div_mul_div_comm]
  simp

theorem sum_eq_lem_1602 (coeff_ne_zero_of_val_lem : V.Nonempty) {m : ℕ} (a : Fin m → L)
    (x : Fin m → MvpolyPolyPrimeStruct36 M L i τ) (w : Fin m → (Fin g → ℂ) → ℂ)
    (hx : ∀ k, SchemesCurvesConeNs2 M i τ (x k) (w k) V) :
    SchemesCurvesConeNs2 M i τ (∑ k, algebraMap L _ (a k) * x k) (fun z => ∑ k, i (a k) * w k z) V := by
  suffices ∀ s : Finset (Fin m), SchemesCurvesConeNs2 M i τ (∑ k ∈ s, algebraMap L _ (a k) * x k)
      (fun z => ∑ k ∈ s, i (a k) * w k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using schemes_curves_eq_lem_2254 M i τ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((schemes_curves_eq_lem_2254 M i τ (a k) V).mul (hx k)).add coeff_ne_zero_of_val_lem ih).congr ?_
    intro z _
    simp [Finset.sum_insert hk]

end h_step_hyp_51008

end Arithmetic2.AbelianHeights
