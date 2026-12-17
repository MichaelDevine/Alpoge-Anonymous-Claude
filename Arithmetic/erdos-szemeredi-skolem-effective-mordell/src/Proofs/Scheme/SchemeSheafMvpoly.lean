module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly7
public import Proofs.Measure.MeasurableMeasureIntegralLe7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

theorem complex_deriv_of_mvpoly_lem_3 {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ι → E → ℂ) (hf : ∀ c, Differentiable ℂ (f c)) (P : MvPolynomial ι ℂ) :
    Differentiable ℂ fun t => eval (fun c => f c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using differentiable_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p c hp => simp only [map_mul, eval_X]; exact hp.mul (hf c)

theorem eval_eq_zero_of_mvpoly_matrix_lem_6 (h_step_39849 : matrixComplexDerivDef_22)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (P : MvPolynomial (aux_sym_10374 g M) ℂ)
    {V : Set (Fin g → ℂ)} (hV : IsOpen V) (aux_sym_8036 : V.Nonempty)
    (h0 : ∀ z ∈ V, eval (fun c => aux_sym_3667 M τ z c) P = 0) (z : Fin g → ℂ) :
    eval (fun c => aux_sym_3667 M τ z c) P = 0 := by
  obtain ⟨z₀, hz₀⟩ := aux_sym_8036
  set φ : ℂ → ℂ := fun t => eval (fun c => aux_sym_3667 M τ (z₀ + t • (z - z₀)) c) P with hφ
  have hd : Differentiable ℂ φ :=
    complex_deriv_of_mvpoly_lem_3 (fun c t => aux_sym_3667 M τ (z₀ + t • (z - z₀)) c)
      (fun c => h_step_39849 g M τ hτ c z₀ (z - z₀)) P
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have aux_sym_398 : φ =ᶠ[nhds 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ nhds (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) aux_sym_398 (Set.mem_univ 1)
  simpa [hφ] using this

theorem complex_eval_of_mvpoly_lem_8 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => aux_sym_3667 M τ z c) P z =
      eval (fun c => aux_sym_3667 M τ z c) (map i P) := by
  rw [eval_map]
  change Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z (eval₂Hom _ _ P) = _
  rw [MvPolynomial.map_eval₂Hom]
  rfl

theorem eval_iff_of_mvpoly_lem_6 {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (aux_sym_10374 g M) L) :
    P ∈ mvpolyMatrixIdealDef_10 L i τ M ↔ ∀ z, eval (fun c => aux_sym_3667 M τ z c) (map i P) = 0 := by
  rw [mvpolyMatrixIdealDef_10, RingHom.mem_ker, funext_iff]
  simp only [complex_eval_of_mvpoly_lem_8, Pi.zero_apply]

theorem mem_of_mvpoly_matrix_lem_6 (h_step_39849 : matrixComplexDerivDef_22) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (P : MvPolynomial (aux_sym_10374 g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V)
    (aux_sym_8036 : V.Nonempty) (h0 : ∀ z ∈ V, eval (fun c => aux_sym_3667 M τ z c) (map i P) = 0) :
    P ∈ mvpolyMatrixIdealDef_10 L i τ M :=
  (eval_iff_of_mvpoly_lem_6 i τ P).2 (eval_eq_zero_of_mvpoly_matrix_lem_6 h_step_39849 hτ _ hV aux_sym_8036 h0)

section Cone

variable (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M)

abbrev mvpolyLocalizationDef_5 [(mvpolyMatrixIdealDef_10 L i τ M).IsPrime] : Type :=
  FractionRing (MvPolynomial (aux_sym_10374 g M) L ⧸ mvpolyMatrixIdealDef_10 L i τ M)

def mvpolyIdealAlgHomDef_15 [(mvpolyMatrixIdealDef_10 L i τ M).IsPrime] :
    MvPolynomial (aux_sym_10374 g M) L →ₐ[L] mvpolyLocalizationDef_5 M L i τ :=
  (IsScalarTower.toAlgHom L (MvPolynomial (aux_sym_10374 g M) L ⧸ mvpolyMatrixIdealDef_10 L i τ M)
    (mvpolyLocalizationDef_5 M L i τ)).comp (Ideal.Quotient.mkₐ L (mvpolyMatrixIdealDef_10 L i τ M))

theorem aux_lem_32904 [(mvpolyMatrixIdealDef_10 L i τ M).IsPrime] :
    mvpolyMatrixRingHomDef_8 L i τ M (mvpolyLocalizationDef_5 M L i τ) (mvpolyIdealAlgHomDef_15 M L i τ) := by
  ext P
  simp only [RingHom.mem_ker, mvpolyIdealAlgHomDef_15, AlgHom.coe_comp, Function.comp_apply,
    IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem eq_of_mvpoly_complex_lem_18 [(mvpolyMatrixIdealDef_10 L i τ M).IsPrime] (h_step_39849 : matrixComplexDerivDef_22)
    (hτ : AuxNs1421 τ) (P Q : MvPolynomial (aux_sym_10374 g M) L) {V : Set (Fin g → ℂ)}
    (hV : IsOpen V) (aux_sym_8036 : V.Nonempty)
    (h : ∀ z ∈ V, eval (fun c => aux_sym_3667 M τ z c) (map i P) =
      eval (fun c => aux_sym_3667 M τ z c) (map i Q)) :
    mvpolyIdealAlgHomDef_15 M L i τ P = mvpolyIdealAlgHomDef_15 M L i τ Q := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
  change P - Q ∈ RingHom.ker (mvpolyIdealAlgHomDef_15 M L i τ).toRingHom
  rw [show RingHom.ker (mvpolyIdealAlgHomDef_15 M L i τ).toRingHom = mvpolyMatrixIdealDef_10 L i τ M from
    aux_lem_32904 M L i τ]
  exact mem_of_mvpoly_matrix_lem_6 h_step_39849 i hτ _ hV aux_sym_8036 fun z hz => by simp [h z hz]

end Cone


open CategoryTheory AlgebraicGeometry

namespace AuxNs6036

private lemma eq_of_scheme_lem_292 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    aux_sym_3936 P U' (Y.presheaf.map (homOfLE hle).op s) = aux_sym_3936 P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  rw [aux_sym_3936, aux_sym_3936, dif_pos h, dif_pos h']
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma eq_of_scheme_lem_397 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    aux_sym_3936 P U (s + s') = aux_sym_3936 P U s + aux_sym_3936 P U s' := by
  simp only [aux_sym_3936, dif_pos h, map_add]

private lemma eq_of_scheme_lem_244 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    aux_sym_3936 P U (s * s') = aux_sym_3936 P U s * aux_sym_3936 P U s' := by
  simp only [aux_sym_3936, dif_pos h, map_mul]

variable {F : Type} [Field F] (A : AuxNs6036 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.aux_decl_252 σ)

private lemma aux_nonempty_lem_18 {U U' : A.toOver.left.Opens} (hU : Nonempty (U : Set A.toOver.left))
    (hU' : Nonempty (U' : Set A.toOver.left)) :
    Nonempty ((U ⊓ U' : A.toOver.left.Opens) : Set A.toOver.left) := by
  obtain ⟨⟨x, hx⟩⟩ := hU
  obtain ⟨⟨x', hx'⟩⟩ := hU'
  obtain ⟨y, hy, hy'⟩ := nonempty_preirreducible_inter U.isOpen U'.isOpen ⟨x, hx⟩ ⟨x', hx'⟩
  exact ⟨⟨y, hy, hy'⟩⟩

theorem AuxNs5367.mono {f : A.auxDef_212} {h : (Fin n → ℂ) → ℂ} {V V' : Set (Fin n → ℂ)}
    (hf : A.AuxNs5367 ψ f h V) (hV : V' ⊆ V) : A.AuxNs5367 ψ f h V' := by
  obtain ⟨U, hU, s, hs, aux_sym_6589⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => aux_sym_6589 z (hV hz)⟩

private lemma AuxNs5367.aux_decl_119 {f f' : A.auxDef_212} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.AuxNs5367 ψ f h V) (hf' : A.AuxNs5367 ψ f' h' V)
    (op : ∀ W : A.toOver.left.Opens, Γ(A.toOver.left, W) → Γ(A.toOver.left, W) →
      Γ(A.toOver.left, W))
    (aux_sym_2215 : ℂ → ℂ → ℂ) (opf : A.auxDef_212 → A.auxDef_212 → A.auxDef_212)
    (h_step_41252 : ∀ (W : A.toOver.left.Opens) [Nonempty W] (s s' : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom (op W s s') =
        opf ((A.toOver.left.germToFunctionField W).hom s)
          ((A.toOver.left.germToFunctionField W).hom s'))
    (aux_sym_1515 : ∀ (W : A.toOver.left.Opens) (P : Spec (.of ℂ) ⟶ A.toOver.left), ⊤ ≤ P ⁻¹ᵁ W →
      ∀ s s' : Γ(A.toOver.left, W),
        aux_sym_3936 P W (op W s s') = aux_sym_2215 (aux_sym_3936 P W s) (aux_sym_3936 P W s')) :
    A.AuxNs5367 ψ (opf f f') (fun z => aux_sym_2215 (h z) (h' z)) V := by
  obtain ⟨U, hU, s, hs, aux_sym_6589⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  obtain ⟨x⟩ := A.aux_nonempty_lem_18 hU hU'
  refine ⟨U ⊓ U', ⟨⟨x.1, x.2⟩⟩, op _ (A.toOver.left.presheaf.map (homOfLE inf_le_left).op s)
    (A.toOver.left.presheaf.map (homOfLE inf_le_right).op s'), ?_, fun z hz => ?_⟩
  · rw [h_step_41252, ← hs, ← hs']
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
  · have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(aux_sym_6589 z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨h3, ?_⟩
    show aux_sym_2215 (h z) (h' z) = _
    rw [aux_sym_1515 _ _ h3, eq_of_scheme_lem_292 _ _ _ h3, eq_of_scheme_lem_292 _ _ _ h3, (aux_sym_6589 z hz).2,
      (hv' z hz).2]

theorem AuxNs5367.add {f f' : A.auxDef_212} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.AuxNs5367 ψ f h V) (hf' : A.AuxNs5367 ψ f' h' V) :
    A.AuxNs5367 ψ (f + f') (h + h') V :=
  hf.aux_decl_119 A ψ hf' (fun _ => (· + ·)) (· + ·) (· + ·) (fun _ _ _ _ => map_add _ _ _)
    fun _ P hP s s' => eq_of_scheme_lem_397 P hP s s'

theorem AuxNs5367.mul {f f' : A.auxDef_212} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.AuxNs5367 ψ f h V) (hf' : A.AuxNs5367 ψ f' h' V) :
    A.AuxNs5367 ψ (f * f') (h * h') V :=
  hf.aux_decl_119 A ψ hf' (fun _ => (· * ·)) (· * ·) (· * ·) (fun _ _ _ _ => map_mul _ _ _)
    fun _ P hP s s' => eq_of_scheme_lem_244 P hP s s'

theorem alg_hom_of_complex_lem (k : F) (V : Set (Fin n → ℂ)) :
    A.AuxNs5367 ψ (algebraMap F A.auxDef_212 k) (fun _ => σ k) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv k), rfl,
    fun z _ => ⟨fun _ _ => trivial, ?_⟩⟩
  have hw : (Additive.toMul (ψ z)).left ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ) :=
    Over.w (Additive.toMul (ψ z))
  have htop : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  rw [aux_sym_3936, dif_pos htop]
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

theorem AuxNs5367.aux_lem_392 {f : A.auxDef_212} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.AuxNs5367 ψ f h V) (hf' : A.AuxNs5367 ψ f h' V) : ∀ z ∈ V, h z = h' z := by
  obtain ⟨U, hU, s, hs, aux_sym_6589⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  intro z hz
  obtain ⟨x⟩ := A.aux_nonempty_lem_18 hU hU'
  have inj := @Scheme.germToFunctionField_injective _ _ (U ⊓ U') ⟨⟨x.1, x.2⟩⟩
  have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
    fun y hy => ⟨(aux_sym_6589 z hz).1 hy, (hv' z hz).1 hy⟩
  have hres : A.toOver.left.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op s =
      A.toOver.left.presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op s' := by
    apply inj
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
    exact hs.trans hs'.symm
  rw [(aux_sym_6589 z hz).2, (hv' z hz).2, ← eq_of_scheme_lem_292 _ inf_le_left s h3,
    ← eq_of_scheme_lem_292 _ inf_le_right s' h3, hres]

theorem AuxNs5367.congr {f : A.auxDef_212} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.AuxNs5367 ψ f h V) (hh : ∀ z ∈ V, h z = h' z) : A.AuxNs5367 ψ f h' V := by
  obtain ⟨U, hU, s, hs, aux_sym_6589⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => ⟨(aux_sym_6589 z hz).1, (hh z hz).symm.trans (aux_sym_6589 z hz).2⟩⟩

theorem sum_of_complex_lem_33 {m : ℕ} (c : Fin m → F) (f : Fin m → A.auxDef_212)
    (h : Fin m → (Fin n → ℂ) → ℂ) {V : Set (Fin n → ℂ)}
    (hf : ∀ k, A.AuxNs5367 ψ (f k) (h k) V) :
    A.AuxNs5367 ψ (∑ k, algebraMap F A.auxDef_212 (c k) * f k)
      (fun z => ∑ k, σ (c k) * h k z) V := by
  suffices ∀ s : Finset (Fin m), A.AuxNs5367 ψ (∑ k ∈ s, algebraMap F A.auxDef_212 (c k) * f k)
      (fun z => ∑ k ∈ s, σ (c k) * h k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using A.alg_hom_of_complex_lem ψ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((A.alg_hom_of_complex_lem ψ (c k) V).mul A ψ (hf k)).add A ψ ih).congr A ψ ?_
    intro z _
    simp [Finset.sum_insert hk]

end AuxNs6036

section h_step_45171

variable {L : Type} [Field L]

def mvpolyMatrixRingHomDef_5 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) : ℂ :=
  eval (fun c => aux_sym_3667 M τ z c) (map i P)

variable {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}

@[simp] theorem eq_of_mvpoly_complex_lem_46 (P Q : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_5 i τ M (P * Q) z = mvpolyMatrixRingHomDef_5 i τ M P z * mvpolyMatrixRingHomDef_5 i τ M Q z := by
  simp [mvpolyMatrixRingHomDef_5]

@[simp] theorem eq_of_mvpoly_complex_lem_36 (P Q : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_5 i τ M (P + Q) z = mvpolyMatrixRingHomDef_5 i τ M P z + mvpolyMatrixRingHomDef_5 i τ M Q z := by
  simp [mvpolyMatrixRingHomDef_5]

@[simp] theorem mvpoly_eq_of_complex_lem_7 (a : L) (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_5 i τ M (C a : MvPolynomial (aux_sym_10374 g M) L) z = i a := by
  simp [mvpolyMatrixRingHomDef_5]

@[simp] theorem mvpoly_eq_of_complex_lem (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_5 i τ M (1 : MvPolynomial (aux_sym_10374 g M) L) z = 1 := by
  simp [mvpolyMatrixRingHomDef_5]

@[simp] theorem mvpoly_eq_of_complex_lem_14 (c : aux_sym_10374 g M) (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_5 i τ M (X c : MvPolynomial (aux_sym_10374 g M) L) z = aux_sym_3667 M τ z c := by
  simp [mvpolyMatrixRingHomDef_5]

variable [(mvpolyMatrixIdealDef_10 L i τ M).IsPrime]

theorem ring_hom_eq_lem_97 :
    RingHom.ker (mvpolyIdealAlgHomDef_15 M L i τ) = mvpolyMatrixIdealDef_10 L i τ M :=
  aux_lem_32904 M L i τ

theorem ne_zero_of_mvpoly_complex_lem_8 {Q : MvPolynomial (aux_sym_10374 g M) L} {z : Fin g → ℂ}
    (hz : mvpolyMatrixRingHomDef_5 i τ M Q z ≠ 0) : mvpolyIdealAlgHomDef_15 M L i τ Q ≠ 0 := by
  intro h0
  have hmem : Q ∈ mvpolyMatrixIdealDef_10 L i τ M := by
    rw [← ring_hom_eq_lem_97]
    exact RingHom.mem_ker.2 h0
  exact hz ((eval_iff_of_mvpoly_lem_6 i τ Q).1 hmem z)

private lemma eq_of_mvpoly_complex_lem_24 {P Q : MvPolynomial (aux_sym_10374 g M) L}
    (h : mvpolyIdealAlgHomDef_15 M L i τ P = mvpolyIdealAlgHomDef_15 M L i τ Q) (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_5 i τ M P z = mvpolyMatrixRingHomDef_5 i τ M Q z := by
  have hmem : P - Q ∈ mvpolyMatrixIdealDef_10 L i τ M := by
    rw [← ring_hom_eq_lem_97, RingHom.mem_ker, map_sub, h, sub_self]
  have := (eval_iff_of_mvpoly_lem_6 i τ _).1 hmem z
  rw [map_sub, eval_sub, sub_eq_zero] at this
  exact this

variable (i τ M) in
def AuxNs6841 (x : mvpolyLocalizationDef_5 M L i τ) (w : (Fin g → ℂ) → ℂ) (V : Set (Fin g → ℂ)) :
    Prop :=
  ∃ P Q : MvPolynomial (aux_sym_10374 g M) L,
    x = mvpolyIdealAlgHomDef_15 M L i τ P / mvpolyIdealAlgHomDef_15 M L i τ Q ∧
      ∀ z ∈ V, mvpolyMatrixRingHomDef_5 i τ M Q z ≠ 0 ∧ w z = mvpolyMatrixRingHomDef_5 i τ M P z / mvpolyMatrixRingHomDef_5 i τ M Q z

variable {x x' : mvpolyLocalizationDef_5 M L i τ} {w w' : (Fin g → ℂ) → ℂ} {V V' : Set (Fin g → ℂ)}

theorem AuxNs6841.mono (hx : AuxNs6841 M i τ x w V) (h : V' ⊆ V) :
    AuxNs6841 M i τ x w V' := by
  obtain ⟨P, Q, hx, aux_sym_6589⟩ := hx
  exact ⟨P, Q, hx, fun z hz => aux_sym_6589 z (h hz)⟩

theorem AuxNs6841.congr (hx : AuxNs6841 M i τ x w V) (h : ∀ z ∈ V, w z = w' z) :
    AuxNs6841 M i τ x w' V := by
  obtain ⟨P, Q, hx, aux_sym_6589⟩ := hx
  exact ⟨P, Q, hx, fun z hz => ⟨(aux_sym_6589 z hz).1, (h z hz).symm.trans (aux_sym_6589 z hz).2⟩⟩

theorem AuxNs6841.eq (h_step_39849 : matrixComplexDerivDef_22) (hτ : AuxNs1421 τ) (hV : IsOpen V)
    (aux_sym_8036 : V.Nonempty) (hx : AuxNs6841 M i τ x w V) (hx' : AuxNs6841 M i τ x' w V) :
    x = x' := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := aux_sym_8036
  have hQ := ne_zero_of_mvpoly_complex_lem_8 (hPQ z₀ hz₀).1
  have hQ' := ne_zero_of_mvpoly_complex_lem_8 (hPQ' z₀ hz₀).1
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul]
  refine eq_of_mvpoly_complex_lem_18 M L i τ h_step_39849 hτ _ _ hV ⟨z₀, hz₀⟩ fun z hz => ?_
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_step_48525, h2'⟩ := hPQ' z hz
  have := h2.symm.trans h2'
  rw [div_eq_div_iff h1 h_step_48525] at this
  simpa [mvpolyMatrixRingHomDef_5] using this

theorem AuxNs6841.aux_eq_lem_68 (hx : AuxNs6841 M i τ x w V)
    (hx' : AuxNs6841 M i τ x w' V) : ∀ z ∈ V, w z = w' z := by
  obtain ⟨P, Q, hx, hPQ⟩ := hx
  obtain ⟨P', Q', hx', hPQ'⟩ := hx'
  intro z hz
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_step_48525, h2'⟩ := hPQ' z hz
  have hQ := ne_zero_of_mvpoly_complex_lem_8 h1
  have hQ' := ne_zero_of_mvpoly_complex_lem_8 h_step_48525
  have heq : mvpolyIdealAlgHomDef_15 M L i τ (P * Q') = mvpolyIdealAlgHomDef_15 M L i τ (P' * Q) := by
    rw [map_mul, map_mul, ← div_eq_div_iff hQ hQ', ← hx, ← hx']
  have := eq_of_mvpoly_complex_lem_24 heq z
  rw [eq_of_mvpoly_complex_lem_46, eq_of_mvpoly_complex_lem_46] at this
  rw [h2, h2', div_eq_div_iff h1 h_step_48525, this]

variable (i τ M) in
theorem alg_hom_of_complex_lem_2 (a : L) (V : Set (Fin g → ℂ)) :
    AuxNs6841 M i τ (algebraMap L _ a) (fun _ => i a) V :=
  ⟨C a, 1, by rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes],
    fun z _ => by simp⟩

theorem AuxNs6841.add (aux_sym_8036 : V.Nonempty) (hx : AuxNs6841 M i τ x w V)
    (hx' : AuxNs6841 M i τ x' w' V) : AuxNs6841 M i τ (x + x') (w + w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := aux_sym_8036
  have hQ := ne_zero_of_mvpoly_complex_lem_8 (hPQ z₀ hz₀).1
  have hQ' := ne_zero_of_mvpoly_complex_lem_8 (hPQ' z₀ hz₀).1
  refine ⟨P * Q' + Q * P', Q * Q', by rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul],
    fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_step_48525, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, h_step_48525], ?_⟩
  rw [Pi.add_apply, h2, h2', div_add_div _ _ h1 h_step_48525]
  simp

theorem AuxNs6841.mul (hx : AuxNs6841 M i τ x w V)
    (hx' : AuxNs6841 M i τ x' w' V) : AuxNs6841 M i τ (x * x') (w * w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  refine ⟨P * P', Q * Q', by rw [div_mul_div_comm, map_mul, map_mul], fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_step_48525, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, h_step_48525], ?_⟩
  rw [Pi.mul_apply, h2, h2', div_mul_div_comm]
  simp

theorem alg_hom_sum_of_complex_lem (aux_sym_8036 : V.Nonempty) {m : ℕ} (a : Fin m → L)
    (x : Fin m → mvpolyLocalizationDef_5 M L i τ) (w : Fin m → (Fin g → ℂ) → ℂ)
    (hx : ∀ k, AuxNs6841 M i τ (x k) (w k) V) :
    AuxNs6841 M i τ (∑ k, algebraMap L _ (a k) * x k) (fun z => ∑ k, i (a k) * w k z) V := by
  suffices ∀ s : Finset (Fin m), AuxNs6841 M i τ (∑ k ∈ s, algebraMap L _ (a k) * x k)
      (fun z => ∑ k ∈ s, i (a k) * w k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using alg_hom_of_complex_lem_2 M i τ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((alg_hom_of_complex_lem_2 M i τ (a k) V).mul (hx k)).add aux_sym_8036 ih).congr ?_
    intro z _
    simp [Finset.sum_insert hk]

end h_step_45171

end aux_sym_5167.aux_sym_6953
