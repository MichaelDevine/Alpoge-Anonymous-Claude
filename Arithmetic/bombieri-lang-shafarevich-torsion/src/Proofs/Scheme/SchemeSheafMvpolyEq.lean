module
public import Proofs.Galois.GaloisIntermediateFieldNumberField4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly7
public import Proofs.Measure.MeasurableMeasureIntegralLe7
public import Proofs.Measure.MeasureIntegrableIntegralLe11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace AuxNs6036

variable {F : Type} [Field F] (A : AuxNs6036 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.aux_decl_252 σ)

private lemma eq_of_scheme_lem_292 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    aux_sym_3936 P U' (Y.presheaf.map (homOfLE hle).op s) = aux_sym_3936 P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  unfold aux_sym_3936
  simp only [h, h', ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma eq_of_scheme_lem_244 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    aux_sym_3936 P U (s * s') = aux_sym_3936 P U s * aux_sym_3936 P U s' := by
  unfold aux_sym_3936
  split_ifs <;> simp

private lemma eq_of_scheme_lem_397 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    aux_sym_3936 P U (s + s') = aux_sym_3936 P U s + aux_sym_3936 P U s' := by
  unfold aux_sym_3936
  split_ifs <;> simp

private lemma eq_zero_of_scheme_lem_12 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) : aux_sym_3936 P U 0 = 0 := by
  unfold aux_sym_3936
  split_ifs <;> simp

private lemma aux_nonempty_lem_18 (U U' : A.toOver.left.Opens) [hU : Nonempty U] [hU' : Nonempty U'] :
    Nonempty (U ⊓ U' : A.toOver.left.Opens) := by
  obtain ⟨x, -, hx, hx'⟩ := (PreirreducibleSpace.isPreirreducible_univ (X := A.toOver.left))
    U U' U.isOpen U'.isOpen ⟨hU.some.1, trivial, hU.some.2⟩ ⟨hU'.some.1, trivial, hU'.some.2⟩
  exact ⟨⟨x, hx, hx'⟩⟩

private lemma of_complex_lem_76 {f f' : A.auxDef_212} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.AuxNs5367 ψ f h V) (hf' : A.AuxNs5367 ψ f' h' V) :
    A.AuxNs5367 ψ (f * f') (fun z => h z * h' z) V := by
  obtain ⟨U, hU, s, hs, aux_sym_6589⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.aux_nonempty_lem_18 U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s *
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_mul, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(aux_sym_6589 z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z * h' z = _
    rw [eq_of_scheme_lem_244, eq_of_scheme_lem_292 _ _ _ hle, eq_of_scheme_lem_292 _ _ _ hle, (aux_sym_6589 z hz).2,
      (hv' z hz).2]

private lemma of_complex_lem_313 {f f' : A.auxDef_212} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.AuxNs5367 ψ f h V) (hf' : A.AuxNs5367 ψ f' h' V) :
    A.AuxNs5367 ψ (f + f') (fun z => h z + h' z) V := by
  obtain ⟨U, hU, s, hs, aux_sym_6589⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.aux_nonempty_lem_18 U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s +
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_add, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(aux_sym_6589 z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z + h' z = _
    rw [eq_of_scheme_lem_397, eq_of_scheme_lem_292 _ _ _ hle, eq_of_scheme_lem_292 _ _ _ hle, (aux_sym_6589 z hz).2,
      (hv' z hz).2]

private lemma scheme_eq_of_complex_lem (P : Spec (.of ℂ) ⟶ A.toOver.left)
    (hP : P ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ)) (a : F) :
    aux_sym_3936 P ⊤ (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)) = σ a := by
  have ht : ⊤ ≤ P ⁻¹ᵁ ⊤ := by simp
  unfold aux_sym_3936
  simp only [ht, ↓reduceDIte]
  have e : P.appLE ⊤ ⊤ ht = P.appTop := P.appLE_eq_app
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫ P.appTop ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom = CommRingCat.ofHom σ := by
    rw [← Category.assoc A.toOver.hom.appTop, ← Scheme.Hom.comp_appTop, hP,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rw [e]
  have := congrArg (fun φ => φ.hom a) key
  simpa using this

private lemma alg_hom_of_complex_lem (a : F) (V : Set (Fin n → ℂ)) :
    A.AuxNs5367 ψ (algebraMap F A.auxDef_212 a) (fun _ => σ a) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a), rfl,
    fun z _ => ⟨le_top, ?_⟩⟩
  exact (A.scheme_eq_of_complex_lem _ (Over.w (Additive.toMul (ψ z))) a).symm

private lemma AuxNs5367.aux_eq_zero_lem_13 {h : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.AuxNs5367 ψ 0 h V) : ∀ z ∈ V, h z = 0 := by
  obtain ⟨U, hU, s, hs, aux_sym_6589⟩ := hf
  have hs0 : s = 0 := A.toOver.left.germToFunctionField_injective U (by rw [hs, map_zero])
  intro z hz
  rw [(aux_sym_6589 z hz).2, hs0, eq_zero_of_scheme_lem_12]

end AuxNs6036

section Combination

variable {F : Type} [Field F] (A : AuxNs6036 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.aux_decl_252 σ) {L : Type} [Field L] [Algebra F L] (i : L →+* ℂ) {d : ℕ}
  (b : Module.Basis (Fin d) F L) (V : Set (Fin n → ℂ))

private def AuxNs970 (φ : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ (f : Fin d → A.auxDef_212) (h : Fin d → (Fin n → ℂ) → ℂ),
    (∀ l, A.AuxNs5367 ψ (f l) (h l) V) ∧ ∀ z ∈ V, φ z = ∑ l, i (b l) * h l z

variable {A ψ i b V}

private lemma AuxNs970.congr {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : AuxNs970 A ψ i b V φ) (he : ∀ z ∈ V, φ z = φ' z) :
    AuxNs970 A ψ i b V φ' := by
  obtain ⟨f, h, hf, hφ⟩ := hφ
  exact ⟨f, h, hf, fun z hz => (he z hz).symm.trans (hφ z hz)⟩

private lemma of_alg_hom_complex_lem_18 (hσ : i.comp (algebraMap F L) = σ) {f : A.auxDef_212}
    {h : (Fin n → ℂ) → ℂ} (hf : A.AuxNs5367 ψ f h V) (a : L) :
    AuxNs970 A ψ i b V fun z => i a * h z := by
  refine ⟨fun l => algebraMap F _ (b.repr a l) * f, fun l z => σ (b.repr a l) * h z,
    fun l => A.of_complex_lem_76 ψ (A.alg_hom_of_complex_lem ψ _ V) hf, fun z _ => ?_⟩
  dsimp only
  conv_lhs => rw [← b.sum_repr a]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, map_mul, ← hσ, RingHom.comp_apply]
  ring

private lemma AuxNs970.add {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : AuxNs970 A ψ i b V φ) (hφ' : AuxNs970 A ψ i b V φ') :
    AuxNs970 A ψ i b V fun z => φ z + φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', aux_sym_7719⟩ := hφ'
  refine ⟨fun l => f l + f' l, fun l z => h l z + h' l z,
    fun l => A.of_complex_lem_313 ψ (hf l) (hf' l), fun z hz => ?_⟩
  dsimp only
  rw [he z hz, aux_sym_7719 z hz, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma aux_lem_25934 : AuxNs970 A ψ i b V fun _ => 0 := by
  have h0 := A.alg_hom_of_complex_lem ψ (0 : F) V
  rw [map_zero, map_zero] at h0
  exact ⟨fun _ => 0, fun _ _ => 0, fun _ => h0, fun z _ => by simp⟩

private lemma sum_mem_of_complex_finset_lem_22 {ι : Type} (s : Finset ι) {φ : ι → (Fin n → ℂ) → ℂ}
    (hφ : ∀ k ∈ s, AuxNs970 A ψ i b V (φ k)) :
    AuxNs970 A ψ i b V fun z => ∑ k ∈ s, φ k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_25934
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hφ k (Finset.mem_insert_of_mem hk))

private lemma AuxNs970.mul (hσ : i.comp (algebraMap F L) = σ)
    {φ φ' : (Fin n → ℂ) → ℂ} (hφ : AuxNs970 A ψ i b V φ)
    (hφ' : AuxNs970 A ψ i b V φ') :
    AuxNs970 A ψ i b V fun z => φ z * φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', aux_sym_7719⟩ := hφ'
  have hs : AuxNs970 A ψ i b V
      fun z => ∑ l, ∑ l', i (b l * b l') * (h l z * h' l' z) :=
    sum_mem_of_complex_finset_lem_22 _ fun l _ => sum_mem_of_complex_finset_lem_22 _ fun l' _ =>
      of_alg_hom_complex_lem_18 hσ (A.of_complex_lem_76 ψ (hf l) (hf' l')) _
  refine hs.congr fun z hz => ?_
  rw [he z hz, aux_sym_7719 z hz, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by rw [map_mul]; ring

private lemma of_alg_hom_complex_lem_12 (hσ : i.comp (algebraMap F L) = σ)
    {f : A.auxDef_212} {h : (Fin n → ℂ) → ℂ} (hf : A.AuxNs5367 ψ f h V) :
    AuxNs970 A ψ i b V h :=
  (of_alg_hom_complex_lem_18 hσ hf 1).congr fun z _ => by simp

private lemma of_alg_hom_lem_77 (hσ : i.comp (algebraMap F L) = σ) (a : L) :
    AuxNs970 A ψ i b V fun _ => i a := by
  have h1 := A.alg_hom_of_complex_lem ψ (1 : F) V
  rw [map_one, map_one] at h1
  exact (of_alg_hom_complex_lem_18 hσ h1 a).congr fun z _ => by simp

private lemma eval_of_mvpoly_alg_hom_lem (hσ : i.comp (algebraMap F L) = σ) {ι : Type}
    {r : ι → (Fin n → ℂ) → ℂ} (hr : ∀ c, AuxNs970 A ψ i b V (r c))
    (Q : MvPolynomial ι L) :
    AuxNs970 A ψ i b V fun z => eval₂ i (fun c => r c z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using of_alg_hom_lem_77 hσ a
  | add p q hp hq => simpa [eval₂_add] using hp.add hq
  | mul_X p c hp => simpa [eval₂_mul] using hp.mul hσ (hr c)

end Combination

section Theta

variable {g M : ℕ}

private lemma complex_eval_of_mvpoly_lem_13 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => aux_sym_3667 M τ z c) P z =
      eval₂ i (fun c => aux_sym_3667 M τ z c) P := by
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => aux_sym_3667 M τ z c) P
  exact h

private lemma eval_iff_of_mvpoly_lem_6 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (aux_sym_10374 g M) L) :
    P ∈ mvpolyMatrixIdealDef_10 L i τ M ↔ ∀ z, eval₂ i (fun c => aux_sym_3667 M τ z c) P = 0 := by
  rw [mvpolyMatrixIdealDef_10, RingHom.mem_ker, funext_iff]
  simp only [complex_eval_of_mvpoly_lem_13, Pi.zero_apply]

private lemma complex_deriv_of_mvpoly_lem_2 {ι L : Type} [Field L] (i : L →+* ℂ) {r : ι → ℂ → ℂ}
    (hr : ∀ c, Differentiable ℂ (r c)) (Q : MvPolynomial ι L) :
    Differentiable ℂ fun t => eval₂ i (fun c => r c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact differentiable_const (i a)
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hr c)

private lemma eval_eq_zero_of_mvpoly_matrix_lem (h_step_39849 : matrixComplexDerivDef_22) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (Q : MvPolynomial (aux_sym_10374 g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V) {z₀ : Fin g → ℂ}
    (hz₀ : z₀ ∈ V) (h0 : ∀ z ∈ V, eval₂ i (fun c => aux_sym_3667 M τ z c) Q = 0)
    (w : Fin g → ℂ) : eval₂ i (fun c => aux_sym_3667 M τ w c) Q = 0 := by
  set φ : ℂ → ℂ := fun t => eval₂ i (fun c => aux_sym_3667 M τ (z₀ + t • (w - z₀)) c) Q
  have hφ : Differentiable ℂ φ :=
    complex_deriv_of_mvpoly_lem_2 i (fun c => h_step_39849 g M τ hτ c z₀ (w - z₀)) Q
  have h_step_30518 : Filter.Tendsto (fun t : ℂ => z₀ + t • (w - z₀)) (nhds 0) (nhds z₀) := by
    have hc : Continuous fun t : ℂ => z₀ + t • (w - z₀) := by fun_prop
    simpa using hc.tendsto 0
  have aux_sym_398 : φ =ᶠ[nhds 0] 0 :=
    (h_step_30518.eventually (hV.mem_nhds hz₀)).mono fun t ht => h0 _ ht
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hφ.analyticAt t
  have hon := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) aux_sym_398 (Set.mem_univ 1)
  simpa [φ] using hon

private lemma eval_eq_of_ring_hom_lem_6 {ι L : Type} [Field L] (i : L →+* ℂ)
    {Q : MvPolynomial ι L} {e : ℕ} (hQ : Q.IsHomogeneous e) (a : ℂ) (x : ι → ℂ) :
    eval₂ i (fun c => a * x c) Q = a ^ e * eval₂ i x Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have aux_sym_8921 : ∑ c ∈ m.support, m c = e := by
    have := hQ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl fun c _ => mul_pow a (x c) (m c), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private lemma eq_of_matrix_complex_lem_253 (hg : g = 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : aux_sym_10374 g M) : aux_sym_3667 M τ z c = 1 := by
  subst hg
  simp [aux_sym_3667, dotProduct, tsum_fintype]

end Theta

private lemma mvpoly_lin_indep_ne_zero_lem {ι L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial ι ℂ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (Q : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L c) ∧
      (∀ k α, (Q k).coeff α ≠ 0 → P.coeff α ≠ 0) ∧ P = ∑ k, C (c k) * map i (Q k) := by
  classical
  let _ := i.toAlgebra
  set W : Submodule L ℂ := Submodule.span L ((fun α => P.coeff α) '' (↑P.support : Set (ι →₀ ℕ)))
  have : FiniteDimensional L W :=
    FiniteDimensional.span_of_finite L (P.support.finite_toSet.image _)
  have hmem : ∀ α, P.coeff α ∈ W := by
    intro α
    by_cases h : P.coeff α = 0
    · rw [h]; exact W.zero_mem
    · exact Submodule.subset_span ⟨α, by simpa [mem_support_iff] using h, rfl⟩
  set c := Module.finBasis L W
  set κ : (ι →₀ ℕ) → Fin (Module.finrank L W) → L := fun α => c.repr ⟨P.coeff α, hmem α⟩
  have hκ : ∀ α k, κ α k ≠ 0 → P.coeff α ≠ 0 := by
    intro α k h hc
    apply h
    have h0 : (⟨P.coeff α, hmem α⟩ : W) = 0 := Subtype.ext hc
    simp [κ, h0]
  set Q : Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun k => ∑ α ∈ P.support, monomial α (κ α k)
  have hQ : ∀ k β, (Q k).coeff β = κ β k := by
    intro k β
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hκ β k (Ne.symm h'))
  refine ⟨Module.finrank L W, fun k => c k, Q, ?_, ?_, ?_⟩
  · exact c.linearIndependent.map' W.subtype W.ker_subtype
  · intro k α h
    rw [hQ] at h
    exact hκ α k h
  · ext α
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map]
    have hs := congrArg Subtype.val (c.sum_repr ⟨P.coeff α, hmem α⟩)
    rw [Submodule.coe_sum] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Submodule.coe_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm, hQ]

private lemma of_lin_indep_ring_hom_lem_4 {F L : Type} [Field F] [Field L] [Algebra F L]
    (i : L →+* ℂ) {σ : F →+* ℂ} (hσ : i.comp (algebraMap F L) = σ) {d m : ℕ}
    (b : Module.Basis (Fin d) F L) {c : Fin m → ℂ}
    (hc : letI := i.toAlgebra; LinearIndependent L c) :
    letI := σ.toAlgebra; LinearIndependent F fun p : Fin d × Fin m => i (b p.1) * c p.2 := by
  let _ := i.toAlgebra
  let _ := σ.toAlgebra
  have : IsScalarTower F L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [RingHom.algebraMap_toAlgebra, ← hσ, RingHom.comp_apply]
  have h := linearIndependent_smul b.linearIndependent hc
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h

private lemma AuxNs6036.AuxNs5367.mono {F : Type} [Field F] {A : AuxNs6036 F}
    {σ : F →+* ℂ} {n : ℕ} {ψ : (Fin n → ℂ) → A.aux_decl_252 σ} {f : A.auxDef_212}
    {h : (Fin n → ℂ) → ℂ} {V W : Set (Fin n → ℂ)} (hf : A.AuxNs5367 ψ f h V) (hW : W ⊆ V) :
    A.AuxNs5367 ψ f h W := by
  obtain ⟨U, hU, s, hs, aux_sym_6589⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => aux_sym_6589 z (hW hz)⟩

private lemma aux_subset_lem_93 {ι E : Type} [TopologicalSpace E] [Finite ι]
    (D : ι → Set E → Prop) (hmono : ∀ c V W, W ⊆ V → D c V → D c W)
    (hex : ∀ c V₀, IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ D c V)
    {V₀ : Set E} (h_step_47763 : IsOpen V₀) (aux_sym_8036 : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c, D c V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c ∈ s, D c V by
    obtain ⟨V, h1, h2, h3, h4⟩ := h Finset.univ
    exact ⟨V, h1, h2, h3, fun c => h4 c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨V₀, subset_rfl, h_step_47763, aux_sym_8036, by simp⟩
  | insert a s ha ih =>
    obtain ⟨V, hV, hVo, h_step_30291, hD⟩ := ih
    obtain ⟨W, hW, h_step_51250, h_step_19053, h_step_47264⟩ := hex a V hVo h_step_30291
    refine ⟨W, hW.trans hV, h_step_51250, h_step_19053, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact h_step_47264
    · exact hmono c V W hW (hD c hc)

private lemma mvpoly_ideal_mem_of_matrix_lem {F : Type} [Field F] {A : AuxNs6036 F} {σ : F →+* ℂ}
    {ψ : (Fin A.dim → ℂ) → A.aux_decl_252 σ} {L : Type} [Field L] [Algebra F L] {i : L →+* ℂ}
    (hσ : i.comp (algebraMap F L) = σ) {d : ℕ} {b : Module.Basis (Fin d) F L} {M : ℕ}
    (hM : 0 < M) {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ} (h_step_54887 : AuxNs1421 Ω)
    (h_step_39849 : matrixComplexDerivDef_22)
    (hdisj : ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.auxDef_212)
      (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) → (∀ k, A.AuxNs5367 ψ (f k) (h k) V) →
      (∀ z ∈ V, ∑ k, c k * h k z = 0) → ∀ k, f k = 0)
    {V : Set (Fin A.dim → ℂ)} (hVo : IsOpen V) (h_step_30291 : V.Nonempty)
    (hr : ∀ c, AuxNs970 A ψ i b V fun z => matrixComplexDef_113 hM Ω c z)
    {P : MvPolynomial (aux_sym_10374 A.dim M) ℂ} (hP : P ∈ mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) Ω M)
    (w : (Fin A.dim → ℂ) → ℂ) (hw : ∀ z ∈ V, w z ≠ 0)
    (aux_sym_3318 : ∀ Q : MvPolynomial (aux_sym_10374 A.dim M) L, (∀ α, Q.coeff α ≠ 0 → P.coeff α ≠ 0) →
      ∀ z ∈ V, eval₂ i (fun c => aux_sym_3667 M Ω z c) Q =
        w z * eval₂ i (fun c => matrixComplexDef_113 hM Ω c z) Q) :
    P ∈ Ideal.map (MvPolynomial.map i) (mvpolyMatrixIdealDef_10 L i Ω M) := by
  obtain ⟨m, c, Q, hc, hsupp, h_step_44488⟩ := mvpoly_lin_indep_ne_zero_lem i P
  have h_step_50466 : ∀ k, AuxNs970 A ψ i b V
      fun z => eval₂ i (fun c => matrixComplexDef_113 hM Ω c z) (Q k) :=
    fun k => eval_of_mvpoly_alg_hom_lem hσ hr (Q k)
  choose G H hGH h_step_29811 using h_step_50466
  have h_step_29811 : ∀ k, ∀ z ∈ V, eval₂ i (fun c => matrixComplexDef_113 hM Ω c z) (Q k) =
      ∑ l, i (b l) * H k l z := h_step_29811
  have hrel : ∀ z, ∑ k, c k * eval₂ i (fun c => aux_sym_3667 M Ω z c) (Q k) = 0 := by
    intro z
    have h := (eval_iff_of_mvpoly_lem_6 _ _ _).1 hP z
    rw [h_step_44488] at h
    simpa [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map] using h
  have hsum : ∀ z ∈ V, ∑ p : Fin d × Fin m, i (b p.1) * c p.2 * H p.2 p.1 z = 0 := by
    intro z hz
    have h1 : ∑ k, c k * (w z * ∑ l, i (b l) * H k l z) = 0 := by
      rw [← hrel z]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [aux_sym_3318 (Q k) (hsupp k) z hz, h_step_29811 k z hz]
    have h2 : w z * ∑ k, c k * ∑ l, i (b l) * H k l z = 0 := by
      rw [Finset.mul_sum, ← h1]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 := (mul_eq_zero.mp h2).resolve_left (hw z hz)
    rw [← h3, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have aux_sym_6647 : ∀ k l, G k l = 0 := by
    intro k l
    let _ := σ.toAlgebra
    have aux_sym_8385 := (of_lin_indep_ring_hom_lem_4 i hσ b hc).comp _ finProdFinEquiv.symm.injective
    have := hdisj (d * m) (fun j => i (b (finProdFinEquiv.symm j).1) * c (finProdFinEquiv.symm j).2)
      (fun j => G (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)
      (fun j => H (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1) V hVo h_step_30291 aux_sym_8385
      (fun j => hGH _ _)
      (fun z hz => (finProdFinEquiv.symm.sum_comp
        (fun p => i (b p.1) * c p.2 * H p.2 p.1 z)).trans (hsum z hz))
      (finProdFinEquiv (l, k))
    simpa using this
  have h_step_17180 : ∀ k, ∀ z ∈ V, eval₂ i (fun c => aux_sym_3667 M Ω z c) (Q k) = 0 := by
    intro k z hz
    rw [aux_sym_3318 (Q k) (hsupp k) z hz, h_step_29811 k z hz]
    have hH : ∀ l, H k l z = 0 := fun l =>
      AuxNs6036.AuxNs5367.aux_eq_zero_lem_13 A ψ (aux_sym_6647 k l ▸ hGH k l) z hz
    simp [hH]
  obtain ⟨z₀, hz₀⟩ := h_step_30291
  have hQ : ∀ k, Q k ∈ mvpolyMatrixIdealDef_10 L i Ω M := fun k =>
    (eval_iff_of_mvpoly_lem_6 _ _ _).2 (eval_eq_zero_of_mvpoly_matrix_lem h_step_39849 i h_step_54887 (Q k) hVo hz₀ (h_step_17180 k))
  rw [h_step_44488]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hQ k))

public theorem aux_lem_977 : auxDef_6417 := by
  intro h_step_39849 hhom h_step_27226 aux_sym_8683 _ M hM h_step_21241 K _ A σ Ω U t u N h_step_54887 hA L _ _ _ j i y hσ hy h_step_44887
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap, eval_iff_of_mvpoly_lem_6]
    rw [eval_iff_of_mvpoly_lem_6] at hP
    intro z
    simpa [eval₂_map] using hP z
  · intro P hP
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have hcont : Continuous fun z => aux_sym_3667 M Ω z (aux_sym_5276 hM) :=
      (MeasurableMeasureNs59.complex_deriv_lem_25 h_step_54887.2 _).continuous
    obtain ⟨z₁, hz₁⟩ := aux_lem_32920 A.dim M Ω h_step_54887 (aux_sym_5276 hM)
    have h_step_47763 : IsOpen {z | aux_sym_3667 M Ω z (aux_sym_5276 hM) ≠ 0} :=
      isOpen_ne_fun hcont continuous_const
    obtain ⟨V, h_step_24279, hVo, h_step_30291, hD⟩ := aux_subset_lem_93
      (fun c V => ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.auxDef_212)
        (h : Fin n → (Fin A.dim → ℂ) → ℂ), (∀ k, A.AuxNs5367 (A.aux_sym_7692 u N M) (f k) (h k) V) ∧
        ∀ z ∈ V, matrixComplexDef_113 hM Ω c z = ∑ k, i (a k) * h k z)
      (fun c V W hW ⟨n, a, f, h, hf, he⟩ =>
        ⟨n, a, f, h, fun k => (hf k).mono hW, fun z hz => he z (hW hz)⟩)
      (fun c V₀ ho aux_sym_8036 => by
        obtain ⟨n, a, f, aux_sym_3246⟩ := aux_sym_8683 M hM h_step_21241 K A σ Ω U t u N h_step_54887 hA L j i y hσ hy h_step_44887 c
        obtain ⟨h, V, hV, hVo, h_step_30291, hf, he⟩ := aux_sym_3246 V₀ ho aux_sym_8036
        exact ⟨V, hV, hVo, h_step_30291, n, a, f, h, hf, he⟩)
      h_step_47763 ⟨z₁, hz₁⟩
    have hr : ∀ c, AuxNs970 A (A.aux_sym_7692 u N M) i (Module.finBasis K L) V
        fun z => matrixComplexDef_113 hM Ω c z := by
      intro c
      obtain ⟨n, a, f, h, hf, he⟩ := hD c
      exact (sum_mem_of_complex_finset_lem_22 Finset.univ fun k _ =>
        of_alg_hom_complex_lem_18 hσ (hf k) (a k)).congr fun z hz => (he z hz).symm
    have hdisj := (h_step_27226 _ A σ U t u N M hM hA.1 hA.2.1).2.2
    have hθ : ∀ z ∈ V, aux_sym_3667 M Ω z (aux_sym_5276 hM) ≠ 0 := fun z hz => h_step_24279 hz
    rcases Nat.eq_zero_or_pos A.dim with hg | hg
    · refine mvpoly_ideal_mem_of_matrix_lem hσ hM h_step_54887 h_step_39849 hdisj hVo h_step_30291 hr hP (fun _ => 1)
        (fun _ _ => one_ne_zero) fun Q _ z _ => ?_
      simp only [matrixComplexDef_113, eq_of_matrix_complex_lem_253 hg, div_one, one_mul]
    · rw [← sum_homogeneousComponent P]
      refine Ideal.sum_mem _ fun e _ => ?_
      refine mvpoly_ideal_mem_of_matrix_lem hσ hM h_step_54887 h_step_39849 hdisj hVo h_step_30291 hr
        (hhom A.dim M hg ℂ (RingHom.id ℂ) Ω h_step_54887 P hP e)
        (fun z => aux_sym_3667 M Ω z (aux_sym_5276 hM) ^ e)
        (fun z hz => pow_ne_zero _ (hθ z hz)) fun Q hQ z hz => ?_
      have h_step_14648 : Q.IsHomogeneous e := fun α hα =>
        homogeneousComponent_isHomogeneous e P (hQ α hα)
      rw [← eval_eq_of_ring_hom_lem_6 i h_step_14648]
      congr 1
      funext c
      rw [matrixComplexDef_113, mul_div_cancel₀ _ (hθ z hz)]

end aux_sym_5167.aux_sym_6953
