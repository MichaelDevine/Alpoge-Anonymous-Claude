import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties.CombinatoricsGraphNs6

variable {N : ℕ}

theorem ideal_iff_lem_16 {A : Type} [CommRing A] {I : Ideal (CombinatoricsGraphNs8 N A)} {f : CombinatoricsGraphNs8 N A} : f ∈ IsAbsExistsPred10 I ↔ IsSaturated I f := Iff.rfl

theorem ideal_le_lem_92 {A : Type} [CommRing A] (I : Ideal (CombinatoricsGraphNs8 N A)) : I ≤ IsAbsExistsPred10 I :=
  fun f hf => ideal_iff_lem_16.2 fun _ => ⟨0, by simpa using hf⟩

theorem core_arithmetic_eq_lem_5028 {A : Type} [CommRing A] (I : Ideal (CombinatoricsGraphNs8 N A)) : IsAbsExistsPred10 (IsAbsExistsPred10 I) = IsAbsExistsPred10 I := by
  refine le_antisymm (fun f hf => ideal_iff_lem_16.2 fun l => ?_) (ideal_le_lem_92 _)
  obtain ⟨u, hu⟩ := ideal_iff_lem_16.1 hf l
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ideal_iff_lem_16.1 hu l
  exact ⟨v + u, by rw [pow_add, mul_assoc]; exact core_arithmetic_eq_lem_15176⟩

theorem core_arithmetic_subset_lem_8 {A : Type} [CommRing A] {I I' : Ideal (CombinatoricsGraphNs8 N A)} (h : I ≤ I') : IsAbsExistsPred10 I ≤ IsAbsExistsPred10 I' :=
  fun _ hf => ideal_iff_lem_16.2 fun l => (ideal_iff_lem_16.1 hf l).imp fun _ hu => h hu

theorem matrix_linear_le_of_ideal_lem_48 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (CombinatoricsGraphNs8 N A)) :
    (IsAbsExistsPred10 I).map (map ψ) ≤ IsAbsExistsPred10 (I.map (map ψ)) :=
  Ideal.map_le_iff_le_comap.2 fun f hf => Ideal.mem_comap.2 (ideal_iff_lem_16.2 fun l =>
    (ideal_iff_lem_16.1 hf l).imp fun u hu => by simpa using Ideal.mem_map_of_mem (map ψ) hu)

theorem convex_measure_eq_of_matrix_lem_50 {B C : Type} [CommRing B] [CommRing C] (φ : B →+* C) (M : Ideal (CombinatoricsGraphNs8 N B)) :
    IsAbsExistsPred10 ((IsAbsExistsPred10 M).map (map φ)) = IsAbsExistsPred10 (M.map (map φ)) :=
  le_antisymm ((core_arithmetic_subset_lem_8 (matrix_linear_le_of_ideal_lem_48 φ M)).trans (core_arithmetic_eq_lem_5028 _).le) (core_arithmetic_subset_lem_8 (Ideal.map_mono (ideal_le_lem_92 M)))

def mvpoly_poly_det_exists_lem_2 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : CombinatoricsGraphNs8 N R) : k :=
  ∑ i, eval₂ φ x (pderiv i f) * w i

theorem matrix_linear_eq_lem_11262 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : CombinatoricsGraphNs8 N R) :
    mvpoly_poly_det_exists_lem_2 φ x w (g * f) = eval₂ φ x g * mvpoly_poly_det_exists_lem_2 φ x w f + eval₂ φ x f * mvpoly_poly_det_exists_lem_2 φ x w g := by
  unfold mvpoly_poly_det_exists_lem_2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul]
  ring

theorem matrix_linear_eq_lem_11344 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : CombinatoricsGraphNs8 N R) :
    mvpoly_poly_det_exists_lem_2 φ x w (g + f) = mvpoly_poly_det_exists_lem_2 φ x w g + mvpoly_poly_det_exists_lem_2 φ x w f := by
  unfold mvpoly_poly_det_exists_lem_2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, eval₂_add]
  ring

theorem matrix_linear_eq_lem_9718 {R S k : Type} [CommRing R] [CommRing S] [Field k] (ψ : R →+* S) (φ : S →+* k) (x w : Fin N → k)
    (f : CombinatoricsGraphNs8 N R) : mvpoly_poly_det_exists_lem_2 φ x w (map ψ f) = mvpoly_poly_det_exists_lem_2 (φ.comp ψ) x w f := by
  simp only [mvpoly_poly_det_exists_lem_2, pderiv_map, eval₂_map]

def idealDef_134 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) : Ideal (CombinatoricsGraphNs8 N R) where
  carrier := {f | eval₂ φ x f = 0 ∧ mvpoly_poly_det_exists_lem_2 φ x w f = 0}
  add_mem' := fun {f g} hf hg => ⟨by rw [eval₂_add, hf.1, hg.1, add_zero], by rw [matrix_linear_eq_lem_11344, hf.2, hg.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp [mvpoly_poly_det_exists_lem_2]⟩
  smul_mem' := fun c f hf => ⟨by rw [smul_eq_mul, eval₂_mul, hf.1, mul_zero],
    by rw [smul_eq_mul, matrix_linear_eq_lem_11262, hf.1, hf.2]; simp⟩

theorem matrix_linear_iff_lem_288 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : CombinatoricsGraphNs8 N R) :
    f ∈ idealDef_134 φ x w ↔ eval₂ φ x f = 0 ∧ mvpoly_poly_det_exists_lem_2 φ x w f = 0 := Iff.rfl

theorem matrix_linear_iff_of_ideal_lem_16 {R k : Type} [CommRing R] [Field k] (I : Ideal (CombinatoricsGraphNs8 N R)) (φ : R →+* k) (x w : Fin N → k) :
    w ∈ tangent_2 I φ x ↔ ∀ f ∈ I, mvpoly_poly_det_exists_lem_2 φ x w f = 0 := Iff.rfl

theorem matrix_linear_iff_of_ideal_lem_26 {A : Type} [CommRing A] (I : Ideal (CombinatoricsGraphNs8 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) :
    ArtinGaloisNs2186 (IsAbsExistsPred10 I) φ x ↔ ArtinGaloisNs2186 I φ x := by
  refine ⟨fun h => ⟨h.1, fun f hf => h.2 f (ideal_le_lem_92 I hf)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := ideal_iff_lem_16.1 hf l
  have := h.2 _ hu
  rw [eval₂_mul, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem matrix_linear_eq_of_ideal_lem_92 {A : Type} [CommRing A] (I : Ideal (CombinatoricsGraphNs8 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)
    (h : ArtinGaloisNs2186 I φ x) : tangent_2 (IsAbsExistsPred10 I) φ x = tangent_2 I φ x := by
  have hs := (matrix_linear_iff_of_ideal_lem_26 I φ x).2 h
  ext w
  rw [matrix_linear_iff_of_ideal_lem_16, matrix_linear_iff_of_ideal_lem_16]
  refine ⟨fun hw f hf => hw f (ideal_le_lem_92 I hf), fun hw f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := ideal_iff_lem_16.1 hf l
  have := hw _ hu
  rw [matrix_linear_eq_lem_11262, hs.2 f hf, zero_mul, add_zero, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem matrix_linear_iff_of_ideal_lem_6 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (CombinatoricsGraphNs8 N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) : ArtinGaloisNs2186 (I.map (map ψ)) φ x ↔ ArtinGaloisNs2186 I (φ.comp ψ) x := by
  refine ⟨fun h => ⟨h.1, fun f hf => ?_⟩, fun h => ⟨h.1, fun g hg => ?_⟩⟩
  · rw [← eval₂_map]
    exact h.2 _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ RingHom.ker (eval₂Hom φ x) := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map]
      exact h.2 f hf
    simpa [RingHom.mem_ker] using this hg

theorem matrix_linear_eq_of_ideal_lem_66 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (CombinatoricsGraphNs8 N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) (h : ArtinGaloisNs2186 I (φ.comp ψ) x) :
    tangent_2 (I.map (map ψ)) φ x = tangent_2 I (φ.comp ψ) x := by
  ext w
  rw [matrix_linear_iff_of_ideal_lem_16, matrix_linear_iff_of_ideal_lem_16]
  refine ⟨fun hw f hf => ?_, fun hw g hg => ?_⟩
  · rw [← matrix_linear_eq_lem_9718]
    exact hw _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ idealDef_134 φ x w := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, matrix_linear_iff_lem_288, eval₂_map, matrix_linear_eq_lem_9718]
      exact ⟨h.2 f hf, hw f hf⟩
    exact ((matrix_linear_iff_lem_288 φ x w g).1 (this hg)).2

theorem matrix_linear_prop_of_ideal_lem_14 {A : Type} [CommRing A] {n a b e : ℕ} {I I' : Ideal (CombinatoricsGraphNs8 N A)} (γ : polynomialRingsDef_1168 N n a A)
    (hon : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), ArtinGaloisNs2186 I φ x ↔ ArtinGaloisNs2186 I' φ x)
    (htan : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), ArtinGaloisNs2186 I' φ x → tangent_2 I φ x = tangent_2 I' φ x) :
    WittSubspaceNs614 n a b e I γ → WittSubspaceNs614 n a b e I' γ := by
  rintro ⟨h1, h2⟩
  refine ⟨h1, fun k _ φ x hx hI' => ?_⟩
  have h_step_hyp_27716 : ArtinGaloisNs2186 I' φ x := ⟨hx, hI'⟩
  obtain ⟨w, c, hw, h_mem_hyp_2074, hc, zmodDef_48⟩ := h2 k φ x hx ((hon k φ x).2 h_step_hyp_27716).2
  exact ⟨w, c, hw, h_mem_hyp_2074.trans (htan k φ x h_step_hyp_27716), hc, zmodDef_48⟩

theorem matrix_linear_iff_of_ideal_lem {A : Type} [CommRing A] {n a b e : ℕ} (I : Ideal (CombinatoricsGraphNs8 N A)) (γ : polynomialRingsDef_1168 N n a A) :
    WittSubspaceNs614 n a b e (IsAbsExistsPred10 I) γ ↔ WittSubspaceNs614 n a b e I γ :=
  ⟨matrix_linear_prop_of_ideal_lem_14 γ (fun _ _ φ x => matrix_linear_iff_of_ideal_lem_26 I φ x) (fun _ _ φ x h => matrix_linear_eq_of_ideal_lem_92 I φ x h),
    matrix_linear_prop_of_ideal_lem_14 γ (fun _ _ φ x => (matrix_linear_iff_of_ideal_lem_26 I φ x).symm) (fun _ _ φ x h => (matrix_linear_eq_of_ideal_lem_92 I φ x ((matrix_linear_iff_of_ideal_lem_26 I φ x).1 h)).symm)⟩

theorem matrix_linear_eq_of_ideal_lem_80 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {n a b e : ℕ} (I : Ideal (CombinatoricsGraphNs8 N A))
    (γ : polynomialRingsDef_1168 N n a A) (h : WittSubspaceNs614 n a b e I γ) :
    WittSubspaceNs614 n a b e (I.map (map ψ)) fun l S => map ψ (γ l S) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun l S => (h1 l S).map ψ, fun k _ φ x hx hI => ?_⟩
  have hon : ArtinGaloisNs2186 I (φ.comp ψ) x := (matrix_linear_iff_of_ideal_lem_6 ψ I φ x).1 ⟨hx, hI⟩
  obtain ⟨w, c, hw, h_mem_hyp_2074, hc, zmodDef_48⟩ := h2 k (φ.comp ψ) x hx hon.2
  refine ⟨w, c, hw, h_mem_hyp_2074.trans (matrix_linear_eq_of_ideal_lem_66 ψ I φ x hon).symm, hc, fun l S => ?_⟩
  rw [eval₂_map]
  exact zmodDef_48 l S

theorem matrix_linear_prop_of_ideal_lem {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (CombinatoricsGraphNs8 N A)) (h : CoreArithmeticNs2844 I) :
    CoreArithmeticNs2844 (I.map (map ψ)) := fun k _ _ φ l hl =>
  h k (φ.comp ψ) l fun x hx => hl x ((matrix_linear_iff_of_ideal_lem_6 ψ I φ x).2 hx)

theorem matrix_linear_prop_of_ideal_lem_36 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (CombinatoricsGraphNs8 N A)) {n d a b : ℕ}
    (h : IsModel n d a b I) : IsModel n d a b (IsAbsExistsPred10 (I.map (map ψ))) := by
  obtain ⟨h_eq_hyp_4572, hint, ⟨e, γ, hcan⟩⟩ := h
  refine ⟨fun f => ?_, fun k _ φ => ?_, ⟨e, _, (matrix_linear_iff_of_ideal_lem (I.map (map ψ)) _).2 (matrix_linear_eq_of_ideal_lem_80 ψ I γ hcan)⟩⟩
  · have h1 : IsAbsExistsPred10 (Ideal.span {g | g ∈ IsAbsExistsPred10 (I.map (map ψ)) ∧ g.IsHomogeneous d}) ≤ IsAbsExistsPred10 (I.map (map ψ)) :=
      (core_arithmetic_subset_lem_8 (Ideal.span_le.2 fun g hg => hg.1)).trans (core_arithmetic_eq_lem_5028 _).le
    have h0 : I ≤ IsAbsExistsPred10 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := fun f hf => ideal_iff_lem_16.2 ((h_eq_hyp_4572 f).1 hf)
    have h2 : I.map (map ψ) ≤ IsAbsExistsPred10 (Ideal.span {g | g ∈ IsAbsExistsPred10 (I.map (map ψ)) ∧ g.IsHomogeneous d}) := by
      refine (Ideal.map_mono h0).trans ((matrix_linear_le_of_ideal_lem_48 ψ _).trans (core_arithmetic_subset_lem_8 ?_))
      rw [Ideal.map_span]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      exact Ideal.subset_span ⟨ideal_le_lem_92 _ (Ideal.mem_map_of_mem _ hg.1), hg.2.map ψ⟩
    have h3 := (core_arithmetic_subset_lem_8 h2).trans (core_arithmetic_eq_lem_5028 _).le
    exact ⟨fun hf => ideal_iff_lem_16.1 (h3 hf), fun hf => h1 (ideal_iff_lem_16.2 hf)⟩
  · obtain ⟨P, hP, hiff, matrixLinearDef_1242⟩ := hint k (φ.comp ψ)
    refine ⟨P, hP, fun f => (hiff f).trans ?_, matrixLinearDef_1242⟩
    have hc : (map φ).comp (map ψ) = (map (φ.comp ψ) : CombinatoricsGraphNs8 N A →+* CombinatoricsGraphNs8 N k) :=
      RingHom.ext fun p => by simp [MvPolynomial.map_map]
    rw [← ideal_iff_lem_16, ← ideal_iff_lem_16, convex_measure_eq_of_matrix_lem_50, Ideal.map_map, hc]

theorem null {A : Type} [CommRing A] (I : Ideal (CombinatoricsGraphNs8 N A)) (f : CombinatoricsGraphNs8 N A)
    (hf : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), ArtinGaloisNs2186 I φ x → eval₂ φ x f = 0) (l : Fin N) :
    ∃ e : ℕ, (X l * f) ^ e ∈ I := by
  have hr : X l * f ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (P : Ideal (CombinatoricsGraphNs8 N A)) ⟨hIP, hP⟩
    haveI : P.IsPrime := hP
    let ρ : CombinatoricsGraphNs8 N A →+* FractionRing (CombinatoricsGraphNs8 N A ⧸ P) :=
      (algebraMap (CombinatoricsGraphNs8 N A ⧸ P) (FractionRing (CombinatoricsGraphNs8 N A ⧸ P))).comp (Ideal.Quotient.mk P)
    have hρ : ∀ g, ρ g = 0 ↔ g ∈ P := fun g => by
      constructor
      · intro h
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact IsFractionRing.injective (CombinatoricsGraphNs8 N A ⧸ P) (FractionRing (CombinatoricsGraphNs8 N A ⧸ P)) (h.trans (map_zero _).symm)
      · intro h
        simp [ρ, Ideal.Quotient.eq_zero_iff_mem.2 h]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ g, eval₂ (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) g = ρ g := fun g => by
      conv_rhs => rw [← eval₂_eta g]
      rw [eval₂_comp_left]
    by_cases hx : (⇑ρ ∘ X : Fin N → FractionRing (CombinatoricsGraphNs8 N A ⧸ P)) = 0
    · have h0 : ρ (X l) = 0 := congrFun hx l
      exact P.mul_mem_right f ((hρ _).1 h0)
    · have hon : ArtinGaloisNs2186 I (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) := ⟨hx, fun g hg => by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact (hρ g).2 (hIP hg)⟩
      have h1 := hf _ (ρ.comp MvPolynomial.C) _ hon
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at h1
      exact P.mul_mem_left _ ((hρ f).1 h1)
  exact hr

end ProjectiveVarieties.CombinatoricsGraphNs6

theorem ProjectiveVarieties.matrix_linear_eq_lem_12096 : ProjectiveVarieties.IsIdealIffPred12 := by
  intro N A _ I
  exact ⟨ProjectiveVarieties.CombinatoricsGraphNs6.ideal_le_lem_92 I, ProjectiveVarieties.CombinatoricsGraphNs6.core_arithmetic_eq_lem_5028 I, fun _ h => ProjectiveVarieties.CombinatoricsGraphNs6.core_arithmetic_subset_lem_8 h,
    fun _ _ φ x => ⟨ProjectiveVarieties.CombinatoricsGraphNs6.matrix_linear_iff_of_ideal_lem_26 I φ x, ProjectiveVarieties.CombinatoricsGraphNs6.matrix_linear_eq_of_ideal_lem_92 I φ x⟩, fun f hf l => ProjectiveVarieties.CombinatoricsGraphNs6.null I f hf l,
    fun _ _ _ _ γ => ProjectiveVarieties.CombinatoricsGraphNs6.matrix_linear_iff_of_ideal_lem I γ,
    fun _ _ ψ => ⟨ProjectiveVarieties.CombinatoricsGraphNs6.matrix_linear_le_of_ideal_lem_48 ψ I, fun _ _ φ x => ⟨ProjectiveVarieties.CombinatoricsGraphNs6.matrix_linear_iff_of_ideal_lem_6 ψ I φ x, ProjectiveVarieties.CombinatoricsGraphNs6.matrix_linear_eq_of_ideal_lem_66 ψ I φ x⟩,
      fun _ _ _ _ γ h => ProjectiveVarieties.CombinatoricsGraphNs6.matrix_linear_eq_of_ideal_lem_80 ψ I γ h, ProjectiveVarieties.CombinatoricsGraphNs6.matrix_linear_prop_of_ideal_lem ψ I, fun _ _ _ _ h => ProjectiveVarieties.CombinatoricsGraphNs6.matrix_linear_prop_of_ideal_lem_36 ψ I h⟩⟩
