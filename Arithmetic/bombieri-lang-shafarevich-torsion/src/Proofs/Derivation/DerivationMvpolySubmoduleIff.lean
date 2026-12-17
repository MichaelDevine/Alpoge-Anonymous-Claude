import Proofs.MvPolynomial.MvpolyMatrixDet128
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace aux_sym_7646.AuxNs76

variable {N : ℕ}

theorem iff_of_ideal_lem_8 {A : Type} [CommRing A] {I : Ideal (aux_sym_123 N A)} {f : aux_sym_123 N A} : f ∈ aux_decl_279 I ↔ aux_sym_305 I f := Iff.rfl

theorem aux_le_lem_7113 {A : Type} [CommRing A] (I : Ideal (aux_sym_123 N A)) : I ≤ aux_decl_279 I :=
  fun f hf => iff_of_ideal_lem_8.2 fun _ => ⟨0, by simpa using hf⟩

theorem aux_eq_lem_3367 {A : Type} [CommRing A] (I : Ideal (aux_sym_123 N A)) : aux_decl_279 (aux_decl_279 I) = aux_decl_279 I := by
  refine le_antisymm (fun f hf => iff_of_ideal_lem_8.2 fun l => ?_) (aux_le_lem_7113 _)
  obtain ⟨u, hu⟩ := iff_of_ideal_lem_8.1 hf l
  obtain ⟨v, aux_sym_6589⟩ := iff_of_ideal_lem_8.1 hu l
  exact ⟨v + u, by rw [pow_add, mul_assoc]; exact aux_sym_6589⟩

theorem aux_lem_3310 {A : Type} [CommRing A] {I I' : Ideal (aux_sym_123 N A)} (h : I ≤ I') : aux_decl_279 I ≤ aux_decl_279 I' :=
  fun _ hf => iff_of_ideal_lem_8.2 fun l => (iff_of_ideal_lem_8.1 hf l).imp fun _ hu => h hu

theorem le_of_ideal_ring_hom_lem_3 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (aux_sym_123 N A)) :
    (aux_decl_279 I).map (map ψ) ≤ aux_decl_279 (I.map (map ψ)) :=
  Ideal.map_le_iff_le_comap.2 fun f hf => Ideal.mem_comap.2 (iff_of_ideal_lem_8.2 fun l =>
    (iff_of_ideal_lem_8.1 hf l).imp fun u hu => by simpa using Ideal.mem_map_of_mem (map ψ) hu)

theorem aux_eq_lem_4086 {B C : Type} [CommRing B] [CommRing C] (φ : B →+* C) (M : Ideal (aux_sym_123 N B)) :
    aux_decl_279 ((aux_decl_279 M).map (map φ)) = aux_decl_279 (M.map (map φ)) :=
  le_antisymm ((aux_lem_3310 (le_of_ideal_ring_hom_lem_3 φ M)).trans (aux_eq_lem_3367 _).le) (aux_lem_3310 (Ideal.map_mono (aux_le_lem_7113 M)))

def aux_sym_4684 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : aux_sym_123 N R) : k :=
  ∑ i, eval₂ φ x (pderiv i f) * w i

theorem aux_eq_lem_13238 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : aux_sym_123 N R) :
    aux_sym_4684 φ x w (g * f) = eval₂ φ x g * aux_sym_4684 φ x w f + eval₂ φ x f * aux_sym_4684 φ x w g := by
  unfold aux_sym_4684
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul]
  ring

theorem eq_of_ring_hom_lem_363 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : aux_sym_123 N R) :
    aux_sym_4684 φ x w (g + f) = aux_sym_4684 φ x w g + aux_sym_4684 φ x w f := by
  unfold aux_sym_4684
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, eval₂_add]
  ring

theorem eq_of_ring_hom_lem_308 {R S k : Type} [CommRing R] [CommRing S] [Field k] (ψ : R →+* S) (φ : S →+* k) (x w : Fin N → k)
    (f : aux_sym_123 N R) : aux_sym_4684 φ x w (map ψ f) = aux_sym_4684 (φ.comp ψ) x w f := by
  simp only [aux_sym_4684, pderiv_map, eval₂_map]

def aux_sym_4982 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) : Ideal (aux_sym_123 N R) where
  carrier := {f | eval₂ φ x f = 0 ∧ aux_sym_4684 φ x w f = 0}
  add_mem' := fun {f g} hf hg => ⟨by rw [eval₂_add, hf.1, hg.1, add_zero], by rw [eq_of_ring_hom_lem_363, hf.2, hg.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp [aux_sym_4684]⟩
  smul_mem' := fun c f hf => ⟨by rw [smul_eq_mul, eval₂_mul, hf.1, mul_zero],
    by rw [smul_eq_mul, aux_eq_lem_13238, hf.1, hf.2]; simp⟩

theorem eval_iff_of_ring_hom_lem {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : aux_sym_123 N R) :
    f ∈ aux_sym_4982 φ x w ↔ eval₂ φ x f = 0 ∧ aux_sym_4684 φ x w f = 0 := Iff.rfl

theorem iff_of_ideal_ring_hom_lem_3 {R k : Type} [CommRing R] [Field k] (I : Ideal (aux_sym_123 N R)) (φ : R →+* k) (x w : Fin N → k) :
    w ∈ aux_decl_207 I φ x ↔ ∀ f ∈ I, aux_sym_4684 φ x w f = 0 := Iff.rfl

theorem iff_of_ideal_ring_hom_lem_4 {A : Type} [CommRing A] (I : Ideal (aux_sym_123 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) :
    aux_sym_7508 (aux_decl_279 I) φ x ↔ aux_sym_7508 I φ x := by
  refine ⟨fun h => ⟨h.1, fun f hf => h.2 f (aux_le_lem_7113 I hf)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := iff_of_ideal_lem_8.1 hf l
  have := h.2 _ hu
  rw [eval₂_mul, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem eq_of_ideal_ring_hom_lem_20 {A : Type} [CommRing A] (I : Ideal (aux_sym_123 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)
    (h : aux_sym_7508 I φ x) : aux_decl_207 (aux_decl_279 I) φ x = aux_decl_207 I φ x := by
  have hs := (iff_of_ideal_ring_hom_lem_4 I φ x).2 h
  ext w
  rw [iff_of_ideal_ring_hom_lem_3, iff_of_ideal_ring_hom_lem_3]
  refine ⟨fun hw f hf => hw f (aux_le_lem_7113 I hf), fun hw f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := iff_of_ideal_lem_8.1 hf l
  have := hw _ hu
  rw [aux_eq_lem_13238, hs.2 f hf, zero_mul, add_zero, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem aux_lem_5924 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (aux_sym_123 N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) : aux_sym_7508 (I.map (map ψ)) φ x ↔ aux_sym_7508 I (φ.comp ψ) x := by
  refine ⟨fun h => ⟨h.1, fun f hf => ?_⟩, fun h => ⟨h.1, fun g hg => ?_⟩⟩
  · rw [← eval₂_map]
    exact h.2 _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ RingHom.ker (eval₂Hom φ x) := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map]
      exact h.2 f hf
    simpa [RingHom.mem_ker] using this hg

theorem of_ideal_ring_hom_lem_13 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (aux_sym_123 N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) (h : aux_sym_7508 I (φ.comp ψ) x) :
    aux_decl_207 (I.map (map ψ)) φ x = aux_decl_207 I (φ.comp ψ) x := by
  ext w
  rw [iff_of_ideal_ring_hom_lem_3, iff_of_ideal_ring_hom_lem_3]
  refine ⟨fun hw f hf => ?_, fun hw g hg => ?_⟩
  · rw [← eq_of_ring_hom_lem_308]
    exact hw _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ aux_sym_4982 φ x w := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, eval_iff_of_ring_hom_lem, eval₂_map, eq_of_ring_hom_lem_308]
      exact ⟨h.2 f hf, hw f hf⟩
    exact ((eval_iff_of_ring_hom_lem φ x w g).1 (this hg)).2

theorem of_ideal_ring_hom_lem_6 {A : Type} [CommRing A] {n a b e : ℕ} {I I' : Ideal (aux_sym_123 N A)} (γ : aux_decl_973 N n a A)
    (hon : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), aux_sym_7508 I φ x ↔ aux_sym_7508 I' φ x)
    (htan : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), aux_sym_7508 I' φ x → aux_decl_207 I φ x = aux_decl_207 I' φ x) :
    AuxNs3658 n a b e I γ → AuxNs3658 n a b e I' γ := by
  rintro ⟨h1, h2⟩
  refine ⟨h1, fun k _ φ x hx hI' => ?_⟩
  have h_step_24504 : aux_sym_7508 I' φ x := ⟨hx, hI'⟩
  obtain ⟨w, c, hw, h_step_26873, hc, aux_sym_1515⟩ := h2 k φ x hx ((hon k φ x).2 h_step_24504).2
  exact ⟨w, c, hw, h_step_26873.trans (htan k φ x h_step_24504), hc, aux_sym_1515⟩

theorem iff_of_ideal_lem_5 {A : Type} [CommRing A] {n a b e : ℕ} (I : Ideal (aux_sym_123 N A)) (γ : aux_decl_973 N n a A) :
    AuxNs3658 n a b e (aux_decl_279 I) γ ↔ AuxNs3658 n a b e I γ :=
  ⟨of_ideal_ring_hom_lem_6 γ (fun _ _ φ x => iff_of_ideal_ring_hom_lem_4 I φ x) (fun _ _ φ x h => eq_of_ideal_ring_hom_lem_20 I φ x h),
    of_ideal_ring_hom_lem_6 γ (fun _ _ φ x => (iff_of_ideal_ring_hom_lem_4 I φ x).symm) (fun _ _ φ x h => (eq_of_ideal_ring_hom_lem_20 I φ x ((iff_of_ideal_ring_hom_lem_4 I φ x).1 h)).symm)⟩

theorem of_ideal_ring_hom_lem_18 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {n a b e : ℕ} (I : Ideal (aux_sym_123 N A))
    (γ : aux_decl_973 N n a A) (h : AuxNs3658 n a b e I γ) :
    AuxNs3658 n a b e (I.map (map ψ)) fun l S => map ψ (γ l S) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun l S => (h1 l S).map ψ, fun k _ φ x hx hI => ?_⟩
  have hon : aux_sym_7508 I (φ.comp ψ) x := (aux_lem_5924 ψ I φ x).1 ⟨hx, hI⟩
  obtain ⟨w, c, hw, h_step_26873, hc, aux_sym_1515⟩ := h2 k (φ.comp ψ) x hx hon.2
  refine ⟨w, c, hw, h_step_26873.trans (of_ideal_ring_hom_lem_13 ψ I φ x hon).symm, hc, fun l S => ?_⟩
  rw [eval₂_map]
  exact aux_sym_1515 l S

theorem of_ideal_ring_hom_lem {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (aux_sym_123 N A)) (h : AuxNs4866 I) :
    AuxNs4866 (I.map (map ψ)) := fun k _ _ φ l hl =>
  h k (φ.comp ψ) l fun x hx => hl x ((aux_lem_5924 ψ I φ x).2 hx)

theorem of_ideal_ring_hom_lem_10 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (aux_sym_123 N A)) {n d a b : ℕ}
    (h : AuxNs6188 n d a b I) : AuxNs6188 n d a b (aux_decl_279 (I.map (map ψ))) := by
  obtain ⟨h_step_26491, hint, ⟨e, γ, hcan⟩⟩ := h
  refine ⟨fun f => ?_, fun k _ φ => ?_, ⟨e, _, (iff_of_ideal_lem_5 (I.map (map ψ)) _).2 (of_ideal_ring_hom_lem_18 ψ I γ hcan)⟩⟩
  · have h1 : aux_decl_279 (Ideal.span {g | g ∈ aux_decl_279 (I.map (map ψ)) ∧ g.IsHomogeneous d}) ≤ aux_decl_279 (I.map (map ψ)) :=
      (aux_lem_3310 (Ideal.span_le.2 fun g hg => hg.1)).trans (aux_eq_lem_3367 _).le
    have h0 : I ≤ aux_decl_279 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := fun f hf => iff_of_ideal_lem_8.2 ((h_step_26491 f).1 hf)
    have h2 : I.map (map ψ) ≤ aux_decl_279 (Ideal.span {g | g ∈ aux_decl_279 (I.map (map ψ)) ∧ g.IsHomogeneous d}) := by
      refine (Ideal.map_mono h0).trans ((le_of_ideal_ring_hom_lem_3 ψ _).trans (aux_lem_3310 ?_))
      rw [Ideal.map_span]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      exact Ideal.subset_span ⟨aux_le_lem_7113 _ (Ideal.mem_map_of_mem _ hg.1), hg.2.map ψ⟩
    have h3 := (aux_lem_3310 h2).trans (aux_eq_lem_3367 _).le
    exact ⟨fun hf => iff_of_ideal_lem_8.1 (h3 hf), fun hf => h1 (iff_of_ideal_lem_8.2 hf)⟩
  · obtain ⟨P, hP, hiff, aux_sym_8385⟩ := hint k (φ.comp ψ)
    refine ⟨P, hP, fun f => (hiff f).trans ?_, aux_sym_8385⟩
    have hc : (map φ).comp (map ψ) = (map (φ.comp ψ) : aux_sym_123 N A →+* aux_sym_123 N k) :=
      RingHom.ext fun p => by simp [MvPolynomial.map_map]
    rw [← iff_of_ideal_lem_8, ← iff_of_ideal_lem_8, aux_eq_lem_4086, Ideal.map_map, hc]

theorem null {A : Type} [CommRing A] (I : Ideal (aux_sym_123 N A)) (f : aux_sym_123 N A)
    (hf : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), aux_sym_7508 I φ x → eval₂ φ x f = 0) (l : Fin N) :
    ∃ e : ℕ, (X l * f) ^ e ∈ I := by
  have hr : X l * f ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (P : Ideal (aux_sym_123 N A)) ⟨hIP, hP⟩
    haveI : P.IsPrime := hP
    let ρ : aux_sym_123 N A →+* FractionRing (aux_sym_123 N A ⧸ P) :=
      (algebraMap (aux_sym_123 N A ⧸ P) (FractionRing (aux_sym_123 N A ⧸ P))).comp (Ideal.Quotient.mk P)
    have hρ : ∀ g, ρ g = 0 ↔ g ∈ P := fun g => by
      constructor
      · intro h
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact IsFractionRing.injective (aux_sym_123 N A ⧸ P) (FractionRing (aux_sym_123 N A ⧸ P)) (h.trans (map_zero _).symm)
      · intro h
        simp [ρ, Ideal.Quotient.eq_zero_iff_mem.2 h]
    have aux_sym_398 : ∀ g, eval₂ (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) g = ρ g := fun g => by
      conv_rhs => rw [← eval₂_eta g]
      rw [eval₂_comp_left]
    by_cases hx : (⇑ρ ∘ X : Fin N → FractionRing (aux_sym_123 N A ⧸ P)) = 0
    · have h0 : ρ (X l) = 0 := congrFun hx l
      exact P.mul_mem_right f ((hρ _).1 h0)
    · have hon : aux_sym_7508 I (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) := ⟨hx, fun g hg => by rw [aux_sym_398]; exact (hρ g).2 (hIP hg)⟩
      have h1 := hf _ (ρ.comp MvPolynomial.C) _ hon
      rw [aux_sym_398] at h1
      exact P.mul_mem_left _ ((hρ f).1 h1)
  exact hr

end aux_sym_7646.AuxNs76

theorem aux_sym_7646.aux_lem_28675 : aux_sym_7646.idealRingHomEvalDef_2 := by
  intro N A _ I
  exact ⟨aux_sym_7646.AuxNs76.aux_le_lem_7113 I, aux_sym_7646.AuxNs76.aux_eq_lem_3367 I, fun _ h => aux_sym_7646.AuxNs76.aux_lem_3310 h,
    fun _ _ φ x => ⟨aux_sym_7646.AuxNs76.iff_of_ideal_ring_hom_lem_4 I φ x, aux_sym_7646.AuxNs76.eq_of_ideal_ring_hom_lem_20 I φ x⟩, fun f hf l => aux_sym_7646.AuxNs76.null I f hf l,
    fun _ _ _ _ γ => aux_sym_7646.AuxNs76.iff_of_ideal_lem_5 I γ,
    fun _ _ ψ => ⟨aux_sym_7646.AuxNs76.le_of_ideal_ring_hom_lem_3 ψ I, fun _ _ φ x => ⟨aux_sym_7646.AuxNs76.aux_lem_5924 ψ I φ x, aux_sym_7646.AuxNs76.of_ideal_ring_hom_lem_13 ψ I φ x⟩,
      fun _ _ _ _ γ h => aux_sym_7646.AuxNs76.of_ideal_ring_hom_lem_18 ψ I γ h, aux_sym_7646.AuxNs76.of_ideal_ring_hom_lem ψ I, fun _ _ _ _ h => aux_sym_7646.AuxNs76.of_ideal_ring_hom_lem_10 ψ I h⟩⟩
