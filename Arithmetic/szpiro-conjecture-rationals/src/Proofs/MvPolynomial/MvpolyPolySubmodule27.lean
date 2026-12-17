import Proofs.MvPolynomial.MvpolyPolyFinrank14

open MvPolynomial
noncomputable section
namespace aux_sym_5167.aux_sym_9444

variable {σ φ K : Type} [Field K] (f : φ ↪ σ)

abbrev aux_sym_10545 (f : φ ↪ σ) (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial {s : σ // s ∉ Set.range f} K)

def algHomAevalDef_4 : MvPolynomial σ K →ₐ[K] MvPolynomial φ (aux_sym_10545 f K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h)
    else C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩))

theorem aux_eq_lem_10901 (v : φ) : algHomAevalDef_4 f (K := K) (X (f v)) = X v := by
  have h : f v ∈ Set.range f := ⟨v, rfl⟩
  rw [algHomAevalDef_4, aeval_X, dite_eq_left h]
  exact congrArg X (f.injective (Classical.choose_spec h))

private theorem mvpoly_alg_hom_eq_lem_36 {s : σ} (h : s ∉ Set.range f) :
    algHomAevalDef_4 f (K := K) (X s) = C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩)) := by
  rw [algHomAevalDef_4, aeval_X, dite_eq_right h]

private theorem mvpoly_alg_hom_lem_5 (r : K) :
    algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (aux_sym_10545 f K) (C r) =
      algebraMap K (aux_sym_10545 f K) r := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial {s : σ // s ∉ Set.range f} K) (aux_sym_10545 f K),
    MvPolynomial.algebraMap_eq]

private def mvpolyAlgHomAevalDef_9 :
    MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h) else C (X ⟨s, h⟩)

private def mvpolyRingHomEvalDef_10 :
    MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) →+* MvPolynomial σ K :=
  eval₂Hom (rename Subtype.val).toRingHom fun v => X (f v)

private theorem eq_of_mvpoly_lem_259 (p : MvPolynomial σ K) : mvpolyRingHomEvalDef_10 f (mvpolyAlgHomAevalDef_9 f p) = p := by
  have key : (mvpolyRingHomEvalDef_10 f).comp (mvpolyAlgHomAevalDef_9 f (K := K)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvpolyAlgHomAevalDef_9, mvpolyRingHomEvalDef_10, MvPolynomial.algebraMap_eq]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          mvpolyAlgHomAevalDef_9, aeval_X, dite_eq_left h, mvpolyRingHomEvalDef_10, eval₂Hom_X', RingHom.id_apply]
        exact congrArg X (Classical.choose_spec h)
      · simp [mvpolyAlgHomAevalDef_9, aeval_X, dite_eq_right h, mvpolyRingHomEvalDef_10]
  exact DFunLike.congr_fun key p

private theorem mvpoly_alg_hom_eq_lem_19 (p : MvPolynomial σ K) :
    algHomAevalDef_4 f p = MvPolynomial.map (algebraMap _ (aux_sym_10545 f K)) (mvpolyAlgHomAevalDef_9 f p) := by
  have key : (algHomAevalDef_4 f (K := K)).toRingHom =
      (MvPolynomial.map (algebraMap _ (aux_sym_10545 f K))).comp (mvpolyAlgHomAevalDef_9 f (K := K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.algebraMap_eq, mvpoly_alg_hom_lem_5]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp [algHomAevalDef_4, mvpolyAlgHomAevalDef_9, aeval_X, dite_eq_left h]
      · simp [algHomAevalDef_4, mvpolyAlgHomAevalDef_9, aeval_X, dite_eq_right h]
  exact DFunLike.congr_fun key p

theorem aux_injective_lem_117 : Function.Injective (algHomAevalDef_4 f (K := K)) := by
  intro p q h
  rw [mvpoly_alg_hom_eq_lem_19, mvpoly_alg_hom_eq_lem_19] at h
  have h' := MvPolynomial.map_injective _
    (IsFractionRing.injective (MvPolynomial {s : σ // s ∉ Set.range f} K) (aux_sym_10545 f K)) h
  rw [← eq_of_mvpoly_lem_259 f p, ← eq_of_mvpoly_lem_259 f q, h']

private theorem alg_hom_eq_of_mvpoly_lem_17 (q : MvPolynomial {s : σ // s ∉ Set.range f} K) :
    algHomAevalDef_4 f (rename Subtype.val q) = C (algebraMap _ (aux_sym_10545 f K) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [algHomAevalDef_4, MvPolynomial.algebraMap_eq, mvpoly_alg_hom_lem_5]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, rename_X, mvpoly_alg_hom_eq_lem_36 f s.2]

theorem of_mvpoly_lem_232 {R : MvPolynomial σ K} (hR : R ≠ 0) (hs : R ∈ supported K (Set.range f)ᶜ) :
    IsUnit (algHomAevalDef_4 f R) := by
  rw [supported_eq_range_rename] at hs
  obtain ⟨q, rfl⟩ : ∃ q : MvPolynomial {s : σ // s ∉ Set.range f} K, rename Subtype.val q = R :=
    (AlgHom.mem_range _).mp hs
  have hq : q ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  have h0 : algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (aux_sym_10545 f K) q ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (aux_sym_10545 f K))]
    exact (IsFractionRing.injective _ _).ne hq
  rw [alg_hom_eq_of_mvpoly_lem_17 f q]
  exact (isUnit_iff_ne_zero.mpr h0).map C

def mvpolyAlgHomAevalDef_7 (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    MvPolynomial φ (aux_sym_10545 f K) →ₐ[aux_sym_10545 f K] MvPolynomial φ (MvPolynomial φ (aux_sym_10545 f K)) :=
  aeval fun v => MvPolynomial.map (algHomAevalDef_4 f (K := K)).toRingHom (τ (X (f v)))

theorem mvpoly_eq_of_alg_hom_lem (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (hτ : ∀ v ∉ Set.range f, τ (X v) = C (X v)) (Q : MvPolynomial σ K) :
    mvpolyAlgHomAevalDef_7 f τ (algHomAevalDef_4 f Q) = MvPolynomial.map (algHomAevalDef_4 f (K := K)).toRingHom (τ Q) := by
  have key : (mvpolyAlgHomAevalDef_7 f τ).toRingHom.comp (algHomAevalDef_4 f (K := K)).toRingHom =
      (MvPolynomial.map (algHomAevalDef_4 f (K := K)).toRingHom).comp τ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hr : (C r : MvPolynomial σ K) = algebraMap K _ r := rfl
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr,
        AlgHom.commutes]
      simp [MvPolynomial.algebraMap_eq, mvpolyAlgHomAevalDef_7, algHomAevalDef_4]
    · intro s
      by_cases h : s ∈ Set.range f
      · obtain ⟨v, rfl⟩ := h
        simp [aux_eq_lem_10901, mvpolyAlgHomAevalDef_7]
      · simp [mvpoly_alg_hom_eq_lem_36 f h, mvpolyAlgHomAevalDef_7, hτ s h, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun key Q

def mvpolyPolyRingHomDef_13 : MvPolynomial φ (Polynomial (MvPolynomial σ K)) →+* MvPolynomial φ (Polynomial (MvPolynomial φ (aux_sym_10545 f K))) :=
  MvPolynomial.map (Polynomial.mapRingHom (algHomAevalDef_4 f (K := K)).toRingHom)

private theorem poly_ring_hom_eq_of_submonoid_lem {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : Polynomial B) :
    ∃ d ∈ D.map (Polynomial.C : A →+* Polynomial A), ∃ a,
      Polynomial.mapRingHom g a = Polynomial.mapRingHom g d * b := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial n c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨Polynomial.C d, ⟨d, hd, rfl⟩, Polynomial.monomial n a, ?_⟩
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.map_C, ha,
      Polynomial.C_mul_monomial]

private theorem mvpoly_ring_hom_of_submonoid_lem {ι A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : MvPolynomial ι B) :
    ∃ d ∈ D.map (C : A →+* MvPolynomial ι A), ∃ a, MvPolynomial.map g a = MvPolynomial.map g d * b := by
  induction b using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial u c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨C d, ⟨d, hd, rfl⟩, monomial u a, ?_⟩
    simp only [MvPolynomial.map_monomial, MvPolynomial.map_C, ha, C_mul_monomial]

private theorem ideal_eq_of_ring_hom_submonoid_lem {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (G : Set A) {y : B}
    (hy : y ∈ Ideal.span (g '' G)) : ∃ d ∈ D, ∃ x ∈ Ideal.span G, g x = g d * y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨1, D.one_mem, x, Ideal.subset_span hx, by simp⟩
  | zero => exact ⟨1, D.one_mem, 0, Ideal.zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨d₁, hd₁, x₁, hx₁, e₁⟩ := h₁
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, d₂ * x₁ + d₁ * x₂,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx₁) (Ideal.mul_mem_left _ _ hx₂), ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | smul c y _ hy' =>
    obtain ⟨d₁, hd₁, x₁, e₁⟩ := h c
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := hy'
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, x₁ * x₂, Ideal.mul_mem_left _ _ hx₂, ?_⟩
    simp only [map_mul, e₁, e₂, smul_eq_mul]
    ring

private abbrev mvpolySubmonoidDef (f : φ ↪ σ) (K : Type) [Field K] : Submonoid (MvPolynomial σ K) :=
  (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)).map (rename Subtype.val)

private theorem of_mvpoly_lem_442 (y : MvPolynomial φ (aux_sym_10545 f K)) :
    ∃ d ∈ mvpolySubmonoidDef f K, ∃ x, (algHomAevalDef_4 f (K := K)).toRingHom x = (algHomAevalDef_4 f (K := K)).toRingHom d * y := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction y using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (R := MvPolynomial {s : σ // s ∉ Set.range f} K)
      (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)) a
    refine ⟨rename Subtype.val (d : MvPolynomial {s : σ // s ∉ Set.range f} K), ⟨d, d.2, rfl⟩,
      rename Subtype.val n, ?_⟩
    rw [alg_hom_eq_of_mvpoly_lem_17, alg_hom_eq_of_mvpoly_lem_17, ← e, map_mul, mul_comm]
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | mul_X p v hp =>
    obtain ⟨d, hd, a, ha⟩ := hp
    exact ⟨d, hd, a * X (f v), by rw [map_mul, ha, aux_eq_lem_10901, mul_assoc]⟩

theorem mvpoly_poly_ne_zero_lem_2 (G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))))
    (p : Polynomial (MvPolynomial φ (aux_sym_10545 f K))) (hp : p.Monic)
    (hmem : (C p : MvPolynomial φ (Polynomial (MvPolynomial φ (aux_sym_10545 f K)))) ∈ Ideal.span (mvpolyPolyRingHomDef_13 f '' G)) :
    ∃ M : Polynomial (MvPolynomial σ K), M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      (C M : MvPolynomial φ (Polynomial (MvPolynomial σ K))) ∈ Ideal.span G := by
  obtain ⟨d, hd, x, hx, e⟩ := ideal_eq_of_ring_hom_submonoid_lem (mvpolyPolyRingHomDef_13 f) _
    (mvpoly_ring_hom_of_submonoid_lem _ _ (poly_ring_hom_eq_of_submonoid_lem _ _ (of_mvpoly_lem_442 f))) G hmem
  obtain ⟨d₁, ⟨d₀, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ := hd
  set t := algHomAevalDef_4 f (K := K) (rename Subtype.val q)
  have hlift : ∀ M : Polynomial (MvPolynomial σ K),
      mvpolyPolyRingHomDef_13 f (C M) = C (M.map (algHomAevalDef_4 f (K := K)).toRingHom) := by
    intro M
    simp [mvpolyPolyRingHomDef_13]
  have hd : mvpolyPolyRingHomDef_13 f (C (Polynomial.C (rename Subtype.val q))) = C (Polynomial.C t) := by
    rw [hlift, Polynomial.map_C]
    rfl
  rw [hd, ← map_mul] at e
  set M := x.coeff 0
  have h_step_42628 : x = C M := by
    apply MvPolynomial.map_injective (Polynomial.mapRingHom (algHomAevalDef_4 f (K := K)).toRingHom)
      (Polynomial.map_injective _ (aux_injective_lem_117 f))
    change mvpolyPolyRingHomDef_13 f x = mvpolyPolyRingHomDef_13 f (C M)
    rw [hlift, e]
    congr 1
    have h0 := congrArg (fun y => y.coeff 0) e
    simp only [mvpolyPolyRingHomDef_13, MvPolynomial.coeff_map] at h0
    simp at h0
    exact h0.symm
  have h_step_13287 : M.map (algHomAevalDef_4 f (K := K)).toRingHom = Polynomial.C t * p := by
    have := e
    rw [h_step_42628, hlift] at this
    exact C_injective _ _ this
  have hlc : M.leadingCoeff = rename Subtype.val q := by
    apply aux_injective_lem_117 f
    have h1 := Polynomial.leadingCoeff_map_of_injective (aux_injective_lem_117 f (K := K)) M
    rw [h_step_13287, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hp.leadingCoeff, mul_one] at h1
    exact h1.symm
  refine ⟨M, ?_, ?_, h_step_42628 ▸ hx⟩
  · rw [hlc]
    exact fun h0 => nonZeroDivisors.ne_zero hq
      (rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm))
  · rw [hlc, supported_eq_range_rename]
    exact (AlgHom.mem_range _).mpr ⟨q, rfl⟩

end aux_sym_5167.aux_sym_9444
