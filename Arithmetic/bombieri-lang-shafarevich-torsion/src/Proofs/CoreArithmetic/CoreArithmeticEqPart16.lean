import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
set_option autoImplicit false

private theorem core_arithmetic_eq_of_inj_lem_102 {A C Ω : Type} [CommRing A] [CommRing C] [Field Ω] [IsAlgClosed Ω]
    [Algebra A C] [Algebra.IsIntegral A C] (hinj : Function.Injective (algebraMap A C))
    (f : A →+* Ω) : ∃ g : C →+* Ω, g.comp (algebraMap A C) = f := by
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal C)
    (fun a ha => by
      have : algebraMap A C a = algebraMap A C 0 := by simpa using ha
      rw [hinj this]; exact P.zero_mem)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  let : Algebra (A ⧸ P) Ω := (RingHom.kerLift f).toAlgebra
  have : Module.IsTorsionFree (A ⧸ P) Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (RingHom.kerLift_injective f)
  have : Module.IsTorsionFree (A ⧸ P) (C ⧸ Q) := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  let g := IsAlgClosed.lift (R := A ⧸ P) (S := C ⧸ Q) (M := Ω)
  refine ⟨(g : C ⧸ Q →+* Ω).comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have := g.commutes (Ideal.Quotient.mk P a)
  simp only [RingHom.comp_apply, RingHom.coe_coe]
  rw [show Ideal.Quotient.mk Q (algebraMap A C a) = algebraMap (A ⧸ P) (C ⧸ Q) (Ideal.Quotient.mk P a) from rfl, this]
  rfl

private theorem core_arithmetic_eq_of_poly_inj_lem {B R Ω : Type} [CommRing B] [CommRing R] [Algebra B R] [Field Ω] [IsAlgClosed Ω]
    (hinj : Function.Injective (algebraMap B R)) (x : R) (hadj : Algebra.adjoin B {x} = ⊤)
    (p : Polynomial B) (hp : Polynomial.aeval x p = 0) (φ : B →+* Ω) (hφ : φ p.leadingCoeff ≠ 0) :
    ∃ ψ : R →+* Ω, ψ.comp (algebraMap B R) = φ := by
  set a := p.leadingCoeff
  let M := Submonoid.powers a
  let MatrixLinearNs1932 := Localization M
  let MatrixLinearNs2466 := Localization (Algebra.algebraMapSubmonoid R M)
  have hx : IsIntegral MatrixLinearNs1932 (algebraMap R MatrixLinearNs2466 x) :=
    is_integral_localization_at_leadingCoeff (Rₘ := MatrixLinearNs1932) (Sₘ := MatrixLinearNs2466) p hp (Submonoid.mem_powers a)
  have core_arithmetic_eq_lem_7230 : ∀ r : R, IsIntegral MatrixLinearNs1932 (algebraMap R MatrixLinearNs2466 r) := by
    intro r
    have hr : r ∈ Algebra.adjoin B {x} := hadj ▸ Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.mp hy]; exact hx
    | algebraMap b =>
      rw [← IsScalarTower.algebraMap_apply B R MatrixLinearNs2466, IsScalarTower.algebraMap_apply B MatrixLinearNs1932 MatrixLinearNs2466]
      exact isIntegral_algebraMap
    | add _ _ _ _ h1 h2 => rw [map_add]; exact h1.add h2
    | mul _ _ _ _ h1 h2 => rw [map_mul]; exact h1.mul h2
  have : Algebra.IsIntegral MatrixLinearNs1932 MatrixLinearNs2466 := ⟨fun z => by
    obtain ⟨⟨r, s, hs⟩, hz⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid R M) z
    obtain ⟨m, hm, rfl⟩ := hs
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := isUnit_iff_exists_inv.1 (IsLocalization.map_units MatrixLinearNs1932 ⟨m, hm⟩)
    have hz' : z = algebraMap R MatrixLinearNs2466 r * algebraMap MatrixLinearNs1932 MatrixLinearNs2466 v := by
      rw [← hz, mul_assoc, ← IsScalarTower.algebraMap_apply B R MatrixLinearNs2466,
        IsScalarTower.algebraMap_apply B MatrixLinearNs1932 MatrixLinearNs2466, ← map_mul]
      simp [core_arithmetic_eq_lem_15176]
    rw [hz']
    exact (core_arithmetic_eq_lem_7230 r).mul isIntegral_algebraMap⟩
  have h_inj_hyp_128 : Function.Injective (algebraMap MatrixLinearNs1932 MatrixLinearNs2466) :=
    localizationAlgebra_injective (Rₘ := MatrixLinearNs1932) (Sₘ := MatrixLinearNs2466) hinj
  have hu : IsUnit (φ a) := isUnit_iff_ne_zero.mpr hφ
  let h_step_hyp_34280 : MatrixLinearNs1932 →+* Ω := IsLocalization.Away.lift a hu
  obtain ⟨g, hg⟩ := core_arithmetic_eq_of_inj_lem_102 h_inj_hyp_128 h_step_hyp_34280
  refine ⟨g.comp (algebraMap R MatrixLinearNs2466), ?_⟩
  ext b
  have h1 := congrArg (fun f => f (algebraMap B MatrixLinearNs1932 b)) hg
  simp only [RingHom.comp_apply] at h1 ⊢
  rw [← IsScalarTower.algebraMap_apply B R MatrixLinearNs2466, IsScalarTower.algebraMap_apply B MatrixLinearNs1932 MatrixLinearNs2466, h1]
  exact IsLocalization.lift_eq _ _

private theorem core_arithmetic_ne_zero_of_inj_lem_2 {B R : Type} [CommRing B] [CommRing R] [IsDomain R] [Algebra B R]
    (hinj : Function.Injective (algebraMap B R)) (x : R) (hadj : Algebra.adjoin B {x} = ⊤)
    (h : R) (hh : h ≠ 0) : ∃ D : B, D ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω),
      φ D ≠ 0 → ∃ ψ : R →+* Ω, ψ h ≠ 0 ∧ ψ.comp (algebraMap B R) = φ := by
  have : IsDomain B := hinj.isDomain (algebraMap B R)
  by_cases halg : IsAlgebraic B x
  · obtain ⟨p, hp0, hp⟩ := halg
    have hR : (Algebra.adjoin B {x}).IsAlgebraic :=
      Algebra.isAlgebraic_adjoin_singleton_iff.mpr ⟨p, hp0, hp⟩
    have h_step_hyp_21558 : IsAlgebraic B h := hR h (hadj ▸ Algebra.mem_top)
    obtain ⟨c, hc0, t, ht⟩ := h_step_hyp_21558.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hh)
    refine ⟨p.leadingCoeff * c, mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) hc0, ?_⟩
    intro Ω _ _ φ hφ
    rw [map_mul] at hφ
    obtain ⟨ψ, hψ⟩ := core_arithmetic_eq_of_poly_inj_lem hinj x hadj p hp φ (left_ne_zero_of_mul hφ)
    refine ⟨ψ, fun h0 => right_ne_zero_of_mul hφ ?_, hψ⟩
    have := congrArg ψ ht
    rw [map_mul, h0, zero_mul, ← RingHom.comp_apply, hψ] at this
    exact this
  · have h_inj_hyp_244 : Function.Injective (Polynomial.aeval (R := B) x) :=
      transcendental_iff_injective.mp halg
    have hsurj : Function.Surjective (Polynomial.aeval (R := B) x) := by
      intro r
      have hr : r ∈ Algebra.adjoin B {x} := hadj ▸ Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
      exact hr
    let e : Polynomial B ≃ₐ[B] R := AlgEquiv.ofBijective (Polynomial.aeval x) ⟨h_inj_hyp_244, hsurj⟩
    set q := e.symm h with hq
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
      intro h0; apply hh; rw [← e.apply_symm_apply h, ← hq, h0, map_zero]
    refine ⟨q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr polynomial_rings_eq_lem_1442, ?_⟩
    intro Ω _ _ φ hφ
    have mvpoly_poly_coeff_eq_lem_106 : q.map φ ≠ 0 := by
      intro h0
      apply hφ
      have := congrArg (fun f => Polynomial.coeff f q.natDegree) h0
      simpa [Polynomial.coeff_map] using this
    obtain ⟨ξ, hξ⟩ : ∃ ξ, (q.map φ).eval ξ ≠ 0 := by
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      exact mvpoly_poly_coeff_eq_lem_106 (Polynomial.eq_zero_of_infinite_isRoot _ (by
        convert Set.infinite_univ (α := Ω); ext ξ; simp [coeff_ne_zero_of_val_lem ξ]))
    refine ⟨(Polynomial.eval₂RingHom φ ξ).comp (e.symm : R →+* Polynomial B), ?_, ?_⟩
    · simpa [Polynomial.eval_map, ← hq] using hξ
    · ext b
      simp

private theorem CoreArithmeticStruct326 {B S T : Type} [CommRing B] [CommRing S] [CommRing T] (f : B →+* S) (g : S →+* T)
    (hf : ∀ s : S, s ≠ 0 → ∃ D : B, D ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω),
      φ D ≠ 0 → ∃ ψ : S →+* Ω, ψ s ≠ 0 ∧ ψ.comp f = φ)
    (hg : ∀ t : T, t ≠ 0 → ∃ D : S, D ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : S →+* Ω),
      φ D ≠ 0 → ∃ ψ : T →+* Ω, ψ t ≠ 0 ∧ ψ.comp g = φ) :
    ∀ t : T, t ≠ 0 → ∃ D : B, D ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω),
      φ D ≠ 0 → ∃ ψ : T →+* Ω, ψ t ≠ 0 ∧ ψ.comp (g.comp f) = φ := by
  intro t ht
  obtain ⟨D', hD', hS⟩ := hg t ht
  obtain ⟨D, hD, hB⟩ := hf D' hD'
  refine ⟨D, hD, fun Ω _ _ φ hφ => ?_⟩
  obtain ⟨ψ₁, hψ₁, h_step_hyp_62122⟩ := hB Ω φ hφ
  obtain ⟨ψ₂, hψ₂, h_step_hyp_46022⟩ := hS Ω ψ₁ hψ₁
  exact ⟨ψ₂, hψ₂, by rw [← RingHom.comp_assoc, h_step_hyp_46022, h_step_hyp_62122]⟩

private theorem core_arithmetic_ne_zero_of_inj_lem {B R : Type} [CommRing B] [CommRing R] [IsDomain R] [Algebra B R]
    (hinj : Function.Injective (algebraMap B R)) (t : Finset R) :
    ∀ h : Algebra.adjoin B (t : Set R), h ≠ 0 → ∃ D : B, D ≠ 0 ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω), φ D ≠ 0 →
        ∃ ψ : Algebra.adjoin B (t : Set R) →+* Ω, ψ h ≠ 0 ∧
          ψ.comp (algebraMap B (Algebra.adjoin B (t : Set R))) = φ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro h hh
    have h_inj_hyp_128 : Function.Injective (algebraMap B (Algebra.adjoin B ((∅ : Finset R) : Set R))) :=
      fun a b hab => hinj (congrArg Subtype.val hab)
    have hadj : Algebra.adjoin B {(0 : Algebra.adjoin B ((∅ : Finset R) : Set R))} = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨z, hz⟩ -
      rw [Finset.coe_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hz
      obtain ⟨b, rfl⟩ := hz
      exact Subalgebra.algebraMap_mem _ b
    simpa using core_arithmetic_ne_zero_of_inj_lem_2 h_inj_hyp_128 0 hadj h hh
  | insert x t hx ih =>
    have hle : Algebra.adjoin B (t : Set R) ≤ Algebra.adjoin B ((insert x t : Finset R) : Set R) :=
      Algebra.adjoin_mono (by simp)
    let ι := Subalgebra.inclusion hle
    let : Algebra (Algebra.adjoin B (t : Set R)) (Algebra.adjoin B ((insert x t : Finset R) : Set R)) :=
      ι.toRingHom.toAlgebra
    have hxm : x ∈ Algebra.adjoin B ((insert x t : Finset R) : Set R) :=
      Algebra.subset_adjoin (by simp)
    have hadj : Algebra.adjoin (Algebra.adjoin B (t : Set R)) {(⟨x, hxm⟩ : Algebra.adjoin B ((insert x t : Finset R) : Set R))} = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨z, hz⟩ -
      induction hz using Algebra.adjoin_induction with
      | mem y hy =>
        rw [Finset.coe_insert, Set.mem_insert_iff] at hy
        rcases hy with rfl | hy
        · exact Algebra.subset_adjoin rfl
        · exact Subalgebra.algebraMap_mem _ (⟨y, Algebra.subset_adjoin hy⟩ : Algebra.adjoin B (t : Set R))
      | algebraMap b =>
        exact Subalgebra.algebraMap_mem _ (algebraMap B (Algebra.adjoin B (t : Set R)) b)
      | add _ _ _ _ h1 h2 => exact Subalgebra.add_mem _ h1 h2
      | mul _ _ _ _ h1 h2 => exact Subalgebra.mul_mem _ h1 h2
    have h_inj_hyp_128 : Function.Injective (algebraMap (Algebra.adjoin B (t : Set R))
        (Algebra.adjoin B ((insert x t : Finset R) : Set R))) := Subalgebra.inclusion_injective hle
    have key := CoreArithmeticStruct326 (algebraMap B (Algebra.adjoin B (t : Set R))) _ ih
      (fun h hh => core_arithmetic_ne_zero_of_inj_lem_2 h_inj_hyp_128 _ hadj h hh)
    have hcomp : (algebraMap (Algebra.adjoin B (t : Set R))
        (Algebra.adjoin B ((insert x t : Finset R) : Set R))).comp
          (algebraMap B (Algebra.adjoin B (t : Set R))) =
        algebraMap B (Algebra.adjoin B ((insert x t : Finset R) : Set R)) :=
      RingHom.ext fun b => ι.commutes b
    rwa [hcomp] at key

theorem MatrixLinearNs2372.F.core_arithmetic_eq_lem_14016 : MatrixLinearNs2372.F.InjStruct50 := by
  intro B R _ _ _ _ _ hinj h hh
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := B) (A := R)
  let e : Algebra.adjoin B (t : Set R) ≃ₐ[B] R :=
    (Subalgebra.equivOfEq _ _ ht).trans Subalgebra.topEquiv
  obtain ⟨D, hD, H⟩ := core_arithmetic_ne_zero_of_inj_lem hinj t (e.symm h) (by simpa using hh)
  refine ⟨D, hD, fun Ω _ _ φ hφ => ?_⟩
  obtain ⟨ψ, hψ, hψφ⟩ := H Ω φ hφ
  refine ⟨ψ.comp (e.symm : R →+* _), hψ, fun b => ?_⟩
  rw [← hψφ]
  simp
