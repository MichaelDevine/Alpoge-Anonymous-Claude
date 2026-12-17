import Proofs.Scheme.SchemeDerivationAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs1900

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

namespace SchemeIntermediateFieldNs10

open Polynomial IntermediateField

def polyAlgHomAevalDef_9 {K F : Type} [Field K] [Field F] [Algebra K F] (t x : F) (μ : K[X][X]) : Prop :=
  μ.Monic ∧ μ.eval₂ (aeval t : K[X] →ₐ[K] F).toRingHom x = 0 ∧
    ∀ ν : K[X][X], ν ≠ 0 → ν.eval₂ (aeval t : K[X] →ₐ[K] F).toRingHom x = 0 → μ.natDegree ≤ ν.natDegree

theorem aux_lem_31784 (K F : Type) [Field K] [Field F] [Algebra K F] (t : F)
    (h_step_25907 : AuxNs699 K F) (aux_sym_6778 : Transcendental K t) : FiniteDimensional K⟮t⟯ F := by
  obtain ⟨⟨x, hx, hfx⟩, -⟩ := h_step_25907
  have hxy : IsAlgebraic K⟮t⟯ x :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton hx aux_sym_6778
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic t)))
  let h_step_49977 := restrictScalars K K⟮t⟯⟮x⟯
  let h_step_16938 := restrictScalars K K⟮x⟯⟮t⟯
  let : Algebra K⟮t⟯ h_step_49977 := K⟮t⟯⟮x⟯.algebra
  let : Module K⟮t⟯ h_step_49977 := Algebra.toModule
  let : SMul K⟮t⟯ h_step_49977 := Algebra.toSMul
  let : Algebra K⟮x⟯ h_step_16938 := K⟮x⟯⟮t⟯.algebra
  let : Module K⟮x⟯ h_step_16938 := Algebra.toModule
  let : SMul K⟮x⟯ h_step_16938 := Algebra.toSMul
  have : FiniteDimensional K⟮t⟯ h_step_49977 :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hxy)
  have : FiniteDimensional h_step_49977 F := by
    unfold h_step_49977
    rw [adjoin_simple_comm]
    have : IsScalarTower K⟮x⟯ h_step_16938 F := isScalarTower_mid' K⟮x⟯⟮t⟯
    exact .right K⟮x⟯ h_step_16938 F
  have : IsScalarTower K⟮t⟯ h_step_49977 F := isScalarTower_mid' K⟮t⟯⟮x⟯
  exact .trans K⟮t⟯ h_step_49977 F

def auxDef_5620 : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun n : ℤ => toLex ((0 : ℝ), n)
      map_zero' := rfl
      map_add' := fun a b => by rw [← toLex_add, Prod.mk_add_mk, add_zero] })

theorem aux_lem_9580 : StrictMono auxDef_5620 := by
  apply WithZero.map'_strictMono
  intro a b hab
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hab⟩)

theorem aux_eq_zero_lem_1422 (γ : WithZero (Multiplicative ℤ)) : aux_sym_6360 (auxDef_5620 γ) = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp [aux_sym_6360]
  | coe n =>
    simp [aux_sym_6360, auxDef_5620, WithZero.map'_coe]
    rfl

theorem aux_lem_26257 (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (t : F)
    (hfin : FiniteDimensional K⟮t⟯ F) :
    IsDedekindDomain (integralClosure (Algebra.adjoin K {t}) F) ∧
      IsFractionRing (integralClosure (Algebra.adjoin K {t}) F) F := by
  open IntermediateField.algebraAdjoinAdjoin in
  have hsurj : Function.Surjective
      (aeval (R := K) (⟨t, Algebra.self_mem_adjoin_singleton K t⟩ : Algebra.adjoin K {t})) := by
    rintro ⟨y, hy⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    exact ⟨p, Subtype.ext ((Polynomial.aeval_subalgebra_coe p _ _).trans rfl)⟩
  have : IsPrincipalIdealRing (Algebra.adjoin K {t}) :=
    IsPrincipalIdealRing.of_surjective (R := K[X])
      (aeval (R := K) (⟨t, Algebra.self_mem_adjoin_singleton K t⟩ : Algebra.adjoin K {t})) hsurj
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero K⟮t⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮t⟯).injective
  exact ⟨integralClosure.isDedekindDomain (Algebra.adjoin K {t}) K⟮t⟯ F,
    integralClosure.isFractionRing_of_finite_extension K⟮t⟯ F⟩

theorem valuation_ideal_le_lem (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (t : F)
    (aux_sym_6778 : Transcendental K t) (hfin : FiniteDimensional K⟮t⟯ F) :
    (∀ x : F, (∀ u : Valuation F Γ, aux_sym_9762 K u → u t ≤ 1 → u x ≤ 1) →
      x ∈ integralClosure (Algebra.adjoin K {t}) F) ∧
    ∀ M : Ideal (integralClosure (Algebra.adjoin K {t}) F), M.IsMaximal → M ≠ ⊥ →
      ∃ u : Valuation F Γ, aux_sym_9762 K u ∧
        ∀ y : integralClosure (Algebra.adjoin K {t}) F, y ∈ M → u (y : F) < 1 := by
  classical
  obtain ⟨hD, h_step_34781⟩ := aux_lem_26257 K F t hfin
  let U : IsDedekindDomain.HeightOneSpectrum (integralClosure (Algebra.adjoin K {t}) F) →
      Valuation F Γ := fun v =>
    (v.valuation F).map auxDef_5620 aux_lem_9580.monotone
  have hU : ∀ v g, U v g = auxDef_5620 (v.valuation F g) := fun _ _ => rfl
  have hle : ∀ v g, U v g ≤ 1 ↔ v.valuation F g ≤ 1 := by
    intro v g
    rw [hU, ← map_one auxDef_5620]
    exact aux_lem_9580.le_iff_le
  have hlt : ∀ v g, U v g < 1 ↔ v.valuation F g < 1 := by
    intro v g
    rw [hU, ← map_one auxDef_5620]
    exact aux_lem_9580.lt_iff_lt
  have hmem : ∀ y ∈ Algebra.adjoin K {t}, y ∈ integralClosure (Algebra.adjoin K {t}) F :=
    fun y hy => (mem_integralClosure_iff _ _).2
      (isIntegral_algebraMap (x := (⟨y, hy⟩ : Algebra.adjoin K {t})))
  have hconst :
      ∀ v : IsDedekindDomain.HeightOneSpectrum (integralClosure (Algebra.adjoin K {t}) F),
      ∀ c : K, c ≠ 0 → v.valuation F (algebraMap K F c) = 1 := by
    intro v c hc
    have h1 := v.valuation_le_one (K := F)
      (⟨algebraMap K F c, hmem _ ((Algebra.adjoin K {t}).algebraMap_mem c)⟩ :
        integralClosure (Algebra.adjoin K {t}) F)
    have h2 := v.valuation_le_one (K := F)
      (⟨algebraMap K F c⁻¹, hmem _ ((Algebra.adjoin K {t}).algebraMap_mem c⁻¹)⟩ :
        integralClosure (Algebra.adjoin K {t}) F)
    have h3 : v.valuation F (algebraMap K F c) * v.valuation F (algebraMap K F c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : WithZero (Multiplicative ℤ))
          = v.valuation F (algebraMap K F c) * v.valuation F (algebraMap K F c⁻¹) := h3.symm
      _ ≤ v.valuation F (algebraMap K F c) * 1 := by gcongr; exact h2
      _ = v.valuation F (algebraMap K F c) := mul_one _
  have h_step_12597 : ∀ v, aux_sym_9762 K (U v) := by
    intro v
    refine ⟨fun g => aux_eq_zero_lem_1422 _, fun c => ?_⟩
    by_cases hc : c = 0
    · simp [hc, aux_sym_9748]
    · rw [hU, hconst v c hc, map_one]
      simp [aux_sym_9748]
      rfl
  refine ⟨fun x hx => ?_, fun M hM aux_sym_7333 => ?_⟩
  · have aux_sym_6589 :
        ∀ v : IsDedekindDomain.HeightOneSpectrum (integralClosure (Algebra.adjoin K {t}) F),
        v.valuation F x ≤ 1 := by
      intro v
      have ht : U v t ≤ 1 := by
        rw [hle]
        exact v.valuation_le_one (K := F)
          (⟨t, hmem _ (Algebra.self_mem_adjoin_singleton K t)⟩ :
            integralClosure (Algebra.adjoin K {t}) F)
      exact (hle v x).1 (hx (U v) (h_step_12597 v) ht)
    obtain ⟨a, rfl⟩ :=
      IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F x aux_sym_6589
    exact a.2
  · refine ⟨U ⟨M, hM.isPrime, aux_sym_7333⟩, h_step_12597 _, fun y hy => ?_⟩
    rw [hlt]
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
      (K := F) ⟨M, hM.isPrime, aux_sym_7333⟩ y).2 hy

theorem poly_exists_lem_9 (K F : Type) [Field K] [Field F] [Algebra K F] (t x : F)
    (aux_sym_6778 : Transcendental K t) (hx : x ∈ integralClosure (Algebra.adjoin K {t}) F) :
    ∃ μ : K[X][X], polyAlgHomAevalDef_9 t x μ := by
  classical
  let _ : Algebra K[X] F := (aeval t : K[X] →ₐ[K] F).toRingHom.toAlgebra
  have h_step_21209 : Function.Injective (aeval t : K[X] →ₐ[K] F) :=
    transcendental_iff_injective.mp aux_sym_6778
  have hinj : Function.Injective (algebraMap K[X] F) := h_step_21209
  have : Module.IsTorsionFree K[X] F := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hint : IsIntegral K[X] x := by
    have hA : Algebra.adjoin K {t} = (aeval t : K[X] →ₐ[K] F).range :=
      Algebra.adjoin_singleton_eq_range_aeval K t
    let e := AlgEquiv.ofInjective (aeval t : K[X] →ₐ[K] F) h_step_21209
    let φ : Algebra.adjoin K {t} →+* K[X] :=
      ((Subalgebra.equivOfEq _ _ hA).trans e.symm).toRingEquiv.toRingHom
    have hφ : (algebraMap K[X] F).comp φ =
        (RingHom.id F).comp (algebraMap (Algebra.adjoin K {t}) F) := by
      ext a
      change (aeval t : K[X] →ₐ[K] F) (φ a) = (a : F)
      have h2 : φ a = e.symm (Subalgebra.equivOfEq _ _ hA a) := rfl
      have h1 : (aeval t : K[X] →ₐ[K] F) (e.symm (Subalgebra.equivOfEq _ _ hA a)) =
          ((e (e.symm (Subalgebra.equivOfEq _ _ hA a)) :
            (aeval t : K[X] →ₐ[K] F).range) : F) := by
        rw [AlgEquiv.ofInjective_apply]
      rw [AlgEquiv.apply_symm_apply] at h1
      rw [h2, h1]
      rfl
    exact IsIntegral.map_of_comp_eq φ (RingHom.id F) hφ hx
  refine ⟨minpoly K[X] x, minpoly.monic hint, ?_, ?_⟩
  · have h := minpoly.aeval K[X] x
    rwa [aeval_def] at h
  · intro ν hν h0
    have hd := minpoly.isIntegrallyClosed_dvd hint (p := ν) (by rw [aeval_def]; exact h0)
    exact natDegree_le_of_dvd hd hν

theorem ideal_alg_hom_ne_of_poly_lem (K F : Type) [Field K] [Field F] [Algebra K F] (t x : F) (μ : K[X][X]) (b c : K)
    (aux_sym_6778 : Transcendental K t) (hμ : polyAlgHomAevalDef_9 t x μ) (hbc : (μ.map (evalRingHom b)).eval c = 0) :
    ∃ M : Ideal (integralClosure (Algebra.adjoin K {t}) F), M.IsMaximal ∧ M ≠ ⊥ ∧
      ∃ y₁ y₂ : integralClosure (Algebra.adjoin K {t}) F, (y₁ : F) = t - algebraMap K F b ∧
        (y₂ : F) = x - algebraMap K F c ∧ y₁ ∈ M ∧ y₂ ∈ M := by
  classical
  set T := Algebra.adjoin K {t} with hT
  have htT : t ∈ T := Algebra.self_mem_adjoin_singleton K t
  let f₀ : K[X] →+* T := (aeval (⟨t, htT⟩ : T)).toRingHom
  have hf₀ : ∀ P : K[X], ((f₀ P : T) : F) = aeval t P := fun P =>
    aeval_subalgebra_coe P T ⟨t, htT⟩
  have hcomp : (algebraMap T F).comp f₀ = (aeval t : K[X] →ₐ[K] F).toRingHom :=
    RingHom.ext fun P => hf₀ P
  have hxI : IsIntegral T x := by
    refine ⟨μ.map f₀, hμ.1.map f₀, ?_⟩
    rw [eval₂_map, hcomp]
    exact hμ.2.1
  let xA : integralClosure T F := ⟨x, hxI⟩
  let ψ : K[X] →+* integralClosure T F := (algebraMap T (integralClosure T F)).comp f₀
  let φ : K[X][X] →+* integralClosure T F := eval₂RingHom ψ xA
  have aux_sym_6589 : (integralClosure T F).val.toRingHom.comp ψ = (aeval t : K[X] →ₐ[K] F).toRingHom := by
    rw [← hcomp]
    rfl
  have key : ∀ P : K[X][X], ((φ P : integralClosure T F) : F) =
      P.eval₂ (aeval t : K[X] →ₐ[K] F).toRingHom x := by
    intro P
    have h := Polynomial.hom_eval₂ P ψ (integralClosure T F).val.toRingHom xA
    rw [aux_sym_6589] at h
    exact h
  have hint : φ.IsIntegral := by
    intro a
    obtain ⟨p, aux_sym_6094, hp⟩ := (mem_integralClosure_iff T F).1 a.2
    have hsurj : Function.Surjective f₀ := by
      intro s
      have hs : (s : F) ∈ (aeval t : K[X] →ₐ[K] F).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]
        exact s.2
      obtain ⟨P, hP⟩ := hs
      exact ⟨P, Subtype.ext ((hf₀ P).trans hP)⟩
    have hl : p ∈ lifts f₀ := (lifts_iff_coeff_lifts p).2 fun n => hsurj _
    obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl aux_sym_6094
    refine ⟨q.map C, hqm.map C, ?_⟩
    rw [eval₂_map]
    have h_step_41970 : φ.comp C = ψ := RingHom.ext fun P => eval₂_C ψ xA
    rw [h_step_41970]
    apply Subtype.ext
    show ((eval₂ ((algebraMap T (integralClosure T F)).comp f₀) a q : integralClosure T F) : F) = _
    rw [← eval₂_map, hq]
    exact (Polynomial.hom_eval₂ p (algebraMap T (integralClosure T F))
      (integralClosure T F).val.toRingHom a).trans hp
  let ev : K[X][X] →+* K := (evalRingHom c).comp (mapRingHom (evalRingHom b))
  have aux_sym_5181 : RingHom.ker φ ≤ RingHom.ker ev := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : P.eval₂ (aeval t : K[X] →ₐ[K] F).toRingHom x = 0 := by
      rw [← key, hP]
      rfl
    have hμ1 : μ ≠ 1 := by
      intro h
      have h' := hμ.2.1
      rw [h, eval₂_one] at h'
      exact one_ne_zero h'
    have hr : (P %ₘ μ).eval₂ (aeval t : K[X] →ₐ[K] F).toRingHom x = 0 := by
      have e := congrArg (fun Q => Q.eval₂ (aeval t : K[X] →ₐ[K] F).toRingHom x)
        (modByMonic_add_div P μ)
      simp only [eval₂_add, eval₂_mul, hμ.2.1, zero_mul, add_zero, h0] at e
      exact e
    have hr0 : P %ₘ μ = 0 := by
      by_contra aux_sym_8036
      exact absurd (hμ.2.2 _ aux_sym_8036 hr) (not_le.2 (natDegree_modByMonic_lt P hμ.1 hμ1))
    have hPe : P = μ * (P /ₘ μ) := by
      have e := modByMonic_add_div P μ
      rw [hr0, zero_add] at e
      exact e.symm
    have aux_sym_398 : ev μ = 0 := hbc
    rw [hPe, map_mul, aux_sym_398, zero_mul]
  have aux_sym_8036 : Ideal.map φ (RingHom.ker ev) ≠ ⊤ := by
    rw [Ne, Ideal.map_eq_top_iff_of_ker_le φ aux_sym_5181 hint]
    exact RingHom.ker_ne_top ev
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
  have h1 : φ (C (X : K[X]) - C (C b)) ∈ M :=
    hle (Ideal.mem_map_of_mem φ (by simp [RingHom.mem_ker, ev]))
  have h2 : φ ((X : K[X][X]) - C (C c)) ∈ M :=
    hle (Ideal.mem_map_of_mem φ (by simp [RingHom.mem_ker, ev]))
  have aux_sym_5336 : ((φ (C (X : K[X]) - C (C b)) : integralClosure T F) : F) = t - algebraMap K F b := by
    rw [key]
    simp
  have aux_sym_5555 : ((φ ((X : K[X][X]) - C (C c)) : integralClosure T F) : F) =
      x - algebraMap K F c := by
    rw [key]
    simp
  refine ⟨M, hM, ?_, _, _, aux_sym_5336, aux_sym_5555, h1, h2⟩
  intro hbot
  rw [hbot, Ideal.mem_bot] at h1
  have h3 : t - algebraMap K F b = 0 := by
    rw [← aux_sym_5336, h1]
    rfl
  exact aux_sym_6778 (by rw [sub_eq_zero.1 h3]; exact isAlgebraic_algebraMap b)

theorem alg_hom_eq_of_valuation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) (c : K) (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).mpr hc
  have h1 := hu.1 (algebraMap K F c)
  have h2 := hu.2 c
  unfold aux_sym_6360 at h1
  unfold aux_sym_9748 at h2
  simp only [h0, ↓reduceDIte] at h1 h2
  have h3 : WithZero.unzero h0 = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext h1 (by simpa using h2)
  rw [← WithZero.coe_unzero h0, h3]
  rfl

theorem alg_hom_le_of_valuation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (alg_hom_eq_of_valuation_lem_28 hu c hc).le

theorem eval_le_of_valuation_poly_lem_3 {F : Type} [Field F] {u : Valuation F Γ} (Q : F[X])
    (hQ : ∀ i, u (Q.coeff i) ≤ 1) {y : F} (hy : u y ≤ 1) : u (Q.eval y) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine u.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_of_le_one_of_le (hQ i) (Right.pow_le_one_of_le hy)

theorem eval_le_of_valuation_poly_lem_4 {F : Type} [Field F] {u : Valuation F Γ} (Q : F[X])
    (hQ : ∀ i, u (Q.coeff i) ≤ 1) {y z : F} (hy : u y ≤ 1) (hz : u z ≤ 1) :
    u (Q.eval y - Q.eval z) ≤ u (y - z) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine u.map_sum_le fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hs : u (∑ j ∈ Finset.range i, y ^ j * z ^ (i - 1 - j)) ≤ 1 :=
    u.map_sum_le fun j _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_of_le_one_of_le (Right.pow_le_one_of_le hy) (Right.pow_le_one_of_le hz)
  calc u (Q.coeff i) * (u (∑ j ∈ Finset.range i, y ^ j * z ^ (i - 1 - j)) * u (y - z))
      ≤ 1 * (1 * u (y - z)) := mul_le_mul' (hQ i) (mul_le_mul_left hs _)
    _ = u (y - z) := by rw [one_mul, one_mul]

theorem le_of_valuation_poly_lem_21 {F : Type} [Field F] {u : Valuation F Γ} (Q : F[X]) (hm : Q.Monic)
    (hQ : ∀ i, u (Q.coeff i) ≤ 1) {x : F} (hx : Q.eval x = 0) : u x ≤ 1 := by
  by_contra h
  push Not at h
  have hs := congrArg (eval x) hm.as_sum
  rw [hx, eval_add, eval_pow, eval_X, eval_finsetSum] at hs
  have hxn : x ^ Q.natDegree = -∑ i ∈ Finset.range Q.natDegree, eval x (C (Q.coeff i) * X ^ i) :=
    eq_neg_of_add_eq_zero_left hs.symm
  have hn : Q.natDegree ≠ 0 := by
    intro h0
    rw [h0, Finset.sum_range_zero, pow_zero, neg_zero] at hxn
    exact one_ne_zero hxn
  have hle : u x ^ Q.natDegree ≤ u x ^ (Q.natDegree - 1) := by
    rw [← map_pow, hxn, Valuation.map_neg]
    refine u.map_sum_le fun i hi => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow]
    calc u (Q.coeff i) * u x ^ i ≤ 1 * u x ^ (Q.natDegree - 1) :=
          mul_le_mul' (hQ i) ((pow_le_pow_iff_right₀ h).mpr
            (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)))
      _ = u x ^ (Q.natDegree - 1) := one_mul _
  have := (pow_le_pow_iff_right₀ h).mp hle
  omega

theorem alg_hom_eval_eq_zero_of_valuation_lem (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (u : Valuation F Γ) (t x : F) (b : K) (μ : K[X][X]) (hu : aux_sym_9762 K u)
    (hb : u (t - algebraMap K F b) < 1) (hm : μ.Monic)
    (h0 : μ.eval₂ (aeval t : K[X] →ₐ[K] F).toRingHom x = 0) :
    (∃ c : K, u (x - algebraMap K F c) < 1) ∧
      ∀ c : K, u (x - algebraMap K F c) < 1 → (μ.map (evalRingHom b)).eval c = 0 := by
  have ht : u t ≤ 1 := by
    have : t = (t - algebraMap K F b) + algebraMap K F b := by ring
    rw [this]
    exact u.map_add_le hb.le (alg_hom_le_of_valuation_lem_6 hu b)
  have hP : ∀ P : K[X], ∀ i, u ((P.map (algebraMap K F)).coeff i) ≤ 1 := fun P i => by
    rw [coeff_map]; exact alg_hom_le_of_valuation_lem_6 hu _
  set Q : F[X] := μ.map (aeval t : K[X] →ₐ[K] F).toRingHom with h_step_49587
  have aux_sym_9943 : ∀ i, Q.coeff i = aeval t (μ.coeff i) := fun i => by
    rw [h_step_49587, coeff_map]; rfl
  have hQ : ∀ i, u (Q.coeff i) ≤ 1 := fun i => by
    rw [aux_sym_9943, ← eval_map_algebraMap]; exact eval_le_of_valuation_poly_lem_3 _ (hP _) ht
  have hQx : Q.eval x = 0 := by rw [h_step_49587, eval_map]; exact h0
  have hx : u x ≤ 1 := le_of_valuation_poly_lem_21 Q (hm.map _) hQ hQx
  set ν : K[X] := μ.map (evalRingHom b) with h_step_7405
  set ν' : F[X] := ν.map (algebraMap K F) with h_step_22011
  have h_step_29439 : ∀ i, ν'.coeff i = algebraMap K F ((μ.coeff i).eval b) := fun i => by
    rw [h_step_22011, coeff_map, h_step_7405, coeff_map, coe_evalRingHom]
  have hν' : ∀ i, u (ν'.coeff i) ≤ 1 := hP ν
  have h_step_41736 : u (ν'.eval x) ≤ u (t - algebraMap K F b) := by
    have aux_sym_1538 : ν'.natDegree < μ.natDegree + 1 :=
      Nat.lt_succ_of_le ((natDegree_map_le).trans natDegree_map_le)
    have aux_sym_5488 : Q.natDegree < μ.natDegree + 1 := Nat.lt_succ_of_le natDegree_map_le
    have he : ν'.eval x = -(Q.eval x - ν'.eval x) := by rw [hQx]; ring
    rw [he, Valuation.map_neg, eval_eq_sum_range' aux_sym_5488, eval_eq_sum_range' aux_sym_1538,
      ← Finset.sum_sub_distrib]
    refine u.map_sum_le fun i _ => ?_
    rw [← sub_mul, map_mul, aux_sym_9943, h_step_29439, ← eval_map_algebraMap, ← eval₂_at_apply, ← eval_map]
    calc u (((μ.coeff i).map (algebraMap K F)).eval t -
          ((μ.coeff i).map (algebraMap K F)).eval (algebraMap K F b)) * u (x ^ i)
        ≤ u (t - algebraMap K F b) * 1 :=
          mul_le_mul' (eval_le_of_valuation_poly_lem_4 _ (hP _) ht (alg_hom_le_of_valuation_lem_6 hu b))
            (by rw [map_pow]; exact Right.pow_le_one_of_le hx)
      _ = u (t - algebraMap K F b) := mul_one _
  have hlt : u (ν'.eval x) < 1 := h_step_41736.trans_lt hb
  refine ⟨?_, fun c hc => ?_⟩
  · have hsplit : ν = (ν.roots.map fun a => X - C a).prod :=
      (IsAlgClosed.splits ν).eq_prod_roots_of_monic (hm.map _)
    have aux_sym_8200 : ν'.eval x = (ν.roots.map fun a => x - algebraMap K F a).prod := by
      rw [h_step_22011]
      conv_lhs => rw [hsplit]
      simp [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map]
    rw [aux_sym_8200, map_multiset_prod, Multiset.map_map] at hlt
    by_contra hno
    push Not at hno
    refine absurd hlt (not_lt.mpr (Multiset.one_le_prod_of_one_le fun y hy => ?_))
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hy
    exact hno a
  · have hxc : u (algebraMap K F c) ≤ 1 := alg_hom_le_of_valuation_lem_6 hu c
    have hd := eval_le_of_valuation_poly_lem_4 ν' hν' hx hxc
    have h_step_41280 : ν'.eval (algebraMap K F c) = algebraMap K F (ν.eval c) := by
      rw [h_step_22011, eval_map, eval₂_at_apply]
    have aux_sym_6589 : u (algebraMap K F (ν.eval c)) < 1 := by
      have : algebraMap K F (ν.eval c) = ν'.eval x - (ν'.eval x - ν'.eval (algebraMap K F c)) := by
        rw [h_step_41280]; ring
      rw [this]
      exact lt_of_le_of_lt (u.map_sub _ _) (max_lt hlt (hd.trans_lt hc))
    by_contra aux_sym_8036
    rw [alg_hom_eq_of_valuation_lem_28 hu _ aux_sym_8036] at aux_sym_6589
    exact lt_irrefl _ aux_sym_6589

theorem norm_sum_le_of_multiset_lem {E : Type} [NormedField E] [IsUltrametricDist E] (s : Multiset E)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ x ∈ s, ‖x‖ ≤ B) : ‖s.sum‖ ≤ B := by
  induction s using Multiset.induction_on with
  | empty => simpa using hB
  | cons a s ih =>
    rw [Multiset.sum_cons]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Multiset.mem_cons_self a s)
    · exact ih fun x hx => h x (Multiset.mem_cons_of_mem hx)

theorem norm_prod_eq_of_multiset_lem_2 {E : Type} [NormedField E] (s : Multiset E) :
    ‖s.prod‖ = (s.map (fun x => ‖x‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

theorem norm_le_of_multiset_prod_lem {E : Type} [NormedField E] [IsUltrametricDist E] (s : Multiset E)
    (k : ℕ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ t ∈ Multiset.powersetCard k s, ‖t.prod‖ ≤ B) :
    ‖s.esymm k‖ ≤ B := by
  unfold Multiset.esymm
  refine norm_sum_le_of_multiset_lem _ B hB ?_
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  exact h t ht

theorem poly_norm_eq_zero_lem_2 (E : Type) [NormedField E] [IsUltrametricDist E] [IsAlgClosed E]
    (Q : E[X]) (hQ : Q.Monic) (hd : 0 < Q.natDegree) :
    ∃ α : E, Q.eval α = 0 ∧ ∀ i, ‖Q.coeff i‖ ≤ ‖α‖ ^ (Q.natDegree - i) := by
  have hcard : Q.roots.card = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have aux_sym_8036 : Q.roots ≠ 0 := by
    intro h
    rw [h, Multiset.card_zero] at hcard
    omega
  obtain ⟨α, hα, hmax⟩ := Multiset.exists_max_image (fun r : E => ‖r‖) aux_sym_8036
  refine ⟨α, (Polynomial.mem_roots hQ.ne_zero).1 hα, fun i => ?_⟩
  by_cases hi : i ≤ Q.natDegree
  · rw [Polynomial.coeff_eq_esymm_roots_of_card hcard hi, hQ.leadingCoeff, one_mul, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine norm_le_of_multiset_prod_lem _ _ _ (pow_nonneg (norm_nonneg _) _) fun t ht => ?_
    obtain ⟨aux_sym_1270, htc⟩ := Multiset.mem_powersetCard.1 ht
    rw [norm_prod_eq_of_multiset_lem_2, ← htc]
    calc (t.map (fun x => ‖x‖)).prod ≤ (t.map (fun _ => ‖α‖)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
            (fun r hr => hmax r (Multiset.mem_of_le aux_sym_1270 hr))
      _ = ‖α‖ ^ Multiset.card t := by rw [Multiset.map_const', Multiset.prod_replicate]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    exact pow_nonneg (norm_nonneg _) _

theorem norm_eq_lem_28 (K : Type) [NormedField K] [IsUltrametricDist K]
    (h2 : ‖(2 : K)‖ = 1 / 2) (k : ℕ) : ‖((2 * k + 1 : ℕ) : K)‖ = 1 := by
  have aux_sym_6640 : ‖((k : ℕ) : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K k
  have hk : ‖((2 : K) * (k : K))‖ < ‖(1 : K)‖ := by
    rw [norm_mul, norm_one, h2]
    nlinarith [norm_nonneg ((k : ℕ) : K)]
  push_cast
  rw [add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hk), norm_one]
  exact max_eq_left (by rw [norm_one] at hk; exact hk.le)

theorem norm_le_lem_111 (K : Type) [NormedField K] [IsUltrametricDist K]
    (h2 : ‖(2 : K)‖ = 1 / 2) (k : ℕ) (η : K) (hη : η ^ (2 * k + 1) = 1) (aux_sym_8036 : η ≠ 1) :
    1 ≤ ‖η - 1‖ := by
  by_contra hlt
  push Not at hlt
  have h_step_21851 : ‖η‖ ≤ 1 := by
    have : η = (η - 1) + 1 := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlt.le (by simp))
  have aux_sym_5406 : ∀ j : ℕ, ‖η ^ j - 1‖ < 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have : η ^ (j + 1) - 1 = η * (η ^ j - 1) + (η - 1) := by ring
      rw [this]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hlt)
      rw [norm_mul]
      calc ‖η‖ * ‖η ^ j - 1‖ ≤ 1 * ‖η ^ j - 1‖ :=
            mul_le_mul_of_nonneg_right h_step_21851 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact ih
  have hsum : ∀ n : ℕ, ‖(∑ j ∈ Finset.range n, η ^ j) - (n : K)‖ < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have : (∑ j ∈ Finset.range n, η ^ j) + η ^ n - ((n : K) + 1) =
          ((∑ j ∈ Finset.range n, η ^ j) - n) + (η ^ n - 1) := by ring
      rw [this]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ih (aux_sym_5406 n))
  have hz : ∑ j ∈ Finset.range (2 * k + 1), η ^ j = 0 := by
    have h := geom_sum_mul η (2 * k + 1)
    rw [hη, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 aux_sym_8036)
  have := hsum (2 * k + 1)
  rw [hz, zero_sub, norm_neg, norm_eq_lem_28 K h2 k] at this
  exact lt_irrefl _ this

theorem norm_le_of_finset_lem_3 (K : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    (h2 : ‖(2 : K)‖ = 1 / 2) (T : Finset K) : ∃ b : K, ‖b‖ ≤ 1 ∧ ∀ r ∈ T, 1 ≤ ‖b - r‖ := by
  have hm1 : ‖((2 * T.card + 1 : ℕ) : K)‖ = 1 := norm_eq_lem_28 K h2 T.card
  have : NeZero ((2 * T.card + 1 : ℕ) : K) :=
    ⟨fun h => by rw [h, norm_zero] at hm1; exact zero_ne_one hm1⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (2 * T.card + 1)
  have h_step_20110 : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ.pow_eq_one
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h
  have h_step_54295 : ∀ i j, i < 2 * T.card + 1 → j < 2 * T.card + 1 → i < j →
      1 ≤ ‖ζ ^ j - ζ ^ i‖ := by
    intro i j hi hj hij
    have : ζ ^ j - ζ ^ i = ζ ^ i * (ζ ^ (j - i) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hij.le, mul_one]
    rw [this, norm_mul, norm_pow, h_step_20110, one_pow, one_mul]
    refine norm_le_lem_111 K h2 T.card _ ?_ ?_
    · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  by_contra hcon
  push Not at hcon
  have h_step_46044 : ∀ i : ℕ, ∃ r ∈ T, ‖ζ ^ i - r‖ < 1 := fun i =>
    hcon _ (by rw [norm_pow, h_step_20110, one_pow])
  choose f h_step_48527 hfl using h_step_46044
  obtain ⟨i, hi, j, hj, hij, h_step_16239⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (2 * T.card + 1)) (t := T) (by simp; omega) (f := f)
    (fun i _ => h_step_48527 i)
  simp only [Finset.mem_range] at hi hj
  have key : ∀ a c, a < 2 * T.card + 1 → c < 2 * T.card + 1 → a < c → f a = f c → False := by
    intro a c ha hc hac he
    have h1 := hfl a
    have h3 := hfl c
    rw [he] at h1
    have hlt : ‖ζ ^ c - ζ ^ a‖ < 1 := by
      have : ζ ^ c - ζ ^ a = (ζ ^ c - f c) + -(ζ ^ a - f c) := by ring
      rw [this]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h3 ?_)
      rw [norm_neg]
      exact h1
    exact absurd (h_step_54295 a c ha hc hac) (not_le.2 hlt)
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j hi hj h h_step_16239
  · exact key j i hj hi h h_step_16239.symm

theorem norm_coeff_le_of_poly_lem (K : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    (h2 : ‖(2 : K)‖ = 1 / 2) (P : K[X]) :
    ∃ b : K, ‖b‖ ≤ 1 ∧ ∀ n, ‖P.coeff n‖ ≤ ‖P.eval b‖ := by
  by_cases hP : P = 0
  · exact ⟨0, by simp, fun n => by simp [hP]⟩
  have hcard : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨b, hb, h_step_6004⟩ := norm_le_of_finset_lem_3 K h2 P.roots.toFinset
  refine ⟨b, hb, fun n => ?_⟩
  have aux_sym_3753 : ∀ u : Multiset K, 1 ≤ (u.map (fun r => max 1 ‖r‖)).prod := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ih
  have heval : ‖P.eval b‖ = ‖P.leadingCoeff‖ * (P.roots.map (fun a => ‖b - a‖)).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map,
      norm_mul, norm_prod_eq_of_multiset_lem_2, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro a _
    simp
  have aux_sym_8976 : (P.roots.map (fun r => max 1 ‖r‖)).prod ≤
      (P.roots.map (fun a => ‖b - a‖)).prod := by
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le_one.trans (le_max_left _ _)) ?_
    intro r hr
    have h_step_34892 : 1 < ‖r‖ → ‖r‖ ≤ ‖b - r‖ := by
      intro hr1
      have h_step_42392 : ‖b‖ ≠ ‖-r‖ := by rw [norm_neg]; exact ne_of_lt (lt_of_le_of_lt hb hr1)
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_step_42392, norm_neg]
      exact le_max_right _ _
    by_cases hr1 : ‖r‖ ≤ 1
    · have h1 : 1 ≤ ‖b - r‖ := h_step_6004 r (Multiset.mem_toFinset.2 hr)
      exact max_le h1 (hr1.trans h1)
    · push Not at hr1
      exact max_le (hr1.le.trans (h_step_34892 hr1)) (h_step_34892 hr1)
  by_cases hn : n ≤ P.natDegree
  · rw [Polynomial.coeff_eq_esymm_roots_of_card hcard hn, heval, norm_mul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_le_of_multiset_prod_lem _ _ _ (zero_le_one.trans (aux_sym_3753 _)) fun t ht => ?_).trans aux_sym_8976
    obtain ⟨aux_sym_1270, -⟩ := Multiset.mem_powersetCard.1 ht
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 aux_sym_1270
    rw [hu, norm_prod_eq_of_multiset_lem_2, Multiset.map_add, Multiset.prod_add]
    calc (t.map (fun x => ‖x‖)).prod ≤ (t.map (fun r => max 1 ‖r‖)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
            (fun _ _ => le_max_right _ _)
      _ ≤ (t.map (fun r => max 1 ‖r‖)).prod * (u.map (fun r => max 1 ‖r‖)).prod :=
          le_mul_of_one_le_right (zero_le_one.trans (aux_sym_3753 _)) (aux_sym_3753 _)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    exact norm_nonneg _

theorem poly_norm_eq_zero_lem :
    (∀ (E : Type) [NormedField E] [IsUltrametricDist E] [IsAlgClosed E] (Q : E[X]), Q.Monic →
      0 < Q.natDegree → ∃ α : E, Q.eval α = 0 ∧ ∀ i, ‖Q.coeff i‖ ≤ ‖α‖ ^ (Q.natDegree - i)) ∧
    ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K], ‖(2 : K)‖ = 1 / 2 →
      ∀ P : K[X], ∃ b : K, ‖b‖ ≤ 1 ∧ ∀ n, ‖P.coeff n‖ ≤ ‖P.eval b‖ := by
  refine ⟨fun E _ _ _ Q hQ hd => poly_norm_eq_zero_lem_2 E Q hQ hd, fun K _ _ _ h2 P => ?_⟩
  exact norm_coeff_le_of_poly_lem K h2 P

def valuationPolyNormDef (K : Type) [NormedField K] [IsUltrametricDist K] : Valuation K[X] NNReal where
  toFun P := ⟨P.gaussNorm (NormedField.toAbsoluteValue K) 1, P.gaussNorm_nonneg _ zero_le_one⟩
  map_zero' := by
    ext
    show Polynomial.gaussNorm (NormedField.toAbsoluteValue K) 1 (0 : K[X]) = 0
    simp
  map_one' := by
    ext
    show Polynomial.gaussNorm (NormedField.toAbsoluteValue K) 1 (1 : K[X]) = 1
    rw [← Polynomial.C_1, Polynomial.gaussNorm_C]
    simp
  map_mul' P Q := by
    ext
    exact Polynomial.gaussNorm_mul (fun a b => by
      simpa only [NormedField.toAbsoluteValue_apply] using
        (IsUltrametricDist.isNonarchimedean_norm (R := K)) a b) one_pos P Q
  map_add_le_max' P Q := by
    have h := Polynomial.isNonarchimedean_gaussNorm (NormedField.toAbsoluteValue K) (fun a b => by
      simpa only [NormedField.toAbsoluteValue_apply] using
        (IsUltrametricDist.isNonarchimedean_norm (R := K)) a b) zero_le_one P Q
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (by exact h)
    · exact le_max_of_le_right (by exact h)

theorem norm_nnreal_eq_of_poly_lem (K : Type) [NormedField K] [IsUltrametricDist K] (P : K[X]) :
    ((valuationPolyNormDef K P : NNReal) : ℝ) = P.gaussNorm (NormedField.toAbsoluteValue K) 1 := rfl

theorem poly_le_of_norm_lem (K : Type) [NormedField K] [IsUltrametricDist K] :
    nonZeroDivisors K[X] ≤ (valuationPolyNormDef K).supp.primeCompl := by
  intro s hs
  change s ∉ (valuationPolyNormDef K).supp
  rw [Valuation.mem_supp_iff]
  intro h0
  have h1 : ((valuationPolyNormDef K s : NNReal) : ℝ) = 0 := by rw [h0]; rfl
  rw [norm_nnreal_eq_of_poly_lem, Polynomial.gaussNorm_eq_zero_iff _ _
    (fun x hx => by simpa using hx) one_pos] at h1
  exact nonZeroDivisors.ne_zero hs h1

def valuationNormNnrealDef (K : Type) [NormedField K] [IsUltrametricDist K] :
    Valuation (RatFunc K) NNReal :=
  (valuationPolyNormDef K).extendToLocalization (poly_le_of_norm_lem K) (RatFunc K)

def normNnrealDef (K : Type) [NormedField K] [IsUltrametricDist K] :
    AbsoluteValue (RatFunc K) ℝ where
  toFun x := ((valuationNormNnrealDef K x : NNReal) : ℝ)
  map_mul' x y := by simp [map_mul]
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    have h := (valuationNormNnrealDef K).map_add x y
    have h' : ((valuationNormNnrealDef K (x + y) : NNReal) : ℝ) ≤
        max ((valuationNormNnrealDef K x : NNReal) : ℝ) ((valuationNormNnrealDef K y : NNReal) : ℝ) := by
      exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))


theorem poly_ring_hom_le_lem (K : Type) [NormedField K] [IsUltrametricDist K] :
    ∃ (L : Type) (_ : NormedField L) (_ : IsUltrametricDist L) (φ : K[X] →+* L),
      Function.Injective φ ∧ ∀ P : K[X], (∀ n, ‖P.coeff n‖ ≤ ‖φ P‖) ∧ ∃ n, ‖φ P‖ = ‖P.coeff n‖ := by
  let _ : NormedField (RatFunc K) := (normNnrealDef K).toNormedField
  have hn : ∀ x : RatFunc K, ‖x‖ = ((valuationNormNnrealDef K x : NNReal) : ℝ) := fun x => rfl
  have aux_sym_5060 : ∀ P : K[X], ‖algebraMap K[X] (RatFunc K) P‖ =
      P.gaussNorm (NormedField.toAbsoluteValue K) 1 := by
    intro P
    rw [hn, valuationNormNnrealDef, Valuation.extendToLocalization_apply_map_apply]
    rfl
  have _ : IsUltrametricDist (RatFunc K) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (fun x y => by
      simp only [hn]
      exact_mod_cast (valuationNormNnrealDef K).map_add x y)
  refine ⟨RatFunc K, inferInstance, inferInstance, algebraMap K[X] (RatFunc K),
    IsFractionRing.injective _ _, fun P => ⟨fun n => ?_, ?_⟩⟩
  · rw [aux_sym_5060]
    simpa using P.le_gaussNorm (NormedField.toAbsoluteValue K) zero_le_one n
  · obtain ⟨n, h⟩ := P.exists_eq_gaussNorm (NormedField.toAbsoluteValue K) 1
    exact ⟨n, by rw [aux_sym_5060, h]; simp⟩

theorem of_norm_lem_42 (L : Type) [NormedField L] [IsUltrametricDist L] :
    IsUltrametricDist (UniformSpace.Completion L) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b =>
    simpa only [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe] using
      IsUltrametricDist.norm_add_le_max a b

theorem ring_hom_norm_eq_lem_2 (L : Type) [NormedField L] (h : ∀ x : L, x ≠ 0 → ‖x‖ = 1) :
    ∃ (Ω : Type) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : IsAlgClosed Ω)
      (ψ : L →+* Ω), ∀ x, ‖ψ x‖ = ‖x‖ := by
  classical
  let : NormedField (AlgebraicClosure L) :=
    (AbsoluteValue.trivial : AbsoluteValue (AlgebraicClosure L) ℝ).toNormedField
  have hn : ∀ z : AlgebraicClosure L, ‖z‖ = if z = 0 then 0 else 1 := fun z => rfl
  have : IsUltrametricDist (AlgebraicClosure L) := by
    refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => ?_
    simp only [hn]
    split_ifs <;> simp_all
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, AlgebraicClosure.isAlgClosed L,
    algebraMap L (AlgebraicClosure L), fun x => ?_⟩
  rw [hn]
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx, h x hx]

theorem ring_hom_norm_eq_lem_5 (L : Type) [NormedField L] [IsUltrametricDist L]
    (h : ∃ x : L, x ≠ 0 ∧ ‖x‖ ≠ 1) :
    ∃ (Ω : Type) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : IsAlgClosed Ω)
      (ψ : L →+* Ω), ∀ x, ‖ψ x‖ = ‖x‖ := by
  have := of_norm_lem_42 L
  have hc : ∃ y : UniformSpace.Completion L, y ≠ 0 ∧ ‖y‖ ≠ 1 := by
    obtain ⟨x, hx0, hx1⟩ := h
    refine ⟨(x : UniformSpace.Completion L), ?_, ?_⟩
    · rw [← norm_ne_zero_iff, UniformSpace.Completion.norm_coe]
      exact norm_ne_zero_iff.2 hx0
    · rwa [UniformSpace.Completion.norm_coe]
  let : NontriviallyNormedField (UniformSpace.Completion L) :=
    NontriviallyNormedField.ofNormNeOne hc
  let : NormedField (AlgebraicClosure (UniformSpace.Completion L)) :=
    spectralNorm.normedField (UniformSpace.Completion L)
      (AlgebraicClosure (UniformSpace.Completion L))
  have : IsUltrametricDist (AlgebraicClosure (UniformSpace.Completion L)) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K := UniformSpace.Completion L)
        (L := AlgebraicClosure (UniformSpace.Completion L)))
  refine ⟨AlgebraicClosure (UniformSpace.Completion L), inferInstance, inferInstance,
    AlgebraicClosure.isAlgClosed _,
    (algebraMap (UniformSpace.Completion L) (AlgebraicClosure (UniformSpace.Completion L))).comp
      UniformSpace.Completion.coeRingHom, fun x => ?_⟩
  change spectralNorm (UniformSpace.Completion L) (AlgebraicClosure (UniformSpace.Completion L))
    (algebraMap (UniformSpace.Completion L) _ (x : UniformSpace.Completion L)) = ‖x‖
  rw [spectralNorm_extends, UniformSpace.Completion.norm_coe]

theorem ring_hom_norm_eq_lem_4 (L : Type) [NormedField L] [IsUltrametricDist L] :
    ∃ (Ω : Type) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : IsAlgClosed Ω) (ψ : L →+* Ω),
      ∀ x, ‖ψ x‖ = ‖x‖ := by
  by_cases h : ∃ x : L, x ≠ 0 ∧ ‖x‖ ≠ 1
  · exact ring_hom_norm_eq_lem_5 L h
  · push Not at h
    exact ring_hom_norm_eq_lem_2 L h

theorem poly_alg_hom_lem_6 (K F : Type) [Field K] [Field F] [Algebra K F] (t : F)
    (aux_sym_6778 : Transcendental K t) (P : K[X]) :
    (((RatFunc.algEquivOfTranscendental t aux_sym_6778) (algebraMap K[X] (RatFunc K) P) : K⟮t⟯) : F) =
      aeval t P := by
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  rw [← IntermediateField.aeval_coe]
  simp

theorem poly_ring_hom_eq_of_eval_lem (K F Ω : Type) [Field K] [Field F] [Algebra K F] [Field Ω]
    [IsAlgClosed Ω] (t x : F) (μ : K[X][X]) (φ : K[X] →+* Ω) (α : Ω)
    (aux_sym_6778 : Transcendental K t) (hfin : FiniteDimensional K⟮t⟯ F) (hμ : polyAlgHomAevalDef_9 t x μ)
    (hφ : Function.Injective φ) (hα : (μ.map φ).eval α = 0) :
    ∃ σ : F →+* Ω, σ x = α ∧ ∀ P : K[X], σ (aeval t P) = φ P := by
  set E := K⟮t⟯ with hE
  set e := RatFunc.algEquivOfTranscendental t aux_sym_6778
  let ρ : K[X] →+* E := e.toRingHom.comp (algebraMap K[X] (RatFunc K))
  have hρ : ∀ P, ((ρ P : E) : F) = aeval t P := poly_alg_hom_lem_6 K F t aux_sym_6778
  have h_step_39170 : (algebraMap E F).comp ρ = (aeval t : K[X] →ₐ[K] F).toRingHom := by
    ext P <;> simp [hρ]

  have hx0 : (μ.map ρ).eval₂ (algebraMap E F) x = 0 := by
    rw [eval₂_map, h_step_39170]; exact hμ.2.1
  have h_step_16576 : (μ.map ρ).Monic := hμ.1.map ρ
  have hint : IsIntegral E x := ⟨μ.map ρ, h_step_16576, hx0⟩
  set m := minpoly E x with hm
  have hdvd : m ∣ μ.map ρ := minpoly.dvd E x (by rw [aeval_def]; exact hx0)
  let m' : (RatFunc K)[X] := m.map e.symm.toRingHom
  obtain ⟨b, h_step_43635, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) m'
  set ν := IsLocalization.integerNormalization (nonZeroDivisors K[X]) m' with hν
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  have h_step_12747 : m' ≠ 0 := by
    simp only [m', ne_eq, Polynomial.map_eq_zero_iff e.symm.toRingHom.injective]; exact hm0
  have h_step_12390 : ν ≠ 0 := by
    rw [ne_eq, hν, IsFractionRing.integerNormalization_eq_zero_iff]; exact h_step_12747
  have h_step_1947 : ν.eval₂ (aeval t : K[X] →ₐ[K] F).toRingHom x = 0 := by
    have h1 : (aeval t : K[X] →ₐ[K] F).toRingHom =
        ((algebraMap E F).comp e.toRingHom).comp (algebraMap K[X] (RatFunc K)) := by
      rw [← h_step_39170]; rfl
    rw [h1, ← eval₂_map, hb, ← IsScalarTower.algebraMap_smul (RatFunc K) b m', smul_eq_C_mul,
      eval₂_mul, eval₂_map]
    have h2 : ((algebraMap E F).comp e.toRingHom).comp e.symm.toRingHom = algebraMap E F := by
      ext y; simp
    rw [h2, ← aeval_def, minpoly.aeval, mul_zero]
  have h_step_16081 : μ.natDegree ≤ m.natDegree := by
    refine (hμ.2.2 ν h_step_12390 h_step_1947).trans ?_
    have h3 : ν.natDegree = (ν.map (algebraMap K[X] (RatFunc K))).natDegree :=
      (natDegree_map_eq_of_injective (IsFractionRing.injective K[X] (RatFunc K)) ν).symm
    rw [h3, hb]
    refine (natDegree_smul_le _ _).trans ?_
    simp only [m']
    rw [natDegree_map_eq_of_injective e.symm.toRingHom.injective]
  have h_step_47120 : μ.map ρ = m := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_step_16576 hdvd ?_
    rw [hμ.1.natDegree_map]
    exact h_step_16081

  let h_step_9124 : E →+* Ω := (IsFractionRing.lift (K := RatFunc K) hφ).comp e.symm.toRingHom
  have h_step_41144 : h_step_9124.comp ρ = φ := by
    refine RingHom.ext fun P => ?_
    change IsFractionRing.lift hφ (e.symm (e (algebraMap K[X] (RatFunc K) P))) = φ P
    rw [AlgEquiv.symm_apply_apply, IsFractionRing.lift_algebraMap]
  let _ : Algebra E Ω := h_step_9124.toAlgebra
  have h_step_54693 : α ∈ m.aroots Ω := by
    rw [mem_aroots']
    refine ⟨(minpoly.monic hint).map _ |>.ne_zero, ?_⟩
    rw [← h_step_47120, aeval_def, eval₂_map]
    change eval₂ (h_step_9124.comp ρ) α μ = 0
    rw [h_step_41144, ← eval_map]; exact hα
  let σ₁ := (algHomAdjoinIntegralEquiv E hint).symm ⟨α, h_step_54693⟩
  have h_step_13932 : σ₁ (AdjoinSimple.gen E x) = α := algHomAdjoinIntegralEquiv_symm_apply_gen E hint _
  let _ : Algebra E⟮x⟯ Ω := σ₁.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.of_finite E F
  have : Algebra.IsAlgebraic E⟮x⟯ F := Algebra.IsAlgebraic.tower_top (K := E) E⟮x⟯
  have : Module.IsTorsionFree E⟮x⟯ Ω := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree E⟮x⟯ F := DivisionSemiring.to_moduleIsTorsionFree
  let τ : F →ₐ[E⟮x⟯] Ω := IsAlgClosed.lift
  refine ⟨τ.toRingHom, ?_, fun P => ?_⟩
  · change τ x = α
    calc τ x = τ (algebraMap E⟮x⟯ F (AdjoinSimple.gen E x)) := rfl
      _ = α := by rw [τ.commutes]; exact h_step_13932
  · have h1 : aeval t P = algebraMap E⟮x⟯ F (algebraMap E E⟮x⟯ (ρ P)) := by
      rw [← hρ P]; rfl
    change τ (aeval t P) = φ P
    rw [h1, τ.commutes]
    change σ₁ (algebraMap E E⟮x⟯ (ρ P)) = φ P
    rw [σ₁.commutes]
    change h_step_9124 (ρ P) = φ P
    rw [← RingHom.comp_apply, h_step_41144]

theorem valuation_norm_iff_lem (Ω : Type) [NormedField Ω] [IsUltrametricDist Ω] :
    ∃ v : Valuation Ω Γ, ∀ a b : Ω, v a ≤ v b ↔ ‖a‖ ≤ ‖b‖ := by
  let f : ℝ → Γ := fun r => if r = 0 then 0 else
    ((Multiplicative.ofAdd (toLex (Real.log r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)
  have aux_sym_706 : f 0 = 0 := by simp [f]
  have h_step_34814 : ∀ r, r ≠ 0 → f r =
      ((Multiplicative.ofAdd (toLex (Real.log r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
    intro r hr; simp [f, hr]
  have hf1 : f 1 = 1 := by
    rw [h_step_34814 1 one_ne_zero, Real.log_one]; rfl
  have hle : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → (f r ≤ f s ↔ r ≤ s) := by
    intro r s hr hs
    rcases hr.eq_or_lt with rfl | hr'
    · simp [aux_sym_706, hs]
    rcases hs.eq_or_lt with rfl | hs'
    · rw [aux_sym_706, h_step_34814 r hr'.ne']
      simp only [le_zero_iff, WithZero.coe_ne_zero, false_iff, not_le]
      exact hr'
    rw [h_step_34814 r hr'.ne', h_step_34814 s hs'.ne', WithZero.coe_le_coe, Multiplicative.ofAdd_le,
      Prod.Lex.toLex_le_toLex]
    simp only [le_refl, and_true]
    rw [← le_iff_lt_or_eq, Real.log_le_log_iff hr' hs']
  have hmul : ∀ r s : ℝ, f (r * s) = f r * f s := by
    intro r s
    by_cases hr : r = 0
    · simp [hr, aux_sym_706]
    by_cases hs : s = 0
    · simp [hs, aux_sym_706]
    rw [h_step_34814 _ (mul_ne_zero hr hs), h_step_34814 r hr, h_step_34814 s hs, ← WithZero.coe_mul, ← ofAdd_add,
      Real.log_mul hr hs]
    rfl
  refine ⟨{ toFun := fun z => f ‖z‖
            map_zero' := by simp [aux_sym_706]
            map_one' := by simp [hf1]
            map_mul' := fun a b => by simp [norm_mul, hmul]
            map_add_le_max' := fun a b => ?_ }, fun a b => hle _ _ (norm_nonneg a) (norm_nonneg b)⟩
  show f ‖a + b‖ ≤ max (f ‖a‖) (f ‖b‖)
  rcases le_total ‖a‖ ‖b‖ with h | h
  · refine le_trans ?_ (le_max_right _ _)
    rw [hle _ _ (norm_nonneg _) (norm_nonneg _)]
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le h le_rfl)
  · refine le_trans ?_ (le_max_left _ _)
    rw [hle _ _ (norm_nonneg _) (norm_nonneg _)]
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le le_rfl h)

theorem poly_coeff_le_of_ring_hom_lem (K F Ω : Type) [NormedField K] [Field F] [Algebra K F] [NormedField Ω]
    [IsUltrametricDist Ω] [IsAlgClosed Ω] (t x : F) (μ : K[X][X]) (φ : K[X] →+* Ω) (α : Ω)
    (aux_sym_6778 : Transcendental K t) (hfin : FiniteDimensional K⟮t⟯ F) (hμ : polyAlgHomAevalDef_9 t x μ)
    (hφ : Function.Injective φ)
    (hG : ∀ P : K[X], (∀ n, ‖P.coeff n‖ ≤ ‖φ P‖) ∧ ∃ n, ‖φ P‖ = ‖P.coeff n‖)
    (hα : (μ.map φ).eval α = 0)
    (hb : ∀ i, ‖(μ.map φ).coeff i‖ ≤ ‖α‖ ^ ((μ.map φ).natDegree - i)) :
    ∃ w ∈ AuxNs417 K t, ∀ i, w (aeval t (μ.coeff i)) ≤ w x ^ (μ.natDegree - i) := by
  obtain ⟨σ, h_step_28580, h_step_43696⟩ := poly_ring_hom_eq_of_eval_lem K F Ω t x μ φ α aux_sym_6778 hfin hμ hφ hα
  obtain ⟨v, aux_sym_6589⟩ := valuation_norm_iff_lem Ω
  have h_step_3236 : ∀ a b : Ω, ‖a‖ = ‖b‖ → v a = v b :=
    fun a b h => le_antisymm ((aux_sym_6589 a b).2 h.le) ((aux_sym_6589 b a).2 h.ge)
  have hC : ∀ c : K, ‖φ (C c)‖ = ‖c‖ := by
    intro c
    obtain ⟨h1, n, hn⟩ := hG (C c)
    refine le_antisymm ?_ (by simpa using h1 0)
    rw [hn, coeff_C]
    split_ifs with h
    · exact le_rfl
    · simp
  have hι : ∀ c : K, σ (algebraMap K F c) = φ (C c) := fun c => by rw [← h_step_43696, aeval_C]
  refine ⟨v.comap σ, ⟨fun c c' => ?_, fun P => ?_⟩, fun i => ?_⟩
  · simp only [Valuation.comap_apply, hι]
    rw [aux_sym_6589, hC, hC]
  · simp only [Valuation.comap_apply, h_step_43696, hι]
    obtain ⟨h1, n, hn⟩ := hG P
    apply le_antisymm
    · by_cases h_step_38524 : n ∈ P.support
      · refine le_trans (le_of_eq (h_step_3236 _ _ ?_))
          (Finset.le_sup (f := fun n => v (φ (C (P.coeff n)))) h_step_38524)
        rw [hn, hC]
      · have h0 : P.coeff n = 0 := notMem_support_iff.mp h_step_38524
        rw [h0, norm_zero, norm_eq_zero] at hn
        rw [hn, map_zero]
        exact zero_le
    · refine Finset.sup_le fun k _ => ?_
      rw [aux_sym_6589, hC]
      exact h1 k
  · simp only [Valuation.comap_apply, h_step_43696, h_step_28580]
    rw [← map_pow, aux_sym_6589, norm_pow, ← coeff_map]
    have h := hb i
    rwa [hμ.1.natDegree_map] at h

theorem poly_norm_le_of_eval_lem {K : Type} [NormedField K] [IsUltrametricDist K] (Q : K[X])
    (hQ : Q.Monic) (c : K) (hc : Q.eval c = 0) (hc0 : c ≠ 0) :
    ∃ i < Q.natDegree, ‖c‖ ^ (Q.natDegree - i) ≤ ‖Q.coeff i‖ := by
  by_contra! h
  have heval : Q.eval c = c ^ Q.natDegree + ∑ i ∈ Finset.range Q.natDegree, Q.coeff i * c ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm, hQ.coeff_natDegree, one_mul]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have aux_sym_5406 : 0 < ‖c ^ Q.natDegree‖ := norm_pos_iff.mpr (pow_ne_zero _ hc0)
  have hsum : ‖∑ i ∈ Finset.range Q.natDegree, Q.coeff i * c ^ i‖ < ‖c ^ Q.natDegree‖ := by
    rcases (Finset.range Q.natDegree).eq_empty_or_nonempty with he | aux_sym_8036
    · rw [he, Finset.sum_empty, norm_zero]; exact aux_sym_5406
    · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty aux_sym_8036
        (fun i => Q.coeff i * c ^ i)
      refine lt_of_le_of_lt hle ?_
      have hi' := Finset.mem_range.mp hi
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖Q.coeff i‖ * ‖c‖ ^ i < ‖c‖ ^ (Q.natDegree - i) * ‖c‖ ^ i :=
            mul_lt_mul_of_pos_right (h i hi') (pow_pos hcpos _)
        _ = ‖c‖ ^ Q.natDegree := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
  have hnorm : ‖Q.eval c‖ = ‖c ^ Q.natDegree‖ := by
    rw [heval, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsum.ne', max_eq_left hsum.le]
  rw [hc, norm_zero] at hnorm
  exact aux_sym_5406.ne hnorm

theorem norm_coeff_le_of_poly_lem_7 {K : Type} [NormedField K] [IsUltrametricDist K] (P : K[X]) (b : K)
    (hb : ‖b‖ ≤ 1) (hP : P ≠ 0) : ∃ m ∈ P.support, ‖P.eval b‖ ≤ ‖P.coeff m‖ := by
  rw [eval_eq_sum, Polynomial.sum_def]
  obtain ⟨m, hm, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (support_nonempty.mpr hP) (fun n => P.coeff n * b ^ n)
  refine ⟨m, hm, hle.trans ?_⟩
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)

theorem norm_le_lem_139 {K : Type} [NormedField K] [IsAlgClosed K]
    (h2 : ‖(2 : K)‖ = 1 / 2) (r : ℝ) (c : K) (hr : 0 ≤ r) (hrc : r < ‖c‖) :
    ∃ c' : K, r ≤ ‖c'‖ ∧ ‖c'‖ < ‖c‖ := by
  have hc : 0 < ‖c‖ := hr.trans_lt hrc
  have hq : r / ‖c‖ < 1 := (div_lt_one hc).mpr hrc
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hq
  have hm0 : m ≠ 0 := by
    rintro rfl
    norm_num at hm
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (Nat.pos_of_ne_zero hm0)
  have h_step_20110 : ‖ζ‖ ^ m = 1 / 2 := by rw [← norm_pow, hζ, h2]
  have hζ1 : ‖ζ‖ < 1 := by
    by_contra! h
    have h' := one_le_pow₀ (n := m) h
    rw [h_step_20110] at h'
    norm_num at h'
  have h_step_37528 : r / ‖c‖ ≤ ‖ζ‖ := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (norm_nonneg _) hm0
    rw [h_step_20110] at h'
    exact lt_asymm hm h'
  refine ⟨ζ * c, ?_, ?_⟩
  · rw [norm_mul]
    rwa [div_le_iff₀ hc] at h_step_37528
  · rw [norm_mul]
    exact mul_lt_of_lt_one_left hc hζ1

theorem valuation_alg_hom_le_of_poly_lem_2 (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [Field F]
    [Algebra K F] (t : F) (h2 : ‖(2 : K)‖ = 1 / 2)
    (aux_sym_8159 : ∀ (k : ℕ) (g : F), g ∈ AuxNs1678 K t k → ∃ μ : K[X][X], polyAlgHomAevalDef_9 t g μ)
    (aux_sym_8976 : ∀ (g : F) (μ : K[X][X]), polyAlgHomAevalDef_9 t g μ →
      ∃ w ∈ AuxNs417 K t, ∀ i, w (aeval t (μ.coeff i)) ≤ w g ^ (μ.natDegree - i))
    (aux_sym_5102 : ∀ (x : F) (μ : K[X][X]) (u : Valuation F Γ) (b c : K), polyAlgHomAevalDef_9 t x μ → aux_sym_9762 K u →
      u (t - algebraMap K F b) < 1 → u (x - algebraMap K F c) < 1 →
        (μ.map (evalRingHom b)).eval c = 0) :
    ∀ (k : ℕ) (g : F) (r : ℝ) (u : Valuation F Γ) (b c : K), g ∈ AuxNs1678 K t k → 0 ≤ r → Le K t g r →
      aux_sym_9762 K u → u (t - algebraMap K F b) < 1 → ‖b‖ ≤ 1 → u (g - algebraMap K F c) < 1 → ‖c‖ ≤ r := by
  intro k g r u b c hg hr hle hu hb hb1 hc
  by_contra! hrc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hrc
    linarith
  obtain ⟨μ, hμ⟩ := aux_sym_8159 k g hg
  have h_step_47028 := aux_sym_5102 g μ u b c hμ hu hb hc
  have h_step_16576 : (μ.map (evalRingHom b)).Monic := hμ.1.map _
  obtain ⟨i, hi, hci⟩ := poly_norm_le_of_eval_lem _ h_step_16576 c h_step_47028 hc0
  rw [hμ.1.natDegree_map] at hi hci
  rw [coeff_map, coe_evalRingHom] at hci
  have aux_sym_8036 : μ.coeff i ≠ 0 := by
    intro h0
    rw [h0, eval_zero, norm_zero] at hci
    exact absurd hci (not_le.mpr (pow_pos (hr.trans_lt hrc) _))
  obtain ⟨m, hm, aux_sym_4348⟩ := norm_coeff_le_of_poly_lem_7 (μ.coeff i) b hb1 aux_sym_8036
  obtain ⟨w, hw, h_step_28213⟩ := aux_sym_8976 g μ hμ
  have hw' := hw
  obtain ⟨h_step_35341, hwP⟩ := hw'
  obtain ⟨c', h_step_38360, h_step_33861⟩ := norm_le_lem_139 h2 r c hr hrc
  have h1 : w (algebraMap K F c) ^ (μ.natDegree - i) ≤ w g ^ (μ.natDegree - i) := by
    calc w (algebraMap K F c) ^ (μ.natDegree - i)
        = w (algebraMap K F (c ^ (μ.natDegree - i))) := by rw [map_pow, map_pow]
      _ ≤ w (algebraMap K F ((μ.coeff i).coeff m)) :=
          (h_step_35341 _ _).mpr (by rw [norm_pow]; exact hci.trans aux_sym_4348)
      _ ≤ w (aeval t (μ.coeff i)) := by
          rw [hwP (μ.coeff i)]
          exact Finset.le_sup (f := fun n => w (algebraMap K F ((μ.coeff i).coeff n))) hm
      _ ≤ _ := h_step_28213 i
  have h_step_48525 : w (algebraMap K F c) ≤ w g :=
    (pow_le_pow_iff_left₀ zero_le zero_le (Nat.sub_ne_zero_of_lt hi)).mp h1
  have h3 : w g ≤ w (algebraMap K F c') := hle w hw c' h_step_38360
  have h4 : w (algebraMap K F c') < w (algebraMap K F c) :=
    not_le.mp fun h => absurd ((h_step_35341 c c').mp h) (not_le.mpr h_step_33861)
  exact absurd (h_step_48525.trans h3) (not_le.mpr h4)

theorem of_poly_alg_hom_lem_4 (K F : Type) [NormedField K] [Field F] [Algebra K F] (t g : F)
    (μ : K[X][X]) (hm : μ.Monic) (h0 : μ.eval₂ (aeval t : K[X] →ₐ[K] F).toRingHom g = 0)
    (ρ : ℝ) (h_step_22640 : 0 ≤ ρ)
    (hρ : ∀ i < μ.natDegree, ∀ j, ‖(μ.coeff i).coeff j‖ ≤ ρ ^ (μ.natDegree - i)) :
    Le K t g ρ := by
  intro w hw c hc
  by_contra hlt
  push Not at hlt
  have h_step_25605 : 0 < w g := lt_of_le_of_lt zero_le hlt
  have h_step_2030 : ∀ i ∈ Finset.range μ.natDegree,
      w ((aeval t : K[X] →ₐ[K] F).toRingHom (μ.coeff i) * g ^ i) < w g ^ μ.natDegree := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h_step_36023 : w (aeval t (μ.coeff i)) ≤ w (algebraMap K F (c ^ (μ.natDegree - i))) := by
      rw [hw.2 (μ.coeff i)]
      refine Finset.sup_le fun j _ => ?_
      rw [hw.1, norm_pow]
      exact (hρ i hi j).trans (pow_le_pow_left₀ h_step_22640 hc _)
    have aux_sym_5406 : w (algebraMap K F (c ^ (μ.natDegree - i))) < w g ^ (μ.natDegree - i) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ hlt zero_le (by omega)
    calc w ((aeval t : K[X] →ₐ[K] F).toRingHom (μ.coeff i) * g ^ i)
        = w (aeval t (μ.coeff i)) * w g ^ i := by rw [map_mul, map_pow]; rfl
      _ < w g ^ (μ.natDegree - i) * w g ^ i :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt h_step_36023 aux_sym_5406) (pow_pos h_step_25605 i)
      _ = w g ^ μ.natDegree := by rw [← pow_add, Nat.sub_add_cancel hi.le]
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at h0
  have hs := Valuation.map_sum_lt w (pow_pos h_step_25605 _).ne' h_step_2030
  rw [h0, Valuation.map_neg, map_pow] at hs
  exact lt_irrefl _ hs

theorem valuation_alg_hom_le_of_poly_lem (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [Field F]
    [Algebra K F] (t : F)
    (aux_sym_8159 : ∀ (k : ℕ) (g : F), g ∈ AuxNs1678 K t k → ∃ μ : K[X][X], polyAlgHomAevalDef_9 t g μ)
    (aux_sym_2202 : ∀ (x : F) (μ : K[X][X]) (b c : K), polyAlgHomAevalDef_9 t x μ → (μ.map (evalRingHom b)).eval c = 0 →
      ∃ u : Valuation F Γ, aux_sym_9762 K u ∧ u (t - algebraMap K F b) < 1 ∧ u (x - algebraMap K F c) < 1)
    (hroots : ∀ Q : K[X], Q.Monic → 0 < Q.natDegree →
      ∃ α : K, Q.eval α = 0 ∧ ∀ i, ‖Q.coeff i‖ ≤ ‖α‖ ^ (Q.natDegree - i))
    (heval : ∀ P : K[X], ∃ b : K, ‖b‖ ≤ 1 ∧ ∀ n, ‖P.coeff n‖ ≤ ‖P.eval b‖) :
    ∀ (k : ℕ) (g : F), g ∈ AuxNs1678 K t k → ¬ AuxStruct24 K t g 1 → ∃ (u : Valuation F Γ) (b c : K), aux_sym_9762 K u ∧
      u (t - algebraMap K F b) < 1 ∧ ‖b‖ ≤ 1 ∧ u (g - algebraMap K F c) < 1 ∧ 1 ≤ ‖c‖ := by
  intro k g hg hlt
  obtain ⟨μ, hμ⟩ := aux_sym_8159 k g hg
  have hpos : 0 < μ.natDegree := by
    rcases Nat.eq_zero_or_pos μ.natDegree with h | h
    · have hc : μ.coeff 0 = 1 := by
        have := Polynomial.Monic.leadingCoeff hμ.1
        rwa [Polynomial.leadingCoeff, h] at this
      have h1 : μ = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_one]
      have h0 := hμ.2.1
      rw [h1, eval₂_one] at h0
      exact absurd h0 one_ne_zero
    · exact h
  have h_step_34892 : ∃ i < μ.natDegree, ∃ j, 1 ≤ ‖(μ.coeff i).coeff j‖ := by
    by_contra h_step_41736
    push Not at h_step_41736
    apply hlt
    let M : NNReal := (Finset.range μ.natDegree).sup fun i =>
      (μ.coeff i).support.sup fun j => ‖(μ.coeff i).coeff j‖₊
    have hM1 : M < 1 := by
      rw [Finset.sup_lt_iff (by simp)]
      intro i hi
      rw [Finset.sup_lt_iff (by simp)]
      intro j _
      have := h_step_41736 i (Finset.mem_range.1 hi) j
      rw [← NNReal.coe_lt_coe, coe_nnnorm]
      simpa using this
    have h_step_47676 : (M : ℝ) < 1 := by exact_mod_cast hM1
    have h_step_35219 : ∀ i < μ.natDegree, ∀ j, ‖(μ.coeff i).coeff j‖ ≤ M := by
      intro i hi j
      by_cases hj : j ∈ (μ.coeff i).support
      · have h1 := Finset.le_sup (f := fun j => ‖(μ.coeff i).coeff j‖₊) hj
        have h2 := Finset.le_sup (f := fun i =>
          (μ.coeff i).support.sup fun j => ‖(μ.coeff i).coeff j‖₊) (Finset.mem_range.2 hi)
        rw [← coe_nnnorm, NNReal.coe_le_coe]
        exact h1.trans h2
      · rw [Polynomial.notMem_support_iff.1 hj, norm_zero]
        exact M.2
    have h_step_36804 : (M : ℝ) ^ ((μ.natDegree : ℝ)⁻¹) < 1 :=
      Real.rpow_lt_one M.2 h_step_47676 (by positivity)
    refine ⟨(M : ℝ) ^ ((μ.natDegree : ℝ)⁻¹), h_step_36804, ?_⟩
    apply of_poly_alg_hom_lem_4 K F t g μ hμ.1 hμ.2.1 _ (Real.rpow_nonneg M.2 _)
    intro i hi j
    calc ‖(μ.coeff i).coeff j‖ ≤ M := h_step_35219 i hi j
      _ = ((M : ℝ) ^ ((μ.natDegree : ℝ)⁻¹)) ^ μ.natDegree :=
          (Real.rpow_inv_natCast_pow M.2 hpos.ne').symm
      _ ≤ _ := pow_le_pow_of_le_one (Real.rpow_nonneg M.2 _) h_step_36804.le (Nat.sub_le _ _)
  obtain ⟨i, hi, j, hj⟩ := h_step_34892
  obtain ⟨b, hb, h_step_29513⟩ := heval (μ.coeff i)
  have h_step_30683 : (μ.map (evalRingHom b)).Monic := hμ.1.map _
  have h_step_17269 : (μ.map (evalRingHom b)).natDegree = μ.natDegree := hμ.1.natDegree_map _
  obtain ⟨c, hc0, hcb⟩ := hroots _ h_step_30683 (by rw [h_step_17269]; exact hpos)
  have h1 : 1 ≤ ‖c‖ ^ (μ.natDegree - i) := by
    have := hcb i
    rw [h_step_17269, Polynomial.coeff_map, coe_evalRingHom] at this
    exact hj.trans ((h_step_29513 j).trans this)
  have hc1 : 1 ≤ ‖c‖ := by
    by_contra h
    push Not at h
    exact absurd h1 (not_le.2 (pow_lt_one₀ (norm_nonneg _) h (by omega)))
  obtain ⟨u, hu, hut, h_step_2567⟩ := aux_sym_2202 g μ b c hμ hc0
  exact ⟨u, b, c, hu, hut, hb, h_step_2567, hc1⟩

theorem norm_sum_lt_lem {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (a : Fin n → K) (ha : ∀ i, ‖a i‖ < 1) : ‖∑ i, a i‖ < 1 := by
  rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, norm_zero]; exact one_pos
  · obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h a
    exact hi.trans_lt (ha i)

theorem norm_le_lem_249 {K : Type} [NormedField K] [IsUltrametricDist K] (x y : K) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_le_of_sum_lem_6 {K : Type} [NormedField K] {n m : ℕ} (M : Fin m → Fin n → K)
    (hQ : ∀ c : Fin n → K, (∀ j, ‖∑ i, c i * M j i‖ < 1) → ∀ i, ‖c i‖ < 1)
    (e : Fin n → K) (he : ∀ j, ‖∑ i, e i * M j i‖ ≤ 1) : ∀ i, ‖e i‖ ≤ 1 := by
  intro i
  by_contra h
  push Not at h
  have aux_sym_8036 : e i ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; linarith
  have hl : ‖(e i)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  have hs : ∀ j, ∑ l, (e i)⁻¹ * e l * M j l = (e i)⁻¹ * ∑ l, e l * M j l := by
    intro j; rw [Finset.mul_sum]; simp only [mul_assoc]
  have := hQ (fun l => (e i)⁻¹ * e l) (fun j => by
    rw [hs j, norm_mul]
    calc ‖(e i)⁻¹‖ * ‖∑ l, e l * M j l‖ ≤ ‖(e i)⁻¹‖ * 1 := by
          gcongr; exact he j
      _ < 1 := by rwa [mul_one]) i
  simp only [inv_mul_cancel₀ aux_sym_8036, norm_one] at this
  exact lt_irrefl _ this

theorem sum_eq_of_norm_lem_2 {K : Type} [NormedField K] {n : ℕ} (M : Fin n → Fin n → K)
    (hQ : ∀ c : Fin n → K, (∀ j, ‖∑ i, c i * M j i‖ < 1) → ∀ i, ‖c i‖ < 1) :
    ∀ v : Fin n → K, ∃ c : Fin n → K, ∀ j, ∑ i, c i * M j i = v j := by
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hc' : ∀ j, ∑ i, c i * M j i = 0 := by
      intro j
      have := congrFun (show Matrix.mulVec M c = 0 from hc) j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    ext i
    by_contra aux_sym_8036
    simp only [Pi.zero_apply] at aux_sym_8036
    have hs : ∀ j, ∑ l, (c i)⁻¹ * c l * M j l = 0 := by
      intro j
      rw [show ∑ l, (c i)⁻¹ * c l * M j l = (c i)⁻¹ * ∑ l, c l * M j l by
        rw [Finset.mul_sum]; simp only [mul_assoc], hc' j, mul_zero]
    have := hQ (fun l => (c i)⁻¹ * c l) (fun j => by rw [hs j, norm_zero]; exact one_pos) i
    simp only [inv_mul_cancel₀ aux_sym_8036, norm_one] at this
    exact lt_irrefl _ this
  intro v
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) v
  refine ⟨c, fun j => ?_⟩
  have := congrFun (show Matrix.mulVec M c = v from hc) j
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

theorem norm_sum_le_lem_21 {K : Type} [NormedField K] [IsUltrametricDist K] {aux_sym_3628 : Type} :
    ∀ (n : ℕ) (v : aux_sym_3628 → Fin n → K), (∀ P i, ‖v P i‖ ≤ 1) →
    (∀ c : Fin n → K, (∃ i, 1 ≤ ‖c i‖) → ∃ P, 1 ≤ ‖∑ i, c i * v P i‖) →
    ∃ P : Fin n → aux_sym_3628, ∀ c : Fin n → K, (∀ j, ‖∑ i, c i * v (P j) i‖ < 1) → ∀ i, ‖c i‖ < 1
  | 0, _, _, _ => ⟨Fin.elim0, fun _ _ i => i.elim0⟩
  | n + 1, v, h1, h2 => by
    obtain ⟨P', hP'⟩ := norm_sum_le_lem_21 n (fun P i => v P (Fin.castSucc i))
      (fun P _ => h1 P _) (fun c ⟨i, hi⟩ => by
        obtain ⟨P, hP⟩ := h2 (Fin.snoc c 0) ⟨Fin.castSucc i, by simpa using hi⟩
        refine ⟨P, ?_⟩
        rw [Fin.sum_univ_castSucc] at hP
        simpa using hP)
    obtain ⟨e, he⟩ := sum_eq_of_norm_lem_2 (fun j i => v (P' j) (Fin.castSucc i)) hP'
      (fun j => v (P' j) (Fin.last n))
    have he1 : ∀ i, ‖e i‖ ≤ 1 :=
      norm_le_of_sum_lem_6 _ hP' e (fun j => by rw [he j]; exact h1 _ _)
    obtain ⟨Q, hQ⟩ := h2 (Fin.snoc (fun i => -e i) 1) ⟨Fin.last n, by simp⟩
    refine ⟨Fin.snoc P' Q, fun c hc => ?_⟩
    set d : Fin n → K := fun i => c (Fin.castSucc i) + c (Fin.last n) * e i with hd
    have aux_sym_1538 : ∀ i, ‖d i‖ < 1 := hP' d (fun j => by
      have := hc (Fin.castSucc j)
      simp only [Fin.snoc_castSucc] at this
      rw [Fin.sum_univ_castSucc, ← he j] at this
      convert this using 2
      simp only [hd, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])
    have hT := hQ
    rw [Fin.sum_univ_castSucc] at hT
    simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul] at hT
    have hS := hc (Fin.last n)
    simp only [Fin.snoc_last] at hS
    rw [Fin.sum_univ_castSucc] at hS
    have hneg : ∑ i, c (Fin.last n) * (-e i * v Q (Fin.castSucc i)) =
        -∑ i, c (Fin.last n) * e i * v Q (Fin.castSucc i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have h_step_2851 : ∑ i, d i * v Q (Fin.castSucc i) = ∑ i, c (Fin.castSucc i) * v Q (Fin.castSucc i)
        + ∑ i, c (Fin.last n) * e i * v Q (Fin.castSucc i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by simp only [hd]; ring)
    have h_step_2030 : c (Fin.last n) * (∑ i, -e i * v Q (Fin.castSucc i) + v Q (Fin.last n)) =
        (∑ i, c (Fin.castSucc i) * v Q (Fin.castSucc i) + c (Fin.last n) * v Q (Fin.last n)) -
        ∑ i, d i * v Q (Fin.castSucc i) := by
      rw [mul_add, Finset.mul_sum, hneg, h_step_2851]; ring
    have hR : ‖∑ i, d i * v Q (Fin.castSucc i)‖ < 1 := by
      apply norm_sum_lt_lem
      intro i
      rw [norm_mul]
      calc ‖d i‖ * ‖v Q (Fin.castSucc i)‖ ≤ ‖d i‖ * 1 := by
            gcongr; exact h1 _ _
        _ < 1 := by rw [mul_one]; exact aux_sym_1538 i
    have aux_sym_7077 : ‖c (Fin.last n)‖ < 1 := by
      have h3 : ‖c (Fin.last n)‖ * ‖∑ i, -e i * v Q (Fin.castSucc i) + v Q (Fin.last n)‖ < 1 := by
        rw [← norm_mul, h_step_2030]
        exact (norm_le_lem_249 _ _).trans_lt (max_lt hS hR)
      calc ‖c (Fin.last n)‖ = ‖c (Fin.last n)‖ * 1 := (mul_one _).symm
        _ ≤ ‖c (Fin.last n)‖ * ‖∑ i, -e i * v Q (Fin.castSucc i) + v Q (Fin.last n)‖ := by
          gcongr
        _ < 1 := h3
    intro i
    induction i using Fin.lastCases with
    | last => exact aux_sym_7077
    | cast i =>
      have : c (Fin.castSucc i) = d i - c (Fin.last n) * e i := by simp only [hd]; ring
      rw [this]
      refine (norm_le_lem_249 _ _).trans_lt (max_lt (aux_sym_1538 i) ?_)
      rw [norm_mul]
      calc ‖c (Fin.last n)‖ * ‖e i‖ ≤ ‖c (Fin.last n)‖ * 1 := by gcongr; exact he1 i
        _ < 1 := by rw [mul_one]; exact aux_sym_7077

theorem alg_hom_eq_of_valuation_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {x : K} (hx : x ≠ 0) : u (algebraMap K F x) = 1 := by
  have h0 : u (algebraMap K F x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).mpr hx
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl := hu.1 (algebraMap K F x)
  have ho := hu.2 x
  rw [← hm] at hl ho
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← hm]
  have hp : ofLex (Multiplicative.toAdd m) = 0 := Prod.ext hl (neg_eq_zero.mp ho)
  have hq : Multiplicative.toAdd m = 0 := by
    rw [← toLex_ofLex (Multiplicative.toAdd m), hp]; rfl
  have hm1 : m = 1 := Multiplicative.toAdd.injective (by rw [hq]; rfl)
  rw [hm1, WithZero.coe_one]

theorem alg_hom_le_of_valuation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) (x : K) : u (algebraMap K F x) ≤ 1 := by
  by_cases h : x = 0
  · rw [h, map_zero, u.map_zero]; exact zero_le
  · rw [alg_hom_eq_of_valuation_lem_18 hu h]

theorem eq_of_valuation_alg_hom_lem {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {y : F} {c d : K} (hc : u (y - algebraMap K F c) < 1)
    (hd : u (y - algebraMap K F d) < 1) : c = d := by
  by_contra aux_sym_8036
  have h1 := alg_hom_eq_of_valuation_lem_18 hu (sub_ne_zero.mpr aux_sym_8036)
  have he : algebraMap K F (c - d) = (y - algebraMap K F d) - (y - algebraMap K F c) := by
    rw [map_sub]; ring
  rw [he] at h1
  have h2 := u.map_sub (y - algebraMap K F d) (y - algebraMap K F c)
  rw [h1] at h2
  exact lt_irrefl _ (h2.trans_lt (max_lt hd hc))

def valuationAlgHomDef_2 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (y : F) : K :=
  if h : ∃ c : K, u (y - algebraMap K F c) < 1 then h.choose else 0

theorem eq_of_valuation_alg_hom_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {y : F} {c : K} (hc : u (y - algebraMap K F c) < 1) :
    valuationAlgHomDef_2 (K := K) u y = c := by
  have h : ∃ c : K, u (y - algebraMap K F c) < 1 := ⟨c, hc⟩
  rw [valuationAlgHomDef_2, dif_pos h]
  exact eq_of_valuation_alg_hom_lem hu h.choose_spec hc

theorem alg_hom_sum_lt_of_valuation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {n : ℕ} (f : Fin n → F) (a c : Fin n → K)
    (ha : ∀ i, u (f i - algebraMap K F (a i)) < 1) :
    u (∑ i, algebraMap K F (c i) * f i - algebraMap K F (∑ i, c i * a i)) < 1 := by
  have he : ∑ i, algebraMap K F (c i) * f i - algebraMap K F (∑ i, c i * a i) =
      ∑ i, algebraMap K F (c i) * (f i - algebraMap K F (a i)) := by
    simp only [map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  apply u.map_sum_lt one_ne_zero
  intro i _
  rw [u.map_mul]
  calc u (algebraMap K F (c i)) * u (f i - algebraMap K F (a i))
      ≤ 1 * u (f i - algebraMap K F (a i)) := mul_le_mul_left (alg_hom_le_of_valuation_lem hu _) _
    _ < 1 := by rw [one_mul]; exact ha i

theorem mem_of_norm_lem_10 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F}
    {k : ℕ} {x y : F} (hx : x ∈ AuxNs1678 K t k) (hy : y ∈ AuxNs1678 K t k) : x - y ∈ AuxNs1678 K t k :=
  fun u hu => (u.map_sub x y).trans (max_le (hx u hu) (hy u hu))

theorem alg_hom_mem_of_norm_lem {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F}
    {k : ℕ} (a : K) {x : F} (hx : x ∈ AuxNs1678 K t k) : algebraMap K F a * x ∈ AuxNs1678 K t k := by
  intro u hu
  rw [u.map_mul]
  calc u (algebraMap K F a) * u x ≤ 1 * u x := mul_le_mul_left (alg_hom_le_of_valuation_lem hu _) _
    _ ≤ _ := by rw [one_mul]; exact hx u hu

theorem alg_hom_sum_mem_of_norm_lem {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F}
    {k n : ℕ} (f : Fin n → F) (c : Fin n → K) (hf : ∀ i, f i ∈ AuxNs1678 K t k) :
    ∑ i, algebraMap K F (c i) * f i ∈ AuxNs1678 K t k := by
  intro u hu
  apply u.map_sum_le
  intro i _
  exact alg_hom_mem_of_norm_lem (c i) (hf i) u hu

theorem alg_hom_norm_lt_of_valuation_lem_3 (K F : Type) [NormedField K] [IsUltrametricDist K] [Field F] [Algebra K F]
    (t : F)
    (aux_sym_1515 : ∀ (k : ℕ) (g : F) (r : ℝ) (u : Valuation F Γ) (b c : K), g ∈ AuxNs1678 K t k → 0 ≤ r →
      Le K t g r → aux_sym_9762 K u → u (t - algebraMap K F b) < 1 → ‖b‖ ≤ 1 →
        u (g - algebraMap K F c) < 1 → ‖c‖ ≤ r)
    (h_step_19212 : ∀ (k : ℕ) (g : F), g ∈ AuxNs1678 K t k → ¬ AuxStruct24 K t g 1 → ∃ (u : Valuation F Γ) (b c : K),
      aux_sym_9762 K u ∧ u (t - algebraMap K F b) < 1 ∧ ‖b‖ ≤ 1 ∧ u (g - algebraMap K F c) < 1 ∧ 1 ≤ ‖c‖)
    (h_step_709 : ∀ (k : ℕ) (x : F) (u : Valuation F Γ) (b : K), x ∈ AuxNs1678 K t k → aux_sym_9762 K u →
      u (t - algebraMap K F b) < 1 → ∃ c : K, u (x - algebraMap K F c) < 1) :
    ∀ (k n : ℕ) (f : Fin n → F) (g : F), g ∈ AuxNs1678 K t k → (∀ i, f i ∈ AuxNs1678 K t k ∧ Le K t (f i) 1) →
      (∀ c : Fin n → K, AuxStruct24 K t (∑ i, algebraMap K F (c i) * f i) 1 → ∀ i, ‖c i‖ < 1) →
      ∃ c : Fin n → K, ∀ (π : K) (c' : Fin n → K),
        AuxStruct24 K t ((g - ∑ i, algebraMap K F (c i) * f i) / algebraMap K F π -
          ∑ i, algebraMap K F (c' i) * f i) 1 → ∀ i, ‖c' i‖ < 1 := by
  intro k n f g hg hf hH
  let ev : (Valuation F Γ × K) → F → K := fun P y => valuationAlgHomDef_2 (K := K) P.1 y
  let aux_sym_3628 := {P : Valuation F Γ × K //
    aux_sym_9762 K P.1 ∧ P.1 (t - algebraMap K F P.2) < 1 ∧ ‖P.2‖ ≤ 1}
  have aux_sym_398 : ∀ (P : aux_sym_3628) (y : F), y ∈ AuxNs1678 K t k →
      P.1.1 (y - algebraMap K F (ev P.1 y)) < 1 := by
    intro P y hy
    obtain ⟨c, hc⟩ := h_step_709 k y P.1.1 P.1.2 hy P.2.1 P.2.2.1
    rw [show ev P.1 y = c from eq_of_valuation_alg_hom_lem_5 P.2.1 hc]
    exact hc
  have hlt : ∀ (P : aux_sym_3628) (y : F), y ∈ AuxNs1678 K t k → AuxStruct24 K t y 1 → ‖ev P.1 y‖ < 1 := by
    rintro P y hy ⟨r, hr, hle⟩
    have hle' : Le K t y (max r 0) := fun w hw c hc => hle w hw c ((le_max_left r 0).trans hc)
    exact (aux_sym_1515 k y (max r 0) P.1.1 P.1.2 (ev P.1 y) hy (le_max_right _ _) hle' P.2.1 P.2.2.1
      P.2.2.2 (aux_sym_398 P y hy)).trans_lt (max_lt hr one_pos)
  have h_step_22516 : ∀ (P : aux_sym_3628) i, ‖ev P.1 (f i)‖ ≤ 1 := fun P i =>
    aux_sym_1515 k (f i) 1 P.1.1 P.1.2 _ (hf i).1 zero_le_one (hf i).2 P.2.1 P.2.2.1 P.2.2.2
      (aux_sym_398 P _ (hf i).1)
  have hsum : ∀ (P : aux_sym_3628) (c : Fin n → K),
      ev P.1 (∑ i, algebraMap K F (c i) * f i) = ∑ i, c i * ev P.1 (f i) := fun P c =>
    eq_of_valuation_alg_hom_lem_5 P.2.1
      (alg_hom_sum_lt_of_valuation_lem P.2.1 f (fun i => ev P.1 (f i)) c (fun i => aux_sym_398 P _ (hf i).1))
  obtain ⟨P, hP⟩ := norm_sum_le_lem_21 n (fun (P : aux_sym_3628) i => ev P.1 (f i)) h_step_22516 (by
    rintro c ⟨i, hi⟩
    have hy := alg_hom_sum_mem_of_norm_lem f c (fun i => (hf i).1)
    have hnlt : ¬ AuxStruct24 K t (∑ i, algebraMap K F (c i) * f i) 1 := fun h =>
      absurd hi (not_le.mpr (hH c h i))
    obtain ⟨u, b, c0, hu, hb, hb1, hc0, h1⟩ := h_step_19212 k _ hy hnlt
    refine ⟨⟨(u, b), hu, hb, hb1⟩, ?_⟩
    show 1 ≤ ‖∑ i, c i * ev (u, b) (f i)‖
    rw [← hsum ⟨(u, b), hu, hb, hb1⟩ c, show ev (u, b) _ = c0 from eq_of_valuation_alg_hom_lem_5 hu hc0]
    exact h1)
  obtain ⟨c, hc⟩ := sum_eq_of_norm_lem_2 (fun j i => ev (P j).1 (f i)) hP (fun j => ev (P j).1 g)
  refine ⟨c, fun π c' hlt' => hP c' (fun j => ?_)⟩
  have hG : (g - ∑ i, algebraMap K F (c i) * f i) / algebraMap K F π -
      ∑ i, algebraMap K F (c' i) * f i ∈ AuxNs1678 K t k := by
    rw [div_eq_inv_mul, ← map_inv₀]
    exact mem_of_norm_lem_10 (alg_hom_mem_of_norm_lem _ (mem_of_norm_lem_10 hg
      (alg_hom_sum_mem_of_norm_lem f c (fun i => (hf i).1)))) (alg_hom_sum_mem_of_norm_lem f c'
      (fun i => (hf i).1))
  have hu := (P j).2.1
  have hC := alg_hom_sum_lt_of_valuation_lem hu f (fun i => ev (P j).1 (f i)) c (fun i => aux_sym_398 (P j) _ (hf i).1)
  have hC' := alg_hom_sum_lt_of_valuation_lem hu f (fun i => ev (P j).1 (f i)) c'
    (fun i => aux_sym_398 (P j) _ (hf i).1)
  have hg' := aux_sym_398 (P j) g hg
  have hcj : ∑ i, c i * ev (P j).1 (f i) = ev (P j).1 g := hc j
  rw [hcj] at hC
  have aux_sym_6589 : (P j).1.1 ((g - ∑ i, algebraMap K F (c i) * f i) / algebraMap K F π -
      ∑ i, algebraMap K F (c' i) * f i -
        algebraMap K F (-∑ i, c' i * ev (P j).1 (f i))) < 1 := by
    have he : (g - ∑ i, algebraMap K F (c i) * f i) / algebraMap K F π -
        ∑ i, algebraMap K F (c' i) * f i - algebraMap K F (-∑ i, c' i * ev (P j).1 (f i)) =
        algebraMap K F π⁻¹ * ((g - algebraMap K F (ev (P j).1 g)) -
          (∑ i, algebraMap K F (c i) * f i - algebraMap K F (ev (P j).1 g))) -
          (∑ i, algebraMap K F (c' i) * f i -
            algebraMap K F (∑ i, c' i * ev (P j).1 (f i))) := by
      rw [div_eq_inv_mul, ← map_inv₀, map_neg]; ring
    rw [he]
    refine ((P j).1.1.map_sub _ _).trans_lt (max_lt ?_ hC')
    rw [(P j).1.1.map_mul]
    calc (P j).1.1 (algebraMap K F π⁻¹) * (P j).1.1 ((g - algebraMap K F (ev (P j).1 g)) -
          (∑ i, algebraMap K F (c i) * f i - algebraMap K F (ev (P j).1 g)))
        ≤ 1 * (P j).1.1 ((g - algebraMap K F (ev (P j).1 g)) -
          (∑ i, algebraMap K F (c i) * f i - algebraMap K F (ev (P j).1 g))) :=
          mul_le_mul_left (alg_hom_le_of_valuation_lem hu _) _
      _ < 1 := by
          rw [one_mul]; exact ((P j).1.1.map_sub _ _).trans_lt (max_lt hg' hC)
  have h3 := hlt (P j) _ hG hlt'
  rw [show ev (P j).1 _ = _ from eq_of_valuation_alg_hom_lem_5 hu aux_sym_6589, norm_neg] at h3
  exact h3

theorem scheme_of_norm_lem (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (t : F) (h2 : ‖(2 : K)‖ = 1 / 2) (h_step_25907 : AuxNs699 K F)
    (aux_sym_6778 : Transcendental K t) : Spec K t := by
  have hfin := aux_lem_31784 K F t h_step_25907 aux_sym_6778
  obtain ⟨hB1, aux_sym_4104⟩ := valuation_ideal_le_lem K F t aux_sym_6778 hfin
  have aux_sym_8159 : ∀ (k : ℕ) (g : F), g ∈ AuxNs1678 K t k → ∃ μ : K[X][X], polyAlgHomAevalDef_9 t g μ := by
    intro k g hg
    refine poly_exists_lem_9 K F t g aux_sym_6778 (hB1 g fun u hu hut => ?_)
    have h := hg u hu
    rwa [max_eq_left hut, one_pow] at h
  have aux_sym_5102 : ∀ (x : F) (μ : K[X][X]) (u : Valuation F Γ) (b c : K), polyAlgHomAevalDef_9 t x μ → aux_sym_9762 K u →
      u (t - algebraMap K F b) < 1 → u (x - algebraMap K F c) < 1 →
        (μ.map (evalRingHom b)).eval c = 0 :=
    fun x μ u b c hμ hu hb hc => (alg_hom_eval_eq_zero_of_valuation_lem K F u t x b μ hu hb hμ.1 hμ.2.1).2 c hc
  have aux_sym_2202 : ∀ (x : F) (μ : K[X][X]) (b c : K), polyAlgHomAevalDef_9 t x μ →
      (μ.map (evalRingHom b)).eval c = 0 →
      ∃ u : Valuation F Γ, aux_sym_9762 K u ∧ u (t - algebraMap K F b) < 1 ∧ u (x - algebraMap K F c) < 1 := by
    intro x μ b c hμ hbc
    obtain ⟨M, hM, aux_sym_7333, y₁, y₂, h₁, h₂, hy₁, hy₂⟩ := ideal_alg_hom_ne_of_poly_lem K F t x μ b c aux_sym_6778 hμ hbc
    obtain ⟨u, hu, hlt⟩ := aux_sym_4104 M hM aux_sym_7333
    refine ⟨u, hu, ?_, ?_⟩
    · rw [← h₁]; exact hlt y₁ hy₁
    · rw [← h₂]; exact hlt y₂ hy₂
  have aux_sym_8976 : ∀ (g : F) (μ : K[X][X]), polyAlgHomAevalDef_9 t g μ →
      ∃ w ∈ AuxNs417 K t, ∀ i, w (aeval t (μ.coeff i)) ≤ w g ^ (μ.natDegree - i) := by
    intro g μ hμ
    obtain ⟨L, _, _, φ, hφ, hG⟩ := poly_ring_hom_le_lem K
    obtain ⟨Ω, _, _, _, ψ, hψ⟩ := ring_hom_norm_eq_lem_4 L
    have hG' : ∀ P : K[X], (∀ n, ‖P.coeff n‖ ≤ ‖(ψ.comp φ) P‖) ∧ ∃ n, ‖(ψ.comp φ) P‖ = ‖P.coeff n‖ := by
      intro P
      simpa only [RingHom.comp_apply, hψ] using hG P
    have aux_sym_8921 : 0 < (μ.map (ψ.comp φ)).natDegree := by
      rw [Polynomial.Monic.natDegree_map hμ.1]
      rcases Nat.eq_zero_or_pos μ.natDegree with h | h
      · have hc : μ.coeff 0 = 1 := by
          have := Polynomial.Monic.leadingCoeff hμ.1
          rwa [Polynomial.leadingCoeff, h] at this
        have h1 : μ = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_one]
        have h0 := hμ.2.1
        rw [h1, eval₂_one] at h0
        exact absurd h0 one_ne_zero
      · exact h
    obtain ⟨α, hα, hb⟩ := poly_norm_eq_zero_lem.1 Ω (μ.map (ψ.comp φ)) (Polynomial.Monic.map _ hμ.1) aux_sym_8921
    exact poly_coeff_le_of_ring_hom_lem K F Ω t g μ (ψ.comp φ) α aux_sym_6778 hfin hμ (ψ.injective.comp hφ) hG' hα hb
  have aux_sym_1515 := valuation_alg_hom_le_of_poly_lem_2 K F t h2 aux_sym_8159 aux_sym_8976 aux_sym_5102
  have h_step_19212 := valuation_alg_hom_le_of_poly_lem K F t aux_sym_8159 aux_sym_2202 (poly_norm_eq_zero_lem.1 K) (poly_norm_eq_zero_lem.2 K h2)
  have h_step_709 : ∀ (k : ℕ) (x : F) (u : Valuation F Γ) (b : K), x ∈ AuxNs1678 K t k → aux_sym_9762 K u →
      u (t - algebraMap K F b) < 1 → ∃ c : K, u (x - algebraMap K F c) < 1 := by
    intro k x u b hx hu hb
    obtain ⟨μ, hμ⟩ := aux_sym_8159 k x hx
    exact (alg_hom_eval_eq_zero_of_valuation_lem K F u t x b μ hu hb hμ.1 hμ.2.1).1
  exact ⟨aux_sym_1515, h_step_19212, alg_hom_norm_lt_of_valuation_lem_3 K F t aux_sym_1515 h_step_19212 h_step_709⟩

end SchemeIntermediateFieldNs10

theorem aux_lem_25396 : AuxNs389 := by
  intro K F _ _ _ _ _ _ D a la h2 h_step_25907 aux_sym_6778
  exact SchemeIntermediateFieldNs10.scheme_of_norm_lem K F (a 1) h2 h_step_25907 aux_sym_6778

end aux_sym_5167.AuxNs1900
