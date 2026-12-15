import Mathlib
import Proofs.PolynomialRings.BProd94

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.B.ConvexMeasureNs28

noncomputable section

theorem witt_poly_coeff_eq_lem_2 {V : Type} (ConvexMeasureNs1902 : Finset V) (j : V) (hj : j ∉ ConvexMeasureNs1902) (G : MvPolynomial V ℂ)
    (hG : G ∈ MvPolynomial.supported ℂ (insert j (↑ConvexMeasureNs1902 : Set V))) (h_ne_zero_hyp_1506 : G ≠ 0) :
    ∃ Q : Polynomial (MvPolynomial ConvexMeasureNs1902 ℂ), Q ≠ 0 ∧ Q.natDegree ≤ MvPolynomial.degreeOf j G ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j))
          (Q.map (φ.comp (MvPolynomial.rename (Subtype.val : ConvexMeasureNs1902 → V)).toRingHom)) = φ G := by
  classical
  let W := {v : V // v ≠ j}
  let e : Option W ≃ V := Equiv.optionSubtypeNe j
  let E : MvPolynomial V ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    (MvPolynomial.renameEquiv ℂ e.symm).trans (MvPolynomial.optionEquivLeft ℂ W)
  have h_coeff_hyp_8 : E (MvPolynomial.X j) = Polynomial.X := by
    have h1 : e.symm j = none := e.symm_apply_eq.2 rfl
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h1,
      MvPolynomial.optionEquivLeft_X_none]
  let incl : ConvexMeasureNs1902 → W := fun i => ⟨i.1, fun h => hj (h ▸ i.2)⟩
  have h_inj_hyp_194 : Function.Injective incl := by
    intro a b h
    exact Subtype.ext (by simpa [incl] using congrArg Subtype.val h)
  have h_lt_hyp_2190 : ∀ i : ConvexMeasureNs1902, E (MvPolynomial.X i.1) = Polynomial.C (MvPolynomial.X (incl i)) := by
    intro i
    have coeff_ne_zero_of_val_lem : i.1 ≠ j := fun h => hj (h ▸ i.2)
    simp [E, e, Equiv.optionSubtypeNe_symm_of_ne coeff_ne_zero_of_val_lem, MvPolynomial.optionEquivLeft_X_some, incl]
  let ρ : MvPolynomial ConvexMeasureNs1902 ℂ →ₐ[ℂ] MvPolynomial W ℂ := MvPolynomial.rename incl
  let Φ : Polynomial (MvPolynomial ConvexMeasureNs1902 ℂ) →ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    Polynomial.mapAlgHom ρ
  have hmem : E G ∈ Φ.range := by
    have hle : MvPolynomial.supported ℂ (insert j (↑ConvexMeasureNs1902 : Set V)) ≤
        Φ.range.comap E.toAlgHom := by
      rw [MvPolynomial.supported_eq_adjoin_X, Algebra.adjoin_le_iff]
      rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      rcases core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
      · exact ⟨Polynomial.X, by simp [Φ, h_coeff_hyp_8]⟩
      · refine ⟨Polynomial.C (MvPolynomial.X ⟨v, core_arithmetic_eq_lem_15176⟩), ?_⟩
        have := h_lt_hyp_2190 ⟨v, core_arithmetic_eq_lem_15176⟩
        simp [Φ, ρ, this]
    exact hle hG
  obtain ⟨Q, hQ⟩ := hmem
  have h_step_hyp_29272 : Q.map ρ.toRingHom = E G := by
    rw [← hQ]; simp [Φ]
  have h_inj_hyp_262 : Function.Injective ρ.toRingHom := MvPolynomial.rename_injective incl h_inj_hyp_194
  refine ⟨Q, ?_, ?_, ?_⟩
  · rintro rfl
    apply h_ne_zero_hyp_1506
    have : E G = 0 := by rw [← h_step_hyp_29272]; simp
    simpa using this
  · rw [← Polynomial.natDegree_map_eq_of_injective h_inj_hyp_262, h_step_hyp_29272]
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.natDegree_optionEquivLeft]
    have h1 : (none : Option W) = e.symm j := (Equiv.optionSubtypeNe_symm_self j).symm
    rw [MvPolynomial.renameEquiv_apply, h1, MvPolynomial.degreeOf_rename_of_injective e.symm.injective]
  · intro B _ φ
    let ψ : Polynomial (MvPolynomial W ℂ) →+* B := φ.comp E.symm.toRingEquiv.toRingHom
    have hψ : ψ = Polynomial.eval₂RingHom (ψ.comp Polynomial.C) (φ (MvPolynomial.X j)) := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        simp [ψ, ← h_coeff_hyp_8]
    have hcomp : (ψ.comp Polynomial.C).comp ρ.toRingHom =
        φ.comp (MvPolynomial.rename (Subtype.val : ConvexMeasureNs1902 → V)).toRingHom := by
      have : (E.symm.toAlgHom.comp ((Polynomial.CAlgHom (R := ℂ)).comp ρ)) =
          MvPolynomial.rename (Subtype.val : ConvexMeasureNs1902 → V) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
        change E.symm _ = _
        rw [AlgEquiv.symm_apply_eq, h_lt_hyp_2190 i]
        simp [ρ]
      have hC : ∀ p : ℂ, E.symm (Polynomial.C (MvPolynomial.C p)) = MvPolynomial.C p := by
        intro p
        rw [AlgEquiv.symm_apply_eq]
        simp [E, MvPolynomial.optionEquivLeft_C]
      ext p
      · simp only [RingHom.comp_apply]
        simp [ψ, ρ, hC]
      · simp only [RingHom.comp_apply]
        rw [← this]; simp [ψ]
    have key : φ G = ψ (Q.map ρ.toRingHom) := by
      rw [h_step_hyp_29272]; simp [ψ]
    rw [key, hψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, hcomp, Polynomial.eval_map]

abbrev MvpolyPolyStruct378 {V : Type} (ConvexMeasureNs1902 : Finset V) : Type := FractionRing (MvPolynomial ConvexMeasureNs1902 ℂ)

abbrev SchemesCurvesNs922 {V : Type} (ConvexMeasureNs1902 : Finset V) : Type := AlgebraicClosure (MvpolyPolyStruct378 ConvexMeasureNs1902)

theorem mvpoly_poly_inj_prop_lem_8 {V : Type} (ConvexMeasureNs1902 : Finset V) :
    Function.Injective (algebraMap (MvPolynomial ConvexMeasureNs1902 ℂ) (SchemesCurvesNs922 ConvexMeasureNs1902)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial ConvexMeasureNs1902 ℂ) (MvpolyPolyStruct378 ConvexMeasureNs1902) (SchemesCurvesNs922 ConvexMeasureNs1902)]
  exact (algebraMap (MvpolyPolyStruct378 ConvexMeasureNs1902) (SchemesCurvesNs922 ConvexMeasureNs1902)).injective.comp (IsFractionRing.injective _ _)


theorem inj_prop_lem_90 (R S M : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Field M] [IsAlgClosed M] [Algebra R M]
    (hS : Function.Injective (algebraMap R S)) (hM : Function.Injective (algebraMap R M))
    (halg : Algebra.IsAlgebraic R S) :
    ∃ ψ : S →ₐ[R] M, Function.Injective ψ := by
  haveI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 hS
  haveI : Module.IsTorsionFree R M := Module.isTorsionFree_iff_algebraMap_injective.2 hM
  let h_step_hyp_43160 : S →ₐ[R] M := IsAlgClosed.lift
  refine ⟨h_step_hyp_43160, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra coeff_ne_zero_of_val_lem
  have hc := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker h_step_hyp_43160) coeff_ne_zero_of_val_lem
    (RingHom.mem_ker.2 hx) (halg.isAlgebraic x)
  apply hc
  rw [eq_bot_iff]
  intro y hy
  rw [Ideal.mem_comap, RingHom.mem_ker] at hy
  have e1 : algebraMap R M y = 0 := by
    rw [← h_step_hyp_43160.commutes]; exact hy
  rw [Ideal.mem_bot]
  exact hM (by rw [e1, map_zero])

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_14 {V : Type} (R S : Type) [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] (g : MvPolynomial V ℂ →+* S) (hg : Function.Surjective g)
    (hC : ∀ c : ℂ, ∃ r : R, algebraMap R S r = g (MvPolynomial.C c))
    (hX : ∀ v, IsAlgebraic R (g (MvPolynomial.X v))) : Algebra.IsAlgebraic R S := by
  constructor
  intro a
  obtain ⟨f, rfl⟩ := hg a
  have hf : g f ∈ Subalgebra.algebraicClosure R S := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨r, hr⟩ := hC c
      rw [← hr]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact mul_mem hp ((Subalgebra.mem_algebraicClosure _ _).2 (hX v))
  exact (Subalgebra.mem_algebraicClosure _ _).1 hf

theorem artin_galois_eq_lem_14 {V : Type} (ConvexMeasureNs1902 : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ)
    (hG : ∀ j, j ∉ ConvexMeasureNs1902 → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑ConvexMeasureNs1902 : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ)
    (𝔭 : Ideal (MvPolynomial V ℂ)) (h_step_hyp_14842 : 𝔭 ∈ mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G) :
    ∃ ψ : MvPolynomial V ℂ →+* SchemesCurvesNs922 ConvexMeasureNs1902, RingHom.ker ψ = 𝔭 ∧
      ψ.comp (MvPolynomial.rename (Subtype.val : ConvexMeasureNs1902 → V)).toRingHom =
        algebraMap (MvPolynomial ConvexMeasureNs1902 ℂ) (SchemesCurvesNs922 ConvexMeasureNs1902) := by
  classical
  obtain ⟨hprime, h_step_hyp_61138, h_step_hyp_35970⟩ := h_step_hyp_14842
  haveI := hprime
  letI : Algebra (MvPolynomial ConvexMeasureNs1902 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) :=
    ((Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : ConvexMeasureNs1902 → V)).toRingHom).toAlgebra
  have mvpoly_poly_coeff_eq_lem_106 : ∀ p, algebraMap (MvPolynomial ConvexMeasureNs1902 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p =
      Ideal.Quotient.mk 𝔭 (MvPolynomial.rename (Subtype.val : ConvexMeasureNs1902 → V) p) := fun p => rfl
  have inj : Function.Injective (algebraMap (MvPolynomial ConvexMeasureNs1902 ℂ) (MvPolynomial V ℂ ⧸ 𝔭)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [mvpoly_poly_coeff_eq_lem_106, Ideal.Quotient.eq_zero_iff_mem] at hp
    have hs : MvPolynomial.rename (Subtype.val : ConvexMeasureNs1902 → V) p ∈
        MvPolynomial.supported ℂ (↑ConvexMeasureNs1902 : Set V) := by
      rw [MvPolynomial.supported_eq_range_rename]; exact ⟨p, rfl⟩
    have h0 := h_step_hyp_35970 _ hs hp
    exact MvPolynomial.rename_injective _ Subtype.val_injective (by rw [map_zero]; exact h0)
  have hX : ∀ v, IsAlgebraic (MvPolynomial ConvexMeasureNs1902 ℂ)
      (Ideal.Quotient.mk 𝔭 (MvPolynomial.X v : MvPolynomial V ℂ)) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1902
    · have e1 : Ideal.Quotient.mk 𝔭 (MvPolynomial.X v) =
          algebraMap (MvPolynomial ConvexMeasureNs1902 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (MvPolynomial.X ⟨v, core_arithmetic_eq_lem_15176⟩) := by
        rw [mvpoly_poly_coeff_eq_lem_106]
        exact (congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_X Subtype.val ⟨v, core_arithmetic_eq_lem_15176⟩)).symm
      rw [e1]; exact isAlgebraic_algebraMap _
    · obtain ⟨h0, hs, -⟩ := hG v core_arithmetic_eq_lem_15176
      obtain ⟨Q, h_ne_zero_hyp_604, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := witt_poly_coeff_eq_lem_2 ConvexMeasureNs1902 v core_arithmetic_eq_lem_15176 (G v) hs h0
      refine ⟨Q, h_ne_zero_hyp_604, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have e2 := matrix_linear_eq_of_mvpoly_poly_lem_12 (MvPolynomial V ℂ ⧸ 𝔭) (Ideal.Quotient.mk 𝔭)
      have matrix_linear_eq_lem_9940 : algebraMap (MvPolynomial ConvexMeasureNs1902 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) =
          (Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : ConvexMeasureNs1902 → V)).toRingHom := rfl
      rw [matrix_linear_eq_lem_9940, e2, Ideal.Quotient.eq_zero_iff_mem]
      exact h_step_hyp_61138 v core_arithmetic_eq_lem_15176
  have halg : Algebra.IsAlgebraic (MvPolynomial ConvexMeasureNs1902 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) := by
    refine combinatorics_graph_prop_of_mvpoly_poly_lem_14 _ _ (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective ?_ hX
    intro c
    refine ⟨MvPolynomial.C c, ?_⟩
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_C Subtype.val c)
  obtain ⟨h_step_hyp_43160, h_step_hyp_32218⟩ := inj_prop_lem_90 (MvPolynomial ConvexMeasureNs1902 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (SchemesCurvesNs922 ConvexMeasureNs1902)
    inj (mvpoly_poly_inj_prop_lem_8 ConvexMeasureNs1902) halg
  refine ⟨h_step_hyp_43160.toRingHom.comp (Ideal.Quotient.mk 𝔭), ?_, ?_⟩
  · ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_eq_zero_iff h_step_hyp_43160 h_step_hyp_32218, Ideal.Quotient.eq_zero_iff_mem]
  · refine RingHom.ext fun p => ?_
    show h_step_hyp_43160 (algebraMap (MvPolynomial ConvexMeasureNs1902 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p) = _
    exact h_step_hyp_43160.commutes p

theorem combinatorics_graph_eq_lem_2632 : TensorLiouvilleNs66.B.MvpolyPolyCardStruct34 := by
  intro V _ ConvexMeasureNs1902 δ G hG
  classical
  let P0 := MvPolynomial ConvexMeasureNs1902 ℂ
  let L := SchemesCurvesNs922 ConvexMeasureNs1902
  let ι := algebraMap P0 L
  let θ : P0 →+* MvPolynomial V ℂ := (MvPolynomial.rename (Subtype.val : ConvexMeasureNs1902 → V)).toRingHom
  let N := {j : V // j ∉ ConvexMeasureNs1902}
  have hQ : ∀ j : N, ∃ Q : Polynomial P0, Q ≠ 0 ∧ Q.natDegree ≤ δ ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j.1)) (Q.map (φ.comp θ)) = φ (G j.1) := by
    intro j
    obtain ⟨h0, hs, hd⟩ := hG j.1 j.2
    obtain ⟨Q, h_ne_zero_hyp_604, h_step_hyp_19510, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := witt_poly_coeff_eq_lem_2 ConvexMeasureNs1902 j.1 j.2 (G j.1) hs h0
    exact ⟨Q, h_ne_zero_hyp_604, h_step_hyp_19510.trans hd, matrix_linear_eq_of_mvpoly_poly_lem_12⟩
  choose Q h_ne_zero_hyp_604 h_step_hyp_19510 h_step_hyp_4854 using hQ
  have hψ : ∀ 𝔭 (_ : 𝔭 ∈ mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G), ∃ ψ : MvPolynomial V ℂ →+* L, RingHom.ker ψ = 𝔭 ∧
      ψ.comp θ = ι := fun 𝔭 h => artin_galois_eq_lem_14 ConvexMeasureNs1902 δ G hG 𝔭 h
  have key : ∀ 𝔭 (h : 𝔭 ∈ mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G) p, Classical.choose (hψ 𝔭 h) (θ p) = ι p := by
    intro 𝔭 h p
    rw [← RingHom.comp_apply, (Classical.choose_spec (hψ 𝔭 h)).2]
  let R : N → Finset L := fun j => ((Q j).map ι).roots.toFinset
  let T : Finset (N → L) := Fintype.piFinset R
  let F : Ideal (MvPolynomial V ℂ) → (N → L) := fun 𝔭 =>
    if h : 𝔭 ∈ mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G then fun j => (Classical.choose (hψ 𝔭 h)) (MvPolynomial.X j.1)
    else 0
  have hF : ∀ 𝔭 ∈ mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G, F 𝔭 ∈ (↑T : Set (N → L)) := by
    intro 𝔭 h
    have det_exists_lem_30 := (Classical.choose_spec (hψ 𝔭 h)).1
    have hcomp := (Classical.choose_spec (hψ 𝔭 h)).2
    simp only [F, dif_pos h]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    have coeff_ne_zero_of_val_lem : (Q j).map ι ≠ 0 := (Polynomial.map_ne_zero_iff (mvpoly_poly_inj_prop_lem_8 ConvexMeasureNs1902)).2 (h_ne_zero_hyp_604 j)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots coeff_ne_zero_of_val_lem, Polynomial.IsRoot.def]
    have e1 := h_step_hyp_4854 j L (Classical.choose (hψ 𝔭 h))
    rw [hcomp] at e1
    rw [e1, ← RingHom.mem_ker, det_exists_lem_30]
    exact h.2.1 j.1 j.2
  have hinj : Set.InjOn F (mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G) := by
    intro 𝔭 h 𝔮 h' heq
    simp only [F, dif_pos h, dif_pos h'] at heq
    have h_zmod_eq_hyp_14 : Classical.choose (hψ 𝔭 h) = Classical.choose (hψ 𝔮 h') := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have e1 : (MvPolynomial.C r : MvPolynomial V ℂ) = θ (MvPolynomial.C r) :=
          (MvPolynomial.rename_C Subtype.val r).symm
        rw [e1, key 𝔭 h, key 𝔮 h']
      · intro v
        by_cases core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1902
        · have e1 : (MvPolynomial.X v : MvPolynomial V ℂ) = θ (MvPolynomial.X ⟨v, core_arithmetic_eq_lem_15176⟩) :=
            (MvPolynomial.rename_X Subtype.val ⟨v, core_arithmetic_eq_lem_15176⟩).symm
          rw [e1, key 𝔭 h, key 𝔮 h']
        · exact congrFun heq ⟨v, core_arithmetic_eq_lem_15176⟩
    rw [← (Classical.choose_spec (hψ 𝔭 h)).1, ← (Classical.choose_spec (hψ 𝔮 h')).1, h_zmod_eq_hyp_14]
  have hfin : (mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G).Finite :=
    Set.Finite.of_finite_image
      ((T.finite_toSet).subset (by rintro _ ⟨𝔭, h, rfl⟩; exact hF 𝔭 h)) hinj
  have hR : ∀ j ∈ (Finset.univ : Finset N), (R j).card ≤ δ := fun j _ =>
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (h_step_hyp_19510 j)))
  refine ⟨hfin, ?_⟩
  calc (mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G).ncard ≤ (↑T : Set (N → L)).ncard :=
        Set.ncard_le_ncard_of_injOn F hF hinj T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ = ∏ j, (R j).card := Fintype.card_piFinset R
    _ ≤ δ ^ (Finset.univ : Finset N).card := Finset.prod_le_pow_card _ _ _ hR
    _ = δ ^ (Fintype.card V - ConvexMeasureNs1902.card) := by
        congr 1
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe]

end

end TensorLiouvilleNs66.B.ConvexMeasureNs28
