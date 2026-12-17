import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.B.AuxNs95

noncomputable section

theorem aux_lem_30607 {V : Type} (aux_sym_9461 : Finset V) (j : V) (hj : j ∉ aux_sym_9461) (G : MvPolynomial V ℂ)
    (hG : G ∈ MvPolynomial.supported ℂ (insert j (↑aux_sym_9461 : Set V))) (h_step_41509 : G ≠ 0) :
    ∃ Q : Polynomial (MvPolynomial aux_sym_9461 ℂ), Q ≠ 0 ∧ Q.natDegree ≤ MvPolynomial.degreeOf j G ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j))
          (Q.map (φ.comp (MvPolynomial.rename (Subtype.val : aux_sym_9461 → V)).toRingHom)) = φ G := by
  classical
  let W := {v : V // v ≠ j}
  let e : Option W ≃ V := Equiv.optionSubtypeNe j
  let E : MvPolynomial V ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    (MvPolynomial.renameEquiv ℂ e.symm).trans (MvPolynomial.optionEquivLeft ℂ W)
  have h_step_4186 : E (MvPolynomial.X j) = Polynomial.X := by
    have h1 : e.symm j = none := e.symm_apply_eq.2 rfl
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h1,
      MvPolynomial.optionEquivLeft_X_none]
  let incl : aux_sym_9461 → W := fun i => ⟨i.1, fun h => hj (h ▸ i.2)⟩
  have h_step_32678 : Function.Injective incl := by
    intro a b h
    exact Subtype.ext (by simpa [incl] using congrArg Subtype.val h)
  have h_step_53596 : ∀ i : aux_sym_9461, E (MvPolynomial.X i.1) = Polynomial.C (MvPolynomial.X (incl i)) := by
    intro i
    have aux_sym_8036 : i.1 ≠ j := fun h => hj (h ▸ i.2)
    simp [E, e, Equiv.optionSubtypeNe_symm_of_ne aux_sym_8036, MvPolynomial.optionEquivLeft_X_some, incl]
  let ρ : MvPolynomial aux_sym_9461 ℂ →ₐ[ℂ] MvPolynomial W ℂ := MvPolynomial.rename incl
  let Φ : Polynomial (MvPolynomial aux_sym_9461 ℂ) →ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    Polynomial.mapAlgHom ρ
  have hmem : E G ∈ Φ.range := by
    have hle : MvPolynomial.supported ℂ (insert j (↑aux_sym_9461 : Set V)) ≤
        Φ.range.comap E.toAlgHom := by
      rw [MvPolynomial.supported_eq_adjoin_X, Algebra.adjoin_le_iff]
      rintro _ ⟨v, aux_sym_6589, rfl⟩
      rcases aux_sym_6589 with rfl | aux_sym_6589
      · exact ⟨Polynomial.X, by simp [Φ, h_step_4186]⟩
      · refine ⟨Polynomial.C (MvPolynomial.X ⟨v, aux_sym_6589⟩), ?_⟩
        have := h_step_53596 ⟨v, aux_sym_6589⟩
        simp [Φ, ρ, this]
    exact hle hG
  obtain ⟨Q, hQ⟩ := hmem
  have h_step_25853 : Q.map ρ.toRingHom = E G := by
    rw [← hQ]; simp [Φ]
  have h_step_41535 : Function.Injective ρ.toRingHom := MvPolynomial.rename_injective incl h_step_32678
  refine ⟨Q, ?_, ?_, ?_⟩
  · rintro rfl
    apply h_step_41509
    have : E G = 0 := by rw [← h_step_25853]; simp
    simpa using this
  · rw [← Polynomial.natDegree_map_eq_of_injective h_step_41535, h_step_25853]
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.natDegree_optionEquivLeft]
    have h1 : (none : Option W) = e.symm j := (Equiv.optionSubtypeNe_symm_self j).symm
    rw [MvPolynomial.renameEquiv_apply, h1, MvPolynomial.degreeOf_rename_of_injective e.symm.injective]
  · intro B _ φ
    let ψ : Polynomial (MvPolynomial W ℂ) →+* B := φ.comp E.symm.toRingEquiv.toRingHom
    have hψ : ψ = Polynomial.eval₂RingHom (ψ.comp Polynomial.C) (φ (MvPolynomial.X j)) := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        simp [ψ, ← h_step_4186]
    have hcomp : (ψ.comp Polynomial.C).comp ρ.toRingHom =
        φ.comp (MvPolynomial.rename (Subtype.val : aux_sym_9461 → V)).toRingHom := by
      have : (E.symm.toAlgHom.comp ((Polynomial.CAlgHom (R := ℂ)).comp ρ)) =
          MvPolynomial.rename (Subtype.val : aux_sym_9461 → V) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
        change E.symm _ = _
        rw [AlgEquiv.symm_apply_eq, h_step_53596 i]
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
      rw [h_step_25853]; simp [ψ]
    rw [key, hψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, hcomp, Polynomial.eval_map]

abbrev aux_sym_9700 {V : Type} (aux_sym_9461 : Finset V) : Type := FractionRing (MvPolynomial aux_sym_9461 ℂ)

abbrev aux_sym_10258 {V : Type} (aux_sym_9461 : Finset V) : Type := AlgebraicClosure (aux_sym_9700 aux_sym_9461)

theorem mvpoly_alg_hom_injective_of_finset_lem {V : Type} (aux_sym_9461 : Finset V) :
    Function.Injective (algebraMap (MvPolynomial aux_sym_9461 ℂ) (aux_sym_10258 aux_sym_9461)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial aux_sym_9461 ℂ) (aux_sym_9700 aux_sym_9461) (aux_sym_10258 aux_sym_9461)]
  exact (algebraMap (aux_sym_9700 aux_sym_9461) (aux_sym_10258 aux_sym_9461)).injective.comp (IsFractionRing.injective _ _)


theorem alg_hom_exists_lem_6 (R S M : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Field M] [IsAlgClosed M] [Algebra R M]
    (hS : Function.Injective (algebraMap R S)) (hM : Function.Injective (algebraMap R M))
    (halg : Algebra.IsAlgebraic R S) :
    ∃ ψ : S →ₐ[R] M, Function.Injective ψ := by
  haveI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 hS
  haveI : Module.IsTorsionFree R M := Module.isTorsionFree_iff_algebraMap_injective.2 hM
  let h_step_38107 : S →ₐ[R] M := IsAlgClosed.lift
  refine ⟨h_step_38107, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra aux_sym_8036
  have hc := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker h_step_38107) aux_sym_8036
    (RingHom.mem_ker.2 hx) (halg.isAlgebraic x)
  apply hc
  rw [eq_bot_iff]
  intro y hy
  rw [Ideal.mem_comap, RingHom.mem_ker] at hy
  have e1 : algebraMap R M y = 0 := by
    rw [← h_step_38107.commutes]; exact hy
  rw [Ideal.mem_bot]
  exact hM (by rw [e1, map_zero])

theorem of_mvpoly_ring_hom_lem_6 {V : Type} (R S : Type) [CommRing R] [IsDomain R] [CommRing S]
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

theorem aux_lem_83 {V : Type} (aux_sym_9461 : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ)
    (hG : ∀ j, j ∉ aux_sym_9461 → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑aux_sym_9461 : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ)
    (𝔭 : Ideal (MvPolynomial V ℂ)) (h_step_13091 : 𝔭 ∈ mvpolyIdealComplexDef_11 aux_sym_9461 G) :
    ∃ ψ : MvPolynomial V ℂ →+* aux_sym_10258 aux_sym_9461, RingHom.ker ψ = 𝔭 ∧
      ψ.comp (MvPolynomial.rename (Subtype.val : aux_sym_9461 → V)).toRingHom =
        algebraMap (MvPolynomial aux_sym_9461 ℂ) (aux_sym_10258 aux_sym_9461) := by
  classical
  obtain ⟨hprime, h_step_54096, h_step_31735⟩ := h_step_13091
  haveI := hprime
  letI : Algebra (MvPolynomial aux_sym_9461 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) :=
    ((Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : aux_sym_9461 → V)).toRingHom).toAlgebra
  have aux_sym_5060 : ∀ p, algebraMap (MvPolynomial aux_sym_9461 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p =
      Ideal.Quotient.mk 𝔭 (MvPolynomial.rename (Subtype.val : aux_sym_9461 → V) p) := fun p => rfl
  have inj : Function.Injective (algebraMap (MvPolynomial aux_sym_9461 ℂ) (MvPolynomial V ℂ ⧸ 𝔭)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [aux_sym_5060, Ideal.Quotient.eq_zero_iff_mem] at hp
    have hs : MvPolynomial.rename (Subtype.val : aux_sym_9461 → V) p ∈
        MvPolynomial.supported ℂ (↑aux_sym_9461 : Set V) := by
      rw [MvPolynomial.supported_eq_range_rename]; exact ⟨p, rfl⟩
    have h0 := h_step_31735 _ hs hp
    exact MvPolynomial.rename_injective _ Subtype.val_injective (by rw [map_zero]; exact h0)
  have hX : ∀ v, IsAlgebraic (MvPolynomial aux_sym_9461 ℂ)
      (Ideal.Quotient.mk 𝔭 (MvPolynomial.X v : MvPolynomial V ℂ)) := by
    intro v
    by_cases aux_sym_6589 : v ∈ aux_sym_9461
    · have e1 : Ideal.Quotient.mk 𝔭 (MvPolynomial.X v) =
          algebraMap (MvPolynomial aux_sym_9461 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (MvPolynomial.X ⟨v, aux_sym_6589⟩) := by
        rw [aux_sym_5060]
        exact (congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_X Subtype.val ⟨v, aux_sym_6589⟩)).symm
      rw [e1]; exact isAlgebraic_algebraMap _
    · obtain ⟨h0, hs, -⟩ := hG v aux_sym_6589
      obtain ⟨Q, h_step_17208, -, aux_sym_398⟩ := aux_lem_30607 aux_sym_9461 v aux_sym_6589 (G v) hs h0
      refine ⟨Q, h_step_17208, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have e2 := aux_sym_398 (MvPolynomial V ℂ ⧸ 𝔭) (Ideal.Quotient.mk 𝔭)
      have aux_sym_7858 : algebraMap (MvPolynomial aux_sym_9461 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) =
          (Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : aux_sym_9461 → V)).toRingHom := rfl
      rw [aux_sym_7858, e2, Ideal.Quotient.eq_zero_iff_mem]
      exact h_step_54096 v aux_sym_6589
  have halg : Algebra.IsAlgebraic (MvPolynomial aux_sym_9461 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) := by
    refine of_mvpoly_ring_hom_lem_6 _ _ (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective ?_ hX
    intro c
    refine ⟨MvPolynomial.C c, ?_⟩
    rw [aux_sym_5060]
    exact congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_C Subtype.val c)
  obtain ⟨h_step_38107, h_step_28419⟩ := alg_hom_exists_lem_6 (MvPolynomial aux_sym_9461 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (aux_sym_10258 aux_sym_9461)
    inj (mvpoly_alg_hom_injective_of_finset_lem aux_sym_9461) halg
  refine ⟨h_step_38107.toRingHom.comp (Ideal.Quotient.mk 𝔭), ?_, ?_⟩
  · ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_eq_zero_iff h_step_38107 h_step_28419, Ideal.Quotient.eq_zero_iff_mem]
  · refine RingHom.ext fun p => ?_
    show h_step_38107 (algebraMap (MvPolynomial aux_sym_9461 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p) = _
    exact h_step_38107.commutes p

theorem aux_lem_14430 : aux_sym_2662.B.mvpolyComplexFinsetDef_10 := by
  intro V _ aux_sym_9461 δ G hG
  classical
  let P0 := MvPolynomial aux_sym_9461 ℂ
  let L := aux_sym_10258 aux_sym_9461
  let ι := algebraMap P0 L
  let θ : P0 →+* MvPolynomial V ℂ := (MvPolynomial.rename (Subtype.val : aux_sym_9461 → V)).toRingHom
  let N := {j : V // j ∉ aux_sym_9461}
  have hQ : ∀ j : N, ∃ Q : Polynomial P0, Q ≠ 0 ∧ Q.natDegree ≤ δ ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j.1)) (Q.map (φ.comp θ)) = φ (G j.1) := by
    intro j
    obtain ⟨h0, hs, hd⟩ := hG j.1 j.2
    obtain ⟨Q, h_step_17208, h_step_17269, aux_sym_398⟩ := aux_lem_30607 aux_sym_9461 j.1 j.2 (G j.1) hs h0
    exact ⟨Q, h_step_17208, h_step_17269.trans hd, aux_sym_398⟩
  choose Q h_step_17208 h_step_17269 h_step_4264 using hQ
  have hψ : ∀ 𝔭 (_ : 𝔭 ∈ mvpolyIdealComplexDef_11 aux_sym_9461 G), ∃ ψ : MvPolynomial V ℂ →+* L, RingHom.ker ψ = 𝔭 ∧
      ψ.comp θ = ι := fun 𝔭 h => aux_lem_83 aux_sym_9461 δ G hG 𝔭 h
  have key : ∀ 𝔭 (h : 𝔭 ∈ mvpolyIdealComplexDef_11 aux_sym_9461 G) p, Classical.choose (hψ 𝔭 h) (θ p) = ι p := by
    intro 𝔭 h p
    rw [← RingHom.comp_apply, (Classical.choose_spec (hψ 𝔭 h)).2]
  let R : N → Finset L := fun j => ((Q j).map ι).roots.toFinset
  let T : Finset (N → L) := Fintype.piFinset R
  let F : Ideal (MvPolynomial V ℂ) → (N → L) := fun 𝔭 =>
    if h : 𝔭 ∈ mvpolyIdealComplexDef_11 aux_sym_9461 G then fun j => (Classical.choose (hψ 𝔭 h)) (MvPolynomial.X j.1)
    else 0
  have hF : ∀ 𝔭 ∈ mvpolyIdealComplexDef_11 aux_sym_9461 G, F 𝔭 ∈ (↑T : Set (N → L)) := by
    intro 𝔭 h
    have aux_sym_5181 := (Classical.choose_spec (hψ 𝔭 h)).1
    have hcomp := (Classical.choose_spec (hψ 𝔭 h)).2
    simp only [F, dif_pos h]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    have aux_sym_8036 : (Q j).map ι ≠ 0 := (Polynomial.map_ne_zero_iff (mvpoly_alg_hom_injective_of_finset_lem aux_sym_9461)).2 (h_step_17208 j)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots aux_sym_8036, Polynomial.IsRoot.def]
    have e1 := h_step_4264 j L (Classical.choose (hψ 𝔭 h))
    rw [hcomp] at e1
    rw [e1, ← RingHom.mem_ker, aux_sym_5181]
    exact h.2.1 j.1 j.2
  have hinj : Set.InjOn F (mvpolyIdealComplexDef_11 aux_sym_9461 G) := by
    intro 𝔭 h 𝔮 h' heq
    simp only [F, dif_pos h, dif_pos h'] at heq
    have h_step_12015 : Classical.choose (hψ 𝔭 h) = Classical.choose (hψ 𝔮 h') := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have e1 : (MvPolynomial.C r : MvPolynomial V ℂ) = θ (MvPolynomial.C r) :=
          (MvPolynomial.rename_C Subtype.val r).symm
        rw [e1, key 𝔭 h, key 𝔮 h']
      · intro v
        by_cases aux_sym_6589 : v ∈ aux_sym_9461
        · have e1 : (MvPolynomial.X v : MvPolynomial V ℂ) = θ (MvPolynomial.X ⟨v, aux_sym_6589⟩) :=
            (MvPolynomial.rename_X Subtype.val ⟨v, aux_sym_6589⟩).symm
          rw [e1, key 𝔭 h, key 𝔮 h']
        · exact congrFun heq ⟨v, aux_sym_6589⟩
    rw [← (Classical.choose_spec (hψ 𝔭 h)).1, ← (Classical.choose_spec (hψ 𝔮 h')).1, h_step_12015]
  have hfin : (mvpolyIdealComplexDef_11 aux_sym_9461 G).Finite :=
    Set.Finite.of_finite_image
      ((T.finite_toSet).subset (by rintro _ ⟨𝔭, h, rfl⟩; exact hF 𝔭 h)) hinj
  have hR : ∀ j ∈ (Finset.univ : Finset N), (R j).card ≤ δ := fun j _ =>
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (h_step_17269 j)))
  refine ⟨hfin, ?_⟩
  calc (mvpolyIdealComplexDef_11 aux_sym_9461 G).ncard ≤ (↑T : Set (N → L)).ncard :=
        Set.ncard_le_ncard_of_injOn F hF hinj T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ = ∏ j, (R j).card := Fintype.card_piFinset R
    _ ≤ δ ^ (Finset.univ : Finset N).card := Finset.prod_le_pow_card _ _ _ hR
    _ = δ ^ (Fintype.card V - aux_sym_9461.card) := by
        congr 1
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe]

end

end aux_sym_2662.B.AuxNs95
