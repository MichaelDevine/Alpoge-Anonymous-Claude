import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
set_option autoImplicit false

open MvPolynomial

namespace aux_sym_9078.F

variable {κ : Type}

private lemma ideal_complex_iff_of_mvpoly_lem (P : Ideal (MvPolynomial κ ℂ)) {r : ℕ} (j : Fin r → κ) :
    AuxNs5689 P j ↔ AlgebraicIndependent ℂ (fun i => Ideal.Quotient.mk P (X (j i))) := by
  have e : ∀ R : MvPolynomial (Fin r) ℂ,
      aeval (fun i => Ideal.Quotient.mk P (X (j i))) R = Ideal.Quotient.mk P (rename j R) := by
    intro R
    have h : (aeval (fun i => Ideal.Quotient.mk P (X (j i))) :
        MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial κ ℂ ⧸ P) = (Ideal.Quotient.mkₐ ℂ P).comp (rename j) := by
      ext i; simp
    rw [h]; rfl
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  simp only [AuxNs5689, e, Ideal.Quotient.eq_zero_iff_mem]

private lemma AuxNs5689.aux_injective_lem_2 {P : Ideal (MvPolynomial κ ℂ)} {r : ℕ} {j : Fin r → κ}
    (hj : AuxNs5689 P j) : Function.Injective j := by
  intro a b hab
  by_contra aux_sym_8036
  have h0 := hj (X a - X b) (by simp [hab])
  have h1 := congrArg (MvPolynomial.eval fun i => if i = a then (1 : ℂ) else 0) h0
  simp [Ne.symm aux_sym_8036] at h1

private lemma iff_of_mvpoly_ideal_lem_3 [Fintype κ] {P : Ideal (MvPolynomial κ ℂ)} (hP : P.IsPrime) (r : ℕ) :
    r ≤ aux_sym_4114 P ↔ ∃ j : Fin r → κ, AuxNs5689 P j := by
  have hbdd : BddAbove {r | ∃ j : Fin r → κ, AuxNs5689 P j} := by
    refine ⟨Fintype.card κ, ?_⟩
    rintro s ⟨j, hj⟩
    simpa using Fintype.card_le_of_injective j hj.aux_injective_lem_2
  have aux_sym_6647 : ∃ j : Fin 0 → κ, AuxNs5689 P j := by
    refine ⟨Fin.elim0, fun R hR => ?_⟩
    have hC : R = C (R.coeff 0) := by
      ext m; rw [Subsingleton.elim m 0]; simp
    rw [hC] at hR ⊢
    rw [rename_C] at hR
    by_contra aux_sym_8036
    have hc : R.coeff 0 ≠ 0 := fun h0 => aux_sym_8036 (by rw [h0, C_0])
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hR ((Ne.isUnit hc).map C))
  have h_step_7145 : ∀ s t, s ≤ t → (∃ j : Fin t → κ, AuxNs5689 P j) → ∃ j : Fin s → κ, AuxNs5689 P j := by
    rintro s t hst ⟨j, hj⟩
    refine ⟨j ∘ Fin.castLE hst, ?_⟩
    rw [ideal_complex_iff_of_mvpoly_lem] at hj ⊢
    exact hj.comp _ (Fin.castLE_injective hst)
  constructor
  · intro hr
    exact h_step_7145 r _ hr (Nat.sSup_mem ⟨0, aux_sym_6647⟩ hbdd)
  · intro hr
    exact le_csSup hbdd hr

private lemma card_le_of_mvpoly_ideal_lem_2 [Fintype κ] {P : Ideal (MvPolynomial κ ℂ)} (hP : P.IsPrime) :
    aux_sym_4114 P ≤ Fintype.card κ := by
  obtain ⟨j, hj⟩ := (iff_of_mvpoly_ideal_lem_3 hP (aux_sym_4114 P)).1 le_rfl
  simpa using Fintype.card_le_of_injective j hj.aux_injective_lem_2
private lemma lt_of_mvpoly_ideal_lem [Fintype κ] {P P' : Ideal (MvPolynomial κ ℂ)} (hP : P.IsPrime)
    (hP' : P'.IsPrime) (hlt : P < P') : aux_sym_4114 P' < aux_sym_4114 P := by
  classical
  have := hP
  obtain ⟨j, hj⟩ := (iff_of_mvpoly_ideal_lem_3 hP' (aux_sym_4114 P')).1 le_rfl
  by_contra hcon
  push Not at hcon
  have h_step_2478 : AuxNs5689 P j := fun R hR => hj R (hlt.le hR)
  have hx := (ideal_complex_iff_of_mvpoly_lem P j).1 h_step_2478
  set x : Fin (aux_sym_4114 P') → MvPolynomial κ ℂ ⧸ P := fun i => Ideal.Quotient.mk P (X (j i))
  have aux_sym_1068 : ∀ f : MvPolynomial κ ℂ,
      aeval (fun k => Ideal.Quotient.mk P (X k)) f = Ideal.Quotient.mk P f := by
    intro f
    have e : (aeval (fun k => Ideal.Quotient.mk P (X k)) :
        MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial κ ℂ ⧸ P) = Ideal.Quotient.mkₐ ℂ P := by
      ext k; simp
    rw [e]; rfl
  have halg : ∀ k : κ,
      IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) (Ideal.Quotient.mk P (X k)) := by
    intro k
    by_contra hk
    have h1 := (hx.option_iff_transcendental _).2 hk
    have h2 := h1.comp _ (finSuccEquiv (aux_sym_4114 P')).injective
    have h3 : AuxNs5689 P (Fin.cons k j : Fin (aux_sym_4114 P' + 1) → κ) := by
      rw [ideal_complex_iff_of_mvpoly_lem]
      convert h2 using 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [x]
    have := (iff_of_mvpoly_ideal_lem_3 hP (aux_sym_4114 P' + 1)).2 ⟨_, h3⟩
    omega
  have aux_sym_3246 : ∀ a : MvPolynomial κ ℂ ⧸ P, IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) a := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic
      (s := Set.range fun k => Ideal.Quotient.mk P (X k)) (t := Set.range x) ?_ ?_
    · rintro _ ⟨⟨k, rfl⟩, -⟩
      exact halg k
    · have hm : Ideal.Quotient.mk P f ∈
          Algebra.adjoin ℂ (Set.range fun k => Ideal.Quotient.mk P (X k)) := by
        rw [← aeval_range]
        exact ⟨f, aux_sym_1068 f⟩
      exact isAlgebraic_algebraMap (⟨_, hm⟩ : Algebra.adjoin ℂ _)
  obtain ⟨f, h_step_12800, hfP⟩ := SetLike.exists_of_lt hlt
  have aux_sym_8036 : Ideal.Quotient.mk P f ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hmem : Ideal.Quotient.mk P f ∈ P'.map (Ideal.Quotient.mk P) := Ideal.mem_map_of_mem _ h_step_12800
  have hbot := Ideal.under_ne_bot_of_algebraic_mem aux_sym_8036 hmem (aux_sym_3246 _)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨R, hR⟩ : ∃ R, aeval x R = (s : MvPolynomial κ ℂ ⧸ P) := by
    have aux_sym_4074 : (s : MvPolynomial κ ℂ ⧸ P) ∈ (aeval (R := ℂ) x).range := by
      rw [aeval_range]
      exact s.2
    exact aux_sym_4074
  have h_step_19652 : aeval x R = Ideal.Quotient.mk P (rename j R) := by
    rw [← aux_sym_1068, aeval_rename]
    rfl
  have h_step_52889 : (s : MvPolynomial κ ℂ ⧸ P) ∈ P'.map (Ideal.Quotient.mk P) := hs
  rw [← hR, h_step_19652, Ideal.mem_quotient_iff_mem hlt.le] at h_step_52889
  have h_step_12408 := hj R h_step_52889
  apply hs0
  apply Subtype.ext
  rw [← hR, h_step_12408, map_zero]
  rfl

private lemma mvpoly_ideal_le_lem_12 [Fintype κ] (hS : auxDef_10148) {P : Ideal (MvPolynomial κ ℂ)}
    (hP : P.IsPrime) {h : MvPolynomial κ ℂ} (hh : h ∉ P) {r : ℕ} (j : Fin (r + 1) → κ)
    (hj : AuxNs5689 P j) : ∃ P' : Ideal (MvPolynomial κ ℂ), P'.IsPrime ∧ P ≤ P' ∧ h ∉ P' ∧
      (∃ c : ℂ, X (j 0) - C c ∈ P') ∧ AuxNs5689 P' (j ∘ Fin.succ) := by
  classical
  have := hP
  let f : MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] MvPolynomial κ ℂ ⧸ P :=
    aeval fun i => Ideal.Quotient.mk P (X (j i))
  have hf : Function.Injective f :=
    algebraicIndependent_iff_injective_aeval.1 ((ideal_complex_iff_of_mvpoly_lem P j).1 hj)
  have hft : (f : MvPolynomial (Fin (r + 1)) ℂ →+* MvPolynomial κ ℂ ⧸ P).FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial (Fin (r + 1)) ℂ)) ?_
    rw [f.comp_algebraMap]
    exact RingHom.finiteType_algebraMap.2
      (Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) (Ideal.Quotient.mkₐ_surjective ℂ P))
  let _ : Algebra (MvPolynomial (Fin (r + 1)) ℂ) (MvPolynomial κ ℂ ⧸ P) :=
    (f : MvPolynomial (Fin (r + 1)) ℂ →+* MvPolynomial κ ℂ ⧸ P).toAlgebra
  have : Algebra.FiniteType (MvPolynomial (Fin (r + 1)) ℂ) (MvPolynomial κ ℂ ⧸ P) := hft
  have hh' : Ideal.Quotient.mk P h ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨D, hD, aux_sym_9549⟩ := hS _ _ hf _ hh'
  have hp : finSuccEquiv ℂ r D ≠ 0 := by
    simpa using (finSuccEquiv ℂ r).injective.ne hD
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (finSuccEquiv ℂ r D).eval (C c) ≠ 0 := by
    by_contra! H
    apply Set.infinite_range_of_injective (C_injective (Fin r) ℂ)
    refine (finSuccEquiv ℂ r D).roots.toFinset.finite_toSet.subset ?_
    rintro _ ⟨a, rfl⟩
    simp [Polynomial.mem_roots hp, H a]
  let e : MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    aeval (Fin.cons (C c) fun k => X k : Fin (r + 1) → MvPolynomial (Fin r) ℂ)
  have aux_sym_7719 : (e : MvPolynomial (Fin (r + 1)) ℂ →+* MvPolynomial (Fin r) ℂ) =
      (Polynomial.evalRingHom (C c)).comp
        (finSuccEquiv ℂ r : MvPolynomial (Fin (r + 1)) ℂ →+* Polynomial (MvPolynomial (Fin r) ℂ)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [e, finSuccEquiv_apply]
    · refine Fin.cases ?_ (fun k => ?_) i <;> simp [e, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  have he : ∀ D' : MvPolynomial (Fin (r + 1)) ℂ, e D' = (finSuccEquiv ℂ r D').eval (C c) :=
    fun D' => RingHom.congr_fun aux_sym_7719 D'
  let ι : MvPolynomial (Fin r) ℂ →+* AlgebraicClosure (FractionRing (MvPolynomial (Fin r) ℂ)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin r) ℂ)) _).comp (algebraMap _ _)
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing (MvPolynomial (Fin r) ℂ)) _).injective.comp
      (IsFractionRing.injective _ _)
  have h_step_11639 : ι.comp e.toRingHom D ≠ 0 := by
    intro h0
    apply hc
    rw [← he]
    exact hι (h0.trans (map_zero ι).symm)
  obtain ⟨ψ, h_step_31336, hψ⟩ := aux_sym_9549 _ (ι.comp e.toRingHom) h_step_11639
  have h1 : (Ideal.Quotient.mk P).comp (rename (R := ℂ) j).toRingHom =
      (f : MvPolynomial (Fin (r + 1)) ℂ →+* MvPolynomial κ ℂ ⧸ P) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · show Ideal.Quotient.mk P (rename j (C a)) = aeval _ (C a)
      rw [rename_C, aeval_C]
      rfl
    · simp [f]
  have key : ∀ R : MvPolynomial (Fin (r + 1)) ℂ, ψ (Ideal.Quotient.mk P (rename j R)) = ι (e R) := by
    intro R
    rw [show Ideal.Quotient.mk P (rename j R) = f R from RingHom.congr_fun h1 R]
    exact hψ R
  refine ⟨RingHom.ker (ψ.comp (Ideal.Quotient.mk P)), RingHom.ker_isPrime _, ?_, ?_, ⟨c, ?_⟩, ?_⟩
  · intro g hg
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.2 hg]
  · simpa [RingHom.mem_ker] using h_step_31336
  · have h2 := key (X 0 - C c)
    have h3 : e (X 0 - C c) = 0 := by simp [e]
    rw [h3, map_zero, map_sub, rename_X, rename_C] at h2
    simpa [RingHom.mem_ker] using h2
  · intro R hR
    rw [RingHom.mem_ker, RingHom.comp_apply, ← rename_rename, key] at hR
    have h3 : e (rename Fin.succ R) = R := by
      show aeval _ (rename Fin.succ R) = R
      rw [aeval_rename]
      have h4 : ((Fin.cons (C c) fun k => X k : Fin (r + 1) → MvPolynomial (Fin r) ℂ) ∘ Fin.succ) = X :=
        funext fun k => Fin.cons_succ _ _ k
      rw [h4, aeval_X_left_apply]
    rw [h3] at hR
    exact hι (hR.trans (map_zero ι).symm)

end aux_sym_9078.F

theorem aux_sym_9078.F.aux_decl_687 : aux_sym_9078.F.auxDef_10148 → aux_sym_9078.F.AuxNs249 := by
  intro hS κ _ P hP
  refine ⟨aux_sym_9078.F.iff_of_mvpoly_ideal_lem_3 hP, aux_sym_9078.F.card_le_of_mvpoly_ideal_lem_2 hP, fun P' hP' hlt => aux_sym_9078.F.lt_of_mvpoly_ideal_lem hP hP' hlt, ?_⟩
  intro h hh r hr
  obtain ⟨j, hj⟩ := (aux_sym_9078.F.iff_of_mvpoly_ideal_lem_3 hP (r + 1)).1 hr.ge
  obtain ⟨P', hP', hle, h_step_31752, ⟨c, hc⟩, hj'⟩ := aux_sym_9078.F.mvpoly_ideal_le_lem_12 hS hP hh j hj
  have h_step_48520 : X (j 0) - C c ∉ P := by
    intro hmem
    have h0 := hj (X 0 - C c) (by simpa using hmem)
    have h1 := congrArg (MvPolynomial.eval fun _ => c + 1) h0
    simp at h1
  have hlt : P < P' := lt_of_le_of_ne hle (fun e => h_step_48520 (e ▸ hc))
  refine ⟨P', hP', hlt, h_step_31752, le_antisymm ?_ ((aux_sym_9078.F.iff_of_mvpoly_ideal_lem_3 hP' r).2 ⟨_, hj'⟩)⟩
  have := aux_sym_9078.F.lt_of_mvpoly_ideal_lem hP hP' hlt
  omega
