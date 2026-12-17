import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs2992
open MvPolynomial

section
variable {A : Type} [CommRing A]

def aux_sym_1070 (f : MvPolynomial (Fin 2) A) : Algebra.Presentation A (mvpolyIdealDef_22 f) (Fin 2) (Fin 1) where
  __ := Algebra.Generators.naive (I := Ideal.span {f})
  relation := ![f]
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_naive]
    simp

theorem ideal_aeval_eq_of_mvpoly_lem (f p : MvPolynomial (Fin 2) A) :
    aeval (aux_sym_1070 f).val p = Ideal.Quotient.mk (Ideal.span {f}) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk A, aeval_unique (Ideal.Quotient.mkₐ A (Ideal.span {f}))]
  rfl

theorem mvpoly_eq_lem_206 (f p : MvPolynomial (Fin 2) A) :
    jacobianWith_2 (aux_sym_1070 f).relation p = pderiv 0 p * pderiv 1 f - pderiv 1 p * pderiv 0 f := by
  simp [jacobianWith_2, Matrix.det_fin_two, aux_sym_1070]

end

section
variable {A : Type} [CommRing A]

abbrev mvpolyDef_313 (a : A) : MvPolynomial (Fin 2) A :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a

def auxDef_74 (a : A) : mvpolyIdealDef_22 (mvpolyDef_313 a) →ₐ[A] A ⧸ Ideal.span {a} :=
  Ideal.Quotient.liftₐ _ (aeval fun _ => 0) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp

theorem ideal_aeval_eq_of_mvpoly_lem_12 (a : A) (p : MvPolynomial (Fin 2) A) :
    auxDef_74 a (Ideal.Quotient.mk _ p) = aeval (fun _ => 0) p := rfl

theorem aux_sym_118 (aux_sym_5952 : derivationAevalDef_3) (a : A) :
    ∃ δ : Derivation A (mvpolyIdealDef_22 (mvpolyDef_313 a)) (mvpolyIdealDef_22 (mvpolyDef_313 a)), IsDualising2 δ ∧ auxDef_4549 δ ∧
      (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a) := by
  obtain ⟨δ, hδ⟩ := aux_sym_5952 A (mvpolyIdealDef_22 (mvpolyDef_313 a)) 1 (aux_sym_1070 (mvpolyDef_313 a))
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * MvPolynomial.X 0 - pderiv 1 p * MvPolynomial.X 1) := by
    intro p
    have := hδ p
    rw [ideal_aeval_eq_of_mvpoly_lem, ideal_aeval_eq_of_mvpoly_lem, mvpoly_eq_lem_206] at this
    rw [this]
    simp
  have hx : ∀ i, Ideal.Quotient.mk _ (MvPolynomial.X i) ∈ Ideal.span (Set.range δ) := by
    have h0 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), rfl⟩
    have h1 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), rfl⟩
    rw [key] at h0 h1
    have h_step_48525 := (Ideal.span (Set.range δ)).neg_mem h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h_step_48525
  refine ⟨δ, ⟨1, aux_sym_1070 (mvpolyDef_313 a), hδ⟩, ?_, ?_⟩
  · have hcomp : (Ideal.Quotient.mkₐ A (Ideal.span (Set.range δ))).comp
        (Ideal.Quotient.mkₐ A (Ideal.span {mvpolyDef_313 a})) =
        (Algebra.ofId A _).comp (aeval fun _ => (0 : A)) := by
      ext i
      simpa [Ideal.Quotient.eq_zero_iff_mem] using hx i
    refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId A _) ?_
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨aeval (fun _ => (0 : A)) p, (AlgHom.congr_fun hcomp p).symm⟩
  · constructor
    · intro h
      have hle : Ideal.span (Set.range δ) ≤ RingHom.ker (auxDef_74 a).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨b, rfl⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [SetLike.mem_coe, RingHom.mem_ker, key]
        change auxDef_74 a _ = 0
        rw [ideal_aeval_eq_of_mvpoly_lem_12]
        simp
      have h1 := hle (h ▸ Submodule.mem_top : (1 : mvpolyIdealDef_22 (mvpolyDef_313 a)) ∈ Ideal.span (Set.range δ))
      rw [RingHom.mem_ker, map_one] at h1
      rw [← Ideal.span_singleton_eq_top, ← Ideal.Quotient.zero_eq_one_iff, h1]
    · intro hu
      apply Ideal.eq_top_of_isUnit_mem _ (hx 0)
      have hm : Ideal.Quotient.mk (Ideal.span {mvpolyDef_313 a}) (MvPolynomial.X 0) *
          Ideal.Quotient.mk _ (MvPolynomial.X 1) = Ideal.Quotient.mk _ (MvPolynomial.C a) := by
        rw [← map_mul, Ideal.Quotient.eq]
        exact Ideal.subset_span rfl
      have hu' := hu.map ((Ideal.Quotient.mk (Ideal.span {mvpolyDef_313 a})).comp MvPolynomial.C)
      rw [RingHom.comp_apply, ← hm] at hu'
      exact isUnit_of_mul_isUnit_left hu'
end

section

abbrev mvpolyDef_339 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3

def aux_decl_343 (c : ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] DualNumber ℚ := aeval ![0, c • DualNumber.eps]

theorem aux_eq_zero_lem_2128 (c : ℚ) : (c • DualNumber.eps : DualNumber ℚ) ^ 2 = 0 := by
  rw [sq, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]

theorem mvpoly_eq_lem_155 (c : ℚ) : aux_decl_343 c (MvPolynomial.X 1) = c • DualNumber.eps := by
  simp [aux_decl_343]

theorem aux_lem_22893 (c : ℚ) : aux_decl_343 c mvpolyDef_339 = 0 := by
  simp [aux_decl_343, mvpolyDef_339, pow_succ]

theorem mvpoly_eq_zero_lem_51 (c : ℚ) : aux_decl_343 c (pderiv 0 mvpolyDef_339) = 0 := by
  simp [aux_decl_343, mvpolyDef_339]

theorem mvpoly_eq_zero_lem_26 (c : ℚ) : aux_decl_343 c (pderiv 1 mvpolyDef_339) = 0 := by
  simp [aux_decl_343, mvpolyDef_339, aux_eq_zero_lem_2128]

def auxDef_7657 (c : ℚ) : mvpolyIdealDef_22 mvpolyDef_339 →ₐ[ℚ] DualNumber ℚ :=
  Ideal.Quotient.liftₐ _ (aux_decl_343 c) fun x hx => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, aux_lem_22893, mul_zero]

theorem ideal_eq_of_mvpoly_lem_4 (c : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    auxDef_7657 c (Ideal.Quotient.mk _ p) = aux_decl_343 c p := rfl

theorem aux_sym_554 (aux_sym_5952 : derivationAevalDef_3) :
    ∃ δ : Derivation ℚ (mvpolyIdealDef_22 mvpolyDef_339) (mvpolyIdealDef_22 mvpolyDef_339), IsDualising2 δ ∧ ¬ auxDef_4549 δ := by
  obtain ⟨δ, hδ⟩ := aux_sym_5952 ℚ (mvpolyIdealDef_22 mvpolyDef_339) 1 (aux_sym_1070 mvpolyDef_339)
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * pderiv 1 mvpolyDef_339 - pderiv 1 p * pderiv 0 mvpolyDef_339) := by
    intro p
    have := hδ p
    rw [ideal_aeval_eq_of_mvpoly_lem, ideal_aeval_eq_of_mvpoly_lem, mvpoly_eq_lem_206] at this
    exact this
  refine ⟨δ, ⟨1, aux_sym_1070 mvpolyDef_339, hδ⟩, fun hN => ?_⟩
  have hle : ∀ c, Ideal.span (Set.range δ) ≤ RingHom.ker (auxDef_7657 c).toRingHom := by
    intro c
    rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [SetLike.mem_coe, RingHom.mem_ker, key]
    change auxDef_7657 c _ = 0
    rw [ideal_eq_of_mvpoly_lem_4, map_sub, map_mul, map_mul, mvpoly_eq_zero_lem_51, mvpoly_eq_zero_lem_26, mul_zero, mul_zero, sub_zero]
  let g : ℚ → (mvpolyIdealDef_22 mvpolyDef_339 ⧸ Ideal.span (Set.range δ)) →ₐ[ℚ] DualNumber ℚ := fun c =>
    Ideal.Quotient.liftₐ _ (auxDef_7657 c) fun x hx => hle c hx
  let I : Ideal (DualNumber ℚ) := Ideal.span {DualNumber.eps}
  have hI : IsNilpotent I := ⟨2, by
    rw [Ideal.span_singleton_pow, sq, DualNumber.eps_mul_eps, Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot]⟩
  have hmem : ∀ c : ℚ, c • DualNumber.eps ∈ I := fun c => by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hcomp : (Ideal.Quotient.mkₐ ℚ I).comp (aux_decl_343 1) = (Ideal.Quotient.mkₐ ℚ I).comp (aux_decl_343 2) := by
    ext i
    fin_cases i
    · simp [aux_decl_343]
    · change Ideal.Quotient.mk I (aux_decl_343 1 (MvPolynomial.X 1)) =
        Ideal.Quotient.mk I (aux_decl_343 2 (MvPolynomial.X 1))
      rw [mvpoly_eq_lem_155, mvpoly_eq_lem_155, Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 1),
        Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 2)]
  have : Algebra.FormallyUnramified ℚ (mvpolyIdealDef_22 mvpolyDef_339 ⧸ Ideal.span (Set.range δ)) := hN
  have heq : g 1 = g 2 := by
    refine Algebra.FormallyUnramified.ext (I := I) hI fun z => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact AlgHom.congr_fun hcomp p
  have h12 := congrArg TrivSqZeroExt.snd
    (AlgHom.congr_fun heq (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X 1))))
  change TrivSqZeroExt.snd (aux_decl_343 1 (MvPolynomial.X 1)) =
    TrivSqZeroExt.snd (aux_decl_343 2 (MvPolynomial.X 1))
    at h12
  rw [mvpoly_eq_lem_155, mvpoly_eq_lem_155] at h12
  norm_num at h12

end
end AuxNs2992

theorem AuxNs2992 : auxDef_11181 := by
  intro _ aux_sym_5952
  refine ⟨fun A _ a f hf => ?_, fun f hf => ?_⟩
  · subst hf
    exact AuxNs2992.aux_sym_118 aux_sym_5952 a
  · subst hf
    exact AuxNs2992.aux_sym_554 aux_sym_5952

end aux_sym_5167.AuxNs2369.AuxNs409
