import Proofs.MvPolynomial.MvpolySubmoduleIdealMem4
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapMem8
set_option autoImplicit false

namespace aux_sym_7646.F.aux_sym_10678
open MvPolynomial
variable {N : ℕ} {E : Type} [Field E] {I : Ideal (aux_sym_123 N E)}
attribute [local instance] gradedAlgebra

theorem hom : (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ↔ I.IsHomogeneous (homogeneousSubmodule (Fin N) E) :=
  ⟨fun h m f q => (decomposition.decompose'_apply f m).symm.subst (motive := (· ∈ I)) (h f q m),
    fun h f q m => (decomposition.decompose'_apply f m).subst (motive := (· ∈ I)) (h m q)⟩

theorem aux_sym_198 [Infinite E] (hS : ∀ f, (∀ l, X l * f ∈ I) → f ∈ I) : ∃ l : aux_sym_123 N E, l.IsHomogeneous 1 ∧ ∀ f, l * f ∈ I → f ∈ I := by
  classical
  have fin : Finite (associatedPrimes (aux_sym_123 N E) (aux_sym_123 N E ⧸ I)) := associatedPrimes.finite _ _
  obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun P : associatedPrimes (aux_sym_123 N E) (aux_sym_123 N E ⧸ I) =>
    (P.1.restrictScalars E).comap (homogeneousSubmodule (Fin N) E 1).subtype) fun P h => by
      obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.1 P.2
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hf : f ∈ I := hS f fun l => by
        have h1 : X l ∈ P.1 := Submodule.eq_top_iff'.1 h ⟨X l, isHomogeneous_X E l⟩
        rw [hx, Submodule.mem_colon_singleton] at h1
        exact Ideal.Quotient.eq_zero_iff_mem.1 h1
      refine hp.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      rw [hx, Submodule.mem_colon_singleton, Ideal.Quotient.eq_zero_iff_mem.2 hf]
      simp
  refine ⟨l, l.2, fun f hf => by_contra fun h => ?_⟩
  obtain ⟨P, hP, le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (aux_sym_123 N E) (Ideal.Quotient.mk I f) (mt Ideal.Quotient.eq_zero_iff_mem.1 h)
  exact hl ⟨P, hP⟩ (le (Submodule.mem_colon_singleton.2 (Ideal.Quotient.eq_zero_iff_mem.2 hf)))

theorem aux_sym_62 [Infinite E] (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) :
    ∃ (l : aux_sym_123 N E) (e : ℕ), l.IsHomogeneous 1 ∧ ∀ k ≥ e, ∀ f : aux_sym_123 N E, f.IsHomogeneous k → l * f ∈ I → f ∈ I := by
  obtain ⟨e, he⟩ := AuxNs4163.aux_sym_9646 (S := aux_decl_279 I) (fun _ h => h) h
  obtain ⟨l, l1, hl⟩ := aux_sym_198 (I := aux_decl_279 I) fun f h i => by
    obtain ⟨u, hu⟩ := h i i
    exact ⟨u + 1, by rwa [pow_succ, mul_assoc]⟩
  exact ⟨l, e, l1, fun k hk f hf h => he k hk f (hl f fun _ => ⟨0, by simpa using h⟩) hf⟩

theorem aux_decl_208 [Infinite E] (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∃ e, idealDef_101 e I := by
  obtain ⟨l, e, l1, a⟩ := aux_sym_62 h
  obtain ⟨l', e', aux_sym_1247, b⟩ := aux_sym_62 (hom.2 ((hom.1 h).sup (Ideal.homogeneous_span _ {l} fun x m => ⟨1, m ▸ l1⟩)))
  exact ⟨max e e', aux_lem_27429 N _ E I l l' l1 aux_sym_1247 h fun k hk f hf => ⟨a k (le_of_max_le_left hk) f hf, b k (le_of_max_le_right hk) f hf⟩⟩

theorem all (fb : linearMapIdealAlgHomDef) (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∃ e, idealDef_101 e I := by
  classical
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists _ I).1 (hom.1 h)
  obtain ⟨e₀, r⟩ := aux_decl_208 (I := I.map (map (algebraMap E (AlgebraicClosure E)))) (hom.2 (by
    rw [hS, Ideal.map_span]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨_, ⟨⟨x, m, q⟩, -, rfl⟩, rfl⟩
    exact ⟨m, IsHomogeneous.map q _⟩))
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := fb N E (AlgebraicClosure E) I
  have up : ∀ f, aux_sym_305 I f → aux_sym_305 (I.map (map (algebraMap E (AlgebraicClosure E)))) (map (algebraMap E _) f) := fun f q =>
    aux_sym_6691.ge (Ideal.mem_map_of_mem _ (I := aux_decl_279 I) q)
  refine ⟨e₀, fun k hk => ⟨fun f a q => aux_sym_8407.le ((r k hk).1 _ (a.map _) (up f q)), fun e g a q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := (r k hk).2 e (fun l => map (algebraMap E _) (g l)) (fun l => (a l).map _) fun l l' => by simpa using up _ (q l l')
  obtain ⟨π, p⟩ := (Algebra.linearMap E (AlgebraicClosure E)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E _).injective)
  obtain ⟨u, u1, aux_sym_8753⟩ := (fb N E (AlgebraicClosure E) (aux_decl_279 I)).2.2 (Fin 2) _ (fun l => ![g l, -X l ^ e]) ![map (algebraMap E _) 1, f] π fun l => by
    simpa [sub_eq_add_neg] using aux_sym_6691.le (f2 l)
  have u0 : u 0 = 1 := MvPolynomial.ext _ _ fun α => (u1 0 α).trans ((congrArg π (coeff_map _ _ α)).trans (LinearMap.congr_fun p _))
  refine ⟨u 1, fun α n => f1 fun z => n ((u1 1 α).trans ((congrArg π z).trans π.map_zero)), fun l => ?_⟩
  have := aux_sym_8753 l
  rw [Fin.sum_univ_two, u0, mul_one] at this
  rw [sub_eq_add_neg, ← neg_mul]
  exact this

end aux_sym_7646.F.aux_sym_10678
