import Proofs.ArtinGalois.ArtinGaloisNs52ArtinGaloisInj

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal

variable {F M E : Type} [Field F] [Field M] [Field E] [Algebra F M] [Algebra F E]

theorem artin_galois_prop_lem_678 {F' : Type} [Field F'] [Algebra F' E] (h : ∀ c, IsAlgebraic F' (algebraMap F E c))
    {S : Set E} (hS : ∀ z ∈ S, IsAlgebraic F' z) {z : E} (hz : IsAlgebraic (adjoin F S) z) : IsAlgebraic F' z :=
  artin_galois_prop_lem_714 (fun c => artin_galois_prop_lem_2374 h hS c.2) hz

theorem matrix_linear_mem_lem_1868 (f : M →ₐ[F] E) {S : Set M} {z : M} (hz : z ∈ adjoin F S) : f z ∈ adjoin F (f '' S) := by
  rw [← adjoin_map]
  exact ⟨z, hz, rfl⟩

theorem witt_subspace_exists_lem_18 (f : M →ₐ[F] E) {S : Set M} {z : M} (hz : IsAlgebraic (adjoin F S) z) :
    IsAlgebraic (adjoin F (f '' S)) (f z) :=
  hz.ringHom_of_comp_eq (((f : M →+* E).comp (algebraMap (adjoin F S) M)).codRestrict (adjoin F (f '' S))
    fun c => matrix_linear_mem_lem_1868 f c.2) (f : M →+* E) (RingHom.injective _) rfl

theorem artin_galois_le_lem_2018 {S T : Set E} (h : S ⊆ T) {z : E} (hz : IsAlgebraic (adjoin F S) z) : IsAlgebraic (adjoin F T) z :=
  artin_galois_prop_lem_714 (fun c => artin_galois_prop_lem_440 (adjoin.mono F S T h c.2)) hz

theorem artin_galois_eq_lem_1834 {σ : Type} (u : E) (z : σ → E) : range (fun o : Option σ => o.elim u z) = range z ∪ {u} := by
  ext w
  simp [Option.exists, eq_comm]

theorem artin_galois_eq_lem_5918 {σ : Type} {z : σ → E} (hz : AlgebraicIndependent F z) {u : E}
    (hu : ¬IsAlgebraic (adjoin F (range z)) u) : AlgebraicIndependent F fun o : Option σ => o.elim u z :=
  (hz.option_iff_transcendental u).2 (IntermediateField.transcendental_adjoin_iff.1 hu)

theorem artin_galois_prop_lem_2016 {σ τ : Type} {x : σ → E} {y : τ → E} (hx : AlgebraicIndependent F x)
    (hy : AlgebraicIndependent (adjoin F (range x)) y) : AlgebraicIndependent F (Sum.elim x y) := by
  convert (hx.sumElim (algebraicIndependent_adjoin_iff.1 hy)).comp Sum.swap Sum.swap_leftInverse.injective using 1
  funext p
  cases p <;> rfl

theorem AlgClosureLoc10.mvpoly_poly_exists_of_ideal_prime_lem {σ : Type} {x : σ → M} (h : AlgClosureLoc10 F x) (z : M) : IsAlgebraic (adjoin F (range x)) z :=
  have := h.fin
  Algebra.IsAlgebraic.isAlgebraic z

theorem artin_galois_finite_lem_74 {S : Set E} (hS : S.Finite) (top : adjoin F S = ⊤) (h : ∀ z ∈ S, IsAlgebraic F z) :
    FiniteDimensional F E := by
  have := hS.to_subtype
  have := finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  rw [top] at this
  exact topEquiv.toLinearEquiv.finiteDimensional

theorem AlgClosureLoc10.complex_analytic_eq_lem_98 {σ : Type} {x : σ → M} (h : AlgClosureLoc10 F x) : ∃ T : Finset M, adjoin F (range x ∪ T) = ⊤ := by
  have := h.fin
  obtain ⟨T, hT⟩ := IntermediateField.fg_of_noetherian (⊤ : IntermediateField (adjoin F (range x)) M)
  exact ⟨T, eq_top_iff.2 fun z _ => (finrank_iff_lem_12 _ _ z).1 (hT ▸ mem_top)⟩

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
