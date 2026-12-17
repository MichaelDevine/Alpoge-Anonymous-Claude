import Proofs.Polynomial.PolyLaurentLinearMapEq

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

section AuxNs1889
variable {k : ℕ} {S : Type} [CommRing S] [Algebra ℂ S] {φ : S} {b : Fin k → S}

private theorem aux_lem_28383 (hb : ∀ y, ∃ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a) :
    (aeval φ : ℂ[X] →ₐ[ℂ] S).toRingHom.Finite := by
  let : Algebra ℂ[X] S := (aeval φ : ℂ[X] →ₐ[ℂ] S).toRingHom.toAlgebra
  refine Module.Finite.of_surjective (Fintype.linearCombination ℂ[X] b) fun y => ?_
  obtain ⟨q, hq⟩ := hb y
  exact ⟨q, by rw [Fintype.linearCombination_apply, hq]; rfl⟩

private theorem submodule_ideal_le_of_poly_lem (hb : ∀ y, ∃ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a) {β : ℂ} {I : Ideal S}
    (h : φ - algebraMap ℂ S β ∈ I) : ⊤ ≤ Submodule.span ℂ (range fun a => Ideal.Quotient.mkₐ ℂ I (b a)) := by
  rintro y -
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
  obtain ⟨q, rfl⟩ := hb y
  have hφ : Ideal.Quotient.mkₐ ℂ I φ = algebraMap ℂ _ β := by
    rw [← (Ideal.Quotient.mkₐ ℂ I).commutes]
    exact Ideal.Quotient.eq.2 h
  rw [map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [map_mul, ← aeval_algHom_apply, hφ, aeval_algebraMap_apply_eq_algebraMap_eval, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private theorem lin_indep_ideal_of_poly_lem (hb : ∀ y, ∃! q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a) (β : ℂ) :
    LinearIndependent ℂ fun a => Ideal.Quotient.mkₐ ℂ (Ideal.span {φ - algebraMap ℂ S β}) (b a) := by
  refine Fintype.linearIndependent_iff.2 fun c hc a => ?_
  have h0 : ∑ a, c a • b a ∈ Ideal.span {φ - algebraMap ℂ S β} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, map_sum, ← hc]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 h0
  obtain ⟨q, hq, -⟩ := hb y
  have := (hb (∑ a, c a • b a)).unique (y₁ := fun a => C (c a)) (y₂ := fun a => (X - C β) * q a)
    (by simp only [aeval_C, Algebra.smul_def])
    (by rw [hy, hq, Finset.mul_sum]; simp only [map_mul, map_sub, aeval_X, aeval_C, mul_assoc])
  simpa using congrArg (eval β) (congrFun this a)

private theorem ring_hom_alg_hom_eq_of_ideal_lem_2 (P : Ideal S) [P.IsPrime] [Module.Finite ℂ (S ⧸ P)] :
    ∃ x : S →ₐ[ℂ] ℂ, RingHom.ker x = P := by
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (S ⧸ P)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ P), Ideal.ext fun y => ?_⟩
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff _ e.symm.injective

end AuxNs1889

variable {k : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩} {φ : A} {b : Fin k → A}

theorem AuxNs146.aux_lem_24769 (hb : AuxNs146 φ b) : Function.Injective fun q : ℂ[X] => aeval φ q := by
  refine (injective_iff_map_eq_zero (aeval φ : ℂ[X] →ₐ[ℂ] A)).2 fun q hq => ?_
  obtain ⟨p, hp, -⟩ := hb 1
  obtain ⟨a, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp ▸ one_ne_zero : ∑ a, aeval φ (p a) * b a ≠ 0)
  exact congrFun ((hb 0).unique (y₁ := fun _ => q) (y₂ := 0) (by simp [hq]) (by simp)) a

theorem AuxNs146.aux_lem_5575 (hb : AuxNs146 φ b) (y : A) :
    ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval φ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0 :=
  (aux_lem_28383 fun y => (hb y).exists).to_isIntegral y

theorem AuxNs146.aux_lem_15 (hb : AuxNs146 φ b) (hA : IsIntegrallyClosed A) : IsDedekindDomain A := by
  let : Algebra ℂ[X] A := (aeval φ : ℂ[X] →ₐ[ℂ] A).toRingHom.toAlgebra
  have : Module.Finite ℂ[X] A := aux_lem_28383 fun y => (hb y).exists
  exact (isDedekindDomain_iff A (FractionRing A)).2 ⟨inferInstance, IsNoetherianRing.of_finite ℂ[X] A,
    Ring.DimensionLEOne.of_isIntegral ℂ[X] A, (isIntegrallyClosed_iff (FractionRing A)).1 hA⟩

theorem AuxNs146.ideal_alg_hom_eq_lem_4 (hb : AuxNs146 φ b) (β : ℂ) :
    Module.rank ℂ (A ⧸ Ideal.span {φ - algebraMap ℂ A β}) = k := by
  rw [rank_eq_card_basis (Module.Basis.mk (lin_indep_ideal_of_poly_lem hb β)
    (submodule_ideal_le_of_poly_lem (fun y => (hb y).exists) (Ideal.mem_span_singleton_self _))), Fintype.card_fin]

theorem AuxNs146.aux_lem_27436 (hb : AuxNs146 φ b) (β : ℂ) (P : Ideal A) (hP : P.IsPrime)
    (h : φ - algebraMap ℂ A β ∈ P) : ∃ x ∈ aux_sym_8060 φ β, RingHom.ker x = P := by
  have : Module.Finite ℂ (A ⧸ P) := ⟨Submodule.fg_def.2 ⟨_, finite_range _,
    top_le_iff.1 (submodule_ideal_le_of_poly_lem (fun y => (hb y).exists) h)⟩⟩
  obtain ⟨x, rfl⟩ := ring_hom_alg_hom_eq_of_ideal_lem_2 P
  refine ⟨x, ?_, rfl⟩
  simpa [aux_sym_8060, sub_eq_zero] using h

end aux_sym_5167.aux_sym_7962.AuxNs5282
