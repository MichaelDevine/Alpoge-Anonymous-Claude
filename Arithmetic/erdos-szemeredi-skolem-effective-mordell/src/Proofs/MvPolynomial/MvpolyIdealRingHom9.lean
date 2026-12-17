module
public import Proofs.Localization.LocalizationRingHomAlgHom2
public import Proofs.MvPolynomial.MvpolySubmoduleIdealNeZero2
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

open TensorProduct

namespace AuxNs5190

universe w

private theorem aux_lem_5931 (A B : Type*) [CommRing A] [Countable A] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] : Countable B := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A B)
  have : Countable (MvPolynomial (Fin n) A) :=
    (AddMonoidAlgebra.coeff_injective (R := A) (M := Fin n →₀ ℕ)).countable
  exact hf.countable

private theorem of_ideal_lem_112 {B R k : Type*} [CommRing B] [CommRing R]
    [Algebra B R] [CommRing k] [Algebra B k] (q : Ideal B) [Algebra (B ⧸ q) k]
    [IsScalarTower B (B ⧸ q) k] [IsDomain (k ⊗[B ⧸ q] ((B ⧸ q) ⊗[B] R))] :
    IsDomain (k ⊗[B] R) :=
  MulEquiv.isDomain _ (Algebra.TensorProduct.cancelBaseChange B (B ⧸ q) k k R).symm.toMulEquiv

private theorem of_ideal_lem_91 {B R k : Type*} [CommRing B] [CommRing R]
    [Algebra B R] [CommRing k] [Algebra B k] (q : Ideal B) [Algebra (B ⧸ q) k]
    [IsScalarTower B (B ⧸ q) k] [IsDomain (k ⊗[B] R)] :
    IsDomain (k ⊗[B ⧸ q] ((B ⧸ q) ⊗[B] R)) :=
  MulEquiv.isDomain _ (Algebra.TensorProduct.cancelBaseChange B (B ⧸ q) k k R).toMulEquiv

theorem alg_hom_ne_zero_lem_46 (A B R Ω : Type*) [CommRing A] [CharZero A] [Countable A]
    [IsNoetherianRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B] [CommRing R]
    [Algebra B R] [Algebra.FiniteType B R] [Field Ω] [IsAlgClosed Ω] [Uncountable Ω] [Algebra A Ω]
    [FaithfulSMul A Ω]
    (h : ∀ [Algebra B Ω] [IsScalarTower A B Ω], IsDomain (Ω ⊗[B] R)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra B k],
      algebraMap B k (algebraMap A B a) ≠ 0 → IsDomain (k ⊗[B] R) := by
  have : IsDomain A :=
    (FaithfulSMul.algebraMap_injective A Ω).isDomain (algebraMap A Ω)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : Countable B := aux_lem_5931 A B
  obtain ⟨a, ha0, ha⟩ := ideal_alg_hom_ne_zero_of_comap_lem_2 (A := A) (B := B)
    (fun q ↦ ∀ (k : Type w) [Field k] [Algebra B k], RingHom.ker (algebraMap B k) = q →
      IsDomain (k ⊗[B] R)) (by
    intro q hq aux_sym_2439
    have := hq
    obtain ⟨φ, hφ⟩ := ring_hom_alg_hom_eq_of_ideal_lem_5 Ω q aux_sym_2439
    have h_step_7002 : ∀ x ∈ q, φ.toRingHom x = 0 := fun x hx ↦ by
      rw [← RingHom.mem_ker]
      exact hφ.ge hx
    let : Algebra B Ω := φ.toRingHom.toAlgebra
    have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
    have : IsDomain (Ω ⊗[B] R) := h
    let : Algebra (B ⧸ q) Ω := (Ideal.Quotient.lift q φ.toRingHom h_step_7002).toAlgebra
    have : IsScalarTower B (B ⧸ q) Ω :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (Ideal.Quotient.lift_mk q φ.toRingHom h_step_7002).symm
    have : FaithfulSMul (B ⧸ q) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2
      (RingHom.lift_injective_of_ker_le_ideal q h_step_7002 hφ.le)
    have : CharZero (B ⧸ q) := charZero_of_injective_algebraMap (R := A) (by
      refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
      rw [IsScalarTower.algebraMap_apply A B (B ⧸ q), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, aux_sym_2439] at hx
      exact hx)
    have := of_ideal_lem_91 (R := R) (k := Ω) q
    have key : ∃ c : B ⧸ q, c ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra (B ⧸ q) k],
        algebraMap (B ⧸ q) k c ≠ 0 → IsDomain (k ⊗[B ⧸ q] ((B ⧸ q) ⊗[B] R)) :=
      alg_hom_ne_zero_lem_26 (B ⧸ q) ((B ⧸ q) ⊗[B] R) Ω
    obtain ⟨c, hc0, hc⟩ := key
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨b, fun hb ↦ hc0 (Ideal.Quotient.eq_zero_iff_mem.2 hb),
      fun q' _ h_step_40849 h_step_199 k _ _ hk ↦ ?_⟩
    have h_step_36560 : ∀ x ∈ q, algebraMap B k x = 0 := fun x hx ↦ by
      rw [← RingHom.mem_ker, hk]
      exact h_step_40849 hx
    let : Algebra (B ⧸ q) k := (Ideal.Quotient.lift q (algebraMap B k) h_step_36560).toAlgebra
    have : IsScalarTower B (B ⧸ q) k :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (Ideal.Quotient.lift_mk q _ h_step_36560).symm
    have := hc k (by
      rw [RingHom.algebraMap_toAlgebra, Ideal.Quotient.lift_mk, Ne, ← RingHom.mem_ker, hk]
      exact h_step_199)
    exact of_ideal_lem_112 q)
  refine ⟨a, ha0, fun k _ _ hk ↦ ?_⟩
  exact ha (RingHom.ker (algebraMap B k)) (RingHom.ker_isPrime _)
    (fun hmem ↦ hk (RingHom.mem_ker.1 hmem)) k rfl

end AuxNs5190
