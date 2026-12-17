module
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5
public import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEqZero3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}

namespace AuxNs6160

theorem aeval_eq_of_mvpoly_lem_114 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aeval_eq_of_mvpoly_alg_hom_lem_5 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

end AuxNs6160

namespace AuxNs3590
variable {E K L L' R : Type} [Field E] [Field K] [Field L] [Field L'] [Algebra k E] [Algebra k K] [Algebra k L] [Algebra k L']
  [Algebra E K] [Algebra E L] [Algebra E L']

theorem AuxStruct13.AuxNs3351.trans {P : ω.AuxStruct13 K} {p : ω.AuxStruct13 L} {p' : ω.AuxStruct13 L'} (h : P.AuxNs3351 E p)
    (h' : p.AuxNs3351 E p') : P.AuxNs3351 E p' :=
  fun q e hq h0 => h' q e hq (h q e hq h0)

theorem AuxStruct13.aux_sym_1130 [CommRing R] [Algebra E R] (i : R →ₐ[E] K) (hi : Function.Injective i)
    (φ : R →ₐ[E] L) {P : ω.AuxStruct13 K} {p : ω.AuxStruct13 L} (z : Fin (r + 1) → R) (hP : P.AuxNs346 fun l => i (z l))
    (hp : p.AuxNs346 fun l => φ (z l)) : P.AuxNs3351 E p := by
  intro q e hq h0
  obtain ⟨u, hu, hrep⟩ := hP.aux_lem_11091 (AuxStruct13.aux_lem_21389 P)
  rw [hrep, AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq, AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5] at h0
  have h1 : aeval z q = 0 := hi (by rw [map_zero]; exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hu))
  obtain ⟨v, -, h_step_30158⟩ := hp.aux_lem_11091 (AuxStruct13.aux_lem_21389 p)
  rw [h_step_30158, AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq, AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5, h1, map_zero,
    mul_zero]

theorem AuxStruct13.AuxNs3351.aux_lem_7012 (hρ : AuxNs70 ρ) {P : ω.AuxStruct13 K} {p : ω.AuxStruct13 L}
    (h : P.AuxNs3351 E p) : ∃ (b : Fin (r + 1)) (ξ : Fin (r + 1) → K) (x : Fin (r + 1) → L), P.AuxNs346 ξ ∧ p.AuxNs346 x ∧
      ω.auxDef_5983 b ξ ∧ ω.auxDef_5983 b x ∧ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  obtain ⟨b, x, hx, hpx⟩ := AuxStruct13.aux_exists_lem_557 hρ p
  have h_step_12211 : P.1.rep b ≠ 0 := h.aux_sym_356 (AuxStruct13.aux_lem_21389 P) hpx (by rw [hx.2.1]; exact one_ne_zero)
  have h_step_39708 : P.AuxNs346 ((P.1.rep b)⁻¹ • P.1.rep) := (AuxStruct13.aux_lem_21389 P).smul (inv_ne_zero h_step_12211)
  have h_step_29888 : ((P.1.rep b)⁻¹ • P.1.rep) b = 1 := by simp [h_step_12211]
  refine ⟨b, _, x, h_step_39708, hpx, ⟨hx.1, h_step_29888, h_step_39708.aeval_lem_2 hρ⟩, hx, ?_⟩
  exact (AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_39708 hpx h_step_29888 hx.2.1).1 h

theorem AuxStruct13.AuxNs3351.of_intermediate_field_lem_3 {P : ω.AuxStruct13 K} {p : ω.AuxStruct13 L} {ξ : Fin (r + 1) → K}
    {x : Fin (r + 1) → L} {b : Fin (r + 1)} (h : P.AuxNs3351 E p) (hP : P.AuxNs346 ξ) (hp : p.AuxNs346 x) (hξ : ξ b = 1)
    (hx : x b = 1) (ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x))) : p.AuxNs3351 E P := by
  rw [AuxStruct13.mvpoly_aeval_iff_lem_9 hp hP hx hξ]
  exact fun q hq => AuxNs6160.aeval_eq_zero_of_intermediate_field_mvpoly_lem ξ x ((AuxStruct13.mvpoly_aeval_iff_lem_9 hP hp hξ hx).1 h) ht q hq

end AuxNs3590
end AuxNs3019.AuxNs3294
