import Proofs.MvPolynomial.MvpolyMatrixIdealEq6
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.MvPolynomial.MvpolyPolyLaurent12
import Proofs.Matrix.MatrixIdealRingHom6
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A AuxStruct54
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct9)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {M L L' : ℕ} {α : aux_sym_5046 D.n ℚ} {κ : aux_sym_5046 D.n (aux_sym_1633 p)}
  {y : aux_sym_3583 D.n ℝ} {γ : aux_sym_5527 D.n}
theorem aux_lem_27423 (aux_sym_2 : ringHomSumDef) : ringHomSumDef_2 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( of_prime_lem_150 fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (aux_lem_465 pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ aux_sym_444 Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := aux_sym_9983 h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, aux_eq_lem_15897 g o o' u (aux_eq_lem_2869 γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := aux_lem_26149 aux_sym_2 h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, normDef_41 (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => aux_lem_465 pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ aux_sym_444 Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := aux_sym_9983 h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ aux_sym_444 y E E' o (aux_eq_lem_2869 γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (eq_of_complex_lem_511 o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (aux_lem_30736 (aux_lem_4726 t) (of_prime_lem_170 g' aux_decl_168)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim)
end aux_sym_6671.aux_sym_6390
