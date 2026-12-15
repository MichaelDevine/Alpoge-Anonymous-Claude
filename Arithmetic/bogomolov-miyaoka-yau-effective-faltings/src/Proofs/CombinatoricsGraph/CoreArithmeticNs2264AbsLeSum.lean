import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

namespace CombinatoricsGraphNs698

def abs_le_of_sum_lem {L : Type} [Field L] {S : MatrixLinearNs2202 L} (I : S.MatrixLinearNs62 S) : (∀ i, S.K i) →ₐ[L] (∀ i, S.K i) :=
  Pi.algHom L S.K fun i => (I.φ i).symm.toAlgHom.comp (Pi.evalAlgHom L S.K (I.π i))

theorem bij_eq_lem_38 {L : Type} [Field L] {S : MatrixLinearNs2202 L} (I : S.MatrixLinearNs62 S) : Function.Bijective (abs_le_of_sum_lem I) := by
  refine ⟨fun f g h => funext fun j => ?_, fun g => ⟨I.π.piCongrLeft S.K fun i => I.φ i (g i), funext fun i => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := I.π.surjective j
    exact (I.φ i).symm.injective (congrFun h i)
  · exact (I.φ i).symm_apply_eq.2 (Equiv.piCongrLeft_apply_apply S.K I.π (fun i => I.φ i (g i)) i)

end CombinatoricsGraphNs698

theorem inj_eq_lem_260 : IsMatrixLinearEqPred446 := by
  intro _ hM L Ω F _ _ _ _ _ _ t hb hg C b S M hm _ hk γ hγ
  choose σ hσ using hk γ hγ
  have hinj : Function.Injective σ := fun i i' h =>
    hm.inj (Valuation.ext fun f => by rw [← hσ i, h, hσ i'])
  obtain ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312, core_arithmetic_le_lem_5848, -⟩ := hM.action L Ω F t hb C.X b S M hm.pre S M hm.pre (prime_spectrum_ideal_norm_ideal_le_lem_2 C γ)
    (fun x => γ.commutes ⟨_, C.N.1.algebraMap_mem (algebraMap L _ x)⟩) (fun c => (hγ c).symm)
    (.ofBijective σ hinj.bijective_of_finite) hσ
  have core_arithmetic_eq_lem_15176 : ∀ i f, M.v (I.π i) (C.ρ γ f) = M.v i f := core_arithmetic_le_lem_4728 ▸ hσ
  let G : MatrixLinearNs34 S := ⟨I, (AlgEquiv.ofBijective _ (CombinatoricsGraphNs698.bij_eq_lem_38 I)).symm, .ofBijective _ core_arithmetic_le_lem_5848, fun f i => by
    have := congrFun ((AlgEquiv.ofBijective _ (CombinatoricsGraphNs698.bij_eq_lem_38 I)).apply_symm_apply f) i
    exact (I.φ i).symm_apply_eq.1 this, fun _ => rfl, core_arithmetic_le_lem_3670⟩
  refine ⟨G, fun k => ?_, core_arithmetic_le_lem_5312⟩
  have hρ : ∀ (k : ℕ) f, (prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ (k + 1))).σ f = C.ρ γ ((prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ k)).σ f) := fun k f => by
    change C.ρ _ f = (C.ρ γ * C.ρ (γ ^ k)) f
    rw [← map_mul, pow_succ']
  have h0 : (prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ 0)).σ = 1 := by
    change C.ρ _ = 1
    rw [pow_zero, map_one]
  induction k with
  | zero =>
    refine ⟨fun i f => by rw [h0]; rfl, fun i i' f y hi _ hy => ?_, fun β x => ?_⟩
    · obtain rfl : i = i' := hi
      rw [h0]
      exact hy
    · have : x.convex_measure_le_lem_14 (prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ 0)) = x := Place.core_arithmetic_eq_lem_22752 (by
        ext a
        change (prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ 0)).σ.symm a ∈ x.R ↔ _
        rw [h0]
        rfl)
      rw [this]
      rfl
  | succ k ih =>
    refine ⟨fun i f => ?_, fun i i' f y hi hf hy => ?_, fun β x => ?_⟩
    · rw [hρ, pow_succ', Equiv.Perm.mul_apply, ← ih.v i f]
      exact core_arithmetic_eq_lem_15176 _ _
    · rw [pow_succ', Equiv.Perm.mul_apply] at hi
      subst hi
      rw [hρ, pow_succ', AlgEquiv.mul_apply]
      refine (G.map _ _).trans ?_
      rw [ih.red i _ f y rfl hf hy]
      exact (core_arithmetic_le_lem_2850 _ _ ((ih.v i f).trans_le hf)).symm
    · have : x.convex_measure_le_lem_14 (prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ (k + 1))) = (x.convex_measure_le_lem_14 (prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ k))).convex_measure_le_lem_14 (prime_spectrum_ideal_norm_ideal_le_lem_2 C γ) :=
        Place.core_arithmetic_eq_lem_22752 (by
          ext a
          obtain ⟨a, rfl⟩ := (prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ (k + 1))).σ.surjective a
          change (prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ (k + 1))).σ.symm _ ∈ x.R ↔ (prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ k)).σ.symm ((C.ρ γ).symm _) ∈ x.R
          rw [RingEquiv.symm_apply_apply, hρ, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply])
      rw [this, pow_succ', Equiv.Perm.mul_apply, ← ih.cls β x]
      exact core_arithmetic_le_lem_3792 _ _

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
