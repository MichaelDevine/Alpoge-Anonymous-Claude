import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.MvPolynomial.MvpolyRingHomAlgHom16

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs993.W
open MvPolynomial Set
open aux_sym_9017 (aux_sym_4644 aux_sym_6738 aux_iff_lem_279)
open AuxNs2186.AuxNs1685

theorem aux_sym_35 (aux_sym_1032 : AuxNs2186.W.auxDef_13518) (aux_sym_2234 : AuxNs2186.mvpolyAevalDef_88) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) : AuxNs2186.W.auxDef_10392 := by
  intro s k K _ _ _ _ fg σ _ _ z D aux_sym_4243 _ _ _ M _ x l u x1 top aux_sym_8626 rel aux_sym_2231 _ j f hf
  have lv := aux_sym_8551 k K fg σ z D aux_sym_4243
  choose p p0 hp using fun q : Fin M × (σ → Fin M) => aux_sym_34.den (k := k) (fun a => x (q.2 a) / x q.1) f
  obtain ⟨e, he⟩ : ∃ e, ∀ q, (s + 1) * (p q).totalDegree ≤ e :=
    ⟨Finset.univ.sup fun q => (s + 1) * (p q).totalDegree, fun q => Finset.le_sup (f := fun q => (s + 1) * (p q).totalDegree) (Finset.mem_univ q)⟩
  have aux_sym_10448 : ∀ O m t γ, aux_sym_6738 D O m t γ → O.valuation f * γ ≤ 1 → aux_sym_6738 D O m (f * t) 1 := by
    rintro O m t γ ⟨w, h1, h2⟩ h3
    refine ⟨w, h1, ?_⟩
    rw [map_mul]
    exact (mul_le_mul_right h2 _).trans (by rw [← mul_assoc]; exact mul_le_mul_left h3 _)
  have u1 : u ∈ aux_sym_4644 D l := aux_iff_lem_279.2 fun O o => by
    obtain ⟨w, h1, h2⟩ := aux_sym_2231.2.2.1 O o
    exact ⟨w, h1, h2.trans (mul_le_mul_left (inv_le_one_of_one_le₀ (le_max_left _ _)) _)⟩
  have un : ∀ n, u ^ n ∈ aux_sym_4644 D (l * n) := fun n => by
    induction n with
    | zero => exact aux_iff_lem_279.2 fun O _ => ⟨fun _ => 0, fun _ => O.zero_mem, by simp⟩
    | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (lv _).2.1 _ (Submodule.mul_mem_mul ih u1)
  refine (isIntegral_of_smul_mem_submodule (aux_sym_4644 D (l * j * e)) (fun h => ?_) (lv _).1 f fun t ht => ?_).isAlgebraic
  · have h1 := un (j * e)
    rw [← mul_assoc, h] at h1
    exact pow_ne_zero _ aux_sym_2231.2.1 h1
  refine aux_sym_8626 _ _ fun O b J go => ?_
  obtain ⟨w, i, aux_sym_3308, -⟩ := go.1.2.2
  obtain ⟨aux_sym_8177, -, ⟨π, hπ⟩, -⟩ := aux_sym_1466 k K fg σ O w i aux_sym_3308
  rcases hf O b J π go hπ with g | g
  · have l := he (b, J)
    rw [add_mul, one_mul] at l
    obtain ⟨tb, h1⟩ : IsTranscendenceBasis k (fun a => x (J a) / x b) ∧ O.valuation π ^ e ≤ O.valuation (aeval (fun a => x (J a) / x b) (p (b, J))) := by
      rcases go.2 with aux_sym_2110 | ⟨r, i', d⟩
      · exact ⟨aux_sym_2110.2.elim fun _ h => h.1.tb, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_right l)).trans ((aux_sym_2234 k K fg σ z D aux_sym_4243 O _ aux_sym_8177.2 aux_sym_2110).2.2 π hπ _ (p0 (b, J)))⟩
      · exact ⟨d.1, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_left l)).trans (((aux_sym_1032 k K fg σ z D aux_sym_4243 _ x top s _ i' x1 rel r).2 O π d hπ).1 _ (p0 (b, J)))⟩
    have h2 := (O.valuation_le_one_iff _).2 (hp (b, J) tb O aux_sym_8177.2 fun a => go.1.2.1 _)
    rw [map_mul, mul_comm] at h2
    exact aux_sym_10448 O _ t _ (g e t ht) ((mul_le_mul_right h1 _).trans h2)
  · exact aux_sym_10448 O _ t _ (aux_iff_lem_279.1 ht O aux_sym_8177) (by rw [mul_one]; exact (O.valuation_le_one_iff _).2 g)

end AuxNs2186.AuxNs993.W
