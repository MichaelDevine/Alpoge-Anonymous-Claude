import Proofs.Integration.IntegralNumberFieldPlace

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

namespace AuxNs4984

theorem finset_prod_eq_lem_3 {s : ℕ} (e : Fin s ≃ Fin s) (h : Fin s → aux_sym_7787) (i : Fin s) :
    ∏ j ∈ Finset.univ.erase i, h (e j) = ∏ j ∈ Finset.univ.erase (e i), h j := by
  have hm : (Finset.univ.erase i).map e.toEmbedding = Finset.univ.erase (e i) := by
    rw [Finset.map_erase, Finset.map_univ_equiv]; rfl
  rw [← hm, Finset.prod_map]; rfl

end AuxNs4984

theorem aux_lem_25734 : AuxNs4984 := by
  intro hp V hRT F K _ _ _ _ _ _ n C X s N b u hP hu η hη h_step_37616
  have h_step_7378 := hRT F K n C X s N b hP
  have h_step_50180 : C.AuxNs243 F (η * aux_sym_310 X b) := fun γ h => by rw [map_mul, h_step_37616 γ h, h_step_7378.1 γ h]
  have hIs : traceAevalDef X (η * aux_sym_310 X b) := (V.traceForm aux_sym_7787 K X s b hP.branch η hη).1
  apply (hp.plain F).2.2.1
  intro γ
  choose τ hτ using hP.points.aux_sym_940 γ
  have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
  let e : Fin s ≃ Fin s := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have aux_sym_5060 := h_step_7378.2 _ h_step_50180 hIs γ
  have aux_sym_398 : ∀ c, γ ((aux_sym_79 X (η * aux_sym_310 X b)).eval c) = (aux_sym_79 X (η * aux_sym_310 X b)).eval (γ c) := fun c => by
    conv_rhs => rw [← aux_sym_5060]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (γ : aux_sym_7787 →+* aux_sym_7787) c).symm
  have hu' : ∀ i, γ (u i) = u (τ i) := fun i => hu γ i (τ i) (hτ i)
  unfold aux_sym_352
  rw [map_sum]
  simp only [map_div₀, map_mul, map_prod, map_sub, aux_sym_398, hτ, hu']
  refine Fintype.sum_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => ?_)
  congr 1
  exact AuxNs4984.finset_prod_eq_lem_3 e (fun j => b (τ i) - b j) i

end aux_sym_5167.AuxNs6225.AuxNs9
