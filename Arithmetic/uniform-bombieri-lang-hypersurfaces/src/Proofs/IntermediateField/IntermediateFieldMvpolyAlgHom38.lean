import Proofs.IntermediateField.IntermediateFieldMvpolyPoly120
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe21
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs5082.S
open Set TensorProduct MvPolynomial IntermediateField AuxNs2186.S
theorem aux_sym_7711 (aux_sym_6146 : AuxNs2186.S.optionSumDef_3) (aux_sym_6944 : aux_sym_9017.auxDef_12274) (aux_sym_4751 : aux_sym_9017.auxDef_5391) : AuxNs2186.S.mvpolyOptionAevalDef_6 := by
  intro k _ ac _ L π ρ σ _ _ _ _ _ β i R Z w fg ir hR
  rintro _ ⟨p, ⟨mp, bp, aux_sym_5381, ap, dp, gp⟩, rfl⟩
  obtain ⟨F, _, _, η, aux_sym_10862, hη⟩ := gen Z ir.2.1 ir.2.2
  obtain ⟨L', _, _, _, _, j, fr⟩ := aux_sym_4751.2 k L fg F
  have ld := (aux_sym_4751.1 k F L' L j fg (fun a h => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) fr).2.1
  have aux_sym_5944 (r : MvPolynomial π k) : aeval η r = 0 ↔ ∀ s ∈ (fun x => (aeval x : MvPolynomial π k →ₐ[k] k)) '' Z, s r = 0 := (hη r).trans ⟨fun h _ ⟨x, m, q⟩ => q ▸ h x m, fun h x m => h _ ⟨x, m, rfl⟩⟩
  let a (o : Option (Option σ)) : MvPolynomial π k ⊗[k] L := ∑ l, X (i o l) ⊗ₜ β l
  have e1 (q : π → k) (o) : aux_sym_5344 (aeval q) (.id k L) (a o) = ∑ l, q (i o l) • β l := by simp [a, aux_eq_lem_4714]
  have e2 (o) : aux_sym_5344 (aeval η) j (a o) = ∑ l, η (i o l) • (j ∘ β) l := by simp [a, aux_eq_lem_4714]
  have aux_sym_8790 (q : π → k) : w q = fun o => aux_sym_5344 (aeval q) (.id k L) (a (some o)) / aux_sym_5344 (aeval q) (.id k L) (a none) := funext fun o => by rw [e1, e1]; rfl
  obtain ⟨w', hw, h_step_875⟩ : ∃ w' : Option σ → L', (w' = aux_sym_638 (j ∘ β) fun o l => η (i o l)) ∧ w' = fun o => aux_sym_5344 (aeval η) j (a (some o)) / aux_sym_5344 (aeval η) j (a none) :=
    ⟨_, rfl, funext fun o => by rw [e2, e2]; rfl⟩
  have r (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) {ν : Type} [Fintype ν] {c : ν → L} (h : aux_sym_3505 k (w q ∘ some) c) : aux_sym_3505 F (w' ∘ some) (j ∘ c) := by
    rw [aux_sym_8790] at h
    rw [h_step_875]
    exact aux_sym_1168 ld aux_sym_5944 ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) (a := fun s => a (some (some s))) h
  have a' : AlgebraicIndependent F (w' ∘ some) := aux_lem_19186.1 (by simpa [Function.comp_def] using r p mp bp (aux_lem_19186.2 ap))
  have aux_sym_7579 : map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R ≠ 0 := fun z => aux_sym_5381 (MvPolynomial.ext _ _ fun d => by
    rw [coeff_map]
    exact (hη _).1 ((coeff_map _ R d).symm.trans (congrArg (·.coeff d) z)) p mp)
  have z : aeval w' (map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R) = 0 := by
    rw [h_step_875]
    refine rel ld aux_sym_5944 ⟨p, mp, rfl⟩ ((e1 p none).symm ▸ bp) R (forall_mem_image.2 fun q m n => ?_)
    rw [← aux_sym_8790]
    exact hR q m (e1 q none ▸ n)
  obtain ⟨it, d⟩ := aux_sym_92 a' aux_sym_7579 z
  replace d : aux_decl_671 F w' ≤ R.degreeOf none := d.trans (degreeOf_le_iff.2 fun m h => monomial_le_degreeOf _ (support_map_subset _ _ h))
  obtain ⟨C, hC⟩ := aux_sym_6944 k F L' L j ac fg fr (adjoin F (range w')) (by
    subst hw
    exact aux_sym_6146 k F L' L j ac fg fr π ρ σ β i p η (eq_top_iff.2 fun c _ => (mem_adjoin_range_iff k η c).2 (aux_sym_10862 c)) (fun f h => (hη f).1 h p mp) bp ap
      (fun h => aux_sym_7579 (algebraicIndependent_iff.1 h _ z)) (d.trans dp) gp)
  have key (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) (aux_sym_816 : map (eval q) R ≠ 0) (aux_sym_6480 : AlgebraicIndependent k (w q ∘ some)) (dq : R.degreeOf none ≤ aux_decl_671 k (w q)) : adjoin k (range (w q)) = C :=
    eq (aux_sym_92 aux_sym_6480 aux_sym_816 (hR q m n)).1 (fun o => by
      have := hC.le (subset_adjoin F _ (mem_range_self o))
      rw [h_step_875] at this
      rw [aux_sym_8790]
      exact aux_sym_208 ld aux_sym_5944 ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) aux_sym_10862 this) fun ν _ c aux_sym_9701 h =>
        (up it (fun n => hC.ge (subset_adjoin F _ (mem_image_of_mem j (aux_sym_9701 n)))) (lin_indep_lem_20 (r q m n (aux_lem_18319 aux_sym_6480 h)))).trans (d.trans dq)
  rintro _ ⟨q, ⟨aux_sym_3042, aux_sym_9084, aux_sym_816, aux_sym_6480, dq, -⟩, rfl⟩
  exact (key p mp bp aux_sym_5381 ap dp).trans (key q aux_sym_3042 aux_sym_9084 aux_sym_816 aux_sym_6480 dq).symm
end AuxNs2186.AuxNs5082.S
