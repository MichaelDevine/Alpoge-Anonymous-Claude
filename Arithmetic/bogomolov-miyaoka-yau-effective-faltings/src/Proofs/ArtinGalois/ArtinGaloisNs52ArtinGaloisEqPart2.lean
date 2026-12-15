import Proofs.ArtinGalois.ArtinGaloisNs52ArtinGaloisInj

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal

theorem artin_galois_eq_lem_5416 : IsMatrixLinearEqPred40 := by
  intro hS m hU F M E _ _ _ _ _ _ _ ι a s₀ s W hW hF n φ d hφ hd
  set x := IsConvexMeasureExistsPred2 W a (Fin.cons s₀ fun _ => s) with hx
  let w : ι → E := fun i => W (0, i)
  let g : Option ι → Fin (m + 1) × ι ⊕ Fin (m + 1) := fun o => o.elim (.inr 0) fun i => .inl (0, i)
  let h : Fin m × ι ⊕ Fin m → Fin (m + 1) × ι ⊕ Fin (m + 1) := Sum.map (Prod.map Fin.succ id) Fin.succ
  have hg : Function.Injective g := by
    rintro (_ | i) (_ | j) e <;> simp_all [g]
  have hp : Function.Injective (Prod.map Fin.succ id : Fin m × ι → Fin (m + 1) × ι) :=
    (Fin.succ_injective m).prodMap Function.injective_id
  have hxg : x ∘ g = fun o : Option ι => o.elim (x (.inr 0)) w := by
    funext o
    cases o <;> rfl
  have core_arithmetic_eq_of_has_deriv_lem : x '' range g = insert (x (.inr 0)) (range w) := by
    rw [← range_comp, hxg]
    ext z
    simp [Option.exists, eq_comm]
  refine hS F M E ι a s₀ w (x (.inr 0)) rfl (hW.comp _ fun i j e => (Prod.mk.inj e).2) (hxg ▸ hF.free.comp g hg)
    φ d _ hd ?_
  rw [← core_arithmetic_eq_of_has_deriv_lem]
  let M' := adjoin M (W '' range fun i => (0, i))
  have hw : ∀ i, w i ∈ M' := fun i => subset_adjoin _ _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have hle : adjoin F (x '' range g) ≤ M'.restrictScalars F := by
    rw [adjoin_le_iff, core_arithmetic_eq_of_has_deriv_lem]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact sum_mem fun i _ => mul_mem (hw i) (M'.algebraMap_mem _)
    · exact hw i
  let _ : Algebra (adjoin F (x '' range g)) M' := ((algebraMap _ E).codRestrict M' fun z => hle z.2).toAlgebra
  have : IsScalarTower (adjoin F (x '' range g)) M' E := .of_algebraMap_eq fun _ => rfl
  have matrix_linear_exists_lem_288 : IsConvexMeasureExistsPred2 (W ∘ Prod.map Fin.succ id) (fun i => algebraMap M M' (a i)) (fun _ => s) = x ∘ h := by
    funext p
    cases p <;> rfl
  have h_nat_deg_hyp_74 : x '' range g ∪ range (x ∘ h) = range x := by
    rw [range_comp, ← image_union, ← image_univ (f := x)]
    congr 1
    refine eq_univ_of_forall ?_
    rintro (⟨j, i⟩ | j)
    · exact Fin.cases (.inl ⟨some i, rfl⟩) (fun j => .inr ⟨.inl (j, i), rfl⟩) j
    · exact Fin.cases (.inl ⟨none, rfl⟩) (fun j => .inr ⟨.inr j, rfl⟩) j
  have key := hU (adjoin F (x '' range g)) M' E ι (fun i => algebraMap M M' (a i)) s (W ∘ Prod.map Fin.succ id)
    (artin_galois_prop_of_inj_lem_54 hW _ _ hp (by
      rintro ⟨j, i⟩ ⟨i', e⟩
      exact Fin.succ_ne_zero j (Prod.mk.inj e).1.symm)) (by
      rw [matrix_linear_exists_lem_288]
      refine ⟨artin_galois_prop_of_inj_lem_54 hF.free _ h (hp.sumMap (Fin.succ_injective m)) ?_, ?_⟩
      · rintro (⟨j, i⟩ | j) ⟨_ | i', e⟩ <;> simp [g, h, (Fin.succ_ne_zero j).symm] at e
      · rw [artin_galois_iff_lem_598, h_nat_deg_hyp_74]
        exact hF.fin) n
  rw [matrix_linear_exists_lem_288, deg_ne_lem, finrank_iff_lem_16, h_nat_deg_hyp_74] at key
  rintro e ⟨f, hf, hl⟩
  choose f₀ hf₀ hff using hf
  refine key e ⟨fun i => algebraMap M M' (f₀ i), fun i v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  · refine PolynomialRingsNs2238.mono hφ (hf₀ i) (v.comap (algebraMap M M')) fun c hc => ?_
    rw [← core_arithmetic_eq_lem_15176 (algebraMap F _ c) ((map_ne_zero _).2 hc), Valuation.comap_apply]
    congr 1
    exact Subtype.ext (IsScalarTower.algebraMap_apply F M E c).symm
  · refine .of_comp (IsScalarTower.toAlgHom _ M' E).toLinearMap ?_
    convert hl using 1
    exact funext hff

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
