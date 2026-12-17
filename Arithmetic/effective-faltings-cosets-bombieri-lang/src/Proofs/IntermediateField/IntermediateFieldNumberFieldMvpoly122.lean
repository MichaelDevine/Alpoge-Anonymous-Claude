module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly123
public import Proofs.MvPolynomial.MvpolyAlgHomLogEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open MvPolynomial aux_sym_5167.V.aux_sym_956 aux_sym_5167.V.aux_sym_7037 NumberField Height Module Filter AuxNs6012

def mvpolyPolyAevalDef_24 (H : MvPolynomial (Fin 2) ℤ) : aux_sym_3199 := aeval ![(Polynomial.C Polynomial.X : aux_sym_3199), Polynomial.X] H

theorem poly_aeval_eq_of_mvpoly_lem_28 {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (H : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aevalAeval u v (mvpolyPolyAevalDef_24 H) = aeval ![u, v] H := by
  have := comp_aeval_apply (f := ![(Polynomial.C Polynomial.X : aux_sym_3199), Polynomial.X])
    ((Polynomial.aevalAeval u v : aux_sym_3199 →ₐ[ℚ] A).restrictScalars ℤ) H
  rw [AlgHom.restrictScalars_apply] at this
  rw [mvpolyPolyAevalDef_24, this]
  congr 2
  funext i
  fin_cases i <;> simp

theorem aux_lem_1862 : auxDef_6815 := by
  intro G h_step_27164 K _ _ P s m φ hK hind hreg
  classical
  set a : Fin 4 → K := ![1, P.x, P.y, s] with ha
  have h0 : a 0 = 1 := rfl
  have hb := mvpoly_lem_19 a h0
  let V := aux_decl_194 a h0
  let L := V.auxDef_212
  let w := aux_sym_2772 V (1 : ℚ) hb
  let T : Fin 2 → Fin (V.M + 1) := ![1, 2]
  let t : Fin 2 → L := fun l => w (some (T l))
  let e : L ≃+* K := RingEquiv.ofBijective (auxDef_567 a h0) (bijective_of_intermediate_field_lem a h0 hK)
  have he : ∀ o, e (w o) = o.elim 1 a := eq_of_mvpoly_option_lem_5 a h0 hb
  have het : ∀ l, e (t l) = ![P.x, P.y] l := fun l => by
    fin_cases l
    exacts [he (some 1), he (some 2)]
  have h_step_39657 := aux_lem_27005 P
  have htop : IntermediateField.adjoin ℚ (Set.range fun o => e (w o)) = ⊤ := by
    rw [eq_top_iff, ← hK, IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl) <;> apply IntermediateField.subset_adjoin
    exacts [⟨some 1, he _⟩, ⟨some 2, he _⟩, ⟨some 3, he _⟩]
  have h_step_55675 : (fun l => e (t l)) = ![P.x, P.y] := funext het
  have hq := fun i => eventually_filter_of_intermediate_field_lem e w htop (e.symm (φ i))
  have hr := fun o => eventually_filter_of_ring_hom_lem e t (w o) (by rw [h_step_55675]; exact h_step_39657.isAlgebraic.isAlgebraic _)
  obtain ⟨g, h_step_56129, hgr, hgq⟩ :=
    ((eventually_ge_atTop (V.M + m)).and ((eventually_all.2 hr).and (eventually_all.2 hq))).exists
  have hS := aux_lem_33502 (Fin 2) (G g)
  let aux_sym_4240 : Finset (MvPolynomial (Fin 2) ℤ) := hS.toFinset.filter (· ≠ 0)
  have aux_sym_5944 := P.independent.restrictScalars (algebraMap ℤ ℚ).injective_int
  refine ⟨∏ H ∈ aux_sym_4240, mvpolyPolyAevalDef_24 H, fun h => ?_, fun F _ _ => ?_⟩
  · have := congrArg (Polynomial.aevalAeval P.x P.y) h
    rw [map_zero, map_prod] at this
    obtain ⟨H, hH, hz⟩ := Finset.prod_eq_zero_iff.1 this
    rw [poly_aeval_eq_of_mvpoly_lem_28] at hz
    exact (Finset.mem_filter.1 hH).2 (aux_sym_5944.eq_zero_of_aeval_eq_zero H hz)
  have hθ : IntermediateField.adjoin ℚ {(1 : ℚ)} = ⊤ := eq_top_iff.2 fun q _ => by
    simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {(1 : ℚ)}) q
  set H₀ : ℝ := G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F
  have hfin := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  refine (Set.Finite.pi (t := fun _ : Fin 3 => {z : F | logHeight₁ z ≤ H₀}) fun _ => hfin).subset ?_
  rintro p ⟨h_step_40546, h_step_27425⟩
  rw [Set.mem_univ_pi]
  intro j
  let x : Fin (V.M + 1) → F := Fin.cons 1 p
  have aux_sym_2202 : V.aux_decl_954 x := by
    refine ⟨fun h => one_ne_zero (congrFun h 0), fun R hR => ?_⟩
    have hR' : aeval ![P.x, P.y, s] (aeval (Fin.cons 1 X : Fin 4 → MvPolynomial (Fin 3) ℚ) R) = 0 :=
      (mvpoly_aeval_eq_lem_105 ![P.x, P.y, s] R).trans (aeval_eq_zero_of_mvpoly_lem_26 a R hR)
    exact (mvpoly_aeval_eq_lem_105 p R).symm.trans (h_step_40546 _ hR')
  rcases h_step_27164 g ℚ 1 V 0 hb 2 m T (fun i => e.symm (φ i)) hθ h_step_56129
      (of_ring_hom_lem_34 e (by rw [← h_step_55675] at h_step_39657; exact h_step_39657.1)) hgr hgq
      (of_ring_hom_lem_205 P e t het m φ hind hreg) F x aux_sym_2202 one_ne_zero with ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ | hineq
  · exfalso
    have hxy : (fun l => x (T l) / x 0) = ![p 0, p 1] := funext fun l => by fin_cases l <;> exact div_one _
    rw [hxy] at h_step_21811
    rw [map_prod] at h_step_27425
    have hmem : H ∈ aux_sym_4240 := Finset.mem_filter.2 ⟨hS.mem_toFinset.2 h_step_53716, h_step_8519⟩
    exact Finset.prod_ne_zero_iff.1 h_step_27425 H hmem (by rw [poly_aeval_eq_of_mvpoly_lem_28]; exact h_step_21811)
  · have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rw [div_le_iff₀ hd] at hineq
    exact (aux_sym_5167.V.AuxNs1561.aux_le_lem_2708       p j).trans hineq

end aux_sym_5167.AuxNs288.AuxNs2543
