import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48.ArtinGaloisNs2248

open CoreArithmeticNs3662 IntermediateField Filter
open scoped Classical

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k}
  {Φ : ∀ i, F₀ → F i}

theorem artin_galois_eventually_lem_56 (hL : MatrixLinearNs2860 U φ Φ) (x : F₀) {a : F₀} (ha : a ∈ k₀⟮x⟯) :
    ∀ᶠ i in U, Φ i a ∈ k⟮Φ i x⟯ := by
  let T : IntermediateField k₀ F₀ :=
    (hL.hom.tensorLiouvilleDef_18 fun i => (k⟮Φ i x⟯).toSubfield).toIntermediateField fun c => by
      show ∀ᶠ i in (U : Filter I), Φ i (algebraMap k₀ F₀ c) ∈ (k⟮Φ i x⟯).toSubfield
      filter_upwards [hL.comm c] with i hi
      rw [hi]
      exact IntermediateField.algebraMap_mem _ _
  have hx : x ∈ T := Eventually.of_forall fun i => IntermediateField.mem_adjoin_simple_self k (Φ i x)
  exact adjoin_simple_le_iff.mpr hx ha

end Arithmetic2.Parshin.CoreArithmeticNs48.ArtinGaloisNs2248

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open CoreArithmeticNs3662 IntermediateField Filter ArtinGaloisNs2248
open scoped Classical

theorem artin_galois_eventually_lem_140 : IsMatrixLinearEqPred98 := by
  intro hC hD hS hU I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL X₀ X sp hX mvpoly_poly_submodule_exists_lem_6
  have hK : ∀ P, ∀ᶠ i in U, (X i).K (sp i P) = X₀.K P := by
    intro P
    obtain ⟨z, hz⟩ := hC.val_fld_3306 k₀ F₀ P
    filter_upwards [mvpoly_poly_submodule_exists_lem_6.ord P z, mvpoly_poly_submodule_exists_lem_6.ord P (X₀.D z),
      hD I U k₀ F₀ k F φ Φ hL X₀ (fun i => (X i).D) z, hX] with i h1 h2 h3 h4
    rw [hz] at h1
    rw [hC.val_fld_2682 k (F i) (X i) (sp i P) (Φ i z) h1, hC.val_fld_2682 k₀ F₀ X₀ P z hz, h3, ← h4, (X i).hD,
      mul_one, h2]
  have h_supp_mem_hyp_54 : ∀ Q : ∀ i, Place k (F i), WittSubspaceNs64 U Φ Q → ∀ᶠ i in U, (X i).K (Q i) = 0 := by
    intro Q hQ
    have hx₀ : ∀ c, X₀.x ≠ algebraMap k₀ F₀ c := fun c h => by
      have h1 := X₀.hD
      rw [h, Derivation.map_algebraMap] at h1
      exact zero_ne_one h1
    have := (hC.artinGaloisDef_748 k₀ F₀ X₀.x hx₀).1
    let e := Module.finBasis k₀⟮X₀.x⟯ F₀
    have h_mem_hyp_2074 : Submodule.span k₀⟮X₀.x⟯ (Set.range e) = ⊤ := e.span_eq
    choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun k₀⟮X₀.x⟯).mp
      (h_mem_hyp_2074 ▸ Submodule.mem_top : X₀.D (e j) ∈ Submodule.span k₀⟮X₀.x⟯ (Set.range e))
    filter_upwards [hS I U k₀ F₀ k F φ Φ hL X₀.x _ e h_mem_hyp_2074, hX, hQ X₀.x,
      eventually_all.2 fun j => eventually_all.2 fun l => artin_galois_eventually_lem_56 hL X₀.x (a j l).2,
      eventually_all.2 fun j => hQ (e j),
      eventually_all.2 fun j => eventually_all.2 fun l => hQ (a j l),
      eventually_all.2 fun j => hD I U k₀ F₀ k F φ Φ hL X₀ (fun i => (X i).D) (e j),
      eventually_all.2 fun j => hL.hom.card_sum_eq_lem_2 Finset.univ (fun l => (a j l : F₀)) e]
      with i hsi hxi h_ideal_hyp_46 hm he hqa hde hsum
    have hm' : ∀ j l, Φ i (a j l) ∈ k⟮(X i).x⟯ := fun j l => hxi ▸ hm j l
    refine hU k (F i) (X i) (Q i) _ (fun j => Φ i (e j)) (fun j l => ⟨Φ i (a j l), hm' j l⟩)
      ((hC.val_fld_892 k (F i) (Q i) _).mp (hxi ▸ h_ideal_hyp_46)) (hxi ▸ hsi) fun j => ⟨(hC.val_fld_892 _ _ _ _).mp (he j),
        ?_, fun l => (hC.val_fld_892 _ _ _ _).mp (hqa j l)⟩
    rw [hde j, ← hxi, (X i).hD, mul_one, ← ha j]
    simp only [IntermediateField.smul_def, smul_eq_mul] at hsum ⊢
    exact hsum j
  have hb : ∀ᶠ i in U, ∀ Q, (X i).K Q ≠ 0 → ∃ P, X₀.K P ≠ 0 ∧ Q = sp i P := by
    have : ∀ i, Nonempty (Place k (F i)) := fun i =>
      haveI := hC.val_fld_5518 k (F i)
      inferInstance
    refine tensor_liouville_eventually_lem_4 U (fun i Q => (X i).K Q ≠ 0 → ∃ P, X₀.K P ≠ 0 ∧ Q = sp i P) fun Q => ?_
    rcases mvpoly_poly_submodule_exists_lem_6.all Q with hQ | ⟨P, hP⟩
    · filter_upwards [h_supp_mem_hyp_54 Q hQ] with i hi h
      exact absurd hi h
    · by_cases h0 : X₀.K P = 0
      · filter_upwards [hP, hK P] with i h1 h2 h
        rw [h1, h2] at h
        exact absurd h0 h
      · filter_upwards [hP] with i h1 _
        exact ⟨P, h0, h1⟩
  refine ⟨hK, hb, ?_⟩
  have hinj : ∀ᶠ i in U, ∀ P ∈ X₀.K.support, ∀ P' ∈ X₀.K.support, P ≠ P' → sp i P ≠ sp i P' := by
    refine eventually_all_finset _ |>.2 fun P _ => eventually_all_finset _ |>.2 fun P' _ => ?_
    by_cases h : P = P'
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · filter_upwards [mvpoly_poly_submodule_exists_lem_6.inj P P' h] with i hi _
      exact hi
  filter_upwards [hb, hinj, eventually_all_finset _ |>.2 fun P _ => hK P] with i matrix_linear_eq_lem_7622 hi hk
  have hsub : (X i).K.support ⊆ X₀.K.support.image (sp i) := fun Q hQ => by
    obtain ⟨P, hP, rfl⟩ := matrix_linear_eq_lem_7622 Q (Finsupp.mem_support_iff.mp hQ)
    exact Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hP)
  have IsPolyCoeffNatDegLePred6 : (X i).K.deg_ne_lem = X₀.K.deg_ne_lem := by
    unfold SchemesCurvesNs8.deg_ne_lem
    rw [Finsupp.sum_of_support_subset _ hsub _ fun _ _ => rfl, Finset.sum_image, Finsupp.sum]
    · exact Finset.sum_congr rfl fun P hP => hk P hP
    · intro P hP P' hP' h
      by_contra coeff_ne_zero_of_val_lem
      exact hi P hP P' hP' coeff_ne_zero_of_val_lem h
  have h1 := hC.val_fld_2456 k (F i) (X i)
  have h2 := hC.val_fld_2456 k₀ F₀ X₀
  omega

end Arithmetic2.Parshin.CoreArithmeticNs48
