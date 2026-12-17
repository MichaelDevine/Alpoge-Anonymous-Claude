import Proofs.General.AuxLemmas303

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459

namespace MvpolyAlgHomNs

theorem of_mvpoly_aeval_lem_2 {F : Type} [Field F] (V : ProjVarietyInternal F)
    {x : Fin (V.M + 1) → F} (hx : x ≠ 0)
    (h : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e → g ∈ V.ideal →
      aeval x g = 0) : V.aux_decl_954 x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem eq_of_mvpoly_lem_112 {F : Type} [Field F] {m : ℕ} (h : m = m) (g : MvPolynomial (Fin m) F) :
    rename (Fin.cast h) g = g := by
  have hc : (Fin.cast h : Fin m → Fin m) = id := funext fun i => Fin.ext rfl
  rw [hc, rename_id]
  rfl

end MvpolyAlgHomNs

open MvpolyAlgHomNs in
theorem aux_lem_14240 : auxDef_2124 := by
  intro h_step_27164 hC hHG k _ _ _ N G h_step_52989 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  obtain ⟨V, hM, n, Q, hn, aux_sym_6778, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [eq_of_mvpoly_lem_112] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h_step_8321 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := h_step_52989 g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have h_step_55487 : NoEntireCurve2 {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} := by
    intro f hf h_step_6581
    refine hG f hf fun z => ⟨(h_step_6581 z).1, fun g hg => ?_⟩
    have h := (h_step_6581 z).2 _ (h_step_8321 g hg)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨h_step_2570, m, ω, hω, hreg⟩ := hHG F V n hn aux_sym_6778 h_step_55487
  have h_step_13020 : IsGeneralTypeInternal F V.auxDef_212 n := ⟨h_step_2570, m, ω, hω, fun i O hO => hreg i O hO.1⟩
  obtain ⟨G', e, h_step_8612, h_step_24982, h_step_47640⟩ := h_step_27164 F V n hn h_step_13020 F
  refine h_step_24982 ((key G' e h_step_8612).1 fun x hx => h_step_47640 x.rep ?_)
  exact of_mvpoly_aeval_lem_2 V x.rep_nonzero fun g e' hg hgV => (key g e' hg).2 hgV x hx

end aux_sym_5167.AuxNs5459
