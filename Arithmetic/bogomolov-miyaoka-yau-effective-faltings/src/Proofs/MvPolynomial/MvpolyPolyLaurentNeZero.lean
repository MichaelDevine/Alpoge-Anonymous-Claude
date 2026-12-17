import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq20

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22)

theorem mvpoly_alg_hom_ne_zero_of_laurent_lem (fl : polyLaurentSubalgebraDef_2) (fn : auxDef_42) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A}
    (hA : AuxNs923 A γ) (hk : 0 < k) (hφ : AuxNs2916 k φ.1) (hf : AuxNs2916 (k + 1) f.1) (hn : IsIntegrallyClosed A)
    {B : Type} {U : aux_sym_2191 B 1} {u : B → AuxNs1909 k d} {T : aux_sym_2191 (B × ℂ × ℂ) 2} {x : B} (hx : x ∈ U.Ω)
    (hu : aux_decl_124 (u x).1 φ f = 0) (hp : ∀ z, T.p z = ![U.p z.1 0, z.2.1])
    (h_step_54887 : T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2})
    (hs : ∀ z ∈ T.Ω, ((u z.1).F z.2.1).Separable) : ∃ w : B × ℂ × ℂ → A →ₐ[ℂ] ℂ,
      (∀ z ∈ (mvpolyAevalDef_37 U T Prod.fst x).Ω, w z φ = z.2.1 ∧ w z f = z.2.2) ∧
      ∀ t, MvPolynomial.eval t (mvpolyAevalDef_37 U T Prod.fst x).Δ ≠ 0 →
        BijOn w ((mvpolyAevalDef_37 U T Prod.fst x).aux_sym_124 t) (aux_sym_8060 φ (t 0)) := by
  obtain ⟨-, v, -, -, aux_sym_6589, -⟩ := fn A γ k d φ f (u x) hA hk hφ hf hu hn
  have hF := ((fl A γ k φ f hA hk hφ hf).2.2.2 d (u x) hu).2
  have hw : ∀ z ∈ (mvpolyAevalDef_37 U T Prod.fst x).Ω, v z.2 φ = z.2.1 ∧ v z.2 f = z.2.2 := by
    rintro z ⟨hz, rfl⟩
    exact aux_sym_6589 z.2 ⟨mem_univ _, hs z hz, (h_step_54887.subset hz).2.2⟩
  have h_step_23817 : ∀ t z, z ∈ (mvpolyAevalDef_37 U T Prod.fst x).aux_sym_124 t ↔ z ∈ (mvpolyAevalDef_37 U T Prod.fst x).Ω ∧ z.2.1 = t 0 := fun t z => by
    simp [aux_sym_2191.aux_sym_124, mvpolyAevalDef_37, hp, funext_iff, Fin.forall_fin_one]
  refine ⟨fun z => v z.2, hw, fun t ht => ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun w hw' => ?_⟩⟩
  · exact (hw z hz.1).1.trans ((h_step_23817 t z).1 hz).2
  · refine Prod.ext (hz.1.2.trans hz'.1.2.symm) (Prod.ext ?_ ?_)
    · rw [((h_step_23817 t z).1 hz).2, ((h_step_23817 t z').1 hz').2]
    · rw [← (hw z hz.1).2, ← (hw z' hz'.1).2]
      exact congrArg (· f) h
  · have hmem : ∀ y, ((u x).F (t 0)).IsRoot y → (x, t 0, y) ∈ T.Ω := fun y hy =>
      h_step_54887.superset ⟨hx, by rwa [hp, ← mvpoly_eval_eq_lem_48 U T Prod.fst], hy⟩
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root ((u x).F (t 0))
      (natDegree_pos_iff_degree_pos.1 (hk.trans_eq (hF (t 0)).2.1.symm)).ne'
    have hb := (hF (t 0)).2.2 (hs (x, t 0, y) (hmem y hy))
    have hz : (x, t 0, w f) ∈ (mvpolyAevalDef_37 U T Prod.fst x).Ω :=
      ⟨hmem _ (by simpa using (mem_rootSet.1 (hb.mapsTo hw')).2), rfl⟩
    exact ⟨_, (h_step_23817 t _).2 ⟨hz, rfl⟩, hb.injOn (hw _ hz).1 hw' (hw _ hz).2⟩

end aux_sym_5167.aux_sym_7962.aux_sym_3661
