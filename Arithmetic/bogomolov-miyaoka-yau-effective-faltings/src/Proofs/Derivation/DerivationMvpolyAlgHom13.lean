module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq27
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq19
public import Proofs.IntermediateField.IntermediateFieldEq3
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule10
public import Proofs.IntermediateField.IntermediateFieldAlgHomFinset3
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open aux_sym_5167.V.aux_sym_7037 AuxNs2694

theorem aux_lem_21732 : AuxNs2694 := by
  intro _ G G' aux_sym_5952 hT h_step_21301 h_step_10666 aux_sym_8237 S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hbasis
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have h_step_51950 : Lift G G' := aux_sym_5952.lift
  obtain ⟨_, h_step_15124, -⟩ := id hS
  have hr : S.r + 1 ≤ g := h_step_15124.2.2.2.1
  have h_step_39204 : S.ω.g ≤ g := h_step_15124.2.2.2.2.2.1
  have aux_sym_10764 : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => h_step_51950.le hx hi
  obtain ⟨C, ⟨Γ⟩⟩ := h_step_21301 S g θ hS Ω P o ξ T hP hbasis
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨Q, η, H, δ, o', b, T', hη, hQ, h_step_50033, -, hδ, hH, h_step_8873, h_step_353⟩ :=
    h_step_10666 S (G g) θ (hS.mono (hG.aux_sym_117 g).le) Ω C P o ξ Γ
  subst hδ
  set f := IsScalarTower.toAlgHom S.k C Ω
  have hQf : (S.G.map S.homogeneous f Q).AuxNs346 fun l => f (η l) := S.G.aux_lem_17408 S.homogeneous f hQ
  have h_step_31929 : S.ω.auxDef_5983 o fun l => f (η l) :=
    ⟨hη.1, show f (η o) = 1 by rw [hη.2.1, map_one], fun i => by
      rw [← MvPolynomial.comp_aeval_apply, hη.2.2 i, map_zero]⟩
  have h_step_39700 : ∀ l, aux_sym_9536 (G^[3] g) (fun t : T => ξ t) (f (η l)) := fun l =>
    aux_lem_13589 hG hT hbasis Γ (h_step_50033 l)
  obtain ⟨a, w, hw, hfix, aux_sym_2965⟩ := alg_hom_le_of_intermediate_field_finset_lem hG hT hS hP hbasis Γ
  have h_step_465 : ∀ l, aux_sym_9536 (G^[40] (G^[3] g)) w (f (η l)) := fun l =>
    aux_sym_2965 _ (η l) (hG.aux_sym_582 3 g) (h_step_39700 l)
  obtain ⟨n, aux_sym_1930, hnle, h_step_15408⟩ := aux_lem_9988 P hw hfix hQf h_step_465 hH
  have hM : G^[40] (G^[3] g) ≤ G^[43] g := hG.aux_le_lem_9759 40 le_rfl
  have hn : n ≤ G' g := by
    refine aux_sym_10764 (i := 45) (hnle.trans (hG.aux_le_lem_55 (hG.aux_sym_32 hM ?_))) (by norm_num)
    exact hr.trans (hG.aux_sym_582 43 g)
  have h2g : 2 * g ≤ G^[1] g := by simpa [two_mul] using hG.aux_sym_266 (i := 0) le_rfl le_rfl
  have h_step_6614 : 2 * G (G g) ≤ G^[3] g := by
    simpa [two_mul] using hG.aux_sym_266 (i := 2) (x := G (G g)) (y := G (G g)) le_rfl le_rfl
  obtain ⟨V₁, hV₁, hτ₁⟩ := alg_hom_finset_iff_lem_2 aux_sym_8237 (hP.mono (by omega : g ≤ 2 * g)) (by omega : 2 * (S.r + 1) ≤ 2 * g)
  have h_step_35702 : g ≤ G (G g) := (hG.aux_sym_117 g).le.trans (hG.aux_sym_117 (G g)).le
  obtain ⟨V₂, hV₂, hτ₂⟩ := alg_hom_finset_iff_lem_2 aux_sym_8237 (h_step_353.mono (by omega : G (G g) ≤ 2 * G (G g)))
    (by omega : 2 * (S.r + 1) ≤ 2 * G (G g))
  set V₃ : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  have hp : Γ.p ≤ G g := by have := Γ.card; omega
  have hV₃ : AuxNs6548 (G^[2] g) V₃ := by
    refine ⟨Finset.card_image_le.trans ?_, fun t ht => ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.aux_sym_351 (i := 1) hp (h_step_39204.trans (hG.aux_sym_582 1 g))
    · obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.1 ht
      exact (Γ.fld_125 i c).1.mono (hG.aux_sym_582 1 (G g))
  have hV : AuxNs6548 (G' g) (V₁ ∪ V₂ ∪ V₃) := by
    refine ((hV₁.aux_lem_9 hV₂).aux_lem_9 hV₃).mono (aux_sym_10764 (i := 7) ?_ (by norm_num))
    have e1 : G (2 * g) ≤ G^[5] g := hG.up (hG.aux_le_lem_6 h2g) (by norm_num)
    have e2 : G (2 * G (G g)) ≤ G^[5] g := hG.up (hG.aux_le_lem_6 h_step_6614) (by norm_num)
    have aux_sym_7858 : G^[2] g ≤ G^[5] g := hG.aux_sym_3857 (by norm_num) le_rfl
    have h_step_46467 := hG.aux_sym_266 e1 e2
    have h_step_20994 := hG.aux_sym_266 (hG.up h_step_46467 (le_refl 6)) (hG.up aux_sym_7858 (by norm_num : 5 ≤ 6))
    exact h_step_20994
  have h_step_40646 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ c, Γ.lam i c • S.derivationDef_128 D P c = 0) → ∀ l, D (f (η l)) = 0 := by
    intro D hD l
    have hu := (Γ.kernel D).2 hD
    have halg := (Γ.closure (f (η l))).1 ⟨η l, rfl⟩
    exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (D.restrictScalars ℚ)
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) halg
  have h_step_52366 : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V₁ ∪ V₂ ∪ V₃, τ t = t) → ∀ x,
      (x ∈ S.aux_sym_2671 P ↔ S.aux_sym_47 τ x ∈ S.aux_sym_2671 P) ∧ (x ∈ H ↔ S.aux_sym_47 τ x ∈ H) := by
    intro τ hτ x
    refine ⟨hτ₁ τ (fun t ht => hτ t (by simp [ht])) x, ?_⟩
    have h2 := hτ₂ τ (fun t ht => hτ t (by simp [ht])) x
    rwa [hH] at h2
  exact ⟨
    { H := H
      Q := S.G.map S.homogeneous f Q
      η := fun l => f (η l)
      p := Γ.p
      lam := Γ.lam
      n := n
      V := V₁ ∪ V₂ ∪ V₃
      sized := hP.mono (aux_sym_10764 (i := 0) le_rfl (by norm_num))
      basis := hbasis
      aux_sym_10975 := ⟨h_step_31929, hQf, fun l => (h_step_39700 l).mono (aux_sym_10764 le_rfl (by norm_num))⟩
      fld_1642 := hH
      aux_sym_8302 := ⟨o', b, T', h_step_353.mono (aux_sym_10764 (i := 2) le_rfl (by norm_num))⟩
      le := h_step_8873
      aux_sym_1817 := aux_lem_1917 _ hH
      index := ⟨aux_sym_1930, hn, h_step_15408⟩
      constants := ⟨hV, hp.trans (aux_sym_10764 (i := 1) le_rfl (by norm_num)), fun i c =>
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, c), Finset.mem_univ _, rfl⟩)⟩
      frame := Γ.constant
      aux_sym_1057 := h_step_40646
      aux_sym_3575 := h_step_52366 }⟩

end AuxNs3019.AuxNs3294
