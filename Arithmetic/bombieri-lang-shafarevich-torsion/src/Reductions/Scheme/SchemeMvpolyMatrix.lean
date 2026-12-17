import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeMvpolyEval
import Reductions.Scheme.SchemeIdealRingHom
import Reductions.Scheme.SchemeMvpolyMatrix2
import Reductions.Scheme.SchemeMvpolyIdeal2
import Reductions.Scheme.SchemeMvpolyRingHom
import Reductions.Scheme.SchemeRingHom
import Reductions.Scheme.SchemeMvpolyRingHom2

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem mvpoly_matrix_lem_10 (k : Type u) [Field k] (M n q : ℕ)
    (lift : Fin q → MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u, 0} (Fin M)), ⊤))
    (s : Fin q → Fin n) :
    detDef_16 k M n q (fun j => auxDef_2944 k M n (lift j)) s =
      auxDef_2944 k M n
        (Matrix.det (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j))) := by
  have key : ∀ i j : Fin q,
      mvpolyMatrixDef_19 k M n q (fun j => auxDef_2944 k M n (lift j)) s i j =
        (mvpolyRingHomDef_12 k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm
          (auxDef_2944 k M n (MvPolynomial.pderiv (s i) (lift j))) := by
    intro i j
    have h0 : mvpolyDef_129 k M n q (fun j => auxDef_2944 k M n (lift j)) j
        = (mvpolyRingHomDef_12 k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm (auxDef_2944 k M n (lift j)) := rfl
    rw [mvpoly_lem_98, h0]
    exact mvpoly_lem_278 k M n (s i) (lift j)
  have h_step_47478 : mvpolyMatrixDef_19 k M n q (fun j => auxDef_2944 k M n (lift j)) s =
      ((((mvpolyRingHomDef_12 k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          (auxDef_2944 k M n)).mapMatrix)
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j)) := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact key i j
  show mvpolyRingHomDef_12 k (ULift.{u, 0} (Fin M ⊕ Fin n))
      (mvpolyMatrixDef_19 k M n q (fun j => auxDef_2944 k M n (lift j)) s).det = _
  rw [h_step_47478, ← RingHom.map_det]
  simp

theorem scheme_mvpoly_lem_12 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (aux_sym_2443 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n q : ℕ) (b : Fin n → B')
    (he : e ≫ schemeDef_189 k (ULift.{u, 0} (Fin M)) = aux_sym_2443)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (lift : Fin q → MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u, 0} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j)
    (s : Fin q → Fin n) :
    (schemeDef_187 k A aux_sym_2443 M e σ n b).appTop
        (detDef_16 k M n q (fun j => auxDef_2944 k M n (lift j)) s) =
      (Scheme.ΓSpecIso B').inv
        (Matrix.det (Matrix.of fun i j : Fin q =>
          MvPolynomial.eval₂ σ.hom b ((MvPolynomial.pderiv (s i)) (rel j)))) := by
  have aux_sym_5060 : ∀ i j : Fin q,
      (MvPolynomial.map (CommRingCat.Hom.hom (Scheme.Hom.appTop e)))
          (MvPolynomial.pderiv (s i) (lift j)) = MvPolynomial.pderiv (s i) (rel j) := by
    intro i j
    rw [← MvPolynomial.pderiv_map, hlift j]
  have hM1 : ((MvPolynomial.map (CommRingCat.Hom.hom (Scheme.Hom.appTop e))).mapMatrix
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j)))
      = Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j) := by
    refine Matrix.ext fun i j => ?_
    simpa [RingHom.mapMatrix_apply] using aux_sym_5060 i j
  have hM2 : ((MvPolynomial.eval₂Hom (CommRingCat.Hom.hom σ) b).mapMatrix
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j)))
      = Matrix.of fun i j : Fin q =>
          MvPolynomial.eval₂ (CommRingCat.Hom.hom σ) b (MvPolynomial.pderiv (s i) (rel j)) := by
    refine Matrix.ext fun i j => ?_
    simp [RingHom.mapMatrix_apply]
  rw [mvpoly_matrix_lem_10 k M n q lift s,
    scheme_mvpoly_lem_5 k A aux_sym_2443 M e σ n b he]
  congr 1
  rw [RingHom.map_det, hM1]
  show (MvPolynomial.eval₂Hom (CommRingCat.Hom.hom σ) b)
      (Matrix.det (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j))) = _
  rw [RingHom.map_det, hM2]

theorem aux_lem_24357 : schemeIdealRingHomDef_4.{u} := by
  intro k _ _ X Y A aux_sym_861 aux_sym_9633 aux_sym_2443 _ _ _ _ i _ _ M ρ _ hρ r h _ _ y
  have : IsAffine X := isAffine_of_isAffineHom (f := i)
  obtain ⟨V, hyV, h_step_24819, B', τ, aux_sym_9885, hτ, h_step_43549, hpb⟩ :=
    SchemeRingHomNs5.scheme_ring_hom_mem_lem i r h y
  have := h_step_43549
  let _ : Algebra Γ(A, ⊤) B' := (CommRingCat.Hom.hom τ).toAlgebra
  have halg : (algebraMap Γ(A, ⊤) B') = CommRingCat.Hom.hom τ := rfl
  obtain ⟨⟨ι, κ, hκ, hι, P, h_step_10002⟩⟩ := hτ
  have := hι
  have := hκ
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  have hA : Algebra.IsStandardSmooth Γ(A, ⊤) B' := ⟨⟨ι, κ, hκ, hι, ⟨P⟩⟩⟩
  have hss : RingHom.IsStandardSmooth (CommRingCat.Hom.hom τ) := hA
  have h_step_2546 : Smooth (schemeDef_192 A τ) :=
    SchemeRingHomNs5.scheme_of_ring_hom_lem_4 τ hss
  have := h_step_2546
  obtain ⟨n, ev, hn⟩ : ∃ (n : ℕ) (_ : ι ≃ Fin n), Nat.card ι = n :=
    ⟨_, Finite.equivFin ι, rfl⟩
  obtain ⟨q, aux_sym_5656, hq⟩ : ∃ (q : ℕ) (_ : κ ≃ Fin q), Nat.card κ = q :=
    ⟨_, Finite.equivFin κ, rfl⟩
  have h_step_302 : Nat.card ι - Nat.card κ = r := h_step_10002
  have hle : Nat.card κ ≤ Nat.card ι := Nat.card_le_card_of_injective P.map P.map_inj
  have hnq : n = q + r := by omega
  obtain ⟨b, hb⟩ : ∃ b : Fin n → B', b = fun t => P.val (ev.symm t) := ⟨_, rfl⟩
  obtain ⟨rel, h_step_12284⟩ : ∃ rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤),
      rel = fun j => MvPolynomial.rename ⇑ev (P.relation (aux_sym_5656.symm j)) := ⟨_, rfl⟩
  obtain ⟨s, h_step_18713⟩ : ∃ s : Fin q → Fin n, s = fun j => ev (P.map (aux_sym_5656.symm j)) := ⟨_, rfl⟩
  have h_step_14876 : Function.Injective s := by
    intro a₁ a₂ hab
    simp only [h_step_18713] at hab
    exact aux_sym_5656.symm.injective (P.map_inj (ev.injective hab))
  have h_step_53432 : (b ∘ ⇑ev) = P.val := by
    funext x
    simp [hb]
  have hvb : (P.val ∘ ⇑ev.symm) = b := by
    funext t
    simp [hb]
  have heval : ∀ p : MvPolynomial ι Γ(A, ⊤),
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b (MvPolynomial.rename ⇑ev p) =
        MvPolynomial.aeval P.val p := by
    intro p
    rw [MvPolynomial.eval₂_rename, h_step_53432, MvPolynomial.aeval_def, halg]
  have hE : ∀ x : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.aeval P.val (MvPolynomial.rename ⇑ev.symm x) =
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b x := by
    intro x
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_rename, hvb, halg]
  have h_step_24596 : ∀ x : MvPolynomial ι Γ(A, ⊤),
      MvPolynomial.aeval P.val x = 0 ↔ x ∈ Ideal.span (Set.range P.relation) := by
    intro x
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simp [RingHom.mem_ker]
  have h_step_28110 : ∀ j : κ, MvPolynomial.aeval P.val (P.relation j) = 0 := fun j =>
    (h_step_24596 _).mpr (Ideal.subset_span ⟨j, rfl⟩)
  have hsub : Ideal.map (MvPolynomial.rename ⇑ev) (Ideal.span (Set.range P.relation))
      ≤ Ideal.span (Set.range rel) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro z ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.subset_span ⟨aux_sym_5656 j, by simp [h_step_12284]⟩
  have aux_sym_5181 : RingHom.ker (MvPolynomial.eval₂Hom (CommRingCat.Hom.hom τ) b) =
      Ideal.span (Set.range rel) := by
    apply le_antisymm
    · intro x hx
      have hx' : MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b x = 0 := by
        simpa [RingHom.mem_ker] using hx
      have h1 : MvPolynomial.rename ⇑ev.symm x ∈ Ideal.span (Set.range P.relation) :=
        (h_step_24596 _).mp (by rw [hE x]; exact hx')
      have h2 := hsub (Ideal.mem_map_of_mem _ h1)
      rw [MvPolynomial.rename_rename, Equiv.self_comp_symm] at h2
      simpa using h2
    · rw [Ideal.span_le]
      rintro z ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, h_step_12284]
      rw [heval]
      exact h_step_28110 _
  have h_step_31130 : ∀ i₀ j₀ : Fin q,
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b (MvPolynomial.pderiv (s i₀) (rel j₀)) =
        MvPolynomial.aeval P.val (P.jacobiMatrix (aux_sym_5656.symm i₀) (aux_sym_5656.symm j₀)) := by
    intro i₀ j₀
    simp only [h_step_18713, h_step_12284]
    rw [MvPolynomial.pderiv_rename (f := ⇑ev) ev.injective, heval, P.jacobiMatrix_apply]
  have hj := P.jacobian_eq_jacobiMatrix_det
  have aux_sym_6395 : (Matrix.of fun i₀ j₀ : Fin q =>
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
          (MvPolynomial.pderiv (s i₀) (rel j₀))).det = P.jacobian := by
    have h1 : (Matrix.of fun i₀ j₀ : Fin q =>
          MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
            (MvPolynomial.pderiv (s i₀) (rel j₀)))
        = (P.jacobiMatrix.map ⇑(MvPolynomial.aeval P.val).toRingHom).submatrix
            ⇑aux_sym_5656.symm ⇑aux_sym_5656.symm := by
      refine Matrix.ext fun i₀ j₀ => ?_
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact h_step_31130 i₀ j₀
    rw [h1, Matrix.det_submatrix_equiv_self, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa [Algebra.Generators.algebraMap_apply] using hj.symm
  have hgen : ∀ x : B', ∃ p : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b p = x := by
    intro x
    refine ⟨MvPolynomial.rename ⇑ev (P.σ x), ?_⟩
    rw [heval]
    exact P.aeval_val_σ x
  choose lift h_step_11654 using fun j : Fin q => mvpoly_eq_of_scheme_lem k A M ρ n q rel j
  have hΔ : IsUnit ((schemeDef_187 k A aux_sym_2443 M ρ τ n b).appTop
      (detDef_16 k M n q (fun j => auxDef_2944 k M n (lift j)) s)) := by
    rw [scheme_mvpoly_lem_12 k A aux_sym_2443 M ρ τ n q b hρ rel lift h_step_11654 s]
    have h2 : IsUnit ((Matrix.of fun i₀ j₀ : Fin q =>
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
          ((MvPolynomial.pderiv (s i₀)) (rel j₀))).det) := by
      rw [aux_sym_6395]
      exact P.jacobian_isUnit
    exact h2.map ((Scheme.ΓSpecIso B').inv).hom
  have h_step_29199 : Smooth (schemeDef_192 A τ ≫ aux_sym_2443) := by infer_instance
  have h_step_4289 : LocallyOfFiniteType (schemeDef_192 A τ ≫ aux_sym_2443) := by infer_instance
  have h_step_50640 : QuasiCompact (schemeDef_192 A τ ≫ aux_sym_2443) := by infer_instance
  refine ⟨V, hyV, h_step_24819, Spec B', schemeDef_192 A τ ≫ aux_sym_2443, inferInstance, h_step_29199,
    h_step_4289, h_step_50640, schemeDef_192 A τ, h_step_2546, rfl, aux_sym_9885, h_step_43549, hpb, n, q, hnq,
    schemeDef_187 k A aux_sym_2443 M ρ τ n b, ?_, ?_, (fun j => auxDef_2944 k M n (lift j)),
    detDef_16 k M n q (fun j => auxDef_2944 k M n (lift j)) s, ?_, ?_, ?_⟩
  · exact of_scheme_mvpoly_lem_4 k A aux_sym_2443 M ρ τ n b hρ hgen
  · exact eq_of_scheme_lem_505 k A aux_sym_2443 M ρ τ n b hρ
  · exact ideal_ring_hom_of_scheme_lem k A aux_sym_2443 M ρ τ n b hρ q rel aux_sym_5181 lift h_step_11654
  · exact eq_of_scheme_lem_162 k A aux_sym_2443 M ρ τ n b _ hΔ
  · exact aux_lem_25617 k M n q (fun j => auxDef_2944 k M n (lift j)) s h_step_14876

end AuxNs6572

end
