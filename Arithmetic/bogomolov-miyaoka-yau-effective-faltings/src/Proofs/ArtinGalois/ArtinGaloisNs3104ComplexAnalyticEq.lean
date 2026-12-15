import Proofs.ArtinGalois.ArtinGaloisNs3104ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PointBounds.ArtinGaloisNs3104

open IntermediateField ArtinGaloisNs2148

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def complex_analytic_eq_lem_98 {W : Type} [Field W] (i : Ω →+* W) {n : ℕ} (p : Fin n → F →+* W) : Set W :=
  i '' (absDef_170 Ω F : Set Ω) ∪ ⋃ l, p l '' (mvpolyPolyDef_1390 Ω F : Set F)

variable {Ω F}

theorem log_exp_le_of_norm_lem_12 (hK : ArtinGaloisNs206) (hU : Submodule.span Ω (mvpolyPolyDef_1390 Ω F : Set F) = ⊤) {g : ℕ}
    (hG : ArtinGaloisNs1996 Ω F g) (n : ℕ) :
    ∃ (W : Type) (_ : Field W) (_ : Algebra ℂ W) (_ : IsAlgClosed W) (i : Ω →ₐ[ℂ] W)
      (p : Fin n → F →+* W), (∀ l c, p l (algebraMap Ω F c) = i c) ∧
      Algebra.IsAlgebraic (adjoin ℂ (complex_analytic_eq_lem_98 Ω F i.toRingHom p)) W ∧
      Algebra.trdeg ℂ W = (3 * g - 3 + n : ℕ) := by
  have := hG.polynomial_rings_mem_of_has_deriv_deriv_lem
  induction n with
  | zero =>
    refine ⟨Ω, inferInstance, inferInstance, hG.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_182, AlgHom.id ℂ Ω, Fin.elim0,
      fun l => l.elim0, ⟨fun x => ?_⟩, by simpa using hG.dim⟩
    have hle : absDef_170 Ω F ≤ adjoin ℂ (complex_analytic_eq_lem_98 Ω F (AlgHom.id ℂ Ω).toRingHom Fin.elim0) := by
      intro μ hμ
      exact subset_adjoin ℂ _ (Or.inl ⟨μ, hμ, rfl⟩)
    exact artin_galois_prop_lem_802 hle (hG.alg.isAlgebraic x)
  | succ n ih =>
    obtain ⟨W, _, _, hW, i, p, hc, halg, matrix_linear_mem_lem_1702⟩ := ih
    obtain ⟨F', _, _, j, hj⟩ := hK.val_fld_148 Ω F W i.toRingHom
    have h_mem_hyp_2010 : MatrixLinearNs232 W F' := (hK.ext.1 Ω F W F' i.toRingHom j hj).1
    let _ : Algebra ℂ F' := ((algebraMap W F').comp (algebraMap ℂ W)).toAlgebra
    have : IsScalarTower ℂ W F' := .of_algebraMap_eq fun _ => rfl
    let W' := AlgebraicClosure F'
    let eA : W →ₐ[ℂ] W' := IsScalarTower.toAlgHom ℂ W W'
    let q : F →+* W' := (algebraMap F' W').comp j
    let p' : Fin (n + 1) → F →+* W' :=
      Fin.snoc (α := fun _ => F →+* W') (fun l => eA.toRingHom.comp (p l)) q
    have he : ∀ w, eA w = algebraMap F' W' (algebraMap W F' w) := fun w =>
      IsScalarTower.algebraMap_apply W F' W' w
    refine ⟨W', inferInstance, inferInstance, inferInstance, eA.comp i, p', ?_, ?_, ?_⟩
    · intro l c
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simp only [p', Fin.snoc_last, q, RingHom.comp_apply, hj.comm, AlgHom.comp_apply, he]
        rfl
      · simp only [p', Fin.snoc_castSucc, RingHom.comp_apply, hc, AlgHom.comp_apply]
        rfl
    · set E' := adjoin ℂ (complex_analytic_eq_lem_98 Ω F (eA.comp i).toRingHom p')
      have hsub : eA '' complex_analytic_eq_lem_98 Ω F i.toRingHom p ⊆ complex_analytic_eq_lem_98 Ω F (eA.comp i).toRingHom p' := by
        rintro _ ⟨w, hw | hw, rfl⟩
        · obtain ⟨μ, hμ, rfl⟩ := hw
          exact Or.inl ⟨μ, hμ, rfl⟩
        · obtain ⟨l, f, hf, rfl⟩ := Set.mem_iUnion.mp hw
          exact Or.inr (Set.mem_iUnion.mpr ⟨l.castSucc, f, hf, by simp [p']⟩)
      have h_step_hyp_336 : ∀ w ∈ adjoin ℂ (complex_analytic_eq_lem_98 Ω F i.toRingHom p), eA.toRingHom w ∈ E' := by
        intro w hw
        have hm : eA w ∈ (adjoin ℂ (complex_analytic_eq_lem_98 Ω F i.toRingHom p)).map eA :=
          (IntermediateField.mem_map _).mpr ⟨w, hw, rfl⟩
        rw [IntermediateField.adjoin_map] at hm
        exact adjoin_le_iff.mpr (hsub.trans (subset_adjoin ℂ _)) hm
      let C := algebraicClosure E' W'
      have hW' : ∀ w : W, eA w ∈ C := fun w =>
        mem_algebraicClosure_iff.mpr (polynomial_rings_prop_lem_1644 eA.toRingHom h_step_hyp_336 (halg.isAlgebraic w))
      have hq : ∀ f ∈ mvpolyPolyDef_1390 Ω F, q f ∈ C := fun f hf => by
        have : q f ∈ E' := subset_adjoin ℂ _
          (Or.inr (Set.mem_iUnion.mpr ⟨Fin.last n, f, hf, by simp [p']⟩))
        exact C.algebraMap_mem ⟨q f, this⟩
      have hF' : ∀ f : F, q f ∈ C := by
        intro f
        have hf : f ∈ Submodule.span Ω (mvpolyPolyDef_1390 Ω F : Set F) := hU ▸ Submodule.mem_top
        induction hf using Submodule.span_induction with
        | mem x hx => exact hq x hx
        | zero => rw [map_zero]; exact zero_mem C
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | smul a x _ hx =>
          rw [Algebra.smul_def, map_mul]
          refine mul_mem ?_ hx
          have ha : q (algebraMap Ω F a) = eA (i a) := by
            simp only [q, RingHom.comp_apply, hj.comm, he]
            rfl
          rw [ha]
          exact hW' _
      have core_arithmetic_eq_lem_7230 : ∀ y : F', algebraMap F' W' y ∈ C := by
        let T : IntermediateField W F' :=
          Subfield.toIntermediateField (C.toSubfield.comap (algebraMap F' W')) fun w => by
            change algebraMap F' W' (algebraMap W F' w) ∈ C
            rw [← he]
            exact hW' w
        have hT : adjoin W (Set.range j) ≤ T :=
          adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact hF' f)
        rw [hj.gen] at hT
        intro y
        exact hT (IntermediateField.mem_top (x := y))
      constructor
      intro x
      let φ : F' →+* C := (algebraMap F' W').codRestrict C core_arithmetic_eq_lem_7230
      let _ : Algebra F' C := φ.toAlgebra
      have : IsScalarTower F' C W' := .of_algebraMap_eq fun _ => rfl
      have hx : IsAlgebraic C x :=
        (Algebra.IsAlgebraic.isAlgebraic (R := F') x).extendScalars φ.injective
      exact hx.restrictScalars E'
    · have h1 := trdeg_add_eq ℂ W (A := F')
      have h2 := trdeg_add_eq ℂ F' (A := W')
      rw [trdeg_eq_zero (R := F') (A := W'), add_zero] at h2
      rw [← h2, ← h1, matrix_linear_mem_lem_1702, artin_galois_eq_lem_7626 W F', show 3 * g - 3 + (n + 1) = 3 * g - 3 + n + 1 by omega,
        Nat.cast_succ]

theorem core_arithmetic_prop_of_exp_lem (hK : ArtinGaloisNs206) (hU : Submodule.span Ω (mvpolyPolyDef_1390 Ω F : Set F) = ⊤) {g : ℕ}
    (hG : ArtinGaloisNs1996 Ω F g) (n : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), WittSubspaceNs156 Ω F g n K := by
  obtain ⟨W, _, _, _, i, p, hc, halg, matrix_linear_mem_lem_1702⟩ := log_exp_le_of_norm_lem_12 hK hU hG n
  set E := adjoin ℂ (complex_analytic_eq_lem_98 Ω F i.toRingHom p)
  have hi : ∀ μ : absDef_170 Ω F, i μ ∈ E := fun μ => subset_adjoin ℂ _ (Or.inl ⟨μ, μ.2, rfl⟩)
  have hp : ∀ l (f : mvpolyPolyDef_1390 Ω F), p l f ∈ E := fun l f =>
    subset_adjoin ℂ _ (Or.inr (Set.mem_iUnion.mpr ⟨l, f, f.2, rfl⟩))
  let i' : absDef_170 Ω F →ₐ[ℂ] E := (i.comp (absDef_170 Ω F).val).codRestrict E.toSubalgebra hi
  let p' : Fin n → mvpolyPolyDef_1390 Ω F →+* E := fun l =>
    ((p l).comp (mvpolyPolyDef_1390 Ω F).subtype).codRestrict E (hp l)
  refine ⟨E, inferInstance, inferInstance, i', p', fun l μ f hf => Subtype.ext ?_, ?_, ?_⟩
  · change p l f.1 = i μ.1
    rw [hf, hc]
  · rw [eq_top_iff, ← artin_galois_eq_lem_1584 (K := ℂ) (complex_analytic_eq_lem_98 Ω F i.toRingHom p)]
    refine adjoin_le_iff.mpr ?_
    rintro ⟨x, hxE⟩ (hx | hx)
    · obtain ⟨μ, hμ, rfl⟩ := hx
      exact subset_adjoin ℂ _ (Or.inl ⟨⟨μ, hμ⟩, rfl⟩)
    · obtain ⟨l, f, hf, rfl⟩ := Set.mem_iUnion.mp hx
      exact subset_adjoin ℂ _ (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨f, hf⟩, rfl⟩))
  · have : FaithfulSMul ℂ E :=
      (faithfulSMul_iff_algebraMap_injective ℂ E).mpr (algebraMap ℂ E).injective
    have h := trdeg_add_eq ℂ E (A := W)
    rw [trdeg_eq_zero (R := E) (A := W), add_zero, matrix_linear_mem_lem_1702] at h
    exact h

end Arithmetic2.CoreArithmeticNs3662.PointBounds.ArtinGaloisNs3104
