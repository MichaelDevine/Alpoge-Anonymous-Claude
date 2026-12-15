module
public import Proofs.WittSubspace.MatrixLinearNs12MvpolyPolySupp

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace MatrixLinearNs1522

noncomputable def matrixLinearDef_102 (γ : SL(2, ℤ)) : (ℍ × ℂ → ℂ) →ₐ[ℂ] (ℍ × ℂ → ℂ) where
  toFun := wittSubspaceDef_640 γ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem matrix_linear_dvd_lem_28 (γ : SL(2, ℤ)) (k : ℕ) (f : ℍ → ℂ) :
    wittSubspaceDef_640 γ (mvpolyPolySuppDef_28 k f) = mvpolyPolySuppDef_28 k (f ∣[(k : ℤ)] γ) := by
  funext x
  have hd : denom γ x.1 ≠ 0 := denom_ne_zero _ _
  simp only [wittSubspaceDef_640, mvpolyPolySuppDef_28, ModularForm.SL_slash_apply, _root_.zpow_neg, zpow_natCast, div_pow,
    ← ModularGroup.denom_apply]
  field_simp

theorem matrix_linear_eq_lem_6174 (k : ℕ) (f f' : ℍ → ℂ) : mvpolyPolySuppDef_28 k (f + f') = mvpolyPolySuppDef_28 k f + mvpolyPolySuppDef_28 k f' := by
  funext x; simp [mvpolyPolySuppDef_28, mul_add]

theorem submodule_abs_exists_lem_34 (k : ℕ) (c : ℂ) (f : ℍ → ℂ) : mvpolyPolySuppDef_28 k (c • f) = c • mvpolyPolySuppDef_28 k f := by
  funext x; simp [mvpolyPolySuppDef_28]; ring

theorem matrix_linear_mem_of_submodule_abs_lem {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (i : ι) {f : ℍ → ℂ}
    (hf : f ∈ Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) :
    mvpolyPolySuppDef_28 (k i) f ∈ wittSubspaceDef_374 k g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := hf
    rw [← hj]
    exact Algebra.subset_adjoin ⟨Sum.inl j, rfl⟩
  | zero =>
    have h0 : mvpolyPolySuppDef_28 (k i) 0 = 0 := by funext x; simp [mvpolyPolySuppDef_28]
    rw [h0]; exact zero_mem _
  | add f f' _ _ hf hf' => rw [matrix_linear_eq_lem_6174]; exact add_mem hf hf'
  | smul c f _ hf => rw [submodule_abs_exists_lem_34]; exact Subalgebra.smul_mem _ hf c

theorem matrix_linear_dvd_lem_12 (γ : SL(2, ℤ)) : (ModularForm.E₄ : ℍ → ℂ) ∣[((4 : ℕ) : ℤ)] γ = ModularForm.E₄ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ ⟨γ, rfl⟩

theorem matrix_linear_mem_lem_1632 (γ : SL(2, ℤ)) : (ModularForm.E₆ : ℍ → ℂ) ∣[((6 : ℕ) : ℤ)] γ = ModularForm.E₆ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₆ _ ⟨γ, rfl⟩

theorem matrix_linear_dvd_lem_70 {N : ℕ} {k : ℕ} (f : ModularForm (Gamma N) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    (f : ℍ → ℂ) ∣[(k : ℤ)] γ = f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)

end MatrixLinearNs1522

open MatrixLinearNs1522 in
theorem matrix_linear_eq_lem_6656 : MatrixLinearNs1522 := by
  intro N ι _ k g _ h_mem_hyp_2074 F hF γ
  set A := wittSubspaceDef_374 k (fun i => g i)
  have hgen : ∀ j, wittSubspaceDef_640 γ (wittSubspaceDef_52 k (fun i => g i) j) ∈ A ∧
      (γ ∈ Gamma N → wittSubspaceDef_640 γ (wittSubspaceDef_52 k (fun i => g i) j) = wittSubspaceDef_52 k (fun i => g i) j) := by
    rintro (i | j)
    · simp only [wittSubspaceDef_52, Sum.elim_inl, matrix_linear_dvd_lem_28]
      exact ⟨matrix_linear_mem_of_submodule_abs_lem k _ i (h_mem_hyp_2074 i γ), fun hγ => by rw [matrix_linear_dvd_lem_70 _ hγ]⟩
    · fin_cases j
      · have h : wittSubspaceDef_52 k (fun i => g i) (.inr 0) = mvpolyPolySuppDef_28 4 ModularForm.E₄ := rfl
        simp only [Fin.zero_eta, h]
        rw [matrix_linear_dvd_lem_28, matrix_linear_dvd_lem_12]
        exact ⟨Algebra.subset_adjoin ⟨.inr 0, h⟩, fun _ => rfl⟩
      · have h : wittSubspaceDef_52 k (fun i => g i) (.inr 1) = mvpolyPolySuppDef_28 6 ModularForm.E₆ := rfl
        simp only [Fin.mk_one, h]
        rw [matrix_linear_dvd_lem_28, matrix_linear_mem_lem_1632]
        exact ⟨Algebra.subset_adjoin ⟨.inr 1, h⟩, fun _ => rfl⟩
  refine ⟨?_, fun hγ => ?_⟩
  · have hle : A ≤ A.comap (matrixLinearDef_102 γ) := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).1)
    exact hle hF
  · have hle : A ≤ AlgHom.equalizer (matrixLinearDef_102 γ) (AlgHom.id ℂ _) :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).2 hγ)
    exact hle hF

end Arithmetic2.Variants.MatrixLinearNs12
