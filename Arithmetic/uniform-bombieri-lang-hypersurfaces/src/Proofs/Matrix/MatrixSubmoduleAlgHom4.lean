module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule46

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace AuxNs3776

noncomputable def algHomComplexDef_4 (γ : SL(2, ℤ)) : (ℍ × ℂ → ℂ) →ₐ[ℂ] (ℍ × ℂ → ℂ) where
  toFun := complexDef_380 γ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem eq_of_complex_lem_320 (γ : SL(2, ℤ)) (k : ℕ) (f : ℍ → ℂ) :
    complexDef_380 γ (aux_decl_587 k f) = aux_decl_587 k (f ∣[(k : ℤ)] γ) := by
  funext x
  have hd : denom γ x.1 ≠ 0 := denom_ne_zero _ _
  simp only [complexDef_380, aux_decl_587, ModularForm.SL_slash_apply, _root_.zpow_neg, zpow_natCast, div_pow,
    ← ModularGroup.denom_apply]
  field_simp

theorem eq_of_complex_lem_471 (k : ℕ) (f f' : ℍ → ℂ) : aux_decl_587 k (f + f') = aux_decl_587 k f + aux_decl_587 k f' := by
  funext x; simp [aux_decl_587, mul_add]

theorem eq_of_complex_lem_303 (k : ℕ) (c : ℂ) (f : ℍ → ℂ) : aux_decl_587 k (c • f) = c • aux_decl_587 k f := by
  funext x; simp [aux_decl_587]; ring

theorem mem_of_submodule_complex_lem {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (i : ι) {f : ℍ → ℂ}
    (hf : f ∈ Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) :
    aux_decl_587 (k i) f ∈ subalgebraComplexDef k g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := hf
    rw [← hj]
    exact Algebra.subset_adjoin ⟨Sum.inl j, rfl⟩
  | zero =>
    have h0 : aux_decl_587 (k i) 0 = 0 := by funext x; simp [aux_decl_587]
    rw [h0]; exact zero_mem _
  | add f f' _ _ hf hf' => rw [eq_of_complex_lem_471]; exact add_mem hf hf'
  | smul c f _ hf => rw [eq_of_complex_lem_303]; exact Subalgebra.smul_mem _ hf c

theorem complex_eq_lem_111 (γ : SL(2, ℤ)) : (ModularForm.E₄ : ℍ → ℂ) ∣[((4 : ℕ) : ℤ)] γ = ModularForm.E₄ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ ⟨γ, rfl⟩

theorem complex_eq_lem_443 (γ : SL(2, ℤ)) : (ModularForm.E₆ : ℍ → ℂ) ∣[((6 : ℕ) : ℤ)] γ = ModularForm.E₆ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₆ _ ⟨γ, rfl⟩

theorem complex_eq_lem_591 {N : ℕ} {k : ℕ} (f : ModularForm (Gamma N) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    (f : ℍ → ℂ) ∣[(k : ℤ)] γ = f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)

end AuxNs3776

open AuxNs3776 in
theorem aux_lem_15652 : AuxNs3776 := by
  intro N ι _ k g _ h_step_26873 F hF γ
  set A := subalgebraComplexDef k (fun i => g i)
  have hgen : ∀ j, complexDef_380 γ (complexDef_29 k (fun i => g i) j) ∈ A ∧
      (γ ∈ Gamma N → complexDef_380 γ (complexDef_29 k (fun i => g i) j) = complexDef_29 k (fun i => g i) j) := by
    rintro (i | j)
    · simp only [complexDef_29, Sum.elim_inl, eq_of_complex_lem_320]
      exact ⟨mem_of_submodule_complex_lem k _ i (h_step_26873 i γ), fun hγ => by rw [complex_eq_lem_591 _ hγ]⟩
    · fin_cases j
      · have h : complexDef_29 k (fun i => g i) (.inr 0) = aux_decl_587 4 ModularForm.E₄ := rfl
        simp only [Fin.zero_eta, h]
        rw [eq_of_complex_lem_320, complex_eq_lem_111]
        exact ⟨Algebra.subset_adjoin ⟨.inr 0, h⟩, fun _ => rfl⟩
      · have h : complexDef_29 k (fun i => g i) (.inr 1) = aux_decl_587 6 ModularForm.E₆ := rfl
        simp only [Fin.mk_one, h]
        rw [eq_of_complex_lem_320, complex_eq_lem_443]
        exact ⟨Algebra.subset_adjoin ⟨.inr 1, h⟩, fun _ => rfl⟩
  refine ⟨?_, fun hγ => ?_⟩
  · have hle : A ≤ A.comap (algHomComplexDef_4 γ) := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).1)
    exact hle hF
  · have hle : A ≤ AlgHom.equalizer (algHomComplexDef_4 γ) (AlgHom.id ℂ _) :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).2 hγ)
    exact hle hF

end aux_sym_5167.AuxNs105.aux_sym_66
