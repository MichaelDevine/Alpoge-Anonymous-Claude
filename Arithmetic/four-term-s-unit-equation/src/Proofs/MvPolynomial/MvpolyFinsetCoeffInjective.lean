module
public import Proofs.Derivation.DerivationMvpolyMatrixMem

public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem injective_of_finset_lem_4 {ι : Type} [DecidableEq ι] (T : Finset ι) :
    Function.Injective (finsetOptionDef_12 T) := by
  intro a b hab
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · by_cases hb : b ∈ T <;> simp [finsetOptionDef_12, hb] at hab
  · by_cases ha : a ∈ T <;> simp [finsetOptionDef_12, ha] at hab
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [finsetOptionDef_12, ha, hb] at hab <;> simp [hab]

private theorem aux_sym_10023 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem coeff_eq_of_mvpoly_lem_63 {S R : Type} (V : MvPolynomial (S ⊕ R) ℤ) (β : S →₀ ℕ)
    (γ : R →₀ ℕ) : ((sumAlgEquiv ℤ S R V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem finsupp_eq_lem_142 {S R : Type} (β : S →₀ ℕ) (γ : R →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

private theorem coeff_of_mvpoly_lem_27 {S R : Type} {g : ℕ} {V : MvPolynomial (S ⊕ R) ℤ}
    (hV : aux_sym_388 g V) (β : S →₀ ℕ) : aux_sym_388 g ((sumAlgEquiv ℤ S R V).coeff β) := by
  classical
  have hmem : ∀ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, Finsupp.sumElim β γ ∈ V.support := by
    intro γ hγ
    rw [mem_support_iff] at hγ ⊢
    rwa [coeff_eq_of_mvpoly_lem_63] at hγ
  have hinj : Function.Injective (Finsupp.sumElim β : (R →₀ ℕ) → (S ⊕ R →₀ ℕ)) := by
    intro γ γ' hγ
    ext x
    simpa using DFunLike.congr_fun hγ (Sum.inr x)
  refine ⟨Finset.sup_le fun γ hγ => ?_, ?_⟩
  · have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (hmem γ hγ)
    rw [finsupp_eq_lem_142] at hle
    change γ.degree ≤ g
    have := hV.1
    omega
  · calc ∑ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, (((sumAlgEquiv ℤ S R V).coeff β).coeff γ).natAbs
        = ∑ m ∈ ((sumAlgEquiv ℤ S R V).coeff β).support.map ⟨Finsupp.sumElim β, hinj⟩, (V.coeff m).natAbs := by
          simp [Finset.sum_map]
      _ ≤ ∑ m ∈ V.support, (V.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.1 hm
          exact hmem γ hγ
      _ ≤ 2 ^ g := hV.2

theorem aux_lem_27932 : mvpolyFinsetCoeffDef_2 := by
  intro ι _ T W g hW hg
  have aux_sym_8036 : mvpolyFinsetOptionDef_3 T W ≠ 0 := by
    intro h
    apply hW
    apply rename_injective _ (injective_of_finset_lem_4 T)
    apply (sumAlgEquiv ℤ _ _).injective
    simpa [mvpolyFinsetOptionDef_3] using h
  obtain ⟨β, hβ, aux_sym_2099⟩ :=
    (mvpolyFinsetOptionDef_3 T W).support.exists_min_image Finsupp.degree (support_nonempty.2 aux_sym_8036)
  exact ⟨β, mem_support_iff.1 hβ,
    coeff_of_mvpoly_lem_27 (aux_sym_10023 (injective_of_finset_lem_4 T) hg) β, aux_sym_2099⟩

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
