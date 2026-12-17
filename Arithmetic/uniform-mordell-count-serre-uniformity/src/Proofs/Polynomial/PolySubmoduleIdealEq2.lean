module

public import Proofs.Polynomial.PolyFinsetCard6
public import Proofs.Polynomial.PolyAlgHomComplexExists
public import Proofs.Polynomial.PolyIdealAlgHomLe
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

theorem poly_complex_eq_lem_11 (m k : ℕ) :
    ∃ P : ℂ[X], (∀ n, IsIntegral ℤ (P.coeff n)) ∧
      ∀ τ, (aux_sym_9751 m τ).coeff k = P.eval (aux_sym_7873 τ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨C ((1 : ℂ[X]).coeff k), fun n ↦ ?_, fun τ ↦ ?_⟩
    · rw [coeff_C, coeff_one]
      split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero
    · simp [aux_sym_9751, aux_sym_6642]
  have aux_sym_8200 : ∀ τ, aux_sym_9751 m τ =
      ((Finset.univ.val.map fun x : aux_sym_6642 m ↦ aux_sym_7873 (aux_sym_5569 x τ)).map
        fun t ↦ X - C t).prod := by
    intro τ
    rw [Multiset.map_map, aux_sym_9751, ← Finset.prod_coe_sort]
    rfl
  have hcard : ∀ τ, Multiset.card (Finset.univ.val.map fun x : aux_sym_6642 m ↦
      aux_sym_7873 (aux_sym_5569 x τ)) = (aux_sym_6642 m).card := by
    intro τ
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
  rcases lt_or_ge (aux_sym_6642 m).card k with hk | hk
  · refine ⟨0, fun n ↦ by simpa using isIntegral_zero, fun τ ↦ ?_⟩
    rw [eval_zero, aux_sym_8200]
    apply coeff_eq_zero_of_natDegree_lt
    rwa [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  choose c hc using fun x : aux_sym_6642 m ↦ complex_exists_lem_15 x.2
  have hF : ∀ γ : SL(2, ℤ), ∃ π : Equiv.Perm (aux_sym_6642 m), ∀ (i : aux_sym_6642 m) τ,
      aux_sym_7873 (aux_sym_5569 i (γ • τ)) = aux_sym_7873 (aux_sym_5569 (π i) τ) := by
    intro γ
    obtain ⟨e, he⟩ := aux_eq_lem_16588 m γ
    choose δ hδ using he
    exact ⟨e, fun i τ ↦ by rw [hδ i τ, aux_sym_3420]⟩
  obtain ⟨Q, -, -, hQ⟩ := poly_finset_le_of_ideal_lem (⊤ : Ideal (integralClosure ℤ ℂ))
    (ι := aux_sym_6642 m) (F := fun x τ ↦ aux_sym_7873 (aux_sym_5569 x τ)) hm hF
    (fun _ _ ↦ Submodule.mem_top) hc ((aux_sym_6642 m).card - k)
  refine ⟨C ((-1 : ℂ) ^ ((aux_sym_6642 m).card - k)) * Q.map (algebraMap _ ℂ), fun n ↦ ?_,
    fun τ ↦ ?_⟩
  · rw [coeff_C_mul, coeff_map]
    exact (isIntegral_one.neg.pow _).mul (Q.coeff n).2
  · rw [aux_sym_8200, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hk), hcard, eval_mul, eval_C,
      eval_map_algebraMap, ← hQ]

end aux_sym_3002
