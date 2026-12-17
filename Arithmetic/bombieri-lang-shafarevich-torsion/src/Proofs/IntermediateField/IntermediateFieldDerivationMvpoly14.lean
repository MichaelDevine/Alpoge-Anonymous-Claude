import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq16
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEqZero7
set_option autoImplicit false

namespace aux_sym_7646.B
open MvPolynomial Set aux_sym_4033 IntermediateFieldDerivationNs63

theorem aux_lem_27476 : AlgHomStruct → intermediateFieldDerivationRingHomDef_7 := by
  intro o N n d q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G t η y x D g hG on hφ hy top aux_sym_4243 aux_sym_1573 O aux_sym_7136 aux_sym_10865 l' S' ι κ aux_sym_8180
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := aux_sym_7136 }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have aux_sym_9684 : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have aux_sym_8863 : ∀ i j, x' i j ∈ O := fun i j => aux_sym_9684 i j ▸ (aux_sym_8180 i).2.2.1 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (aux_sym_9684 i _).trans (div_self (aux_sym_8180 i).2.1)
  have aux_sym_4746 : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, aux_sym_43 φ (hG j), (on i).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  have aux_sym_9032 : ∀ i j j', x i j / x i j' = x' i j / x' i j' := fun i j j' => by rw [aux_sym_9684, aux_sym_9684, div_div_div_cancel_right₀ (aux_sym_8180 i).2.1]
  have aux_sym_10939 := fun i => (aux_sym_8180 i).1
  have v2 := fun i => aux_sym_6736.aux_sym_303 (aux_sym_8180 i).2.2.2
  simp only [← hx] at v2
  simp only [← aux_sym_9684]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : L, Δ = (Matrix.of fun u v : I × Fin n => D (.inr u) (x' v.1 (S' v.1 v.2))).det := ⟨_, rfl⟩
  rw [← hΔ]
  have d1 : Δ ≠ 0 := hΔ.trans_ne (aux_sym_6736.matrix_det_ne_zero_of_derivation_lem_4 (fun u => D (.inr u)) (η := η) (z := fun v : I × Fin n => x' v.1 (S' v.1 v.2))
    (fun a b => (aux_sym_4243.dual (.inr a) (.inr b)).trans (by simp)) fun δ p s => by
      have a : ∀ i, δ (y i) = 0 := fun i => p _ (hy i).2
      have b : ∀ i j, δ (x' i j) = 0 := fun i => aux_sym_6736.aux_lem_31893 δ φ (fun c => aux_decl_178 _ (forall_mem_range.2 a) _ (hφ c)) (fun j => G (ι i j)) (κ i) (fun j => aux_sym_4746 i _) (v2 i).1 fun j h => by
        by_cases aux_sym_3336 : j = l' i
        · rw [aux_sym_3336, x1, Derivation.map_one_eq_zero]
        · obtain ⟨r, rfl⟩ := not_not.1 fun u => h ((aux_sym_10939 i j).2 ⟨aux_sym_3336, u⟩)
          exact s (i, r)
      refine aux_sym_6736.aux_sym_10611 δ top ?_
      rintro _ (⟨i, rfl⟩ | ⟨i, j, j', rfl⟩)
      · exact a i
      · rw [aux_sym_9032, Derivation.leibniz_div, b, b, smul_zero, smul_zero, sub_zero, smul_zero])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = Δ :=
    (aux_sym_6736.matrix_det_eq_lem_13 _ fun r v => aux_sym_4243.dual r (.inl v)).trans hΔ.symm
  refine aux_sym_6736.fin d1 ?_
  obtain ⟨D', M, m1, aux_sym_1112, aux_sym_9946⟩ := aux_sym_288 D _ (dt.trans_ne d1)
  simp only [dt] at aux_sym_9946
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (aux_sym_14 G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have aux_sym_3055 : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have aux_sym_2416 : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have aux_sym_9490 : ∀ i, (eval₂ φ (x' i) (aux_sym_14 G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := aux_sym_4111 (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (aux_sym_3055.trans (IntermediateField.subset_adjoin k W)) (by
      rintro _ ⟨i, j, j', rfl⟩
      rw [aux_sym_9032]
      exact div_mem (IntermediateField.subset_adjoin k W (aux_sym_2416 i j)) (IntermediateField.subset_adjoin k W (aux_sym_2416 i j')))))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine aux_sym_7736 (B := Algebra.adjoin k W) (le W ?_) (o.aux_sym_5811 k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
    (finite_range _), rfl⟩) _ D' m _ (fun r => aux_sym_472 _ Algebra.subset_adjoin ?_) fun O' aux_sym_8177 => ?_)
  · rw [hW]
    rintro _ ((⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩)
    exacts [aux_sym_10865 i, aux_sym_8863 _ _, (v2 i).2]
  · have aux_sym_8322 : ∀ i, D' r (y i) ∈ Algebra.adjoin k W := fun i => by
      rw [m1]
      refine sum_mem fun c _ => ?_
      rcases c with u | u
      · have : M r (.inl u) = D' r (t u) := by
          have du : ∀ s, D s (t u) = if s = .inl u then 1 else 0 := fun s => aux_sym_4243.dual s (.inl u)
          simp only [m1, du, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        refine mul_mem ?_ (Algebra.adjoin_mono aux_sym_3055 ((hy i).1 u))
        rw [this.trans (aux_sym_1112 r (.inl u))]
        exact ite _
      · rw [(hy i).2, mul_zero]
        exact zero_mem _
    have aux_sym_4428 := fun i => aux_decl_445 (D' r) (B := Algebra.adjoin k W) φ (fun c => Algebra.adjoin_mono aux_sym_3055 (hφ c))
      (fun c => aux_sym_472 _ (aux_sym_3055.trans Algebra.subset_adjoin) (forall_mem_range.2 aux_sym_8322) _ (hφ c)) (fun j => Algebra.subset_adjoin (aux_sym_2416 i j))
      (fun j => G (ι i j)) (κ i) (fun j => aux_sym_4746 i _) rfl (v2 i).1 (Algebra.subset_adjoin (aux_sym_9490 i)) fun j h => by
        by_cases aux_sym_3336 : j = l' i
        · rw [aux_sym_3336, x1, Derivation.map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨s, rfl⟩ := not_not.1 fun u => h ((aux_sym_10939 i j).2 ⟨aux_sym_3336, u⟩)
          rw [show D' r (x' i (S' i s)) = _ from aux_sym_1112 r (.inr (i, s))]
          exact ite _
    intro w hw
    rw [hW] at hw
    rcases hw with (⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩
    exacts [aux_sym_8322 i, (aux_sym_4428 _).1 _, (aux_sym_4428 i).2]
  · obtain ⟨u, mu, v⟩ := aux_sym_1573 O' aux_sym_8177
    refine ⟨u, mu, ?_⟩
    rw [AuxNs5267.aux_sym_2504.J.aux_sym_7980, aux_sym_9946, map_mul, mul_pow, one_mul] at v
    rw [one_mul, map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 d1)) m), mul_comm]
    exact v

end aux_sym_7646.B
