import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq16
set_option autoImplicit false

namespace aux_sym_7646
open MvPolynomial Set aux_sym_4033 IntermediateFieldDerivationNs63

theorem aux_lem_28222 : AuxStruct3 → AuxStruct32 → derivationMatrixDetDef_2 → localRingRingHomEvalDef → aux_sym_8435 → Integral := by
  intro _ _ cc aux_sym_10152 aux_sym_5811 N n d a b e q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G γ l S t y x D g hG can on hφ hy top aux_sym_4243 aux_sym_1573 O l' aux_sym_7136 aux_sym_10865 aux_sym_8180
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := aux_sym_7136 }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have aux_sym_9684 : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have aux_sym_8863 : ∀ i j, x' i j ∈ O := fun i j => aux_sym_9684 i j ▸ (aux_sym_8180 i).2 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (aux_sym_9684 i _).trans (div_self (aux_sym_8180 i).1)
  have aux_sym_4746 : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, aux_sym_43 φ (hG j), (on i).1.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  obtain ⟨φ', hφ'⟩ : ∃ φ' : A →+* O, O.subtype.comp φ' = φ :=
    ⟨φ.codRestrict O fun c => le _ (forall_mem_range.2 aux_sym_10865) _ (hφ c), RingHom.ext fun _ => rfl⟩
  have ev : ∀ i f, ((eval₂ φ' (fun j => ⟨x' i j, aux_sym_8863 i j⟩) f : O) : L) = eval₂ φ (x' i) f := fun i f =>
    (eval₂_comp_left O.subtype φ' _ f).trans (by rw [hφ']; rfl)
  choose S' ι κ u1 aux_sym_8753 aux_sym_10939 using fun i => aux_sym_10152 N n a b e d A O J φ' G γ (l' i) (fun j => ⟨x' i j, aux_sym_8863 i j⟩) hG can (Subtype.ext (x1 i))
    fun j => Subtype.ext ((ev i _).trans (aux_sym_4746 i j))
  have v1 := fun i => aux_sym_303 (u1 i)
  have v2 := fun i => aux_sym_303 (aux_sym_8753 i)
  simp only [ev] at v1 v2
  have aux_sym_5270 : ∀ u c, D (.inr u) (φ c) = 0 := fun u c => aux_decl_178 _ (forall_mem_range.2 fun i => (hy i).2 u) _ (hφ c)
  have ch := fun i => cc N n a b e d k A L J φ G γ l S (x i) (fun j => D (.inr (i, j))) hG can (on i).1 (on i).2 (fun j => aux_sym_5270 _)
    fun j j' => (aux_sym_4243.dual _ (.inr (i, j'))).trans (by simp)
  have aux_sym_10146 := fun i => (ch i).2.2 (l' i) (S' i) (aux_sym_8180 i).1
  simp only [← hx, ← aux_sym_9684] at aux_sym_10146
  have aux_sym_5207 : (∏ i, eval₂ φ (x' i) (aux_sym_9676 γ (l' i) (S' i))) ^ m ∈ O := pow_mem (prod_mem fun i _ => ev i _ ▸ Subtype.prop _) m
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : I → L, ∀ i, Δ i = (Matrix.of fun j j' => D (.inr (i, j)) (x' i (S' i j'))).det := ⟨_, fun _ => rfl⟩
  simp only [← hΔ] at aux_sym_10146
  have d0 : ∀ i, Δ i ^ a ≠ 0 := fun i => right_ne_zero_of_mul ((aux_sym_10146 i).symm.trans_ne (mul_ne_zero (v1 i).1 (pow_ne_zero _ (aux_sym_8180 i).1)))
  have e1 : ∀ i, eval₂ φ (x i) (aux_sym_9676 γ l S) / x i (l' i) ^ b = eval₂ φ (x' i) (aux_sym_9676 γ (l' i) (S' i)) / Δ i ^ a := fun i =>
    (div_eq_div_iff (pow_ne_zero _ (aux_sym_8180 i).1) (d0 i)).2 (aux_sym_10146 i).symm
  have e2 : g ^ a * (∏ i, eval₂ φ (x i) (aux_sym_9676 γ l S) / x i (l' i) ^ b) ^ m =
      (g / (∏ i, Δ i) ^ m) ^ a * (∏ i, eval₂ φ (x' i) (aux_sym_9676 γ (l' i) (S' i))) ^ m := by
    simp only [e1]
    rw [Finset.prod_div_distrib, Finset.prod_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm a m]
    ring
  rw [e2]
  refine mul_mem ?_ aux_sym_5207
  rcases a.eq_zero_or_pos with a0 | a0
  · have z : ∀ w : L, w ^ a = 1 := fun w => by rw [a0, pow_zero]
    rw [z]
    exact one_mem O
  refine pow_mem ?_ a
  have d1 : ∏ i, Δ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ z => d0 i (by rw [z, zero_pow a0.ne'])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = ∏ i, Δ i := by
    refine (matrix_det_eq_lem_13 _ (fun r v => aux_sym_4243.dual r (.inl v)) fun i j i' j' ne => ?_).trans (Finset.prod_congr rfl fun i _ => (hΔ i).symm)
    have z := (ch i').2.1 (D (.inr (i, j))) (aux_sym_5270 _) fun s => (aux_sym_4243.dual _ (.inr (i', s))).trans (by simp [ne])
    show D (.inr (i, j)) (x' i' (S' i' j')) = 0
    rw [aux_sym_9684, Derivation.leibniz_div, z, z, smul_zero, smul_zero, sub_zero, smul_zero]
  obtain ⟨D', M, m1, aux_sym_1112, aux_sym_9946⟩ := aux_sym_288 D _ (dt.trans_ne d1)
  simp only [dt] at aux_sym_9946
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (aux_sym_14 G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have aux_sym_3055 : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have aux_sym_2416 : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have aux_sym_9490 : ∀ i, (eval₂ φ (x' i) (aux_sym_14 G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := aux_sym_4111 (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (aux_sym_3055.trans (IntermediateField.subset_adjoin k W)) (range_subset_iff.2 fun u => by
      have := div_mem (IntermediateField.subset_adjoin k W (aux_sym_2416 u.1 u.2)) (IntermediateField.subset_adjoin k W (aux_sym_2416 u.1 l))
      rwa [aux_sym_9684, aux_sym_9684, div_div_div_cancel_right₀ (aux_sym_8180 u.1).1, (on u.1).2, div_one] at this)))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine aux_sym_7736 (B := Algebra.adjoin k W) (le W ?_) (aux_sym_5811 k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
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

end aux_sym_7646
