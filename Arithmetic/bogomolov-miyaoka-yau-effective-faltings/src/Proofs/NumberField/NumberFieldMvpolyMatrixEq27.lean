module
public import Proofs.NumberField.NumberFieldPlaceFinrankExists
public import Proofs.NumberField.NumberFieldMvpolyPoly53

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField aux_sym_4157 MvPolynomial

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

private theorem prod_lem_53 {α : Type} {m : ℕ} (μ : α →₀ ℕ) (hμ : Finsupp.weight 1 μ = m) :
    ∃ τ : Fin m → α, ∀ (L : Type) [CommMonoid L] (f : α → L), ∏ i, f (τ i) = μ.prod fun a n => f a ^ n := by
  classical
  obtain ⟨l, h_step_6068⟩ : ∃ l, l = μ.toMultiset.toList := ⟨_, rfl⟩
  have hl : l.length = m := by
    rw [h_step_6068, Multiset.length_toList, Finsupp.card_toMultiset, ← hμ, Finsupp.weight_apply]
    exact Finsupp.sum_congr fun _ _ => by simp
  subst hl
  refine ⟨fun i => l[i.1], fun L _ f => ?_⟩
  rw [Fin.prod_univ_fun_getElem, h_step_6068, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
  simp [Finsupp.prod, Finsupp.count_toMultiset]

private theorem sum_eq_lem_737 {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m r : Type} [Fintype m]
    [Fintype r] (A : Matrix m r F) (g : r → F) (b : m → V) :
    ∑ l, g l • ∑ j, A j l • b j = ∑ j, (A.mulVec g) j • b j := by
  simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

private theorem eq_of_lin_indep_sum_lem {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m : Type} [Fintype m]
    {b : m → V} (hb : LinearIndependent F b) {u v : m → F} (h : ∑ j, u j • b j = ∑ j, v j • b j) : u = v := by
  have := Fintype.linearIndependent_iff.mp hb (u - v) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem aux_sym_7249 {α : Type} [Finite α] {m : ℕ} (e : ∀ o, α → K o) (M : Ω → ℕ)
    (b : ∀ o, Fin (M o) → K o) (T : ∀ o, (Fin m → α) → Fin (M o) → F o) (hT : ∀ o τ j, ht (T o τ j) ≤ H o)
    (h_step_39840 : ∀ o τ, ∏ i, e o (τ i) = ∑ j, T o τ j • b o j) (P : MvPolynomial α (AuxNs2579 F H))
    (hP : P.IsHomogeneous m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ o, ∃ y : Fin (M o) → F o, (∀ j, ht (y j) ≤ C * max 1 (H o)) ∧
      aeval (e o) (P.map (AuxNs2579.aux_sym_42 o)) = ∑ j, y j • b o j := by
  classical
  obtain ⟨C, aux_sym_9176, hC⟩ := AuxNs2579.coeff_le_of_mvpoly_lem_3 P
  choose τ hτ using fun μ : P.support => prod_lem_53 μ.1 (hP (mem_support_iff.mp μ.2))
  set S := P.support.attach
  refine ⟨Real.log S.card + S.card * (C + 1), by positivity, fun o =>
    ⟨fun j => ∑ μ ∈ S, (P.coeff μ.1).1 o * T o (τ μ) j, fun j => ?_, ?_⟩⟩
  · have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    refine (sum_le_of_finset_lem_83 _ _).trans ?_
    have hs : ∑ μ ∈ S, ht ((P.coeff μ.1).1 o * T o (τ μ) j) ≤ ∑ μ ∈ S, (C + 1) * max 1 (H o) :=
      Finset.sum_le_sum fun μ _ => (aux_sym_8418 _ _).trans <| by
        have h1 : ht ((P.coeff μ.1).1 o) ≤ C * max 1 (H o) := by simpa [MvPolynomial.coeff_map] using hC μ.1 o
        linarith [hT o (τ μ) j, le_max_right 1 (H o)]
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hl := Real.log_natCast_nonneg S.card
    nlinarith
  · conv_lhs => rw [P.as_sum, ← Finset.sum_attach]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, AuxNs2579.aux_eq_lem_5229,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← hτ μ, h_step_39840, ← Algebra.smul_def, Finset.smul_sum]
    simp only [smul_smul]

theorem AuxNs2579.aeval_sum_exists_of_mvpoly_lem {α ι : Type} [Finite α] [Fintype ι] {m : ℕ} (e : ∀ o, α → K o)
    (he : ∀ o, AuxNs5886 (F o) m (e o) (H o)) (Φ : ι → MvPolynomial α (AuxNs2579 F H))
    (Ψ : MvPolynomial α (AuxNs2579 F H)) (hΦ : ∀ i, (Φ i).IsHomogeneous m) (hΨ : Ψ.IsHomogeneous m)
    (h : ∀ o, aeval (e o) (Ψ.map (AuxNs2579.aux_sym_42 o)) ∈
      Submodule.span (F o) (Set.range fun i => aeval (e o) ((Φ i).map (AuxNs2579.aux_sym_42 o)))) :
    ∃ c : ι → AuxNs2579 F H, ∀ o, aeval (e o) (Ψ.map (AuxNs2579.aux_sym_42 o)) =
      ∑ i, (c i).1 o • aeval (e o) ((Φ i).map (AuxNs2579.aux_sym_42 o)) := by
  classical
  have aux_sym_7719 : ∀ o, ∃ (M : ℕ) (b : Fin M → K o), LinearIndependent (F o) b ∧ ∀ τ : Fin m → α,
      ∃ T : Fin M → F o, (∀ j, ht (T j) ≤ H o) ∧ ∏ i, e o (τ i) = ∑ j, T j • b j := he
  choose M b hb hT using aux_sym_7719
  choose T h_step_24761 h_step_54640 using hT
  obtain ⟨h_step_18326, h_step_51280, hψ⟩ := aux_sym_7249 e M b T h_step_24761 h_step_54640 Ψ hΨ
  choose h_step_28426 h_step_55909 h_step_18716 using hψ
  choose h_step_34824 h_step_32367 h_step_7858 using fun i => aux_sym_7249 e M b T h_step_24761 h_step_54640 (Φ i) (hΦ i)
  choose h_step_48524 hyΦ h_step_4284 using h_step_7858
  choose aux_sym_2857 h_step_48201 h_step_2826 using fun k : ℕ => number_field_matrix_le_lem_10 (Fin k)
  set D := ∑ k ∈ Finset.range (Fintype.card ι + 1), aux_sym_2857 k
  set aux_sym_7990 := h_step_18326 + ∑ i, h_step_34824 i
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => h_step_48201 k
  have h_step_45533 : 0 ≤ aux_sym_7990 := add_nonneg h_step_51280 (Finset.sum_nonneg fun i _ => h_step_32367 i)
  have h_step_2799 : ∀ o, ∃ c : ι → F o, (∀ i, ht (c i) ≤ D * (aux_sym_7990 * max 1 (H o) + 1)) ∧
      aeval (e o) (Ψ.map (AuxNs2579.aux_sym_42 o)) =
        ∑ i, c i • aeval (e o) ((Φ i).map (AuxNs2579.aux_sym_42 o)) := by
    intro o
    set φ : ι → K o := fun i => aeval (e o) ((Φ i).map (AuxNs2579.aux_sym_42 o))
    obtain ⟨κ, a, ha, h_step_26873, hli⟩ : ∃ (κ : Type) (a : κ → ι), Function.Injective a ∧
        Submodule.span (F o) (Set.range (φ ∘ a)) = Submodule.span (F o) (Set.range φ) ∧
        LinearIndependent (F o) (φ ∘ a) := exists_linearIndependent' (F o) φ
    have : Finite κ := Finite.of_injective a ha
    set k := Nat.card κ
    set h_step_54949 := Finite.equivFin κ
    set a' : Fin k → ι := a ∘ h_step_54949.symm
    have ha' : Function.Injective a' := ha.comp h_step_54949.symm.injective
    have h_step_21558 : LinearIndependent (F o) (φ ∘ a') := hli.comp _ h_step_54949.symm.injective
    have h_step_27437 : Submodule.span (F o) (Set.range (φ ∘ a')) = Submodule.span (F o) (Set.range φ) := by
      rw [← h_step_26873]
      exact congrArg _ (h_step_54949.symm.surjective.range_comp (φ ∘ a))
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (F o)).mp (by rw [h_step_27437]; exact h o)
    set A : Matrix (Fin (M o)) (Fin k) (F o) := Matrix.of fun j l => h_step_48524 (a' l) o j
    have hφA : ∀ l, φ (a' l) = ∑ j, A j l • b o j := fun l => h_step_4284 (a' l) o
    have hA : LinearIndependent (F o) A.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h_step_46096 : A.mulVec g = 0 := by
        funext j
        have := congrFun hg j
        simpa [Matrix.mulVec, dotProduct, Matrix.col, Finset.sum_apply, mul_comm] using this
      refine Fintype.linearIndependent_iff.mp h_step_21558 g ?_
      simp only [Function.comp_apply, hφA]
      rw [sum_eq_lem_737 A g (b o), h_step_46096]
      simp
    have aux_sym_1012 : A.mulVec d = h_step_28426 o := eq_of_lin_indep_sum_lem (hb o) (by
      rw [← sum_eq_lem_737, ← h_step_18716 o, ← hd]
      simp only [Function.comp_apply, hφA])
    have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    have hB0 : 0 ≤ aux_sym_7990 * max 1 (H o) := mul_nonneg h_step_45533 (by linarith)
    have h_step_590 : ∀ j l, ht (A j l) ≤ aux_sym_7990 * max 1 (H o) := fun j l => (hyΦ (a' l) o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le h_step_51280
        (Finset.single_le_sum (fun i _ => h_step_32367 i) (Finset.mem_univ _))) (by linarith))
    have h_step_33460 : ∀ j, ht (h_step_28426 o j) ≤ aux_sym_7990 * max 1 (H o) := fun j => (h_step_55909 o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h_step_32367 i)) (by linarith))
    have h_step_27260 := h_step_2826 k (F o) (Fin (M o)) A (h_step_28426 o) d _ hB0 hA h_step_590 h_step_33460 aux_sym_1012
    have hk : k ≤ Fintype.card ι := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective a ha
    have h_step_19852 : aux_sym_2857 k ≤ D :=
      Finset.single_le_sum (fun k _ => h_step_48201 k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    refine ⟨Function.extend a' d 0, fun i => ?_, ?_⟩
    · by_cases hi : ∃ l, a' l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [ha'.extend_apply]
        exact (h_step_27260 l).trans (mul_le_mul_of_nonneg_right h_step_19852 (by linarith))
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, aux_sym_2091]
        exact mul_nonneg hD0 (by linarith)
    · rw [← hd]
      refine Fintype.sum_of_injective a' ha' _ _ (fun i hi => ?_) fun l => ?_
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_smul]
      · rw [ha'.extend_apply]
        rfl
  choose c hc h_step_12045 using h_step_2799
  refine ⟨fun i => ⟨fun o => c o i, AuxNs2579.aux_iff_lem_47.mpr ⟨D * (aux_sym_7990 + 1), fun o => (hc o i).trans ?_⟩⟩, h_step_12045⟩
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left 1 (H o)) hD0, mul_nonneg hD0 h_step_45533]

end aux_sym_5167.aux_sym_3096
