import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.NumberField.NumberFieldDerivationMvpolyLe4
import Proofs.MvPolynomial.MvpolyFinsetCard18

noncomputable section

namespace aux_sym_5167.AuxNs436

open aux_sym_4157 NumberField Height MvPolynomial Module Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.V.aux_sym_6479.aux_sym_340 aux_sym_5167.V.AuxNs1934
open Fintype (card)

namespace AuxNs6171

open aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxStruct16.MvpolyFinsetNs7 (aux_sym_10023 aux_lem_1031)

theorem aux_iff_lem_2032 {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) :
    aux_sym_6190 e (t ∘ π) ↔ aux_sym_6190 e t := by
  constructor
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π H, fun h => hH (rename_injective _ π.injective (by rw [h, map_zero])),
      aux_sym_10023 π.injective hb, ?_⟩
    rw [aeval_rename]
    exact hz
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π.symm H, fun h => hH (rename_injective _ π.symm.injective (by rw [h, map_zero])),
      aux_sym_10023 π.symm.injective hb, ?_⟩
    have hc : (t ∘ π) ∘ π.symm = t := by
      funext p
      simp
    rw [aeval_rename, hc]
    exact hz

theorem aux_lem_15362 {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) (x : F) :
    aux_sym_9536 e (t ∘ π) x ↔ aux_sym_9536 e t x :=
  ⟨aux_lem_1031 π.symm (fun p => by simp), aux_lem_1031 π fun _ => rfl⟩

theorem aux_sym_6781 {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (h : aux_sym_9536 g y x) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, hz⟩ := h
  have hn : ¬ AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro hi
    apply hH
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply algebraicIndependent_iff.1 hi
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hz
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h1.trans (map_zero _).symm)
  rw [AlgebraicIndependent.option_iff] at hn
  by_contra hx
  exact hn ⟨hy, hx⟩

theorem aux_sym_2550 {K : Type} [Field K] [CharZero K] {S : Set K} {a : K}
    (ha : a ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic (Algebra.adjoin ℚ S) a := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine IsAlgebraic.of_mul (y := s) (mem_nonZeroDivisors_of_ne_zero h0)
      (isAlgebraic_algebraMap (⟨s, hs⟩ : Algebra.adjoin ℚ S)) ?_
    rw [show s * (r / s) = r by field_simp]
    exact isAlgebraic_algebraMap (⟨r, hr⟩ : Algebra.adjoin ℚ S)

variable (X : AuxStruct121) {g : ℕ}

theorem aux_lem_6072 (hS : X.AuxNs32 g) : IsTranscendenceBasis ℚ X.y := by
  refine hS.indep.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩
  have hgen : ∀ x ∈ Set.range (Sum.elim X.c X.w) \ Set.range X.y,
      IsAlgebraic (Algebra.adjoin ℚ (Set.range X.y)) x := by
    rintro _ ⟨⟨l, rfl⟩, -⟩
    cases l with
    | inl k => exact aux_sym_6781 hS.indep (hS.size.1 k)
    | inr l => exact aux_sym_6781 hS.indep (hS.size.2.1 l)
  have ha : a ∈ gen (Sum.elim X.c X.w) := by
    rw [hS.top]
    exact IntermediateField.mem_top
  exact IsAlgebraic.adjoin_of_forall_isAlgebraic hgen (aux_sym_2550 ha)

theorem intermediate_field_lem_20 (hT : IsTranscendenceBasis ℚ X.y) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (aux_sym_271 X) := by
  have h2 : IsTranscendenceBasis ℚ (aux_sym_271 X) := by
    show IsTranscendenceBasis ℚ (X.y ∘ finSumFinEquiv.symm)
    exact (isTranscendenceBasis_equiv _).2 hT
  haveI : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ X.K) := Algebra.IsIntegral.of_finite ℚ _
  exact (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ X.K)).1 h2

theorem intermediate_field_lem_26 (hS : X.AuxNs32 g) : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
  rw [IntermediateField.fg_def]
  refine ⟨Set.range (Sum.elim X.c X.w), Set.finite_range _, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff, ← hS.top]
  exact IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ hx)

theorem intermediate_field_lem (hS : X.AuxNs32 g) : (⊤ : IntermediateField ℚ X.K).FG := by
  rw [IntermediateField.fg_def]
  exact ⟨_, Set.finite_range (Sum.elim X.c X.w), hS.top⟩

theorem eq_zero_of_intermediate_field_derivation_lem_15 (E : Derivation ℚ X.K X.K) {x : X.K} (hx : x ∈ (⊥ : IntermediateField ℚ X.K)) : E x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact E.map_algebraMap q

theorem sum_apply' {ι : Type} (t : Finset ι) (f : ι → Derivation ℚ X.K X.K) (x : X.K) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem lin_indep_lem_56 {n : ℕ} {T : Fin n → X.K} {D : Fin n → Derivation ℚ X.K X.K}
    (h_step_35907 : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent X.K D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrArg (fun d : Derivation ℚ X.K X.K => d (T i)) hc
  simpa [sum_apply', h_step_35907] using this

theorem aux_sym_6621 (hS : X.AuxNs32 g) (k : Fin X.m) : X.c (X.j k) ∈ X.κ := by
  rw [hS.base]
  exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩

theorem aux_eq_lem_3530 (hS : X.AuxNs32 g) (a : Fin X.s) (j : Fin (X.m + X.s)) :
    X.D a (aux_sym_271 X j) = if Fin.natAdd X.m a = j then 1 else 0 := by
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective j
  rcases p with k | b
  · have hc : aux_sym_271 X (finSumFinEquiv (Sum.inl k)) = X.c (X.j k) := by simp [aux_sym_271, AuxStruct121.y]
    rw [hc, X.vertical a _ (aux_sym_6621 X hS k), if_neg]
    intro h
    have h1 := congrArg Fin.val h
    have h2 := k.isLt
    simp at h1
    omega
  · have hc : aux_sym_271 X (finSumFinEquiv (Sum.inr b)) = X.T b := by simp [aux_sym_271, AuxStruct121.y]
    rw [hc, X.dual]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [if_neg hab, if_neg]
      intro h
      apply hab
      have h1 := congrArg Fin.val h
      simp at h1
      exact Fin.ext (by simpa using h1)

def auxDef_11025 : Fin 0 ⊕ Fin (X.m + X.s) ≃ Fin X.m ⊕ Fin X.s :=
  (Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm

theorem aux_eq_lem_11819 (A : AuxNs4166 X) : A.aux_sym_7565.y = X.y ∘ auxDef_11025 X := by
  funext p
  rcases p with i | i
  · exact i.elim0
  · first | rfl | simp [auxDef_11025, coord, AuxStruct121.y]

theorem aux_lem_1432 (hS : X.AuxNs32 g) (p : Fin X.m ⊕ Fin X.s) : aux_sym_9536 g X.y (X.y p) := by
  rcases p with k | a
  · exact hS.size.1 (X.j k)
  · exact hS.size.2.2 a

theorem aux_lem_32629 (A : AuxNs4166 X) (hS : X.AuxNs32 g) : A.aux_sym_7565.AuxNs32 (2 * g) := by
  have hy : ∀ p, A.aux_sym_7565.y p = X.y (auxDef_11025 X p) := fun p => congrFun (aux_eq_lem_11819 X A) p
  have hle : g ≤ 2 * g := by omega
  refine ⟨?_, ?_, ?_, ?_, ⟨fun j => j.elim, fun l => ?_, fun i => ?_⟩⟩
  · rw [aux_eq_lem_11819 X A]
    exact (algebraicIndependent_equiv _).2 hS.indep
  · show (⊥ : IntermediateField ℚ X.K) = IntermediateField.adjoin ℚ (Set.range (Empty.elim : Empty → X.K))
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  · show IntermediateField.adjoin ℚ (Set.range (Sum.elim (Empty.elim : Empty → X.K) (Sum.elim X.c X.w))) = ⊤
    rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
    exact hS.top
  · have := hS.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    show Fintype.card (Fin 0 ⊕ Fin (X.m + X.s)) + Fintype.card Empty + Fintype.card (X.γ ⊕ X.ι) + (X.m + X.s) ≤ 2 * g
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
    omega
  · rcases l with k | l
    · exact aux_lem_1031 _ hy (aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_sym_10705 (hS.size.1 k) hle)
    · exact aux_lem_1031 _ hy (aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_sym_10705 (hS.size.2.1 l) hle)
  · exact aux_lem_1031 _ hy
      (aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_sym_10705 (aux_lem_1432 X hS (finSumFinEquiv.symm i)) hle)

end AuxNs6171

open AuxNs6171 in
theorem aux_lem_30831 : auxDef_11417 := by
  intro h_step_28813 _ vert X g hS
  have hT := aux_lem_6072 X hS
  have hB := intermediate_field_lem_20 X hT
  obtain ⟨D, h_step_12634, h_step_35907⟩ := h_step_28813 X.K ⊥ (X.m + X.s) (aux_sym_271 X) hB
  have h_step_21229 : AuxNs5957.AuxNs1177 ⊥ D (aux_sym_271 X) := ⟨fun i => h_step_12634 i, h_step_35907⟩
  have aux_sym_4200 : ∀ E : Derivation ℚ X.K X.K, E = ∑ j, E (aux_sym_271 X j) • D j :=
    fun E => vert X.K ⊥ _ (aux_sym_271 X) D hB h_step_21229 E fun x hx => eq_zero_of_intermediate_field_derivation_lem_15 X E hx
  let aux_sym_1508 : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K) :=
    Basis.mk (lin_indep_lem_56 X h_step_35907) fun E _ => by
      rw [aux_sym_4200 E]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have aux_sym_2511 : ∀ i, aux_sym_1508 i = D i := fun i => Basis.mk_apply _ _ _
  have h_step_20501 : ∀ a, D (Fin.natAdd X.m a) = X.D a := by
    intro a
    rw [aux_sym_4200 (X.D a)]
    simp only [aux_eq_lem_3530 X hS, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let A : AuxNs4166 X := ⟨aux_sym_1508, hB, intermediate_field_lem_26 X hS, intermediate_field_lem X hS, fun i j => by rw [aux_sym_2511]; exact h_step_35907 i j,
    fun a => by rw [aux_sym_2511]; exact h_step_20501 a⟩
  refine ⟨A, aux_lem_32629 X A hS, hT, fun R _ φ e => ?_⟩
  have hc : φ ∘ A.aux_sym_7565.y = (φ ∘ X.y) ∘ auxDef_11025 X := by rw [aux_eq_lem_11819 X A]; rfl
  rw [hc]
  exact ⟨aux_iff_lem_2032 _ _, aux_lem_15362 _ _⟩

end aux_sym_5167.AuxNs436
