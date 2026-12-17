import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom8

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module Set
open scoped NNReal

namespace IntermediateFieldMvpolyNs42

theorem aux_lem_150 {K E κ τ : Type} [Field K] [Field E] [Algebra K E] {m : ℕ} {y : Fin m → E}
    (hy : AlgebraicIndependent K y) {α : κ → Fin m →₀ ℕ} (hα : Function.Injective α) {e : τ → E}
    (hl : LinearIndependent (adjoin K (range y)) e) {f : E} (aux_sym_1305 : f ≠ 0) :
    LinearIndependent K fun p : κ × τ => (∏ j, y j ^ α p.1 j) * (f * e p.2) := by
  let b : κ → adjoin K (range y) := fun k =>
    ⟨∏ j, y j ^ α k j, prod_mem fun j _ => pow_mem (subset_adjoin K (range y) ⟨j, rfl⟩) _⟩
  have hb : LinearIndependent K b := by
    refine .of_comp (adjoin K (range y)).val.toLinearMap ?_
    convert ((MvPolynomial.basisMonomials (Fin m) K).linearIndependent.map' (MvPolynomial.aeval y).toLinearMap
      (LinearMap.ker_eq_bot.2 hy)).comp α hα using 1
    funext k
    simp [b, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  exact linearIndependent_smul (c := fun i => f * e i) hb (hl.map' (LinearMap.mulLeft (adjoin K (range y)) f)
    (LinearMap.ker_eq_bot.2 (mul_right_injective₀ aux_sym_1305)))

variable (F K E : Type) {M : Type} [Field F] [Field M] [Field K] [Field E] [Algebra F M] [Algebra M E] [Algebra K E]

def U (A : Finset M) (k : ℕ) : Submodule K E := Submodule.span K (algebraMap M E '' aux_sym_10526 F (k • aux_decl_224 id A))

variable {F K E} {A : Finset M}

theorem mul {k l : ℕ} {z z' : E} (hz : z ∈ U F K E A k) (hz' : z' ∈ U F K E A l) : z * z' ∈ U F K E A (k + l) := by
  have := Submodule.mul_mem_mul hz hz'
  rw [U, U, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, by rw [add_nsmul]; exact aux_sym_10526.mul ha hb, map_mul _ _ _⟩

theorem aux_sym_62 (k : ℕ) : (1 : E) ∈ U F K E A k :=
  Submodule.subset_span ⟨1, aux_sym_10526.mono (nsmul_nonneg (le_of_finset_lem_35 _ _) k) aux_sym_10526.aux_sym_62, map_one _⟩

theorem aux_decl_100 {σ : Type} {y : σ → E} (hy : ∀ j, y j ∈ U F K E A 1) (β : σ → ℕ) (s : Finset σ) :
    ∏ j ∈ s, y j ^ β j ∈ U F K E A (∑ j ∈ s, β j) := by
  classical
  have aux_sym_5406 : ∀ j (k : ℕ), y j ^ k ∈ U F K E A k := fun j k => by
    induction k with
    | zero => simpa using aux_sym_62 0
    | succ k h => rw [pow_succ]; exact mul h (hy j)
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_62 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul (aux_sym_5406 _ _) ih

end IntermediateFieldMvpolyNs42

open IntermediateFieldMvpolyNs42 in
theorem aux_lem_12508 : auxDef_2213 := by
  intro hD hI hM F M E _ _ _ _ _ _ _ m W A hW hA hF
  classical
  let y : Fin m → E := fun j => ∑ i ∈ A, W (j, i) * algebraMap M E i
  have hy : AlgebraicIndependent (adjoin F (range W)) y := by
    have := aux_lem_27694 hF.free (range .inl) .inr Sum.inr_injective (by simp)
    rwa [← range_comp] at this
  have hr : range (aux_sym_283 W id fun _ => A) = range W ∪ range y := Sum.elim_range _ _
  obtain ⟨e, he, hl⟩ := (hI F M E _).1 (range W)
    (fun z hz => subset_adjoin _ _ (by rw [hr]; exact .inl hz)) hW.top hF.fin
  have hl' : LinearIndependent (adjoin (adjoin F (range W)) (range y)) e := by
    have : ∀ N : IntermediateField F E, N = adjoin F (range (aux_sym_283 W id fun _ => A)) → LinearIndependent N e := by
      rintro _ rfl
      exact hl
    exact this ((adjoin (adjoin F (range W)) (range y)).restrictScalars F) (by rw [adjoin_adjoin_left, hr])
  choose e₀ he₀ using he
  obtain ⟨c, f, aux_sym_1305, hf⟩ := hD F M A (Finset.univ.image e₀) hA
  refine ⟨c, fun n => (hI F M E (adjoin F (range W))).2 _ _ ?_⟩
  obtain ⟨α, hα, hn⟩ := hM m n
  have hyU : ∀ j, y j ∈ U F (adjoin F (range W)) E A 1 := fun j => sum_mem fun i hi =>
    (U F (adjoin F (range W)) E A 1).smul_mem ⟨W (j, i), subset_adjoin F (range W) ⟨_, rfl⟩⟩
      (Submodule.subset_span ⟨i, by simpa using aux_sym_10526.aux_decl_224 id hi, rfl⟩)
  refine AuxNs346.of_lin_indep_card_lem _ (fun p => ?_) (aux_lem_150 hy hα hl' ((map_ne_zero (algebraMap M E)).2 aux_sym_1305))
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, aux_sym_377])
  have h1 : algebraMap M E f * e p.2 ∈ U F (adjoin F (range W)) E A c := Submodule.subset_span
    ⟨_, ((aux_sym_10526.aux_lem_17425 _ _).1 hf).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ p.2)), by rw [map_mul, ← he₀, id]⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hn p.1)
  have := mul (mul (aux_decl_100 hyU (α p.1) .univ) (aux_sym_62 k)) h1
  rw [mul_one] at this
  have h2 : ∀ n', n' = ∑ j, α p.1 j + k → _ ∈ U F (adjoin F (range W)) E A (n' + c) := fun _ e => e ▸ this
  exact h2 n hk

end aux_sym_5167.AuxNs727.AuxNs266
