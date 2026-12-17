module
public import Proofs.NumberField.NumberFieldMvpolyAlgHom21
public import Proofs.MvPolynomial.MvpolyIdealLocalizationEq3
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe15
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1449
open MvPolynomial TensorProduct

variable (S : AuxNs1802) {m n : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
  {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
  {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

section Transfer

private theorem aeval_eq_of_mvpoly_lem_114 {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem aeval_eq_zero_of_mvpoly_lem_39 {q : MvPolynomial (Fin (S.r + 1)) S.E}
    (hq : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, ho⟩ : ∃ o, x o ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  let I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E) :=
    Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : X o * q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    have h_step_1650 : ∀ i, aeval y (σ i) = 0 := fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [map_mul, hq y hy0 h_step_1650, mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have aux_sym_5181 : I ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap]
    exact hx i
  have h := aux_sym_5181 hN
  rw [RingHom.mem_ker] at h
  erw [map_pow, map_mul, aeval_X] at h
  exact (mul_eq_zero.mp (pow_eq_zero_iff'.mp h).1).resolve_left ho

private theorem coeff_aeval_mem_of_mvpoly_lem {A B : Type} [Fintype A] [Fintype B] {T : Type} [CommRing T] [Algebra S.E T]
    (F : MvPolynomial (A ⊕ B) S.E) (v : A → T) (w : B → T) :
    aeval (Sum.elim v w) F =
      ∑ γ ∈ F.support, (∏ a, v a ^ γ (Sum.inl a)) * (F.coeff γ • ∏ b, w b ^ γ (Sum.inr b)) := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Algebra.smul_def]
  ring

private theorem aeval_eq_zero_of_mvpoly_lem_16 {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (hy0 : y ≠ 0)
    (hy : ∀ i, aeval y (σ i) = 0) :
    aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] y l) F = 0 := by
  classical
  let aux_sym_3184 : F.support → L := fun γ => F.coeff γ.1 • ∏ b, y b ^ γ.1 (Sum.inr b)
  let W : Submodule S.E L := Submodule.span S.E (Set.range aux_sym_3184)
  have h_step_50446 : ∀ γ, aux_sym_3184 γ ∈ W := fun γ => Submodule.subset_span ⟨γ, rfl⟩
  have : Module.Finite S.E W := Module.Finite.span_of_finite S.E (Set.finite_range _)
  let aux_sym_2422 := Module.finBasis S.E W
  let lam : F.support → Fin (Module.finrank S.E W) → S.E := fun γ u => aux_sym_2422.repr ⟨aux_sym_3184 γ, h_step_50446 γ⟩ u
  have hrep : ∀ γ, aux_sym_3184 γ = ∑ u, lam γ u • (aux_sym_2422 u : L) := fun γ => by
    have := congrArg Subtype.val (aux_sym_2422.sum_repr ⟨aux_sym_3184 γ, h_step_50446 γ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  let H : Fin (Module.finrank S.E W) → MvPolynomial (Fin (S.r + 1)) S.E := fun u =>
    ∑ γ : F.support, C (lam γ u) * ∏ a, X a ^ γ.1 (Sum.inl a)
  have hH : ∀ u, aeval x (H u) = 0 := by
    intro u
    refine aeval_eq_zero_of_mvpoly_lem_39 S ?_ hx0 hx
    intro a ha0 ha
    have hFa : aeval (Sum.elim (fun l => algebraMap S.E L (a l)) y) F = 0 := by
      have hq : ∀ b : Fin (S.r + 1) → S.E, b ≠ 0 → (∀ i, aeval b (σ i) = 0) →
          aeval b (aeval (Sum.elim (fun l => C (a l)) X) F) = 0 := by
        intro b aux_sym_989 hb
        rw [← AlgHom.comp_apply, comp_aeval]
        have h_step_55675 : (fun s => aeval b (Sum.elim (fun l => C (a l)) X s)) = Sum.elim a b := by
          funext s
          cases s <;> simp
        rw [h_step_55675]
        exact hF a b ha0 aux_sym_989 ha hb
      have := aeval_eq_zero_of_mvpoly_lem_39 S hq hy0 hy
      rw [← AlgHom.comp_apply, comp_aeval] at this
      have h_step_55675 : (fun s => aeval y (Sum.elim (fun l => C (a l)) X s)) =
          Sum.elim (fun l => algebraMap S.E L (a l)) y := by
        funext s
        cases s <;> simp
      rw [h_step_55675] at this
      exact this
    rw [coeff_aeval_mem_of_mvpoly_lem] at hFa
    have hsum : (∑ γ : F.support, (∏ l, a l ^ γ.1 (Sum.inl l)) • (⟨aux_sym_3184 γ, h_step_50446 γ⟩ : W)) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hFa, ← Finset.sum_coe_sort F.support]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Submodule.coe_smul, Algebra.smul_def, map_prod, map_pow, aux_sym_3184]
    have := congrArg (fun w => aux_sym_2422.repr w u) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← this]
    simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, lam]
    exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
  rw [coeff_aeval_mem_of_mvpoly_lem, ← Finset.sum_coe_sort F.support]
  have h_step_12338 : ∀ γ : F.support, (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) *
      (F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b)) =
      ∑ u, (lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (aux_sym_2422 u : L) := by
    intro γ
    have h1 : (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) =
        (∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (1 : L) := by
      have := map_prod (Algebra.TensorProduct.includeLeft : L →ₐ[S.E] L ⊗[S.E] L)
        (fun a => x a ^ γ.1 (Sum.inl a)) Finset.univ
      simp only [Algebra.TensorProduct.includeLeft_apply, map_pow] at this
      exact this.symm
    have h2 : F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b) = (1 : L) ⊗ₜ[S.E] aux_sym_3184 γ := by
      have := map_prod (Algebra.TensorProduct.includeRight : L →ₐ[S.E] L ⊗[S.E] L)
        (fun b => y b ^ γ.1 (Sum.inr b)) Finset.univ
      simp only [Algebra.TensorProduct.includeRight_apply, map_pow] at this
      rw [← this, ← tmul_smul]
    rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hrep, tmul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tmul_smul, smul_tmul']
  simp only [h_step_12338]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← sum_tmul]
  have := hH u
  simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X] at this
  have h0 : ∑ γ : F.support, lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a) = 0 := by
    rw [← this]
    exact Finset.sum_congr rfl fun γ _ => by rw [Algebra.smul_def]
  rw [h0, zero_tmul]

private theorem aeval_of_mvpoly_alg_hom_lem_8 {K2 : Type} [Field K2] [Algebra S.E K2] (i i' : L →ₐ[S.E] K2) {A B : Type}
    (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.productMap i i'
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim (fun l => i (v l)) fun l => i' (w l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.productMap i i'
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) =
      Sum.elim (fun l => i (v l)) fun l => i' (w l) := by
    funext s
    cases s <;> simp
  rw [h]

private theorem aeval_of_mvpoly_lem_25 {A B : Type} (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.lmul' S.E
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim v w) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.lmul' S.E
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) = Sum.elim v w := by
    funext s
    cases s <;> simp
  rw [h]

theorem aeval_eq_zero_lem_17 (hσ : AuxNs70 σ) (aux_sym_5944 : mvpolyAevalDef_22 S σ) {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0)
    (hx : ∀ i, aeval x (σ i) = 0) (i : S.ι) : aeval x (S.ρ i) = 0 := by
  have := aeval_eq_zero_of_mvpoly_lem_39 S (q := map (algebraMap S.k S.E) (S.ρ i)) (fun y hy0 hy => by
    obtain ⟨P, hP⟩ := aux_sym_5944 y hy0 hy
    rw [aeval_map_algebraMap]
    exact AuxNs3590.AuxStruct13.AuxNs346.aeval_lem_2 S.homogeneous hP i) hx0 hx
  rwa [aeval_map_algebraMap] at this

end Transfer

section Laws

private theorem aux_lem_5438 (D : Derivation S.E L L) :
    ∃ (K2 : Type) (_ : Field K2) (_ : Algebra S.k K2) (_ : Algebra S.E K2) (_ : IsScalarTower S.k S.E K2)
      (i i' : L →ₐ[S.E] K2) (D' : Derivation S.E K2 K2), Function.Injective (Algebra.TensorProduct.productMap i i') ∧
        (∀ a, D' (i a) = i (D a)) ∧ ∀ c, D' (i' c) = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K2, _, _, _, _, i, i', hi⟩ := AuxNs6160.alg_hom_exists_lem_8 S.k S.E L L
  obtain ⟨D', h1, h2⟩ := AuxNs4208.derivation_eq_of_alg_hom_lem_2 i i' hi D 0
  exact ⟨K2, inferInstance, inferInstance, inferInstance, inferInstance, i, i', D', hi, h1, fun c => by
    rw [h2, Derivation.zero_apply, map_zero]⟩

private def mvpolyAevalSumDef_13 (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L) (D : L → L) :
    L :=
  ∑ m, aeval x (aux_decl_431 (pderiv (Sum.inl m) p)) * D (x m)

private theorem aeval_of_mvpoly_lem_94 (lam : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (o i : Fin (S.r + 1)) (x : Fin (S.r + 1) → L) (D : L → L) :
    mvpolyAevalSumDef_3 lam o i x D =
      aeval x (aux_decl_431 (lam o)) * mvpolyAevalSumDef_13 S (lam i) x D - aeval x (aux_decl_431 (lam i)) * mvpolyAevalSumDef_13 S (lam o) x D := by
  simp only [mvpolyAevalSumDef_3, mvpolyDef_99, mvpolyAevalSumDef_13, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem mvpoly_alg_hom_eq_lem_73 (p q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L)
    (D : L → L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) (map (algebraMap S.k S.E) p * map (algebraMap S.k S.E) q)) *
        D (x m) = aeval x (aux_decl_431 p) * mvpolyAevalSumDef_13 S q x D + aeval x (aux_decl_431 q) * mvpolyAevalSumDef_13 S p x D := by
  simp only [Derivation.leibniz, pderiv_map, smul_eq_mul, map_add, map_mul, aeval_map_algebraMap, mvpolyAevalSumDef_13,
    ← aeval_eq_of_mvpoly_lem_111, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem alg_hom_aeval_eq_lem_13 (hσ : AuxNs70 σ) (aux_sym_5944 : mvpolyAevalDef_22 S σ) (hL : mvpolyAevalDef_47 S σ law)
    {e : Fin (S.r + 1) → S.E} {h_step_41578 : Fin (S.r + 1)} (he : (0 : S.G.AuxStruct13 S.E).AuxNs346 e) (he₀ : e h_step_41578 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (j : Fin n) (l : Fin (S.r + 1)) :
    aeval x (aux_decl_431 (law j l)) = algebraMap S.E L (e l) * aeval x (aux_decl_431 (law j h_step_41578)) := by
  have := aeval_eq_zero_of_mvpoly_lem_39 S (q := map (algebraMap S.k S.E) (aux_decl_431 (law j l)) -
    C (e l) * map (algebraMap S.k S.E) (aux_decl_431 (law j h_step_41578))) ?_ hx0 hx
  · rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, sub_eq_zero] at this
    exact this
  · intro y hy0 hy
    obtain ⟨P, hP⟩ := aux_sym_5944 y hy0 hy
    have h_step_20619 : P.aux_sym_7508 σ := (AuxNs3590.AuxStruct13.AuxNs346.aux_sym_7477 hσ hP).2 hy
    obtain ⟨-, hs⟩ := hL P P y y h_step_20619 h_step_20619 hP hP
    rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, aeval_eq_of_mvpoly_lem_111, aeval_eq_of_mvpoly_lem_111,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hz : ∀ l', aeval (Sum.elim y y) (law j l') = 0
    · rw [hz l, hz h_step_41578, mul_zero, sub_zero]
    · push Not at hz
      obtain ⟨l1, aux_sym_2961⟩ := hz
      have h0 := hs j l1 aux_sym_2961
      rw [sub_self] at h0
      obtain ⟨u, -, hu⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 he h0
      have h1 := congrFun hu l
      have h2 := congrFun hu h_step_41578
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, he₀]
      ring

private theorem mvpoly_aeval_eq_zero_of_derivation_lem_3 {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) F) * D (x m) = 0 := by
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, aux_sym_8433⟩ := aux_lem_5438 S D
  have hT := aeval_eq_zero_of_mvpoly_lem_16 S hF hx0 hx hx0 hx
  have hK : aeval (Sum.elim (fun l => i (x l)) fun l => i' (x l)) F = 0 := by
    rw [← aeval_of_mvpoly_alg_hom_lem_8 S i i', hT, map_zero]
  have h_step_41128 := congrArg D' hK
  rw [IntermediateFieldDerivationNs38.aeval_lem, map_zero, Fintype.sum_sum_type] at h_step_41128
  simp only [Sum.elim_inl, Sum.elim_inr, hD1, aux_sym_8433, smul_zero, smul_eq_mul, mul_zero, Finset.sum_const_zero,
    add_zero] at h_step_41128
  let tt : L ⊗[S.E] L := ∑ m, aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
    (pderiv (Sum.inl m) F) * (D (x m) ⊗ₜ[S.E] (1 : L))
  have h_step_36891 : Algebra.TensorProduct.productMap i i' tt = 0 := by
    simp only [tt, map_sum, map_mul, aeval_of_mvpoly_alg_hom_lem_8, Algebra.TensorProduct.productMap_apply_tmul, map_one,
      mul_one]
    exact h_step_41128
  have h0 : tt = 0 := hi (h_step_36891.trans (map_zero _).symm)
  have := congrArg (Algebra.TensorProduct.lmul' S.E) h0
  simp only [tt, map_sum, map_mul, aeval_of_mvpoly_lem_25, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, map_zero] at this
  exact this

end Laws

theorem alg_hom_aeval_of_derivation_lem_5 (hΛ : ∀ b, S.ω.Λ b = ∅) (hσ : AuxNs70 σ) (aux_sym_5944 : mvpolyAevalDef_22 S σ) (hL : mvpolyAevalDef_47 S σ law)
    {e : Fin (S.r + 1) → S.E} {h_step_41578 : Fin (S.r + 1)} (he : (0 : S.G.AuxStruct13 S.E).AuxNs346 e) (he₀ : e h_step_41578 = 1)
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (hxo : x o = 1) (hx : ∀ i, aeval x (σ i) = 0)
    (D : Derivation S.E L L) (j : Fin n) (a : Fin S.ω.g) :
    aeval x (aux_decl_431 (law j h_step_41578)) ^ 2 * S.ω.aux_sym_42 a o x D =
      ∑ i, algebraMap S.E L (aeval e (S.ω.c a h_step_41578 i)) * mvpolyAevalSumDef_3 (law j) h_step_41578 i x D := by
  classical
  have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
  set g := aeval x (aux_decl_431 (law j h_step_41578)) with h_step_39327
  have aux_sym_6910 : ∀ l, aeval x (aux_decl_431 (law j l)) = algebraMap S.E L (e l) * g := fun l =>
    alg_hom_aeval_eq_lem_13 S hσ aux_sym_5944 hL he he₀ hx0 hx j l
  have hqv : ∀ l, mvpolyAevalSumDef_3 (law j) h_step_41578 l x D =
      g * (mvpolyAevalSumDef_13 S (law j l) x D - algebraMap S.E L (e l) * mvpolyAevalSumDef_13 S (law j h_step_41578) x D) := fun l => by
    rw [aeval_of_mvpoly_lem_94, aux_sym_6910 l, ← h_step_39327]
    ring
  by_cases hg : g = 0
  · simp only [hqv, hg]
    simp
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, aux_sym_8433⟩ := aux_lem_5438 S D
  obtain ⟨Z, h_step_35724⟩ : ∃ Z : Fin (S.r + 1) → L ⊗[S.E] L, Z = fun l =>
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (map (algebraMap S.k S.E) (law j l)) := ⟨_, rfl⟩
  obtain ⟨v, h_step_50439⟩ : ∃ v : Fin (S.r + 1) → K2, v = fun l => i (x l) := ⟨_, rfl⟩
  obtain ⟨v', h_step_45659⟩ : ∃ v' : Fin (S.r + 1) → K2, v' = fun l => i' (x l) := ⟨_, rfl⟩
  obtain ⟨z, h_step_16160⟩ : ∃ z : Fin (S.r + 1) → K2, z = fun l => Algebra.TensorProduct.productMap i i' (Z l) :=
    ⟨_, rfl⟩
  have hz : ∀ l, z l = aeval (Sum.elim v v') (law j l) := fun l => by
    rw [h_step_16160, h_step_35724, h_step_50439, h_step_45659]
    show Algebra.TensorProduct.productMap i i' (aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L))
      fun l => (1 : L) ⊗ₜ[S.E] x l) (map (algebraMap S.k S.E) (law j l))) = _
    rw [aeval_of_mvpoly_alg_hom_lem_8 S i i' x x, aeval_map_algebraMap]
  have h_step_25268 : ∀ l, aeval v (S.ρ l) = 0 := fun l => by
    have := congrArg (i.restrictScalars S.k) (aeval_eq_zero_lem_17 S hσ aux_sym_5944 hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [h_step_50439]
    exact this
  have h_step_16319 : ∀ l, aeval v' (S.ρ l) = 0 := fun l => by
    have := congrArg (i'.restrictScalars S.k) (aeval_eq_zero_lem_17 S hσ aux_sym_5944 hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [h_step_45659]
    exact this
  have hvo : v o = 1 := by simp [h_step_50439, hxo]
  have h_step_39901 : v' o = 1 := by simp [h_step_45659, hxo]
  obtain ⟨aux_sym_3628, h_step_26073⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 S.homogeneous h_step_25268 ⟨o, hΛ o, by rw [hvo]; exact one_ne_zero⟩
  obtain ⟨aux_sym_3604, h_step_40429⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 S.homogeneous h_step_16319 ⟨o, hΛ o, by rw [h_step_39901]; exact one_ne_zero⟩
  have h_step_49849 : z h_step_41578 ≠ 0 := by
    intro h0
    apply hg
    have h1 : Z h_step_41578 = 0 := hi ((congrFun h_step_16160 h_step_41578).symm.trans h0 |>.trans (map_zero _).symm)
    have := congrArg (Algebra.TensorProduct.lmul' S.E) h1
    rw [h_step_35724, map_zero] at this
    beta_reduce at this
    rw [aeval_of_mvpoly_lem_25, aeval_map_algebraMap] at this
    rw [h_step_39327, aeval_eq_of_mvpoly_lem_111]
    exact this
  obtain ⟨j', l', hjl⟩ := S.G.complete K2 aux_sym_3628 aux_sym_3604 v v' h_step_26073 h_step_40429
  let w : Fin (S.r + 1) → K2 := fun l => aeval (Sum.elim v v') (S.G.law j' l)
  have hw : ((S.G.group K2).sub aux_sym_3628 aux_sym_3604).AuxNs346 w := S.G.sound K2 aux_sym_3628 aux_sym_3604 v v' h_step_26073 h_step_40429 j' l' hjl
  have aux_sym_2099 : ∀ a b, z a * w b = z b * w a := by
    intro a b
    let N : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
      map (algebraMap S.k S.E) (law j a) * map (algebraMap S.k S.E) (S.G.law j' b) -
        map (algebraMap S.k S.E) (law j b) * map (algebraMap S.k S.E) (S.G.law j' a)
    have hN : ∀ a0 aux_sym_3389 : Fin (S.r + 1) → S.E, a0 ≠ 0 → aux_sym_3389 ≠ 0 → (∀ i, aeval a0 (σ i) = 0) →
        (∀ i, aeval aux_sym_3389 (σ i) = 0) → aeval (Sum.elim a0 aux_sym_3389) N = 0 := by
      intro a0 aux_sym_3389 ha0 aux_sym_989 ha hb
      obtain ⟨P, hP⟩ := aux_sym_5944 a0 ha0 ha
      obtain ⟨Q, hQ⟩ := aux_sym_5944 aux_sym_3389 aux_sym_989 hb
      obtain ⟨-, hs⟩ := hL P Q a0 aux_sym_3389 ((AuxNs3590.AuxStruct13.AuxNs346.aux_sym_7477 hσ hP).2 ha)
        ((AuxNs3590.AuxStruct13.AuxNs346.aux_sym_7477 hσ hQ).2 hb) hP hQ
      simp only [N, map_sub, map_mul, aeval_map_algebraMap]
      by_cases aux_sym_10234 : ∀ l, aeval (Sum.elim a0 aux_sym_3389) (law j l) = 0
      · rw [aux_sym_10234 a, aux_sym_10234 b]
        ring
      by_cases hz2 : ∀ l, aeval (Sum.elim a0 aux_sym_3389) (S.G.law j' l) = 0
      · rw [hz2 a, hz2 b]
        ring
      push Not at aux_sym_10234 hz2
      obtain ⟨l1, aux_sym_2961⟩ := aux_sym_10234
      obtain ⟨aux_sym_1247, aux_sym_7560⟩ := hz2
      obtain ⟨u, -, hu⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 (hs j l1 aux_sym_2961) (S.G.sound S.E P Q a0 aux_sym_3389 hP hQ j' aux_sym_1247 aux_sym_7560)
      have h1 := congrFun hu a
      have h2 := congrFun hu b
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]
      ring
    have hT := aeval_eq_zero_of_mvpoly_lem_16 S hN hx0 hx hx0 hx
    have hK := congrArg (Algebra.TensorProduct.productMap i i') hT
    rw [aeval_of_mvpoly_alg_hom_lem_8, map_zero] at hK
    simp only [N, map_sub, map_mul, aeval_map_algebraMap] at hK
    rw [hz a, hz b]
    rw [← h_step_50439, ← h_step_45659] at hK
    exact sub_eq_zero.mp hK
  have hwo : w h_step_41578 ≠ 0 := by
    intro h0
    apply hw.aux_sym_356
    funext b
    have := aux_sym_2099 h_step_41578 b
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left h_step_49849
  let aux_sym_2648 : Fin (S.r + 1) → K2 := fun l => z l / z h_step_41578
  have h_step_24346 : aux_sym_2648 = (w h_step_41578)⁻¹ • w := funext fun l => by
    simp only [aux_sym_2648, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_iff h_step_49849]
    have := aux_sym_2099 h_step_41578 l
    field_simp
    linear_combination -this
  have h_step_20032 : ((S.G.group K2).sub aux_sym_3628 aux_sym_3604).AuxNs346 aux_sym_2648 := by
    rw [h_step_24346]
    exact hw.smul (inv_ne_zero hwo)
  have h_step_33926 : S.ω.auxDef_5983 h_step_41578 aux_sym_2648 := ⟨hΛ h_step_41578, div_self h_step_49849, AuxNs3590.AuxStruct13.AuxNs346.aeval_lem_2 S.homogeneous h_step_20032⟩
  have h_step_22665 : S.ω.auxDef_5983 o v := ⟨hΛ o, hvo, h_step_25268⟩
  have h_step_24366 : S.ω.auxDef_5983 o v' := ⟨hΛ o, h_step_39901, h_step_16319⟩
  let D2 : Derivation S.k K2 K2 := D'.restrictScalars S.k
  have aux_sym_4336 := (AuxNs3590.AuxNs4382.aux_sym_198 S.G S.homogeneous a D2).map_sub aux_sym_3628 aux_sym_3604
  rw [AuxNs3590.AuxNs4382.aux_lem_11449 S.G S.homogeneous a D2 h_step_26073 h_step_22665,
    AuxNs3590.AuxNs4382.aux_lem_11449 S.G S.homogeneous a D2 h_step_40429 h_step_24366] at aux_sym_4336
  erw [AuxNs3590.AuxNs4382.aux_lem_11449 S.G S.homogeneous a D2 h_step_20032 h_step_33926] at aux_sym_4336
  have h_step_24439 : S.ω.aux_sym_42 a o v' D2 = 0 := by
    unfold AuxNs3590.aux_sym_42
    refine Finset.sum_eq_zero fun l _ => ?_
    show aeval v' (S.ω.c a o l) * D' (v' l) = 0
    simp only [h_step_45659, aux_sym_8433, mul_zero]
  have hcomm : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = i (aeval x q) := fun q => by
    have := (AlgHom.comp_apply (i.restrictScalars S.k) (aeval x) q).symm
    rw [comp_aeval] at this
    rw [h_step_50439]
    exact this.symm
  have h_step_45863 : S.ω.aux_sym_42 a o v D2 = i (S.ω.aux_sym_42 a o x D) := by
    unfold AuxNs3590.aux_sym_42
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show aeval v (S.ω.c a o l) * D' (v l) = _
    rw [hcomm, map_mul]
    congr 1
    simp only [h_step_50439, hD1]
  rw [h_step_24439, sub_zero, h_step_45863] at aux_sym_4336
  set ζ := z h_step_41578 with hζ
  have h_step_36722 : aux_sym_2648 = ζ⁻¹ • z := funext fun l => by
    simp only [aux_sym_2648, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, hζ]
  have aux_sym_2947 : ζ ^ (S.ω.M + 2) * i (S.ω.aux_sym_42 a o x D) =
      ∑ l, aeval z (S.ω.c a h_step_41578 l) * (ζ * D' (z l) - z l * D' ζ) := by
    rw [← aux_sym_4336]
    unfold AuxNs3590.aux_sym_42
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show ζ ^ (S.ω.M + 2) * (aeval aux_sym_2648 (S.ω.c a h_step_41578 l) * D' (aux_sym_2648 l)) = _
    have hA : aeval aux_sym_2648 (S.ω.c a h_step_41578 l) = (ζ⁻¹) ^ S.ω.M * aeval z (S.ω.c a h_step_41578 l) := by
      rw [h_step_36722, aeval_eq_of_mvpoly_lem_114 (S.ω.homogeneous a h_step_41578 l)]
    have hC : aux_sym_2648 l * ζ = z l := div_mul_cancel₀ (z l) h_step_49849
    have hB : ζ * D' (aux_sym_2648 l) = D' (z l) - aux_sym_2648 l * D' ζ := by
      have h := D'.leibniz (aux_sym_2648 l) ζ
      rw [hC, smul_eq_mul, smul_eq_mul] at h
      rw [h]
      ring
    have hP : ζ ^ (S.ω.M + 2) * (ζ⁻¹) ^ S.ω.M = ζ ^ 2 := by
      rw [pow_add, mul_comm (ζ ^ S.ω.M), mul_assoc, ← mul_pow, mul_inv_cancel₀ h_step_49849, one_pow, mul_one]
    linear_combination (ζ ^ (S.ω.M + 2) * D' (aux_sym_2648 l)) * hA + (aeval z (S.ω.c a h_step_41578 l) * D' (aux_sym_2648 l)) * hP +
      (aeval z (S.ω.c a h_step_41578 l) * ζ) * hB - (aeval z (S.ω.c a h_step_41578 l) * D' ζ) * hC
  rw [hζ] at aux_sym_2947
  obtain ⟨aux_sym_10454, h_step_47083⟩ : ∃ aux_sym_10454 : Fin (S.r + 1) → L ⊗[S.E] L, aux_sym_10454 = fun l => ∑ m,
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (pderiv (Sum.inl m) (map (algebraMap S.k S.E) (law j l))) * (D (x m) ⊗ₜ[S.E] (1 : L)) := ⟨_, rfl⟩
  have aux_sym_8274 : ∀ l, Algebra.TensorProduct.productMap i i' (aux_sym_10454 l) = D' (z l) := fun l => by
    rw [hz l, (aeval_map_algebraMap S.E _ _).symm, IntermediateFieldDerivationNs38.aeval_lem, Fintype.sum_sum_type, h_step_47083]
    simp only [Sum.elim_inl, Sum.elim_inr, h_step_50439, h_step_45659, hD1, aux_sym_8433, smul_zero, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero, map_sum, map_mul, aeval_of_mvpoly_alg_hom_lem_8,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  have h_step_11364 : ∀ l, Algebra.TensorProduct.productMap i i' (Z l) = z l := fun l => by rw [h_step_16160]
  have h_step_8071 : ∀ l, Algebra.TensorProduct.productMap i i' (aeval Z (map (algebraMap S.k S.E) (S.ω.c a h_step_41578 l))) =
      aeval z (S.ω.c a h_step_41578 l) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap, h_step_16160]
  have aux_sym_1515 : Algebra.TensorProduct.productMap i i' (S.ω.aux_sym_42 a o x D ⊗ₜ[S.E] (1 : L)) =
      i (S.ω.aux_sym_42 a o x D) := by
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  obtain ⟨aux_sym_7788, h_step_23726⟩ : ∃ aux_sym_7788 : L ⊗[S.E] L, aux_sym_7788 = Z h_step_41578 ^ (S.ω.M + 2) * (S.ω.aux_sym_42 a o x D ⊗ₜ[S.E] (1 : L)) -
      ∑ l, aeval Z (map (algebraMap S.k S.E) (S.ω.c a h_step_41578 l)) * (Z h_step_41578 * aux_sym_10454 l - Z l * aux_sym_10454 h_step_41578) := ⟨_, rfl⟩
  have aux_sym_4786 : aux_sym_7788 = 0 := by
    apply hi
    rw [map_zero, h_step_23726, map_sub, map_mul, map_pow, map_sum, aux_sym_1515, h_step_11364]
    simp only [map_mul, map_sub, h_step_8071, aux_sym_8274, h_step_11364]
    linear_combination aux_sym_2947
  have h_step_52480 : ∀ l, Algebra.TensorProduct.lmul' S.E (Z l) = algebraMap S.E L (e l) * g := fun l => by
    rw [h_step_35724]
    beta_reduce
    rw [aeval_of_mvpoly_lem_25, aeval_map_algebraMap, ← aeval_eq_of_mvpoly_lem_111, aux_sym_6910 l]
  have h_step_18876 : ∀ l, Algebra.TensorProduct.lmul' S.E (aux_sym_10454 l) = mvpolyAevalSumDef_13 S (law j l) x D := fun l => by
    rw [h_step_47083]
    beta_reduce
    rw [map_sum]
    unfold mvpolyAevalSumDef_13
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, aeval_of_mvpoly_lem_25, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, pderiv_map, aeval_map_algebraMap,
      aeval_eq_of_mvpoly_lem_111]
  have hcx : ∀ l, Algebra.TensorProduct.lmul' S.E (aeval Z (map (algebraMap S.k S.E) (S.ω.c a h_step_41578 l))) =
      g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a h_step_41578 l)) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap]
    simp only [h_step_52480]
    rw [show (fun l => algebraMap S.E L (e l) * g) = g • (algebraMap S.E L ∘ e) from
      funext fun l => by simp [mul_comm], aeval_eq_of_mvpoly_lem_114 (S.ω.homogeneous a h_step_41578 l),
      aeval_algebraMap_apply L e]
  have aux_sym_9303 : Algebra.TensorProduct.lmul' S.E aux_sym_7788 = g ^ (S.ω.M + 2) * S.ω.aux_sym_42 a o x D -
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a h_step_41578 l))) *
        (g * mvpolyAevalSumDef_13 S (law j l) x D - (algebraMap S.E L (e l) * g) * mvpolyAevalSumDef_13 S (law j h_step_41578) x D) := by
    rw [h_step_23726, map_sub, map_mul, map_pow, map_sum, h_step_52480, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, he₀,
      map_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hcx, map_sub, map_mul, map_mul, h_step_52480, h_step_52480, h_step_18876, h_step_18876, he₀, map_one, one_mul]
  have hfin := aux_sym_9303.symm.trans ((congrArg (Algebra.TensorProduct.lmul' S.E) aux_sym_4786).trans (map_zero _))
  simp only [hqv]
  apply mul_left_cancel₀ (pow_ne_zero S.ω.M hg)
  rw [Finset.mul_sum]
  have hsum : ∑ l, g ^ S.ω.M * (algebraMap S.E L (aeval e (S.ω.c a h_step_41578 l)) *
      (g * (mvpolyAevalSumDef_13 S (law j l) x D - algebraMap S.E L (e l) * mvpolyAevalSumDef_13 S (law j h_step_41578) x D))) =
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a h_step_41578 l))) *
        (g * mvpolyAevalSumDef_13 S (law j l) x D - (algebraMap S.E L (e l) * g) * mvpolyAevalSumDef_13 S (law j h_step_41578) x D) :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  linear_combination hfin

theorem aeval_of_derivation_lem (hσ : AuxNs70 σ) (aux_sym_5944 : mvpolyAevalDef_22 S σ) (hL : mvpolyAevalDef_47 S σ law)
    {e : Fin (S.r + 1) → S.E} {h_step_41578 : Fin (S.r + 1)} (he : (0 : S.G.AuxStruct13 S.E).AuxNs346 e) (he₀ : e h_step_41578 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) (j j' : Fin n)
    (i : Fin (S.r + 1)) :
    aeval x (aux_decl_431 (law j' h_step_41578)) ^ 2 * mvpolyAevalSumDef_3 (law j) h_step_41578 i x D =
      aeval x (aux_decl_431 (law j h_step_41578)) ^ 2 * mvpolyAevalSumDef_3 (law j') h_step_41578 i x D := by
  let M : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) (law j i) * map (algebraMap S.k S.E) (law j' h_step_41578) -
      map (algebraMap S.k S.E) (law j' i) * map (algebraMap S.k S.E) (law j h_step_41578)
  have hM : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) M = 0 := by
    intro a b ha0 aux_sym_989 ha hb
    obtain ⟨P, hP⟩ := aux_sym_5944 a ha0 ha
    obtain ⟨Q, hQ⟩ := aux_sym_5944 b aux_sym_989 hb
    obtain ⟨-, hs⟩ := hL P Q a b ((AuxNs3590.AuxStruct13.AuxNs346.aux_sym_7477 hσ hP).2 ha) ((AuxNs3590.AuxStruct13.AuxNs346.aux_sym_7477 hσ hQ).2 hb)
      hP hQ
    simp only [M, map_sub, map_mul, aeval_map_algebraMap]
    by_cases hz : ∀ l, aeval (Sum.elim a b) (law j l) = 0
    · rw [hz i, hz h_step_41578]
      ring
    by_cases hz' : ∀ l, aeval (Sum.elim a b) (law j' l) = 0
    · rw [hz' i, hz' h_step_41578]
      ring
    push Not at hz hz'
    obtain ⟨l1, aux_sym_2961⟩ := hz
    obtain ⟨aux_sym_1247, aux_sym_7560⟩ := hz'
    obtain ⟨u, -, hu⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 (hs j l1 aux_sym_2961) (hs j' aux_sym_1247 aux_sym_7560)
    have h1 := congrFun hu i
    have h2 := congrFun hu h_step_41578
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
    ring
  have hd := mvpoly_aeval_eq_zero_of_derivation_lem_3 S hM hx0 hx D
  simp only [M, map_sub, Finset.sum_sub_distrib, sub_mul] at hd
  rw [mvpoly_alg_hom_eq_lem_73, mvpoly_alg_hom_eq_lem_73] at hd
  rw [aeval_of_mvpoly_lem_94, aeval_of_mvpoly_lem_94, alg_hom_aeval_eq_lem_13 S hσ aux_sym_5944 hL he he₀ hx0 hx j i,
    alg_hom_aeval_eq_lem_13 S hσ aux_sym_5944 hL he he₀ hx0 hx j' i]
  rw [alg_hom_aeval_eq_lem_13 S hσ aux_sym_5944 hL he he₀ hx0 hx j i, alg_hom_aeval_eq_lem_13 S hσ aux_sym_5944 hL he he₀ hx0 hx j' i] at hd
  linear_combination (aeval x (aux_decl_431 (law j h_step_41578)) * aeval x (aux_decl_431 (law j' h_step_41578))) * hd

end AuxNs3019.AuxNs3294.AuxNs1449
