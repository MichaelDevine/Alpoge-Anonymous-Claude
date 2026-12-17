module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace69
public import Proofs.Derivation.DerivationMvpolyAlgHom10
public import Proofs.General.AlgHomSubringComapEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3494
open Module MvPolynomial

def derivationRingHomDef_7 {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L) :
    Derivation E L L where
  toFun x := τ.symm (D (τ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    rw [D.map_smul, map_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show τ.symm (D (τ (x * y))) = x * τ.symm (D (τ y)) + y * τ.symm (D (τ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

theorem eq_of_derivation_lem_531 {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (x : L) : derivationRingHomDef_7 τ D x = τ.symm (D (τ x)) := rfl

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aeval_eq_of_mvpoly_alg_hom_lem_5 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem sum_eq_of_derivation_alg_hom_lem (ω : AuxNs3590 ρ) {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (o : Fin (r + 1)) (z : Fin (r + 1) → L) (i : Fin p) :
    ∑ a, lam i a • ω.aux_sym_42 a o (fun l => τ (z l)) D = τ (∑ a, lam i a • ω.aux_sym_42 a o z (derivationRingHomDef_7 τ D)) := by
  simp only [map_sum, map_smul, AuxNs3590.aux_sym_42, map_mul, eq_of_derivation_lem_531, AlgEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (· * D (τ (z l))) (aeval_eq_of_mvpoly_alg_hom_lem_5 ((τ : L →ₐ[E] L).restrictScalars k) z (ω.c a o l))

theorem alg_hom_sum_eq_zero_of_derivation_lem_2 (ω : AuxNs3590 ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k E] [Algebra k L]
    [Algebra E L] [Algebra K L] [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) {h_step_41578 o' : Fin (r + 1)}
    {x : Fin (r + 1) → K} {η : Fin (r + 1) → L}
    (hη : ∀ D : Derivation E L L, (∀ i, ∑ a, lam i a • ω.aux_sym_42 a o' η D =
        ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (η l) = 0))
    (τ : L ≃ₐ[E] L) (hτ : ∀ z, τ (algebraMap K L z) = algebraMap K L z) (D : Derivation E L L) :
    (∀ i, ∑ a, lam i a • ω.aux_sym_42 a o' (fun l => τ (η l)) D =
        ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (τ (η l)) = 0) := by
  have hx : ∀ i, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K L (x l)) D =
      τ (∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K L (x l)) (derivationRingHomDef_7 τ D)) := fun i => by
    have := sum_eq_of_derivation_alg_hom_lem ω lam τ D h_step_41578 (fun l => algebraMap K L (x l)) i
    simp only [hτ] at this
    exact this
  obtain ⟨h1, h2⟩ := hη (derivationRingHomDef_7 τ D)
  refine ⟨fun i => ?_, fun h l => ?_⟩
  · rw [sum_eq_of_derivation_alg_hom_lem ω lam τ D o' η i, h1 i, hx i]
  · have h0 : ∀ i, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K L (x l)) (derivationRingHomDef_7 τ D) = 0 := fun i => by
      have := hx i
      rw [h i] at this
      exact (map_eq_zero_iff _ τ.injective).1 this.symm
    have := h2 h0 l
    rw [eq_of_derivation_lem_531, map_eq_zero_iff _ τ.symm.injective] at this
    exact this

theorem alg_hom_sum_eq_lem (ω : AuxNs3590 ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra E K] [Algebra E L] [Algebra K L] [IsScalarTower k K L] [IsScalarTower E K L] {p : ℕ}
    (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → K) (D : K → K) (D' : L → L)
    (h : ∀ f, D' (algebraMap K L f) = algebraMap K L (D f)) (i : Fin p) :
    algebraMap K L (∑ a, lam i a • ω.aux_sym_42 a o z D) = ∑ a, lam i a • ω.aux_sym_42 a o (fun l => algebraMap K L (z l)) D' := by
  simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E K L,
    AuxNs1690.aux_sym_1622 ω _ o z D D' h]

theorem derivation_alg_hom_lt_lem [CharZero k] (hρ : AuxNs70 ρ) {ω : AuxNs3590 ρ} (G : ω.AuxNs4382)
    (aux_sym_2720 : ω.aux_decl_392) (hIS : AuxNs5615)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    [IsScalarTower k C K]
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) {h_step_41578 : Fin (r + 1)} {x : Fin (r + 1) → K}
    (hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 x v = 0) (c : K)
    {h_step_39265 : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.auxDef_5983 h_step_39265 η)
    (h_step_16440 : ∀ O : ValuationSubring (AlgebraicClosure K), (∀ c, algebraMap E (AlgebraicClosure K) c ∈ O) →
      (∀ l, algebraMap K (AlgebraicClosure K) (x l) ∈ O) → (algebraMap K (AlgebraicClosure K) c)⁻¹ ∈ O →
        ∀ l, η l ∈ O)
    (h_step_15859 : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.aux_sym_42 a h_step_39265 η D =
        ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.auxDef_5983 o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.aux_sym_42 a o' y D') = n • ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 x D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x l ∈ O) → c⁻¹ ∈ O →
        AuxNs5239 ω.Λ O fun l => algebraMap C K (y l) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let L := AlgebraicClosure K
  let K₁ := IntermediateField.adjoin K (Set.range η)
  haveI : FiniteDimensional K K₁ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  haveI : IsScalarTower k K₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let η₁ : Fin (r + 1) → K₁ := fun l => ⟨η l, IntermediateField.subset_adjoin K _ ⟨l, rfl⟩⟩
  have hη₁ : ω.auxDef_5983 h_step_39265 η₁ := by
    refine ⟨hη.1, Subtype.ext (by rw [IntermediateField.coe_one]; exact hη.2.1), fun i => ?_⟩
    have e := aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
    exact (map_eq_zero_iff (algebraMap K₁ L) (algebraMap K₁ L).injective).1 (e.symm.trans (hη.2.2 i))
  obtain ⟨P₁, hP₁⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ hη₁.2.2
    ⟨h_step_39265, hη₁.1, by rw [hη₁.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := AuxNs1690.alg_hom_sum_exists_lem hρ G (C := K) (P₁ : G.AuxStruct13 K₁)
  obtain ⟨o', aux_sym_5154, h_step_15471, h_step_34435⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 hρ (Q : ω.AuxStruct13 K)
  haveI : Nonempty (K₁ →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  have hτ : ∀ σ : K₁ →ₐ[K] L, ∃ τ : L ≃ₐ[E] L, (∀ z : K, τ (algebraMap K L z) = algebraMap K L z) ∧
      ∀ l, σ (η₁ l) = τ (η l) := by
    intro σ
    let τ : L ≃ₐ[K] L := AlgEquiv.ofBijective (σ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
    refine ⟨τ.restrictScalars E, fun z => τ.commutes z, fun l => ?_⟩
    have := σ.liftNormal_commutes L (η₁ l)
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this.symm
  choose τ h_step_48269 h_step_42497 using hτ
  have hconj := fun σ D => alg_hom_sum_eq_zero_of_derivation_lem_2 ω lam h_step_15859 (τ σ) (h_step_48269 σ) D
  have h_step_23195 : ∀ σ : K₁ →ₐ[K] L, (G.map hρ (σ.restrictScalars k) P₁).AuxNs346 fun l => τ σ (η l) := fun σ => by
    have h := G.aux_lem_17408 hρ (σ.restrictScalars k) hP₁
    have e : (fun l => (σ.restrictScalars k) (η₁ l)) = fun l => τ σ (η l) := funext fun l => h_step_42497 σ l
    rwa [e] at h
  have h_step_206 : ∀ σ : K₁ →ₐ[K] L, ω.auxDef_5983 h_step_39265 fun l => τ σ (η l) := fun σ =>
    AuxNs1690.of_alg_hom_lem_196 (((τ σ : L ≃ₐ[E] L) : L →ₐ[E] L).restrictScalars k) hη
  have aux_sym_4336 : ∀ (aux_sym_8582 : Derivation E L L) a, ω.aux_sym_42 a o' (fun l => algebraMap K L (aux_sym_5154 l)) aux_sym_8582 =
      ∑ σ : K₁ →ₐ[K] L, ω.aux_sym_42 a h_step_39265 (fun l => τ σ (η l)) aux_sym_8582 := by
    intro aux_sym_8582 a
    have h1 := G.aux_lem_11449 hρ a (aux_sym_8582.restrictScalars k) (G.aux_lem_17408 hρ (IsScalarTower.toAlgHom k K L) h_step_34435)
      (AuxNs1690.of_alg_hom_lem_196 _ h_step_15471)
    rw [hQ, map_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
    exact G.aux_lem_11449 hρ a (aux_sym_8582.restrictScalars k) (h_step_23195 σ) (h_step_206 σ)
  have hsum : ∀ (aux_sym_8582 : Derivation E L L) i, ∑ a, lam i a • ω.aux_sym_42 a o' (fun l => algebraMap K L (aux_sym_5154 l)) aux_sym_8582 =
      Fintype.card (K₁ →ₐ[K] L) • ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K L (x l)) aux_sym_8582 := by
    intro aux_sym_8582 i
    calc _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.aux_sym_42 a h_step_39265 (fun l => τ σ (η l)) aux_sym_8582 := by
          simp only [aux_sym_4336, Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K L (x l)) aux_sym_8582 :=
          Finset.sum_congr rfl fun σ _ => (hconj σ aux_sym_8582).1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]
  have h_step_32025 : ∀ l, aux_sym_5154 l ∈ (algebraMap C K).range := by
    intro l
    refine hC _ fun v => ?_
    obtain ⟨aux_sym_5601, h_step_14786⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (E := E) (C := K) (K := L) (v.restrictScalars E)
    have hvx : ∀ i, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K L (x l)) aux_sym_5601 = 0 := fun i => by
      rw [← alg_hom_sum_eq_lem ω lam h_step_41578 x v aux_sym_5601 h_step_14786 i, hxv v i, map_zero]
    have aux_sym_1515 : ∀ a, ω.aux_sym_42 a o' aux_sym_5154 v = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← AuxNs1690.aux_sym_1622 ω a o' aux_sym_5154 v aux_sym_5601 h_step_14786, aux_sym_4336 aux_sym_5601 a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ aux_sym_5601).2 hvx l, mul_zero]
    exact aux_sym_2720 K o' aux_sym_5154 h_step_15471 (v.restrictScalars k) aux_sym_1515 l
  choose y hy using h_step_32025
  have h_step_17688 : (fun l => algebraMap C K (y l)) = aux_sym_5154 := funext hy
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', y, Fintype.card_pos, ⟨h_step_15471.1, ?_, fun i => ?_⟩, ?_, ?_⟩
  · exact (algebraMap C K).injective (by rw [map_one, hy]; exact h_step_15471.2.1)
  · have e := aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom k C K) y (ρ i)
    refine (map_eq_zero_iff (algebraMap C K) (algebraMap C K).injective).1 (e.symm.trans ?_)
    exact (congrArg (fun z => aeval z (ρ i)) h_step_17688).trans (h_step_15471.2.2 i)
  · intro D D' h_step_39735 i
    obtain ⟨aux_sym_8582, hDL⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    have e1 : algebraMap C K (∑ a, lam i a • ω.aux_sym_42 a o' y D') =
        ∑ a, lam i a • ω.aux_sym_42 a o' (fun l => algebraMap C K (y l)) D :=
      alg_hom_sum_eq_lem ω lam o' y D' D h_step_39735 i
    rw [e1, h_step_17688, alg_hom_sum_eq_lem ω lam o' aux_sym_5154 D aux_sym_8582 hDL i, hsum aux_sym_8582 i, map_nsmul,
      alg_hom_sum_eq_lem ω lam h_step_41578 x D aux_sym_8582 hDL i]
  · intro O hE h_step_30374 hc
    obtain ⟨O', h_step_27837⟩ := alg_hom_comap_eq_lem_8 (L := L) O
    have hmem : ∀ z : K, z ∈ O → algebraMap K L z ∈ O' := fun z hz => by
      rw [← h_step_27837] at hz
      exact ValuationSubring.mem_comap.1 hz
    obtain ⟨T, hT⟩ := hIS k r ι ρ hρ ω G
    obtain ⟨H, hH⟩ := hT L O' fun t _ => by
      rw [IsScalarTower.algebraMap_apply k K L, IsScalarTower.algebraMap_apply k E K]
      exact hmem _ (hE _)
    have h_step_20 : ∀ σ : K₁ →ₐ[K] L, G.map hρ (σ.restrictScalars k) P₁ ∈ H := by
      intro σ
      refine (hH _ _ (h_step_23195 σ)).2 ⟨h_step_39265, hη.1, ?_, fun l => ?_⟩
      · rw [(h_step_206 σ).2.1]; exact one_ne_zero
      · rw [(h_step_206 σ).2.1, div_one]
        have := h_step_16440 (O'.comap ((τ σ : L →ₐ[E] L) : L →+* L)) (fun c => ?_) (fun l => ?_) ?_ l
        · exact ValuationSubring.mem_comap.1 this
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap E L c) ∈ O'
          rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply E K L]
          exact hmem _ (hE c)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L (x l)) ∈ O'
          rw [h_step_48269]
          exact hmem _ (h_step_30374 l)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L c)⁻¹ ∈ O'
          rw [map_inv₀, h_step_48269, ← map_inv₀]
          exact hmem _ hc
    have h_step_26224 : G.map hρ (IsScalarTower.toAlgHom k K L) Q ∈ H := by
      rw [hQ]
      exact H.sum_mem fun σ _ => h_step_20 σ
    obtain ⟨b, hb, aux_sym_989, hbl⟩ := (hH _ _ (G.aux_lem_17408 hρ _ h_step_34435)).1 h_step_26224
    rw [h_step_17688]
    refine ⟨b, hb, fun h => aux_sym_989 (by simp [h]), fun l => ?_⟩
    have := hbl l
    rw [← h_step_27837, ValuationSubring.mem_comap, map_div₀]
    exact this

end AuxNs3019.AuxNs3294.AuxNs3494
