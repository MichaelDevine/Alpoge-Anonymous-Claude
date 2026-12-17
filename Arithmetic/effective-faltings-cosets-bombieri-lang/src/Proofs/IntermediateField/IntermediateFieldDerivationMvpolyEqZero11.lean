module
public import Proofs.Derivation.DerivationMvpolyAlgHom12

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs828
open MvPolynomial

private theorem derivation_sum_eq_zero_of_mvpoly_lem {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : AuxNs70 ρ) {ω : AuxNs3590 ρ} (G : ω.AuxNs4382)
    (aux_sym_2720 : ω.aux_decl_392) {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
    [IsScalarTower k E K] {p : ℕ} (lam : Fin p → Fin ω.g → E) {h_step_41578 : Fin (r + 1)} {x : Fin (r + 1) → K}
    {h_step_39265 : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.auxDef_5983 h_step_39265 η)
    (h_step_15859 : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.aux_sym_42 a h_step_39265 η D =
        ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → K) (Q : G.AuxStruct13 K), 0 < n ∧ ω.auxDef_5983 o' y ∧ Q.AuxNs346 y ∧
      (∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.aux_sym_42 a o' y D = n • ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 x D) ∧
      ∀ D : Derivation E K K, (∀ i, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 x D = 0) → ∀ l, D (y l) = 0 := by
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
    have e := AuxNs3494.aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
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
  have hconj := fun σ D => AuxNs3494.alg_hom_sum_eq_zero_of_derivation_lem_2 ω lam h_step_15859 (τ σ) (h_step_48269 σ) D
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
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', aux_sym_5154, Q, Fintype.card_pos, h_step_15471, h_step_34435, fun D i => ?_, fun D hD l => ?_⟩
  · obtain ⟨aux_sym_8582, hDL⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    rw [AuxNs3494.alg_hom_sum_eq_lem ω lam o' aux_sym_5154 D aux_sym_8582 hDL i, hsum aux_sym_8582 i, map_nsmul,
      AuxNs3494.alg_hom_sum_eq_lem ω lam h_step_41578 x D aux_sym_8582 hDL i]
  · obtain ⟨aux_sym_8582, hDL⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (E := E) (C := K) (K := L) D
    have hvx : ∀ i, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (fun l => algebraMap K L (x l)) aux_sym_8582 = 0 := fun i => by
      rw [← AuxNs3494.alg_hom_sum_eq_lem ω lam h_step_41578 x D aux_sym_8582 hDL i, hD i, map_zero]
    have aux_sym_1515 : ∀ a, ω.aux_sym_42 a o' aux_sym_5154 D = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← AuxNs1690.aux_sym_1622 ω a o' aux_sym_5154 D aux_sym_8582 hDL, aux_sym_4336 aux_sym_8582 a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ aux_sym_8582).2 hvx l, mul_zero]
    exact aux_sym_2720 K o' aux_sym_5154 h_step_15471 (D.restrictScalars k) aux_sym_1515 l

variable (S : AuxNs1802)

private theorem eq_of_derivation_lem_296 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (D : Derivation S.E L L) {P : S.G.AuxStruct13 L} {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (h : P.AuxNs346 x)
    (ho : S.ω.auxDef_5983 o x) (a : Fin S.ω.g) : S.derivationDef_128 D P a = S.ω.aux_sym_42 a o x D :=
  S.G.aux_lem_11449 S.homogeneous a _ h ho

variable {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem aux_lem_23307 (SL : AuxNs386) (Y : S.G.AuxStruct13 K) (hY : S.AuxNs48 Y) (h_step_16517 : S.AuxNs5559 Y Y) (Z : S.G.AuxStruct13 K₀)
    (aux_sym_5944 : S.AuxNs48 Z) :
    ∃ (n : ℕ) (Ψ : S.G.AuxStruct13 K₀), n ≠ 0 ∧ S.AuxNs5559 Y (Ψ - n • Z) ∧
      ∃ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → K₀), Ψ.AuxNs346 y ∧ y b = 1 ∧
        ∀ D : Derivation S.E K₀ K₀, AuxNs2172 S Y D Z → ∀ l, D (y l) = 0 := by
  classical
  obtain ⟨m, p, e, lam, -, h_step_26873, aux_sym_5181⟩ := S.submodule_lin_indep_iff_lem Y
  have h_step_40485 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := aux_sym_5181 S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have h_step_8070 : ∀ v : Fin S.ω.g → S.E, (∃ D, S.derivationDef_128 D Y = fun a => algebraMap S.E K (v a)) →
      ∀ i, ∑ a, lam i a * v a = 0 := fun v aux_sym_6589 => (h_step_40485 v).2 ((h_step_26873 v).1 aux_sym_6589)
  obtain ⟨h_step_25589, β, hβ, h_step_18630⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous (Y : S.ω.AuxStruct13 K)
  obtain ⟨o, ξ, hξ, h_step_36913, hadj⟩ := aux_sym_5944
  obtain ⟨q, hq, aux_sym_8119⟩ := SL S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.E K K₀ m p e lam
    (fun t ht => (h_step_40485 t).1 ht) h_step_25589 β hβ
    (fun D i => by
      have h := h_step_16517 (lam i) (fun v aux_sym_6589 => h_step_8070 v aux_sym_6589 i) D
      simpa only [eq_of_derivation_lem_296 S D h_step_18630 hβ] using h)
    (fun j => by
      obtain ⟨D, hD⟩ := (h_step_26873 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
      exact ⟨D, fun a => (eq_of_derivation_lem_296 S D h_step_18630 hβ a).symm.trans (congrFun hD a)⟩)
    o ξ hξ hadj
  have aux_sym_398 : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval (fun l => algebraMap K₀ (AlgebraicClosure K₀) (ξ l)) q' =
        algebraMap K₀ (AlgebraicClosure K₀) (aeval ξ q') := fun q' =>
    AuxNs3494.aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) ξ q'
  obtain ⟨h_step_39265, η, hη, -, h_step_15859⟩ := aux_sym_8119 (AlgebraicClosure K₀) (fun l => algebraMap K₀ _ (ξ l))
    (fun q' h => by rw [aux_sym_398, h, map_zero]) (by rw [aux_sym_398]; exact (map_ne_zero _).2 hq)
  obtain ⟨n, o', y, Q, hn, hy, h_step_34435, hsum, h_step_12634⟩ := derivation_sum_eq_zero_of_mvpoly_lem S.homogeneous S.G S.spanning lam hη h_step_15859
  refine ⟨n, Q, hn.ne', fun h_step_53604 h_step_4369 D => ?_, o', y, h_step_34435, hy.2.1, fun D hD l => h_step_12634 D (fun i => ?_) l⟩
  · have hw : ∀ a, S.derivationDef_128 D (Q - n • Z) a = S.ω.aux_sym_42 a o' y D - n • S.ω.aux_sym_42 a o ξ D := fun a => by
      show S.G.aux_sym_198 S.homogeneous a _ (Q - n • Z) = _
      rw [map_sub, map_nsmul]
      exact congrArg₂ (· - ·) (eq_of_derivation_lem_296 S D h_step_34435 hy a) (congrArg _ (eq_of_derivation_lem_296 S D h_step_36913 hξ a))
    have h_step_24741 : ∀ i, ∑ a, lam i a • S.derivationDef_128 D (Q - n • Z) a = 0 := fun i => by
      rw [Finset.sum_congr rfl fun a _ => by rw [hw a, smul_sub, smul_comm (lam i a) n], Finset.sum_sub_distrib,
        ← Finset.smul_sum, hsum D i, sub_self]
    have h_step_50776 := (aux_sym_5181 K₀ _).1 h_step_24741
    generalize S.derivationDef_128 D (Q - n • Z) = w₀ at h_step_50776 ⊢
    induction h_step_50776 using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      have h := h_step_4369 (e j) ((h_step_26873 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
    | zero => simp
    | add w w' _ _ h h' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, h, h', add_zero]
    | smul c w _ h => simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, h, smul_zero]
  · have h := hD (lam i) (fun v aux_sym_6589 => h_step_8070 v aux_sym_6589 i)
    simpa only [eq_of_derivation_lem_296 S D h_step_36913 hξ] using h

end AuxNs3019.AuxNs3294.AuxNs828
