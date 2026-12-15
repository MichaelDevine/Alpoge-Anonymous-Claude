import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.PolynomialRings.CoreArithmeticNs1218ArtinGalois1026

noncomputable section

open Arithmetic2.V Arithmetic2.V.SchemeSetting

namespace Arithmetic2.WittSubspaceNs904.ArtinGaloisNs878

theorem matrix_linear_eq_zero_lem_1152 {L M : Type} [Field L] [CharZero L]
    [AddCommGroup M] [Module L M] [Module ℚ M] {ι : Type} {τ : ι → L}
    (hτ : IsTranscendenceBasis ℚ τ)
    (D : Derivation ℚ L M) (hD : ∀ i, D (τ i) = 0) : D = 0 := by
  let K : IntermediateField ℚ L :=
    { carrier := {y | D y = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a * b) = 0
        simp [Derivation.leibniz, ha, hb]
      one_mem' := D.map_one_eq_zero
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a + b) = 0
        simp [ha, hb]
      zero_mem' := D.map_zero
      algebraMap_mem' := fun q => D.map_algebraMap q
      inv_mem' := fun a (ha : D a = 0) => by
        change D a⁻¹ = 0
        simp [Derivation.leibniz_inv, ha] }
  have hK : IntermediateField.adjoin ℚ (Set.range τ) ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hD)
  set F := IntermediateField.adjoin ℚ (Set.range τ)
  have : Algebra.IsAlgebraic F L := hτ.isAlgebraic_field
  have : Algebra.IsSeparable F L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let _ : Module F M := Module.compHom M (algebraMap F L)
  have : IsScalarTower F L M := ⟨fun c x m => by
    change ((c : L) * x) • m = (c : L) • x • m
    rw [mul_smul]⟩
  let D' : Derivation F L M := Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        change D ((c : L) * x) = (c : L) • D x
        rw [Derivation.leibniz, show D (c : L) = 0 from hK c.2]
        simp }
    (fun a b => D.leibniz a b)
  ext y
  have h := D'.map_aeval (minpoly F y) y
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at h
  exact h.resolve_left
    ((Algebra.IsSeparable.isSeparable F y).aeval_derivative_ne_zero (minpoly.aeval F y))

theorem matrix_linear_eq_lem_10608 {L : Type} [Field L] [CharZero L] {n : ℕ} (e : Fin n → L)
    (he : IsTranscendenceBasis ℚ e) :
    ∃ b : Module.Basis (Fin n) L (Derivation ℚ L L), ∀ a i, b a (e i) = if a = i then 1 else 0 := by
  classical
  obtain ⟨D, hD⟩ := CoreArithmeticNs1218.schemes_curves_eq_lem_788 (k := ℚ) e he.1
  have hli : LinearIndependent L D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrArg (fun δ : Derivation ℚ L L => δ (e i)) hc
    simpa [hD] using this
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span L (Set.range D) := by
    intro δ _
    have h0 := matrix_linear_eq_zero_lem_1152 he (δ - ∑ a, δ (e a) • D a)
      (fun i => by simp [hD])
    rw [sub_eq_zero.mp h0]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  exact ⟨Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6, fun a i => by simp [hD]⟩

theorem matrix_linear_eq_lem_4858 {k K L : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L]
    [CharZero L] (ι : L →+* K) {κ : Type} {e : κ → L} (he : IsTranscendenceBasis ℚ e)
    (δ : Derivation ℚ L L)
    (D : Derivation k K K) (h : ∀ i, ι (δ (e i)) = D (ι (e i))) (y : L) : ι (δ y) = D (ι y) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _ : Algebra L K := ι.toAlgebra
  have : IsScalarTower ℚ L K := ⟨fun q a z => by
    change ι (q • a) * z = q • (ι a * z)
    rw [map_rat_smul, smul_mul_assoc]⟩
  let Δ : Derivation ℚ L K := Derivation.mk'
    { toFun := fun y => ι (δ y) - D (ι y)
      map_add' := fun a b => by simp only [map_add]; ring
      map_smul' := fun q a => by
        simp only [map_rat_smul, RingHom.id_apply, smul_sub] }
    (fun a b => by
      change ι (δ (a * b)) - D (ι (a * b)) = ι a * (ι (δ b) - D (ι b)) + ι b * (ι (δ a) - D (ι a))
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      ring)
  have h0 := matrix_linear_eq_zero_lem_1152 he Δ (fun i => sub_eq_zero.mpr (h i))
  exact sub_eq_zero.mp (congrArg (fun d : Derivation ℚ L K => d y) h0)

theorem matrix_det_eq_lem_36 {L : Type} [Field L] {p r : ℕ} (M : Matrix (Fin (p + r)) (Fin (p + r)) L)
    (h : ∀ l a, M (finSumFinEquiv (Sum.inr l)) (finSumFinEquiv (Sum.inl a)) = 0) :
    M.det = (Matrix.of fun i a => M (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl a))).det *
      (Matrix.of fun l m => M (finSumFinEquiv (Sum.inr l)) (finSumFinEquiv (Sum.inr m))).det := by
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm M,
    ← Matrix.fromBlocks_toBlocks (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M)]
  have h0 : (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M).toBlocks₂₁ = 0 := by
    ext l a
    exact h l a
  rw [h0, Matrix.det_fromBlocks_zero₂₁]
  rfl

theorem core_arithmetic_le_lem_1182 {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {p r : ℕ}
    (hk : (⊤ : IntermediateField ℚ k).FG) (t : Fin r → k) (ht : IsTranscendenceBasis ℚ t)
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hτ : AlgebraicIndependent k τ)
    (hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i)) (core_arithmetic_eq_zero_lem_46 : ∀ i, f i ≠ 0)
    (D : Fin p → Derivation k K K) (hD : ∀ a i, D a (τ i) = if a = i then 1 else 0) :
    ∃ (P : AbcStatement.Pair) (ι : P.K →+* K) (t₀ : Fin r → P.K) (ext : (Fin p → P.K) → Fin P.n → P.K),
      (∀ y ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f), y ∈ ι.range) ∧
      (∀ y, ι y ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧
      (∀ l, ι (t₀ l) = algebraMap k K (t l)) ∧
      ∀ u : Fin p → P.K, (∀ i, ∃ j, ext u j = u i) ∧
        (∀ j, (∃ i, u i = ext u j) ∨ ∃ l, t₀ l = ext u j) ∧
        ι (P.matrixDetDef_90 (ext u)) * ∏ l, algebraMap k K (t l) = matrixDetDerivDef D fun i => ι (u i) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨s, hs⟩ := hk
  let E := IntermediateField.adjoin k (Set.range τ)
  let F := IntermediateField.adjoin E (Set.range f)
  have polynomial_rings_eq_lem_6720 : ∀ y, y ∈ F ↔ y ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) := fun y => by
    rw [← IntermediateField.adjoin_adjoin_left]
    rfl
  let h_step_hyp_11860 : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have h_le_hyp_5570 : IsTranscendenceBasis k h_step_hyp_11860 := by
    have hind : AlgebraicIndependent k h_step_hyp_11860 := AlgebraicIndependent.of_comp E.val hτ
    rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    have htop : IntermediateField.adjoin k (Set.range h_step_hyp_11860) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin k (Set.range h_step_hyp_11860) := htop ▸ trivial
    exact isAlgebraic_algebraMap (⟨y, hy⟩ : IntermediateField.adjoin k (Set.range h_step_hyp_11860))
  have h_mem_hyp_680 := ht.sumElim_comp h_le_hyp_5570
  have h_step_hyp_27406 : Algebra.IsAlgebraic E F := IntermediateField.isAlgebraic_adjoin fun y ⟨i, hi⟩ =>
    hi ▸ (hf i).isIntegral
  have : FaithfulSMul E F :=
    (faithfulSMul_iff_algebraMap_injective E F).mpr (algebraMap E F).injective
  have h_step_hyp_11026 := h_mem_hyp_680.algebraMap_comp (A := F)
  let e : Fin (p + r) → F :=
    (algebraMap E F ∘ Sum.elim h_step_hyp_11860 (algebraMap k E ∘ t)) ∘ finSumFinEquiv.symm
  have he : IsTranscendenceBasis ℚ e := (isTranscendenceBasis_equiv finSumFinEquiv.symm).mpr h_step_hyp_11026
  obtain ⟨b, hb⟩ := matrix_linear_eq_lem_10608 e he
  let t₀ : Fin r → F := fun l => algebraMap E F (algebraMap k E (t l))
  let ι : F →+* K := F.val.toRingHom
  have h_step_hyp_37554 : ∀ i, ι (e (finSumFinEquiv (Sum.inl i))) = τ i := fun i => by simp [e, ι, h_step_hyp_11860]
  have het : ∀ l, e (finSumFinEquiv (Sum.inr l)) = t₀ l := fun l => by simp [e, t₀]
  have h_step_hyp_3974 : ∀ l, ι (t₀ l) = algebraMap k K (t l) := fun l => by
    simp [ι, t₀, ← IsScalarTower.algebraMap_apply]
  let S : Finset K := ((s.filter (· ≠ 0)).image (algebraMap k K)) ∪ Finset.univ.image τ ∪
    Finset.univ.image f
  let x' : Fin (S.card + 1) → K := Fin.cons 1 fun i => (S.equivFin.symm i : K)
  have h_eq_hyp_4190 : ∀ i, x' i = 1 ∨ x' i ∈ S :=
    Fin.cases (Or.inl rfl) fun i => Or.inr (S.equivFin.symm i).2
  have h_mem_hyp_2648 : ∀ y ∈ S, y ∈ Set.range x' := fun y hy => ⟨Fin.succ (S.equivFin ⟨y, hy⟩), by simp [x']⟩
  have h_mem_hyp_232 : ∀ y ∈ S, y ∈ F := by
    intro y hy
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    rcases hy with (⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact (polynomial_rings_eq_lem_6720 _).mpr (IntermediateField.algebraMap_mem _ a)
    · exact (polynomial_rings_eq_lem_6720 _).mpr (IntermediateField.subset_adjoin k _ (Or.inl ⟨i, rfl⟩))
    · exact IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
  have hxF : ∀ i, x' i ∈ F := fun i => (h_eq_hyp_4190 i).elim (fun h => h ▸ F.one_mem) (h_mem_hyp_232 _)
  let x : Fin (S.card + 1) → F := fun i => ⟨x' i, hxF i⟩
  have coeff_ne_zero_of_val_lem : ∀ i, x i ≠ 0 := by
    intro i h
    have h' : x' i = 0 := congrArg Subtype.val h
    rcases h_eq_hyp_4190 i with h1 | h1
    · exact one_ne_zero (h1 ▸ h')
    · simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1
      rcases h1 with (⟨a, ha, hj⟩ | ⟨j, hj⟩) | ⟨j, hj⟩ <;> rw [← hj] at h'
      · exact ha.2 ((map_eq_zero_iff _ (algebraMap k K).injective).mp h')
      · exact hτ.ne_zero j h'
      · exact core_arithmetic_eq_zero_lem_46 j h'
  let G := IntermediateField.adjoin ℚ (Set.range x')
  have h_step_hyp_642 : ∀ a : k, algebraMap k K a ∈ G := by
    have hle : (⊤ : IntermediateField ℚ k) ≤ G.comap (IsScalarTower.toAlgHom ℚ k K) := by
      rw [← hs, IntermediateField.adjoin_le_iff]
      intro a ha
      by_cases h0 : a = 0
      · simp [h0]
      · refine IntermediateField.subset_adjoin ℚ _ (h_mem_hyp_2648 _ ?_)
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, h0⟩)))
    exact fun a => hle trivial
  let IsPolynomialRingsEqPred380 : IntermediateField k K := { G.toSubfield with algebraMap_mem' := h_step_hyp_642 }
  have hFG : ∀ y ∈ F, y ∈ G := by
    intro y hy
    have hle : IntermediateField.adjoin k (Set.range τ ∪ Set.range f) ≤ IsPolynomialRingsEqPred380 := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
        refine IntermediateField.subset_adjoin ℚ _ (h_mem_hyp_2648 _ ?_) <;> simp [S]
    exact hle ((polynomial_rings_eq_lem_6720 y).mp hy)
  have hadj : IntermediateField.adjoin ℚ (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    have mvpoly_poly_coeff_eq_lem_106 :
        G ≤ (IntermediateField.adjoin ℚ (Set.range x)).map (IsScalarTower.toAlgHom ℚ F K) := by
      rw [IntermediateField.adjoin_map]
      refine IntermediateField.adjoin_le_iff.mpr fun y hy => IntermediateField.subset_adjoin _ _ ?_
      obtain ⟨i, rfl⟩ := hy
      exact ⟨x i, ⟨i, rfl⟩, rfl⟩
    obtain ⟨w, hw, hwz⟩ := mvpoly_poly_coeff_eq_lem_106 (hFG z hz)
    exact (Subtype.ext hwz : w = ⟨z, hz⟩) ▸ hw
  let P : AbcStatement.Pair :=
    { K := F
      M := S.card
      x := x
      x_zero := Subtype.ext rfl
      x_ne := coeff_ne_zero_of_val_lem
      adjoin_x := by convert hadj
      n := p + r
      deriv_sum_eq_of_coeff_lem := b
      r := 1
      g := fun _ => 1
      deg := fun _ => 0
      homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _
      proper := ⟨0, by simp⟩ }
  have h_eq_hyp_322 : ∀ a y, ι (b (finSumFinEquiv (Sum.inl a)) y) = D a (ι y) := by
    intro a y
    refine matrix_linear_eq_lem_4858 ι he _ (D a) (fun i => ?_) y
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rcases j with i | l
    · rw [hb, h_step_hyp_37554, hD]
      split_ifs <;> simp_all
    · rw [hb, het, h_step_hyp_3974, Derivation.map_algebraMap,
        ite_eq_right_iff.mpr fun h => (Sum.inl_ne_inr (finSumFinEquiv.injective h)).elim, map_zero]
  have hdiag : ∀ l m, b (finSumFinEquiv (Sum.inr m)) (t₀ l) = if m = l then 1 else 0 := by
    intro l m
    rw [← het, hb]
    simp
  have hoff : ∀ l a, b (finSumFinEquiv (Sum.inl a)) (t₀ l) = 0 := by
    intro l a
    rw [← het, hb]
    exact ite_eq_right_iff.mpr fun h => (Sum.inl_ne_inr (finSumFinEquiv.injective h)).elim
  let ext : (Fin p → F) → Fin (p + r) → F := fun u j => Sum.elim u t₀ (finSumFinEquiv.symm j)
  refine ⟨P, ι, t₀, ext, fun y hy => ⟨⟨y, (polynomial_rings_eq_lem_6720 y).mpr hy⟩, rfl⟩, fun y => (polynomial_rings_eq_lem_6720 _).mp y.2, h_step_hyp_3974,
    fun u => ⟨fun i => ⟨finSumFinEquiv (Sum.inl i), by simp [ext]⟩, fun j => ?_, ?_⟩⟩
  · rcases h : finSumFinEquiv.symm j with i | l
    · exact Or.inl ⟨i, by simp [ext, h]⟩
    · exact Or.inr ⟨l, by simp [ext, h]⟩
  have diff_on_diff_exists_lem_8 : P.matrixDetDef_90 (ext u) =
      (Matrix.of fun i a => b (finSumFinEquiv (Sum.inl a)) (u i) / u i).det * ∏ l, (t₀ l)⁻¹ := by
    rw [AbcStatement.Pair.matrixDetDef_90, matrix_det_eq_lem_36 _ (fun l a => by
      change b (finSumFinEquiv (Sum.inl a)) (ext u (finSumFinEquiv (Sum.inr l))) /
        ext u (finSumFinEquiv (Sum.inr l)) = 0
      simp only [ext, Equiv.symm_apply_apply, Sum.elim_inr, hoff, zero_div])]
    congr 1
    · congr 1
      refine Matrix.ext fun i a => ?_
      change b (finSumFinEquiv (Sum.inl a)) (ext u (finSumFinEquiv (Sum.inl i))) /
        ext u (finSumFinEquiv (Sum.inl i)) = _
      simp only [ext, Equiv.symm_apply_apply, Sum.elim_inl, Matrix.of_apply]
    · rw [← Matrix.det_diagonal]
      congr 1
      refine Matrix.ext fun l m => ?_
      change b (finSumFinEquiv (Sum.inr m)) (ext u (finSumFinEquiv (Sum.inr l))) /
        ext u (finSumFinEquiv (Sum.inr l)) = Matrix.diagonal (fun l => (t₀ l)⁻¹) l m
      simp only [ext, Equiv.symm_apply_apply, Sum.elim_inr, hdiag, Matrix.diagonal_apply]
      by_cases h : l = m
      · subst h
        simp
      · simp [h, Ne.symm h]
  have h_step_hyp_11710 : ∀ l, algebraMap k K (t l) ≠ 0 := fun l =>
    (map_ne_zero_iff _ (algebraMap k K).injective).mpr (ht.1.ne_zero l)
  rw [diff_on_diff_exists_lem_8, map_mul, RingHom.map_det, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_inv₀, h_step_hyp_3974, inv_mul_cancel₀ (h_step_hyp_11710 _), Finset.prod_const_one, mul_one, matrixDetDerivDef]
  rw [← Matrix.det_transpose]
  congr 1
  refine Matrix.ext fun a i => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply,
    map_div₀, h_eq_hyp_322]

end Arithmetic2.WittSubspaceNs904.ArtinGaloisNs878
