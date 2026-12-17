module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6114

open AuxNs3019 Module Matrix
open scoped Classical

namespace AuxNs4695

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ auxDef_4766 W}

private theorem eq_of_alg_hom_lem_199 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W) :
    aux_sym_5431 W (σ * τ) P = aux_sym_5431 W σ (aux_sym_5431 W τ P) := by
  cases P <;> rfl

private theorem aux_sym_2009 (P : auxDef_4766 W) : aux_sym_5431 W 1 P = P := by
  cases P <;> rfl

private theorem mem_of_alg_hom_zmod_lem (he : weierstrassZmodDef_3 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    aux_sym_5431 W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have aux_sym_6589 : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, aux_sym_6589, map_zero, map_zero]

private def algHomZmodDef (he : weierstrassZmodDef_3 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  Classical.choose (AddMonoidHom.mem_range.mp (mem_of_alg_hom_zmod_lem he σ v))

private theorem eq_of_alg_hom_zmod_lem_4 (he : weierstrassZmodDef_3 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (algHomZmodDef he σ v) = aux_sym_5431 W σ (e v) :=
  Classical.choose_spec (AddMonoidHom.mem_range.mp (mem_of_alg_hom_zmod_lem he σ v))

private def algHomZmodDef_6 (he : weierstrassZmodDef_3 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := algHomZmodDef he σ
  map_zero' := he.1 (by rw [eq_of_alg_hom_zmod_lem_4, map_zero, map_zero])
  map_add' v w := he.1 (by rw [map_add, eq_of_alg_hom_zmod_lem_4, eq_of_alg_hom_zmod_lem_4, eq_of_alg_hom_zmod_lem_4, map_add, map_add])

private def matrixZmodDef_38 (he : weierstrassZmodDef_3 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((algHomZmodDef_6 he σ).toZModLinearMap p)

private theorem eq_of_alg_hom_zmod_lem_10 (he : weierstrassZmodDef_3 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (matrixZmodDef_38 he σ *ᵥ v) = aux_sym_5431 W σ (e v) := by
  rw [matrixZmodDef_38, LinearMap.toMatrix'_mulVec]
  exact eq_of_alg_hom_zmod_lem_4 he σ v

private theorem eq_of_matrix_zmod_lem_64 {A B : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private def matrixAlgHomZmodDef_2 (he : weierstrassZmodDef_3 W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := matrixZmodDef_38 he
  map_one' := eq_of_matrix_zmod_lem_64 fun v => he.1 (by rw [eq_of_alg_hom_zmod_lem_10, aux_sym_2009, one_mulVec])
  map_mul' σ τ := eq_of_matrix_zmod_lem_64 fun v => he.1 (by
    rw [eq_of_alg_hom_zmod_lem_10, ← mulVec_mulVec, eq_of_alg_hom_zmod_lem_10, eq_of_alg_hom_zmod_lem_10, eq_of_alg_hom_lem_199])

private def aux_sym_10531 (he : weierstrassZmodDef_3 W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (matrixAlgHomZmodDef_2 he).toHomUnits

private theorem matrix_zmod_eq_of_alg_hom_lem (he : weierstrassZmodDef_3 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : aux_sym_5431 W σ (e v) = e ((aux_sym_10531 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  (eq_of_alg_hom_zmod_lem_10 he σ v).symm


private def aux_sym_5229 : auxDef_4766 W → Set (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

private theorem aux_sym_10067 (P : auxDef_4766 W) : (aux_sym_5229 P).Finite := by
  cases P <;> simp [aux_sym_5229]

private theorem eq_of_alg_hom_lem_265 (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W)
    (h : ∀ z ∈ aux_sym_5229 P, σ z = z) : aux_sym_5431 W σ P = P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    simp only [aux_sym_5229, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at h
    simp [aux_sym_5431, WeierstrassCurve.Affine.Point.map_some, h.1, h.2]

private def intermediateFieldZmodIUnionDef (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.adjoin F (⋃ v, aux_sym_5229 (e v))

private theorem aux_lem_33389 : FiniteDimensional F (intermediateFieldZmodIUnionDef e) := by
  have : Finite (⋃ v, aux_sym_5229 (e v)) := (Set.finite_iUnion fun v => aux_sym_10067 _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

private theorem galois_le_lem (he : weierstrassZmodDef_3 W p e) :
    (intermediateFieldZmodIUnionDef e).fixingSubgroup ≤ (aux_sym_10531 he).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  ext1
  refine eq_of_matrix_zmod_lem_64 fun v => he.1 ?_
  rw [← matrix_zmod_eq_of_alg_hom_lem he, Units.val_one, one_mulVec]
  refine eq_of_alg_hom_lem_265 σ _ fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z ?_
  exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨v, hz⟩)

private theorem alg_hom_comap_of_subgroup_lem (he : weierstrassZmodDef_3 W p e) (H : Subgroup (GL (Fin 2) (ZMod p))) :
    IsOpen (H.comap (aux_sym_10531 he) : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) := by
  have := aux_lem_33389 (e := e)
  refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen (intermediateFieldZmodIUnionDef e))
  refine (galois_le_lem he).trans fun σ hσ => ?_
  rw [Subgroup.mem_comap, (MonoidHom.mem_ker).1 hσ]
  exact H.one_mem

private theorem galois_finrank_le_of_subgroup_lem [NumberField F]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (hS : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))) (h0 : S.index ≠ 0) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ S.index ∧
      K.fixingSubgroup ≤ S := by
  set K := IntermediateField.fixedField S
  have hK : K.fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, Subgroup.isClosed_of_isOpen S hS⟩
  have hfd : FiniteDimensional F K := (InfiniteGalois.isOpen_iff_finite K).1 (by rw [hK]; exact hS)
  refine ⟨K, hfd, ?_, hK.le⟩
  have : S.FiniteIndex := ⟨h0⟩
  rw [← AlgHom.card F K (AlgebraicClosure F), Fintype.card_eq_nat_card]
  refine Nat.card_le_card_of_surjective (Quotient.lift (s := QuotientGroup.leftRel S)
    (fun σ => (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp K.val) ?_) ?_
  · intro σ τ hστ
    have hmem : σ⁻¹ * τ ∈ K.fixingSubgroup := hK ▸ QuotientGroup.leftRel_apply.mp hστ
    ext x
    have hx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem x x.2
    calc σ x = σ ((σ⁻¹ * τ) x) := by rw [hx]
      _ = τ x := by simp [AlgEquiv.mul_apply]
  · intro φ
    refine ⟨QuotientGroup.mk (AlgEquiv.ofBijective (φ.liftNormal (AlgebraicClosure F))
      (AlgHom.normal_bijective F _ _ _)), ?_⟩
    ext x
    exact φ.liftNormal_commutes (AlgebraicClosure F) x

private theorem galois_intermediate_field_le_of_number_field_lem [NumberField F] (he : weierstrassZmodDef_3 W p e)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hA : matrixZmodDef_34 A) (H : Subgroup (GL (Fin 2) (ZMod p)))
    (hH : ∀ σ, aux_sym_10531 he σ ∈ H → (aux_sym_10531 he σ : Matrix (Fin 2) (Fin 2) (ZMod p))ᵀ ∈ A)
    (h0 : H.relIndex (aux_sym_10531 he).range ≠ 0) (h_step_14821 : H.relIndex (aux_sym_10531 he).range ≤ 60) :
    ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
      FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ matrixZmodDef_34 A ∧
      ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, aux_sym_5431 W σ (e a) = e (a ᵥ* g) := by
  rw [← Subgroup.index_comap] at h0 h_step_14821
  obtain ⟨K, hfd, aux_sym_8921, hK⟩ := galois_finrank_le_of_subgroup_lem _ (alg_hom_comap_of_subgroup_lem he H) h0
  refine ⟨K, A, hfd, aux_sym_8921.trans h_step_14821, hA, fun σ hσ => ⟨_, hH σ (hK hσ), ?_, fun a => ?_⟩⟩
  · rw [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  · rw [vecMul_transpose]
    exact matrix_zmod_eq_of_alg_hom_lem he σ a

private theorem zmod_eq_of_matrix_lem_11 {J M : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J)
    (h : M * J = J * M) : ∃ s t : ZMod p, M = s • 1 + t • J := by
  obtain ⟨aux_sym_6778, hsq⟩ := aux_sym_5952
  rw [trace_fin_two] at aux_sym_6778
  have hb : J 0 1 ≠ 0 := by
    intro hb
    apply hsq (J 0 0)
    rw [det_fin_two, hb]
    linear_combination J 0 0 * aux_sym_6778
  have h_step_44196 := congrFun (congrFun h 0) 0
  have aux_sym_3145 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h_step_44196 aux_sym_3145
  set t := M 0 1 / J 0 1
  have ht : t * J 0 1 = M 0 1 := div_mul_cancel₀ _ hb
  refine ⟨M 0 0 - t * J 0 0, t, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [ht]
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * h_step_44196 - J 1 0 * ht
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * aux_sym_3145 + (J 0 0 - J 1 1) * ht

private theorem zmod_eq_of_matrix_lem_9 {N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hN : N ≠ 0)
    {v w : Fin 2 → ZMod p} (aux_sym_10642 : v ≠ 0) (aux_sym_6589 : N *ᵥ v = 0) (hw : N *ᵥ w = 0) : ∃ c : ZMod p, w = c • v := by
  obtain ⟨i, hi⟩ : ∃ i, N i 0 ≠ 0 ∨ N i 1 ≠ 0 := by
    by_contra! h
    exact hN (Matrix.ext fun i j => by fin_cases j <;> simp [(h i).1, (h i).2])
  have aux_sym_9299 := congrFun aux_sym_6589 i
  have aux_sym_7274 := congrFun hw i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at aux_sym_9299 aux_sym_7274
  have hD : v 0 * w 1 - v 1 * w 0 = 0 := by
    rcases hi with hi | hi
    · apply mul_left_cancel₀ hi
      linear_combination w 1 * aux_sym_9299 - v 1 * aux_sym_7274
    · apply mul_left_cancel₀ hi
      linear_combination v 0 * aux_sym_7274 - w 0 * aux_sym_9299
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => aux_sym_10642 (by ext k; fin_cases k <;> simp [h0, h1])
    have hw0 : v 1 * w 0 = 0 := by linear_combination -hD + w 1 * h0
    refine ⟨w 1 / v 1, ?_⟩
    ext k
    fin_cases k
    · simp [h0, (mul_eq_zero.1 hw0).resolve_left h1]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨w 0 / v 0, ?_⟩
    ext k
    fin_cases k
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination hD

private theorem matrix_zmod_ne_zero_of_det_lem (hp2 : (2 : ZMod p) ≠ 0) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (aux_sym_6778 : J.trace = 0) (aux_sym_6395 : J.det ≠ 0) {a : ZMod p} (ha : a ^ 2 + J.det = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), M * J = J * M →
      ∃ c : ZMod p, M *ᵥ v = c • v := by
  rw [trace_fin_two] at aux_sym_6778
  set N := J - a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  have hN : N ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp [N] at h0 h1
    have h2 : 2 * a = 0 := by linear_combination aux_sym_6778 - h0 - h1
    have ha0 : a = 0 := (mul_eq_zero.1 h2).resolve_left hp2
    exact aux_sym_6395 (by linear_combination ha - a * ha0)
  have h_step_27621 : N.det = 0 := by
    rw [det_fin_two] at ha ⊢
    simp [N]
    linear_combination ha - a * aux_sym_6778
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h_step_27621
  refine ⟨v, aux_sym_10642, fun M hM => ?_⟩
  obtain ⟨c, hc⟩ := zmod_eq_of_matrix_lem_9 hN aux_sym_10642 aux_sym_6589 (w := M *ᵥ v) (by
    have hNM : N * M = M * N := by
      simp only [N, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hM]
    rw [mulVec_mulVec, hNM, ← mulVec_mulVec, aux_sym_6589, mulVec_zero])
  exact ⟨c, hc⟩

private theorem of_matrix_det_lem_16 (hp2 : (2 : ZMod p) ≠ 0) {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (aux_sym_5952 : J.det ≠ 0) (hg : g.det ≠ 0) (h1 : g * J = J * g) (h2 : g * J = -(J * g)) : False := by
  have h : (2 : ZMod p) • (J * g) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h1 ▸ h2)
  have hz := congrArg det ((smul_eq_zero.mp h).resolve_left hp2)
  rw [det_mul, Matrix.det_zero] at hz
  exact mul_ne_zero aux_sym_5952 hg hz

end AuxNs4695

open AuxNs4695 in
theorem aux_lem_29784 : AuxNs4695 := by
  intro h_step_47995 h_step_20135 F _ _ W p _ e aux_sym_8215 he h_step_34892
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h_step_42017 : ∀ σ, (aux_sym_10531 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := fun σ =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  by_cases h_step_7780 : p ∣ Nat.card (aux_sym_10531 he).range
  · rcases h_step_47995 p _ h_step_7780 with ⟨v, aux_sym_10642, aux_sym_6589⟩ | aux_sym_9614
    · refine galois_intermediate_field_le_of_number_field_lem he (matrixZmodDef_41 v) (Or.inl ⟨v, aux_sym_10642, rfl⟩) ⊤ (fun σ _ => ?_) (by simp) (by simp)
      obtain ⟨c, hc⟩ := aux_sym_6589 _ ⟨σ, rfl⟩
      exact ⟨c, by rw [vecMul_transpose, hc]⟩
    · exfalso
      refine h_step_34892 ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := aux_sym_9614 g
      exact ⟨σ, fun v => by rw [matrix_zmod_eq_of_alg_hom_lem he, hσ]; rfl⟩
  · rcases h_step_20135 p _ aux_sym_8215 h_step_7780 with ⟨J, aux_sym_6778, aux_sym_6395, aux_sym_5952⟩ | ⟨hidx, -⟩
    · set h_step_50632 := Matrix.GeneralLinearGroup.mkOfDetNeZero J aux_sym_6395
      set H := Subgroup.centralizer {h_step_50632}
      have hcomm : ∀ σ, (aux_sym_10531 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * aux_sym_10531 he σ ∨
          (aux_sym_10531 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * aux_sym_10531 he σ) :=
        fun σ => aux_sym_5952 _ ⟨σ, rfl⟩
      have h_step_8379 : (h_step_50632 : Matrix (Fin 2) (Fin 2) (ZMod p)) = J := rfl
      have hmem : ∀ σ, aux_sym_10531 he σ ∈ H ↔
          (aux_sym_10531 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * aux_sym_10531 he σ := by
        intro σ
        rw [Subgroup.mem_centralizer_singleton_iff, Units.ext_iff, Units.val_mul, Units.val_mul, h_step_8379]
      have hidx : (H.comap (aux_sym_10531 he)).index ≤ 2 ∧ (H.comap (aux_sym_10531 he)).index ≠ 0 := by
        by_cases aux_sym_3246 : ∀ σ, σ ∈ H.comap (aux_sym_10531 he)
        · rw [(Subgroup.eq_top_iff' _).2 aux_sym_3246, Subgroup.index_top]
          omega
        · push Not at aux_sym_3246
          obtain ⟨σ₀, h_step_36334⟩ := aux_sym_3246
          rw [Subgroup.mem_comap, hmem] at h_step_36334
          have hY := (hcomm σ₀).resolve_left h_step_36334
          have h2 : (H.comap (aux_sym_10531 he)).index = 2 := by
            refine Subgroup.index_eq_two_iff.2 ⟨σ₀, fun b => ?_⟩
            simp only [Subgroup.mem_comap, hmem]
            rw [map_mul, Units.val_mul]
            set X := (aux_sym_10531 he b : Matrix (Fin 2) (Fin 2) (ZMod p))
            set Y := (aux_sym_10531 he σ₀ : Matrix (Fin 2) (Fin 2) (ZMod p))
            have hXY : (X * Y).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (h_step_42017 b) (h_step_42017 σ₀)
            rcases hcomm b with hX | hX
            · have hP : X * Y * J = -(J * (X * Y)) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, mul_assoc]
              exact Or.inr ⟨hX, fun h => of_matrix_det_lem_16 hp2 aux_sym_6395 hXY h hP⟩
            · have hP : X * Y * J = J * (X * Y) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, neg_mul, neg_neg, mul_assoc]
              exact Or.inl ⟨hP, fun h => of_matrix_det_lem_16 hp2 aux_sym_6395 (h_step_42017 b) h hX⟩
          omega
      rw [Subgroup.index_comap] at hidx
      by_cases hs : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := hs
        obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := matrix_zmod_ne_zero_of_det_lem hp2 aux_sym_6778 aux_sym_6395 ha
        refine galois_intermediate_field_le_of_number_field_lem he (matrixZmodDef_41 v) (Or.inl ⟨v, aux_sym_10642, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨c, hc⟩ := aux_sym_6589 _ ((hmem σ).1 hσ)
        exact ⟨c, by rw [vecMul_transpose, hc]⟩
      · push Not at hs
        have h_step_6023 : AuxNs6298 J := ⟨aux_sym_6778, hs⟩
        have hJt : AuxNs6298 Jᵀ := ⟨by rwa [trace_transpose], by simpa [det_transpose] using hs⟩
        refine galois_intermediate_field_le_of_number_field_lem he (matrixZmodDef_17 Jᵀ) (Or.inr ⟨Jᵀ, hJt, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨s, t, hst⟩ := zmod_eq_of_matrix_lem_11 h_step_6023 ((hmem σ).1 hσ)
        exact ⟨s, t, by rw [hst, transpose_add, transpose_smul, transpose_one, transpose_smul]⟩
    · have aux_sym_10642 : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      refine galois_intermediate_field_le_of_number_field_lem he (matrixZmodDef_41 ![1, 0]) (Or.inl ⟨_,               aux_sym_10642, rfl⟩) (Subgroup.center _)
        (fun σ hσ => ?_) (by omega) (by omega)
      obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hσ
      refine ⟨c, ?_⟩
      rw [vecMul_transpose, ← hc]
      ext i
      fin_cases i <;> simp

end AuxNs3019.AuxNs6114
