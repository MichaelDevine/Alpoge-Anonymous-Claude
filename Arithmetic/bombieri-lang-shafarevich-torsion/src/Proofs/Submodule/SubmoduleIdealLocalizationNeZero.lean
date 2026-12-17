module
public import Proofs.MvPolynomial.MvpolyPolyRingHom8
public import Proofs.Submodule.SubmoduleIdealLocalRing
public import Proofs.MvPolynomial.MvpolyMatrixIdeal8

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

variable {g M : ℕ}

private theorem ne_zero_of_submodule_finset_lem {E : Type*} [AddCommGroup E] [Module ℚ E]
    (V : Submodule ℚ E) (F : Finset (Submodule ℚ E)) (hV : V ≠ ⊥) (hF : ∀ U ∈ F, ¬ V ≤ U) :
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U := by
  classical
  let p : {U // U ∈ insert ⊥ F} → Submodule ℚ V := fun U => U.1.comap V.subtype
  have hp : ∀ U, p U ≠ ⊤ := by
    rintro ⟨U, hU⟩ h
    have hle : V ≤ U := Submodule.comap_subtype_eq_top.mp h
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact hV (le_bot_iff.mp hle)
    · exact hF U hU hle
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x, x.2, fun h0 => hx ⟨⊥, Finset.mem_insert_self _ _⟩ ?_,
    fun U hU hxU => hx ⟨U, Finset.mem_insert_of_mem hU⟩ hxU⟩
  change (x : E) ∈ (⊥ : Submodule ℚ E)
  rw [h0]
  exact Submodule.zero_mem _

private theorem aux_ne_zero_lem_47 (h_step_3470 : matrixIdealComplexDef g M) :
    ∃ σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M, auxDef_13019 σ₀ ∧ (prodDef_72 M σ₀).1 ≠ 0 := by
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  obtain ⟨σ₀, h_step_36334, aux_sym_8036⟩ := h_step_3470.2 _ ht
  obtain ⟨x, h_step_54702, hx1⟩ := eq_of_matrix_complex_lem_290 ht 1
  refine ⟨σ₀, h_step_36334, fun h => aux_sym_8036 ?_⟩
  have aux_sym_6589 : aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x (prodDef_72 M σ₀).1 = 0 := by rw [h, map_zero]
  have aux_sym_8200 : (prodDef_72 M σ₀).1 = ∏ s, aux_sym_3115 M (σ₀ s) := by
    simp [prodDef_72]
  rw [aux_sym_8200, map_prod] at aux_sym_6589
  rw [← aux_sym_6589, matrixComplexProdDef_3, ← h_step_54702]
  refine Finset.prod_congr rfl fun s _ => ?_
  change _ = (aux_sym_3115 M (σ₀ s)).1 x
  rw [aux_eq_lem_710, hx1, one_mul]

theorem AuxNs3551.alg_hom_ne_zero_lem_31 (hN2 : AuxNs109.submoduleIdealFinsetDef) (h_step_3470 : matrixIdealComplexDef g M)
    (P : AuxNs3551 g M)
    (hQ : ∀ Q : Ideal P.ring, Q.IsPrime →
      (∀ σ, auxDef_13019 σ → ∀ x : P.ring,
        (x : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ).1 → x ∈ Q) →
      2 ≤ Q.height) :
    ∃ (σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M) (n₂ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ),
      auxDef_13019 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → auxDef_13019 σ) ∧ (prodDef_72 M σ₀).1 ≠ 0 ∧
      sumDef_171 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
        (x₁ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ₀).1 →
        (x₂ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂) →
        IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂) := by
  classical
  have hmem : ∀ σ, algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ).1 ∈ P.ring := fun σ => by
    rw [← P.alg_hom_aeval_lem_2 σ]
    exact P.aeval_mem_of_mvpoly_lem _
  have : IsNoetherianRing P.ring := isNoetherianRing_of_fg ⟨Finset.univ.image P.auxDef_10981, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have : IsIntegrallyClosed P.ring := P.normal
  let χ : {σ : aux_sym_10374 g 2 → aux_sym_10374 g M // auxDef_13019 σ} → P.ring :=
    fun σ => ⟨_, hmem σ.1⟩
  obtain ⟨σ₀, h_step_36334, h₀⟩ := aux_ne_zero_lem_47 (M := M) h_step_3470
  have h_step_25948 : ∀ i, χ i ∈ Submodule.span ℚ (Set.range χ) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have h_step_30991 : χ ⟨σ₀, h_step_36334⟩ ≠ 0 := by
    intro h
    apply h₀
    apply IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g)
    rw [map_zero]
    exact congrArg Subtype.val h
  have hprime : ∀ Q : Ideal P.ring, Q.IsPrime → Ideal.span (Set.range χ) ≤ Q → 2 ≤ Q.height := by
    intro Q hQp hle
    refine hQ Q hQp fun σ hσ x hx => ?_
    rw [show x = χ ⟨σ, hσ⟩ from Subtype.ext hx]
    exact hle (Ideal.subset_span ⟨_, rfl⟩)
  obtain ⟨F, h_step_41594, hreg, -⟩ := hN2 ℚ P.ring χ hprime (χ ⟨σ₀, h_step_36334⟩) (h_step_25948 _) h_step_30991
  obtain ⟨x, hxV, hx0, hxF⟩ := ne_zero_of_submodule_finset_lem (Submodule.span ℚ (Set.range χ)) F
    (fun h => h_step_30991 ((Submodule.mem_bot ℚ).mp (h ▸ h_step_25948 _))) h_step_41594
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxV
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
  choose m hm using fun i => hb i (Finset.mem_univ i)
  have aux_sym_989 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)
  let n₂ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ := fun σ =>
    if h : auxDef_13019 σ then m ⟨σ, h⟩ else 0
  let c : P.ring := ((b : ℤ) : ℚ) • x
  have h_step_5169 : c ∈ Submodule.span ℚ (Set.range χ) := Submodule.smul_mem _ _ hxV
  have hcF : ∀ U ∈ F, c ∉ U := fun U hU hc => hxF U hU ((U.smul_mem_iff aux_sym_989).mp hc)
  have hc0 : c ≠ 0 := smul_ne_zero aux_sym_989 hx0
  have hmi : ∀ i, ((b : ℤ) : ℚ) * q i = (m i : ℚ) := fun i => by
    rw [← zsmul_eq_mul, ← hm i, eq_intCast]
  have e1 : (c : aux_sym_10545 g) = ∑ i, ((m i : ℤ) : aux_sym_10545 g) *
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M i.1).1 := by
    have hc : (c : aux_sym_10545 g) = P.ring.val (∑ i, ((b : ℤ) : ℚ) • q i • χ i) := by
      rw [← Finset.smul_sum, hq]
      rfl
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_smul, hmi, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rfl
  have e2 : algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂) = ∑ i, ((m i : ℤ) : aux_sym_10545 g) *
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M i.1).1 := by
    rw [sumDef_171, map_sum, ← Fintype.sum_subtype_add_sum_subtype auxDef_13019]
    have hz : ∀ i : {σ // ¬ auxDef_13019 σ},
        algebraMap (aux_sym_765 g) (aux_sym_10545 g) ((n₂ i.1 : aux_sym_765 g) * (prodDef_72 M i.1).1) = 0 :=
      fun i => by rw [show n₂ i.1 = 0 from dite_eq_right_iff.mpr fun h => absurd h i.2, Int.cast_zero, zero_mul, map_zero]
    rw [Finset.sum_eq_zero fun i _ => hz i, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₂ i.1 = m i from dite_eq_left_of_eq_true (eq_true i.2), map_mul, map_intCast]
  have h_step_35003 : (c : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂) := e1.trans e2.symm
  refine ⟨σ₀, n₂, h_step_36334, fun σ hσ => ?_, h₀, fun h => hc0 ?_, fun x₁ x₂ h₁ h₂ => ?_⟩
  · by_contra hp
    exact hσ (by simp [n₂, hp])
  · apply Subtype.ext
    rw [h_step_35003, h, map_zero]
    rfl
  · have e₁ : x₁ = χ ⟨σ₀, h_step_36334⟩ := Subtype.ext h₁
    have e₂ : x₂ = c := Subtype.ext (h₂.trans h_step_35003.symm)
    subst e₁ e₂
    rw [← Ideal.Quotient.algebraMap_eq]
    exact (isSMulRegular_algebraMap_iff _).mpr (hreg c h_step_5169 hcF)

end aux_sym_5167.aux_sym_6953
