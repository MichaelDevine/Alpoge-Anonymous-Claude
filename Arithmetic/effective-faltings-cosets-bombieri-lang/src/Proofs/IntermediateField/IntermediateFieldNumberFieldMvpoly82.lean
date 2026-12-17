module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom29
public import Proofs.NumberField.NumberFieldPlaceFinrank34
public import Proofs.Galois.GaloisNumberFieldMatrixEqZero2
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe28
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs888
open NumberField Height Module MvPolynomial

def AuxNs6794 (r d : ℕ) : Type := {e : Fin (r + 1) → Fin (d + 1) // ∑ l, (e l : ℕ) = d}

instance (r d : ℕ) : Fintype (AuxNs6794 r d) := by unfold AuxNs6794; infer_instance

def AuxNs6794.finsuppDef_2 {r d : ℕ} (e : AuxNs6794 r d) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (e.1 l : ℕ)

theorem card_le_lem_424 (r d : ℕ) : Fintype.card (AuxNs6794 r d) ≤ (d + 1) ^ (r + 1) := by
  unfold AuxNs6794
  exact (Fintype.card_subtype_le _).trans (by simp)

def aux_sym_4479 {F : Type} [Field F] {r d : ℕ} (w : AuxNs6794 r d → F) : MvPolynomial (Fin (r + 1)) F :=
  ∑ e, monomial e.finsuppDef_2 (w e)

section h_step_36977
variable {F : Type} [Field F] {r d : ℕ}

theorem alg_hom_aeval_eq_lem_16 {E : Type} [Field E] [Algebra F E] (w : AuxNs6794 r d → F) (x : Fin (r + 1) → E) :
    aeval x (aux_sym_4479 w) = ∑ e, algebraMap F E (w e) * ∏ l, x l ^ (e.1 l : ℕ) := by
  simp only [aux_sym_4479, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem AuxNs6794.aux_eq_lem_5845 (e : AuxNs6794 r d) : e.finsuppDef_2.degree = d := by
  show ∑ i ∈ e.finsuppDef_2.support, e.finsuppDef_2 i = d
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  exact e.2

theorem AuxNs6794.aux_injective_lem_11 : Function.Injective (AuxNs6794.finsuppDef_2 (r := r) (d := d)) := by
  intro e e' h
  apply Subtype.ext
  funext l
  apply Fin.ext
  have := congrArg (fun f => f l) h
  simpa [AuxNs6794.finsuppDef_2] using this

theorem aux_lem_3015 (w : AuxNs6794 r d → F) : (aux_sym_4479 w).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_monomial _ e.aux_eq_lem_5845

theorem coeff_sum_le_of_number_field_lem_5 [NumberField F] (w : AuxNs6794 r d → F) :
    ∑ α ∈ (aux_sym_4479 w).support, logHeight₁ ((aux_sym_4479 w).coeff α) ≤ ∑ e, logHeight₁ (w e) := by
  classical
  have hnn : ∀ x : F, 0 ≤ logHeight₁ x := fun x => by
    rw [logHeight₁_eq_logHeight]
    exact logHeight_nonneg _
  have hinj := AuxNs6794.aux_injective_lem_11 (r := r) (d := d)
  have hcoeff : ∀ e, (aux_sym_4479 w).coeff e.finsuppDef_2 = w e := by
    intro e
    simp only [aux_sym_4479, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e (fun e' _ aux_sym_7719 => if_neg (fun h => aux_sym_7719 (hinj h))) (by simp)]
    simp
  have hsupp : (aux_sym_4479 w).support ⊆ Finset.univ.image (AuxNs6794.finsuppDef_2 (r := r) (d := d)) := by
    intro α hα
    by_contra hn
    apply (mem_support_iff.1 hα)
    simp only [aux_sym_4479, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun e _ => if_neg fun h => hn (Finset.mem_image.2 ⟨e, Finset.mem_univ _, h⟩)
  calc ∑ α ∈ (aux_sym_4479 w).support, logHeight₁ ((aux_sym_4479 w).coeff α)
      ≤ ∑ α ∈ Finset.univ.image (AuxNs6794.finsuppDef_2 (r := r) (d := d)),
          logHeight₁ ((aux_sym_4479 w).coeff α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => hnn _
    _ = ∑ e, logHeight₁ (w e) := by
        rw [Finset.sum_image fun e _ e' _ h => hinj h]
        simp_rw [hcoeff]

end h_step_36977


theorem coeff_eq_of_mvpoly_lem_49 {K : Type} [Field K] {r : ℕ} (d : ℕ) (p : MvPolynomial (Fin (r + 1)) K) :
    homogeneousComponent d p = aux_sym_4479 fun e : AuxNs6794 r d => p.coeff e.finsuppDef_2 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  simp only [aux_sym_4479, coeff_sum, coeff_monomial]
  split_ifs with hm
  · have hle : ∀ l, m l ≤ d := fun l => by
      rw [← hm]
      exact Finsupp.le_degree l m
    let e : AuxNs6794 r d := ⟨fun l => ⟨m l, Nat.lt_succ_of_le (hle l)⟩, by
      show ∑ l, m l = d
      rw [← Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
      exact hm⟩
    have he : e.finsuppDef_2 = m := by
      ext l
      rfl
    rw [Finset.sum_eq_single e (fun e' _ aux_sym_7719 => if_neg fun h =>
      aux_sym_7719 (AuxNs6794.aux_injective_lem_11 (h.trans he.symm))) (by simp), if_pos he, he]
  · refine (Finset.sum_eq_zero fun e _ => if_neg fun h => hm ?_).symm
    rw [← h]
    exact e.aux_eq_lem_5845

theorem eq_of_mvpoly_ring_hom_lem_59 {K E : Type} [Field K] [Field E] {r : ℕ} (f : K →+* E) (d : ℕ)
    (p : MvPolynomial (Fin (r + 1)) K) : homogeneousComponent d (map f p) = map f (homogeneousComponent d p) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem iff_of_submodule_linear_map_lem {K M N α γ : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (φ : M →ₗ[K] N) {u : γ → M} {v : α → M}
    (h : Submodule.span K (Set.range u) = Submodule.span K (Set.range v)) :
    (∀ c, φ (u c) = 0) ↔ ∀ a, φ (v a) = 0 := by
  have key : ∀ {β : Type} (x : β → M),
      (∀ c, φ (x c) = 0) ↔ Submodule.span K (Set.range x) ≤ LinearMap.ker φ :=
    fun x => by
      rw [Submodule.span_le, Set.range_subset_iff]
      rfl
  rw [key, key, h]

def mvpolyLinearMapSumDef (K : Type) [Field K] (r d : ℕ) :
    (AuxNs6794 r d → K) →ₗ[K] MvPolynomial (Fin (r + 1)) K :=
  ∑ e, (monomial e.finsuppDef_2).comp (LinearMap.proj e)

theorem aux_eq_lem_3378 {K : Type} [Field K] {r d : ℕ} (u : AuxNs6794 r d → K) :
    mvpolyLinearMapSumDef K r d u = aux_sym_4479 u := by
  simp [mvpolyLinearMapSumDef, aux_sym_4479]

theorem finrank_eq_of_number_field_alg_hom_lem {F F' K ι : Type} [Field F] [Field F'] [NumberField F'] [Field K] [NumberField K]
    [Algebra F F'] [Algebra F K] [Finite ι] (τ : F' →ₐ[F] K) (x : ι → F') :
    logHeight (fun i => τ (x i)) * finrank F F' = finrank F K * logHeight x := by
  letI : Algebra F' K := τ.toRingHom.toAlgebra
  haveI : IsScalarTower F F' K := IsScalarTower.of_algebraMap_eq fun a => (τ.commutes a).symm
  have h1 : logHeight (fun i => algebraMap F' K (x i)) = finrank F' K * logHeight x := finrank_alg_hom_eq_lem_5 x
  have h2 := Module.finrank_mul_finrank F F' K
  change logHeight (fun i => algebraMap F' K (x i)) * _ = _
  rw [h1, ← h2]
  push_cast
  ring

variable {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ} {ι' : Type} [Fintype ι'] {n : ℕ}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}

theorem aux_lem_3207 {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (h_step_34433 : aux_sym_5167.V.aux_sym_7037.aux_sym_388 g μ)
    (hθ : aeval (fun _ => θ) μ = 0) (hσ : ∀ i, AuxNs302 g θ (σ i))
    (h_step_25479 : ∀ j l, ∃ q, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l)
    (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
    [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
    (y : Fin (r + 1) → F') (b : Fin (r + 1)) (hb : y b = 1) (d : ℕ) :
    ∃ (s : ℕ) (w : Fin s → AuxNs6794 r d → F), s ≤ Fintype.card (AuxNs6794 r d) ∧
      (∀ x : Fin (r + 1) → E, (∀ i, ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) = 0) ↔
        ∀ (f : F' →ₐ[F] E) i j,
          aeval x (homogeneousComponent d (mvpolyAevalDef_86 (σ i) (law j) fun l => f (y l))) = 0) ∧
      ∀ i e, logHeight₁ (w i e) ≤
        s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F := by
  classical
  letI : Algebra k F' := ((algebraMap F F').comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let K : IntermediateField F E := IntermediateField.normalClosure F F' E
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  haveI : FiniteDimensional ℚ K := Module.Finite.trans F K
  haveI : NumberField K := ⟨⟩
  haveI : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k F E, IsScalarTower.algebraMap_apply k F K]
    rfl
  have hτ : ∀ f : F' →ₐ[F] E, ∃ τ : F' →ₐ[F] K, ∀ a, algebraMap K E (τ a) = f a := fun f =>
    ⟨f.codRestrict K.toSubalgebra (fun a => AlgHom.fieldRange_le_normalClosure f ⟨a, rfl⟩), fun a => rfl⟩
  let v : (F' →ₐ[F] K) × ι' × Fin n → AuxNs6794 r d → K :=
    fun a e => (mvpolyAevalDef_86 (σ a.2.1) (law a.2.2) fun l => a.1 (y l)).coeff e.finsuppDef_2
  have aux_sym_6589 : ∀ (τ : F' →ₐ[F] K) i j e,
      v (τ, i, j) e = τ ((mvpolyAevalDef_86 (σ i) (law j) y).coeff e.finsuppDef_2) := by
    intro τ i j e
    have := congrArg (fun q => q.coeff e.finsuppDef_2) (ring_hom_eq_of_mvpoly_alg_hom_lem (τ.restrictScalars k) (σ i) (law j) y)
    rw [coeff_map] at this
    exact this.symm
  have h_step_20424 : ∀ (s : K ≃ₐ[F] K) a, ∃ a', ∀ e, s (v a e) = v a' e := by
    rintro s ⟨τ, i, j⟩
    refine ⟨((s : K →ₐ[F] K).comp τ, i, j), fun e => ?_⟩
    rw [aux_sym_6589, aux_sym_6589]
    rfl
  set H' : ℝ := (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ F' with h_step_47210
  have hD' : (0 : ℝ) < finrank F F' := by exact_mod_cast Module.finrank_pos
  have h_step_41128 : (0 : ℝ) < finrank F K := by exact_mod_cast Module.finrank_pos
  have hh : ∀ a, logHeight (v a) ≤ finrank F K * H' / finrank F F' := by
    rintro ⟨τ, i, j⟩
    have aux_sym_10077 := finrank_coeff_le_of_number_field_lem_2 hμ h_step_34433 hθ (hσ i) (h_step_25479 j) y b hb
      (fun e : AuxNs6794 r d => e.finsuppDef_2)
    have heq := finrank_eq_of_number_field_alg_hom_lem τ
      (fun e : AuxNs6794 r d => (mvpolyAevalDef_86 (σ i) (law j) y).coeff e.finsuppDef_2)
    have h_step_55675 : v (τ, i, j) = fun e => τ ((mvpolyAevalDef_86 (σ i) (law j) y).coeff e.finsuppDef_2) := funext (aux_sym_6589 τ i j)
    rw [h_step_55675, le_div_iff₀ hD', heq]
    exact mul_le_mul_of_nonneg_left aux_sym_10077 (Nat.cast_nonneg _)
  obtain ⟨s, w, hs, h_step_26873, hw⟩ := finrank_submodule_le_of_galois_lem (F := F) (L := K) v h_step_20424 _ hh
  refine ⟨s, w, hs, fun x => ?_, fun i e => ?_⟩
  · let φ : (AuxNs6794 r d → K) →ₗ[K] E := (aeval x).toLinearMap.comp (mvpolyLinearMapSumDef K r d)
    have hφ : ∀ u, φ u = aeval x (aux_sym_4479 u) := fun u => by
      simp [φ, aux_eq_lem_3378]
    have aux_sym_1515 : ∀ (τ : F' →ₐ[F] K) i j, φ (v (τ, i, j)) =
        aeval x (homogeneousComponent d (mvpolyAevalDef_86 (σ i) (law j) fun l => algebraMap K E (τ (y l)))) := by
      intro τ i j
      have hm := ring_hom_eq_of_mvpoly_alg_hom_lem (IsScalarTower.toAlgHom k K E) (σ i) (law j) (fun l => τ (y l))
      simp only [IsScalarTower.coe_toAlgHom, IsScalarTower.coe_toAlgHom'] at hm
      rw [hφ, ← hm, eq_of_mvpoly_ring_hom_lem_59, aeval_map_algebraMap, coeff_eq_of_mvpoly_lem_49]
    have hleft : ∀ i, φ (fun e => algebraMap F K (w i e)) =
        ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) := fun i => by
      rw [hφ, alg_hom_aeval_eq_lem_16]
      simp only [← IsScalarTower.algebraMap_apply]
    simp_rw [← hleft]
    rw [iff_of_submodule_linear_map_lem φ h_step_26873]
    constructor
    · intro h f i j
      obtain ⟨τ, h_step_26793⟩ := hτ f
      have := h (τ, i, j)
      rw [aux_sym_1515] at this
      simpa only [h_step_26793] using this
    · rintro h ⟨τ, i, j⟩
      rw [aux_sym_1515]
      exact h ((IsScalarTower.toAlgHom F K E).comp τ) i j
  · have h_step_21179 : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
    have h_step_14406 : (finrank ℚ F' : ℝ) = finrank ℚ F * finrank F F' := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F F').symm
    have e1 : (s : ℝ) * (finrank F K * H' / finrank F F') + (s : ℝ) ^ 2 * finrank ℚ K =
        finrank F K * (s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F) := by
      rw [h_step_21179, h_step_47210, h_step_14406]
      field_simp
    exact le_of_mul_le_mul_left ((hw i e).trans_eq e1) h_step_41128

end AuxNs3019.AuxNs3294.AuxNs888
