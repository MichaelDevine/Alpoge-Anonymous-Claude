module
public import Proofs.AbelianHeights.LogCotangentHomogeneous2
public import Proofs.PolynomialRings.PolynomialRingsNs262MvpolyPolyMvpoly
public import Proofs.WittSubspace.PolynomialRingsNs262InfPlaceFinrank
public import Proofs.MatrixLinear.PolynomialRingsNs262LogHeightEq
public import Proofs.AbelianHeights.PolynomialRingsNs262TotDegLe
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs262
open NumberField Height Module MvPolynomial

def ArtinGaloisNs3134 (r d : ℕ) : Type := {e : Fin (r + 1) → Fin (d + 1) // ∑ l, (e l : ℕ) = d}

instance (r d : ℕ) : Fintype (ArtinGaloisNs3134 r d) := by unfold ArtinGaloisNs3134; infer_instance

def ArtinGaloisNs3134.IsCardLePred2 {r d : ℕ} (e : ArtinGaloisNs3134 r d) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (e.1 l : ℕ)

theorem mvpoly_poly_card_le_lem_70 (r d : ℕ) : Fintype.card (ArtinGaloisNs3134 r d) ≤ (d + 1) ^ (r + 1) := by
  unfold ArtinGaloisNs3134
  exact (Fintype.card_subtype_le _).trans (by simp)

def mvpolyPolySumDef_34 {F : Type} [Field F] {r d : ℕ} (w : ArtinGaloisNs3134 r d → F) : MvPolynomial (Fin (r + 1)) F :=
  ∑ e, monomial e.IsCardLePred2 (w e)

section h_step_hyp_41902
variable {F : Type} [Field F] {r d : ℕ}

theorem sum_prod_eq_lem_142 {E : Type} [Field E] [Algebra F E] (w : ArtinGaloisNs3134 r d → F) (x : Fin (r + 1) → E) :
    aeval x (mvpolyPolySumDef_34 w) = ∑ e, algebraMap F E (w e) * ∏ l, x l ^ (e.1 l : ℕ) := by
  simp only [mvpolyPolySumDef_34, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem ArtinGaloisNs3134.inj_supp_deg_mem_lem (e : ArtinGaloisNs3134 r d) : e.IsCardLePred2.degree = d := by
  show ∑ i ∈ e.IsCardLePred2.support, e.IsCardLePred2 i = d
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  exact e.2

theorem ArtinGaloisNs3134.inj_eq_lem_14 : Function.Injective (ArtinGaloisNs3134.IsCardLePred2 (r := r) (d := d)) := by
  intro e e' h
  apply Subtype.ext
  funext l
  apply Fin.ext
  have := congrArg (fun f => f l) h
  simpa [ArtinGaloisNs3134.IsCardLePred2] using this

theorem log_height_supp_coeff_le_lem (w : ArtinGaloisNs3134 r d → F) : (mvpolyPolySumDef_34 w).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_monomial _ e.inj_supp_deg_mem_lem

theorem log_height_supp_coeff_le_lem_2 [NumberField F] (w : ArtinGaloisNs3134 r d → F) :
    ∑ α ∈ (mvpolyPolySumDef_34 w).support, logHeight₁ ((mvpolyPolySumDef_34 w).coeff α) ≤ ∑ e, logHeight₁ (w e) := by
  classical
  have hnn : ∀ x : F, 0 ≤ logHeight₁ x := fun x => by
    rw [logHeight₁_eq_logHeight]
    exact logHeight_nonneg _
  have hinj := ArtinGaloisNs3134.inj_eq_lem_14 (r := r) (d := d)
  have hcoeff : ∀ e, (mvpolyPolySumDef_34 w).coeff e.IsCardLePred2 = w e := by
    intro e
    simp only [mvpolyPolySumDef_34, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e (fun e' _ matrix_linear_eq_zero_lem_1192 => if_neg (fun h => matrix_linear_eq_zero_lem_1192 (hinj h))) (by simp)]
    simp
  have hsupp : (mvpolyPolySumDef_34 w).support ⊆ Finset.univ.image (ArtinGaloisNs3134.IsCardLePred2 (r := r) (d := d)) := by
    intro α hα
    by_contra hn
    apply (mem_support_iff.1 hα)
    simp only [mvpolyPolySumDef_34, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun e _ => if_neg fun h => hn (Finset.mem_image.2 ⟨e, Finset.mem_univ _, h⟩)
  calc ∑ α ∈ (mvpolyPolySumDef_34 w).support, logHeight₁ ((mvpolyPolySumDef_34 w).coeff α)
      ≤ ∑ α ∈ Finset.univ.image (ArtinGaloisNs3134.IsCardLePred2 (r := r) (d := d)),
          logHeight₁ ((mvpolyPolySumDef_34 w).coeff α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => hnn _
    _ = ∑ e, logHeight₁ (w e) := by
        rw [Finset.sum_image fun e _ e' _ h => hinj h]
        simp_rw [hcoeff]

end h_step_hyp_41902


theorem coeff_eq_of_mvpoly_poly_lem_238 {K : Type} [Field K] {r : ℕ} (d : ℕ) (p : MvPolynomial (Fin (r + 1)) K) :
    homogeneousComponent d p = mvpolyPolySumDef_34 fun e : ArtinGaloisNs3134 r d => p.coeff e.IsCardLePred2 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  simp only [mvpolyPolySumDef_34, coeff_sum, coeff_monomial]
  split_ifs with hm
  · have hle : ∀ l, m l ≤ d := fun l => by
      rw [← hm]
      exact Finsupp.le_degree l m
    let e : ArtinGaloisNs3134 r d := ⟨fun l => ⟨m l, Nat.lt_succ_of_le (hle l)⟩, by
      show ∑ l, m l = d
      rw [← Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
      exact hm⟩
    have he : e.IsCardLePred2 = m := by
      ext l
      rfl
    rw [Finset.sum_eq_single e (fun e' _ matrix_linear_eq_zero_lem_1192 => if_neg fun h =>
      matrix_linear_eq_zero_lem_1192 (ArtinGaloisNs3134.inj_eq_lem_14 (h.trans he.symm))) (by simp), if_pos he, he]
  · refine (Finset.sum_eq_zero fun e _ => if_neg fun h => hm ?_).symm
    rw [← h]
    exact e.inj_supp_deg_mem_lem

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1338 {K E : Type} [Field K] [Field E] {r : ℕ} (f : K →+* E) (d : ℕ)
    (p : MvPolynomial (Fin (r + 1)) K) : homogeneousComponent d (map f p) = map f (homogeneousComponent d p) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem artin_galois_iff_of_submodule_lem_4 {K M N α γ : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (φ : M →ₗ[K] N) {u : γ → M} {v : α → M}
    (h : Submodule.span K (Set.range u) = Submodule.span K (Set.range v)) :
    (∀ c, φ (u c) = 0) ↔ ∀ a, φ (v a) = 0 := by
  have key : ∀ {β : Type} (x : β → M),
      (∀ c, φ (x c) = 0) ↔ Submodule.span K (Set.range x) ≤ LinearMap.ker φ :=
    fun x => by
      rw [Submodule.span_le, Set.range_subset_iff]
      rfl
  rw [key, key, h]

def mvpolyPolyDef_594 (K : Type) [Field K] (r d : ℕ) :
    (ArtinGaloisNs3134 r d → K) →ₗ[K] MvPolynomial (Fin (r + 1)) K :=
  ∑ e, (monomial e.IsCardLePred2).comp (LinearMap.proj e)

theorem artin_galois_eq_lem_2024 {K : Type} [Field K] {r d : ℕ} (u : ArtinGaloisNs3134 r d → K) :
    mvpolyPolyDef_594 K r d u = mvpolyPolySumDef_34 u := by
  simp [mvpolyPolyDef_594, mvpolyPolySumDef_34]

theorem log_height_finrank_eq_lem_4 {F F' K ι : Type} [Field F] [Field F'] [NumberField F'] [Field K] [NumberField K]
    [Algebra F F'] [Algebra F K] [Finite ι] (τ : F' →ₐ[F] K) (x : ι → F') :
    logHeight (fun i => τ (x i)) * finrank F F' = finrank F K * logHeight x := by
  letI : Algebra F' K := τ.toRingHom.toAlgebra
  haveI : IsScalarTower F F' K := IsScalarTower.of_algebraMap_eq fun a => (τ.commutes a).symm
  have h1 : logHeight (fun i => algebraMap F' K (x i)) = finrank F' K * logHeight x := log_height_finrank_eq_lem_34 x
  have h2 := Module.finrank_mul_finrank F F' K
  change logHeight (fun i => algebraMap F' K (x i)) * _ = _
  rw [h1, ← h2]
  push_cast
  ring

variable {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ} {ι' : Type} [Fintype ι'] {n : ℕ}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}

theorem lin_indep_prop_of_matrix_lem_2 {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (h_step_hyp_38966 : Arithmetic2.V.EffectiveForm.Bounded2 g μ)
    (hθ : aeval (fun _ => θ) μ = 0) (hσ : ∀ i, Sized2 g θ (σ i))
    (h_step_hyp_28838 : ∀ j l, ∃ q, Arithmetic2.V.EffectiveForm.Bounded2 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l)
    (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
    [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
    (y : Fin (r + 1) → F') (b : Fin (r + 1)) (hb : y b = 1) (d : ℕ) :
    ∃ (s : ℕ) (w : Fin s → ArtinGaloisNs3134 r d → F), s ≤ Fintype.card (ArtinGaloisNs3134 r d) ∧
      (∀ x : Fin (r + 1) → E, (∀ i, ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) = 0) ↔
        ∀ (f : F' →ₐ[F] E) i j,
          aeval x (homogeneousComponent d (mvpolyPolyMvpolyDef_338 (σ i) (law j) fun l => f (y l))) = 0) ∧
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
  let v : (F' →ₐ[F] K) × ι' × Fin n → ArtinGaloisNs3134 r d → K :=
    fun a e => (mvpolyPolyMvpolyDef_338 (σ a.2.1) (law a.2.2) fun l => a.1 (y l)).coeff e.IsCardLePred2
  have core_arithmetic_eq_lem_15176 : ∀ (τ : F' →ₐ[F] K) i j e,
      v (τ, i, j) e = τ ((mvpolyPolyMvpolyDef_338 (σ i) (law j) y).coeff e.IsCardLePred2) := by
    intro τ i j e
    have := congrArg (fun q => q.coeff e.IsCardLePred2) (polynomial_rings_eq_of_mvpoly_poly_lem_430 (τ.restrictScalars k) (σ i) (law j) y)
    rw [coeff_map] at this
    exact this.symm
  have h_step_hyp_23066 : ∀ (s : K ≃ₐ[F] K) a, ∃ a', ∀ e, s (v a e) = v a' e := by
    rintro s ⟨τ, i, j⟩
    refine ⟨((s : K →ₐ[F] K).comp τ, i, j), fun e => ?_⟩
    rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176]
    rfl
  set H' : ℝ := (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ F' with h_lt_hyp_1960
  have hD' : (0 : ℝ) < finrank F F' := by exact_mod_cast Module.finrank_pos
  have h_ne_zero_hyp_1494 : (0 : ℝ) < finrank F K := by exact_mod_cast Module.finrank_pos
  have hh : ∀ a, logHeight (v a) ≤ finrank F K * H' / finrank F F' := by
    rintro ⟨τ, i, j⟩
    have artin_galois_le_lem_3434 := abelian_heights_prop_of_mvpoly_poly_lem_96 hμ h_step_hyp_38966 hθ (hσ i) (h_step_hyp_28838 j) y b hb
      (fun e : ArtinGaloisNs3134 r d => e.IsCardLePred2)
    have heq := log_height_finrank_eq_lem_4 τ
      (fun e : ArtinGaloisNs3134 r d => (mvpolyPolyMvpolyDef_338 (σ i) (law j) y).coeff e.IsCardLePred2)
    have h_eq_hyp_9734 : v (τ, i, j) = fun e => τ ((mvpolyPolyMvpolyDef_338 (σ i) (law j) y).coeff e.IsCardLePred2) := funext (core_arithmetic_eq_lem_15176 τ i j)
    rw [h_eq_hyp_9734, le_div_iff₀ hD', heq]
    exact mul_le_mul_of_nonneg_left artin_galois_le_lem_3434 (Nat.cast_nonneg _)
  obtain ⟨s, w, hs, h_mem_hyp_2074, hw⟩ := log_height_finrank_exists_of_galois_lem (F := F) (L := K) v h_step_hyp_23066 _ hh
  refine ⟨s, w, hs, fun x => ?_, fun i e => ?_⟩
  · let φ : (ArtinGaloisNs3134 r d → K) →ₗ[K] E := (aeval x).toLinearMap.comp (mvpolyPolyDef_594 K r d)
    have hφ : ∀ u, φ u = aeval x (mvpolyPolySumDef_34 u) := fun u => by
      simp [φ, artin_galois_eq_lem_2024]
    have zmodDef_48 : ∀ (τ : F' →ₐ[F] K) i j, φ (v (τ, i, j)) =
        aeval x (homogeneousComponent d (mvpolyPolyMvpolyDef_338 (σ i) (law j) fun l => algebraMap K E (τ (y l)))) := by
      intro τ i j
      have hm := polynomial_rings_eq_of_mvpoly_poly_lem_430 (IsScalarTower.toAlgHom k K E) (σ i) (law j) (fun l => τ (y l))
      simp only [IsScalarTower.coe_toAlgHom, IsScalarTower.coe_toAlgHom'] at hm
      rw [hφ, ← hm, polynomial_rings_eq_of_mvpoly_poly_lem_1338, aeval_map_algebraMap, coeff_eq_of_mvpoly_poly_lem_238]
    have hleft : ∀ i, φ (fun e => algebraMap F K (w i e)) =
        ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) := fun i => by
      rw [hφ, sum_prod_eq_lem_142]
      simp only [← IsScalarTower.algebraMap_apply]
    simp_rw [← hleft]
    rw [artin_galois_iff_of_submodule_lem_4 φ h_mem_hyp_2074]
    constructor
    · intro h f i j
      obtain ⟨τ, h_le_hyp_7494⟩ := hτ f
      have := h (τ, i, j)
      rw [zmodDef_48] at this
      simpa only [h_le_hyp_7494] using this
    · rintro h ⟨τ, i, j⟩
      rw [zmodDef_48]
      exact h ((IsScalarTower.toAlgHom F K E).comp τ) i j
  · have h_ne_zero_hyp_738 : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
    have h_finrank_eq_hyp_10 : (finrank ℚ F' : ℝ) = finrank ℚ F * finrank F F' := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F F').symm
    have e1 : (s : ℝ) * (finrank F K * H' / finrank F F') + (s : ℝ) ^ 2 * finrank ℚ K =
        finrank F K * (s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F) := by
      rw [h_ne_zero_hyp_738, h_lt_hyp_1960, h_finrank_eq_hyp_10]
      field_simp
    exact le_of_mul_le_mul_left ((hw i e).trans_eq e1) h_ne_zero_hyp_1494

end Corollaries.LogCotangent.PolynomialRingsNs262
