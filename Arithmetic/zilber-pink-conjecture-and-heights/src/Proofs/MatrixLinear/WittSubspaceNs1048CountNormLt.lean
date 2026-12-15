module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
public import Proofs.MatrixLinear.WittSubspaceNs1048ConvexMeasure112
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs420WittSubspaceLe

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

private theorem norm_lt_lem (hw : ∀ v, 0 < w v) : (0 : ℝ) < (Fintype.card σ).factorial * ∏ v, w v :=
  mul_pos (by exact_mod_cast Nat.factorial_pos _) (Finset.prod_pos fun v _ => hw v)

theorem card_ncard_abs_le_lem_4 (hw : ∀ v, 0 < w v) (T : ℝ) :
    {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  CombinatoricsGraphNs420.det_log_exists_of_fin_place_matrix_lem hw T

theorem card_ncard_abs_le_lem_8 (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have h := CombinatoricsGraphNs420.card_ncard_prod_le_lem hw Finset.univ T hT
  rw [CombinatoricsGraphNs420.abs_eq_lem_678, Finset.card_univ] at h
  rwa [div_le_iff₀ (norm_lt_lem hw), mul_comm]

theorem matrix_linear_prop_of_poly_inj_lem (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have h := CombinatoricsGraphNs420.card_ncard_sum_le_lem hw Finset.univ T hT
  rw [CombinatoricsGraphNs420.abs_eq_lem_678, Finset.card_univ] at h
  rwa [le_div_iff₀ (norm_lt_lem hw), mul_comm]

end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

def matrixLinearDef_60 (v : ConvexMeasureNs106 dep) : ConvexMeasureNs106 dep :=
  ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_lem_30 (v : ConvexMeasureNs106 dep) : matrixLinearDef_60 (matrixLinearDef_60 v) = v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  exact Subtype.ext (by simp only [matrixLinearDef_60, Prod.mk.injEq, true_and]; omega)

private theorem matrix_linear_eq_lem_7436 {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) := by
  rw [Finsupp.mapDomain, map_finsuppSum]
  simp [Finsupp.weight_single]

omit [Fintype ι] [DecidableEq ι] in
private theorem matrix_linear_eq_lem_12490 (ω : ι → ℝ) (v : ConvexMeasureNs106 dep) :
    ω (matrixLinearDef_60 v).1.1 / (p : ℝ) ^ (matrixLinearDef_60 v).1.2 = ω v.1.1 * val_iff_lem_160 p v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1 - k) * (p : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  simp only [matrixLinearDef_60, val_iff_lem_160, e]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_ne_zero_lem_294 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    matrixLinearDef_1512 p ω (a.mapDomain matrixLinearDef_60) = deg_ne_lem p ω a := by
  rw [matrixLinearDef_1512, matrix_linear_eq_lem_7436, deg_ne_lem, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v _ => by rw [matrix_linear_eq_lem_12490]

omit [Fintype ι] [DecidableEq ι] in
private theorem ncard_abs_eq_lem_6 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : CombinatoricsGraphNs4 dep | P (deg_ne_lem p ω a) (deg_ne_lem p ω' a)}.ncard =
      {a : CombinatoricsGraphNs4 dep | P (matrixLinearDef_1512 p ω a) (matrixLinearDef_1512 p ω' a)}.ncard := by
  have hff : ∀ a : CombinatoricsGraphNs4 dep, (a.mapDomain matrixLinearDef_60).mapDomain matrixLinearDef_60 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show matrixLinearDef_60 ∘ matrixLinearDef_60 = id from funext matrix_linear_eq_lem_30, Finsupp.mapDomain_id]
  have e : {a : CombinatoricsGraphNs4 dep | P (deg_ne_lem p ω a) (deg_ne_lem p ω' a)} =
      (·.mapDomain matrixLinearDef_60) ⁻¹' {a | P (matrixLinearDef_1512 p ω a) (matrixLinearDef_1512 p ω' a)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, matrix_linear_ne_zero_lem_294]
  rw [e, Set.ncard_preimage_of_injective_subset_range (Function.LeftInverse.injective hff)
    fun a _ => ⟨_, hff a⟩]

private theorem finrank_ncard_eq_lem_2 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard := by
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K s), Nat.card_coe_set_eq]

private theorem matrix_linear_eq_lem_5862 {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) := by
  ext Q
  simp only [Submodule.mem_inf, mem_restrictSupport_iff, Set.subset_inter_iff]

omit [DecidableEq ι] in
private theorem abs_lt_lem_366 (N : ℝ) : {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N}.Finite :=
  (abs_le_lem_1396 (p := p) N).subset fun _ (ha : deg_ne_lem p 1 _ < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_eq_of_submodule_lem_12 (N : ℝ) (M : Submodule K (CoreArithmeticNs16 K dep)) :
    Module.finrank K ↥(submoduleDef_258 p dep K N ⊓ M) + Module.finrank K (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N M) =
      Module.finrank K (submoduleDef_258 p dep K N) := by
  have hc : M.comap (submoduleDef_258 p dep K N).subtype = (submoduleDef_258 p dep K N ⊓ M).comap (submoduleDef_258 p dep K N).subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [poly_deriv_ne_zero_of_inf_place_finrank_lem, ← Subspace.finrank_add_finrank_dualAnnihilator_eq (M.comap (submoduleDef_258 p dep K N).subtype)]
  congr 1; rw [hc]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq.symm

omit [DecidableEq ι] in
private theorem finrank_ncard_lt_of_submodule_lem {N : ℝ} {M : Submodule K (CoreArithmeticNs16 K dep)} {s : Set (CombinatoricsGraphNs4 dep)}
    (h : Module.finrank K ↥(submoduleDef_258 p dep K N ⊓ M) =
      Module.finrank K ↥(submoduleDef_258 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N M) = ({a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N} \ s).ncard := by
  have h1 := finrank_eq_of_submodule_lem_12 (p := p) N M
  have h2 : Module.finrank K ↥(submoduleDef_258 p dep K N) = {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N}.ncard :=
    finrank_ncard_eq_lem_2 _
  have h3 : Module.finrank K ↥(submoduleDef_258 p dep K N ⊓ restrictSupport K s) =
      ({a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N} ∩ s).ncard := by
    rw [submoduleDef_258, IsSubmoduleAbsLtPred2, matrix_linear_eq_lem_5862, finrank_ncard_eq_lem_2]
  have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N} s
    (abs_lt_lem_366 N)
  omega

private theorem finrank_eq_of_submodule_lem_32 {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  let e : V ≃ₗ[K] V := LinearEquiv.ofLinearMap g f (LinearMap.ext hgf) (LinearMap.ext hfg)
  have hm : (U ⊓ M).map (e : V →ₗ[K] V) = U ⊓ M.comap f := by
    ext x
    rw [Submodule.mem_map_equiv]
    exact ⟨fun h => ⟨hgf x ▸ hg _ h.1, h.2⟩, fun h => ⟨hf x h.1, h.2⟩⟩
  rw [← hm, LinearEquiv.finrank_map_eq]

private theorem finrank_eq_of_submodule_lem_4 (N : ℝ) (y : ArtinGaloisNs1088 p ι K) (M : Submodule K (CoreArithmeticNs16 K dep)) :
    Module.finrank K ↥(submoduleDef_258 p dep K N ⊓ M.comap (mvpoly_poly_eq_lem_4 dep K y).toLinearMap) =
      Module.finrank K ↥(submoduleDef_258 p dep K N ⊓ M) := by
  have h1 : ∀ z : ArtinGaloisNs1088 p ι K, ∀ Q, mvpoly_poly_eq_lem_4 dep K z (mvpoly_poly_eq_lem_4 dep K (-z) Q) = Q := fun z Q => by
    rw [← artin_galois_eq_zero_lem_142, add_neg_cancel, matrix_linear_eq_zero_lem_934, AlgHom.id_apply]
  have hnn : ∀ l, (0 : ℝ) ≤ (1 : ι → ℝ) l := fun _ => zero_le_one
  refine finrank_eq_of_submodule_lem_32 (g := (mvpoly_poly_eq_lem_4 dep K (-y)).toLinearMap) (h1 y) (fun Q => ?_)
    (fun _ => witt_subspace_mem_lem_660 hnn y) (fun _ => witt_subspace_mem_lem_660 hnn (-y)) M
  have h2 := h1 (-y) Q
  rw [neg_neg] at h2
  exact h2

theorem finrank_ncard_abs_lt_lem (N : ℝ) :
    Module.finrank K (IsSubmoduleAbsLtPred2 p dep K 1 N) = {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N}.ncard :=
  finrank_ncard_eq_lem_2 _

theorem finrank_ncard_abs_lt_lem_2 (N : ℝ) :
    Module.finrank K (SubmoduleStruct50 p dep K N) = {a : CombinatoricsGraphNs4 dep | matrixLinearDef_1512 p 1 a < N}.ncard := by
  rw [show Module.finrank K (SubmoduleStruct50 p dep K N) = Module.finrank K (submoduleDef_258 p dep K N) from
    Subspace.dual_finrank_eq, submoduleDef_258, finrank_ncard_abs_lt_lem]
  exact ncard_abs_eq_lem_6 1 1 fun x _ => x < N

theorem finrank_ncard_abs_le_lem (N : ℝ) (y : ArtinGaloisNs1088 p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (submoduleDef_36 dep K y ω θ)) =
      {a : CombinatoricsGraphNs4 dep | matrixLinearDef_1512 p 1 a < N ∧ matrixLinearDef_1512 p ω a ≤ θ}.ncard := by
  rw [finrank_ncard_lt_of_submodule_lem (M := submoduleDef_36 dep K y ω θ) (s := {a | θ < deg_ne_lem p ω a})
    (finrank_eq_of_submodule_lem_4 N y (IsSubmoduleAbsLtPred6 p dep K ω θ))]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (ncard_abs_eq_lem_6 1 ω fun x z => x < N ∧ z ≤ θ)

theorem finrank_ncard_abs_le_lem_4 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (IsSubmoduleAbsLtPred2 p dep K τ γ)) =
      {a : CombinatoricsGraphNs4 dep | matrixLinearDef_1512 p 1 a < N ∧ γ ≤ matrixLinearDef_1512 p τ a}.ncard := by
  rw [finrank_ncard_lt_of_submodule_lem (M := IsSubmoduleAbsLtPred2 p dep K τ γ) (s := {a | deg_ne_lem p τ a < γ}) rfl]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (ncard_abs_eq_lem_6 1 τ fun x z => x < N ∧ γ ≤ z)

theorem finrank_card_le_lem_20 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N)
    (hb : (Fintype.card (ConvexMeasureNs106 dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (ConvexMeasureNs106 dep) * Module.finrank K (SubmoduleStruct50 p dep K N) ≤
      Module.finrank K (IsSubmoduleAbsLtPred2 p dep K 1 (θ * N)) := by
  set w : ConvexMeasureNs106 dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * val_iff_lem_160 p v
  have hw : ∀ v, 0 < w v := fun v => by simpa [w] using witt_subspace_le_lem_354 (p := p) v
  have hs : 0 ≤ ∑ v, w v ∧ ∑ v, w v ≤ N := by
    refine ⟨Finset.sum_nonneg fun v _ => (hw v).le,
      (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans (by simpa using hb)⟩
    simpa [w] using prime_le_lem_34 (p := p) v
  have hA : (Module.finrank K (SubmoduleStruct50 p dep K N) : ℝ) ≤
      {a : CombinatoricsGraphNs4 dep | Finsupp.weight w a ≤ N}.ncard := by
    rw [show Module.finrank K (SubmoduleStruct50 p dep K N) = Module.finrank K (submoduleDef_258 p dep K N) from
      Subspace.dual_finrank_eq, submoduleDef_258, finrank_ncard_abs_lt_lem]
    exact_mod_cast Set.ncard_le_ncard (fun a (ha : deg_ne_lem p 1 a < N) => ha.le)
      (card_ncard_abs_le_lem_4 hw N)
  rw [finrank_ncard_abs_lt_lem]
  set b := Fintype.card (ConvexMeasureNs106 dep)
  have hc := (norm_lt_lem hw).le
  calc _ ≤ (θ / 2) ^ b * ((2 * N) ^ b / (b.factorial * ∏ v, w v)) := by
        gcongr
        exact (hA.trans (matrix_linear_prop_of_poly_inj_lem hw hN.le)).trans (by gcongr <;> linarith)
    _ = (θ * N) ^ b / (b.factorial * ∏ v, w v) := by
        rw [mul_div_assoc', ← mul_pow]
        congr 2
        ring
    _ ≤ _ := card_ncard_abs_le_lem_8 hw (mul_pos hθ hN)

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
