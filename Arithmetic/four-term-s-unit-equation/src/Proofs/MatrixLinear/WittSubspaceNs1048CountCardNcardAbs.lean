module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
public import Proofs.MatrixLinear.WittSubspaceNs1048ConvexMeasure112
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs420SuppLe32

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

theorem card_ncard_abs_le_lem_4 (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  CombinatoricsGraphNs420.det_log_exists_of_fin_place_matrix_lem hw T

theorem card_ncard_abs_le_lem_8 (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := CombinatoricsGraphNs420.card_ncard_prod_le_lem hw Finset.univ T hT
  rw [CombinatoricsGraphNs420.abs_eq_lem_678, Finset.card_univ] at h
  rwa [div_le_iff₀' (by positivity)]

theorem matrix_linear_prop_of_poly_inj_lem (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := CombinatoricsGraphNs420.card_ncard_sum_le_lem hw Finset.univ T hT
  rw [CombinatoricsGraphNs420.abs_eq_lem_678, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

def matrixLinearDef_60 (v : ConvexMeasureNs106 dep) : ConvexMeasureNs106 dep := ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_lem_30 (v : ConvexMeasureNs106 dep) : matrixLinearDef_60 (matrixLinearDef_60 v) = v := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have := v.2
  show dep v.1.1 - 1 - (dep v.1.1 - 1 - v.1.2) = v.1.2
  omega

private theorem matrix_linear_eq_lem_7436 {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) :=
  Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • w v) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_ne_zero_lem_294 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) : matrixLinearDef_1512 p ω (a.mapDomain matrixLinearDef_60) = deg_ne_lem p ω a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (matrix_linear_eq_lem_7436 _ matrixLinearDef_60 a).trans (Finset.sum_congr rfl fun v _ => congrArg (a v • ·) ?_)
  have core_arithmetic_eq_lem_15176 : dep v.1.1 = v.1.2 + 1 + (dep v.1.1 - 1 - v.1.2) := by have := v.2; omega
  show ω v.1.1 / (p : ℝ) ^ (dep v.1.1 - 1 - v.1.2) = ω v.1.1 * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1)
  conv_rhs => rw [core_arithmetic_eq_lem_15176, pow_add _ (v.1.2 + 1)]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem ncard_abs_eq_lem_6 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : CombinatoricsGraphNs4 dep | P (deg_ne_lem p ω a) (deg_ne_lem p ω' a)}.ncard = {a : CombinatoricsGraphNs4 dep | P (matrixLinearDef_1512 p ω a) (matrixLinearDef_1512 p ω' a)}.ncard := by
  have hinv : ∀ a : CombinatoricsGraphNs4 dep, (a.mapDomain matrixLinearDef_60).mapDomain matrixLinearDef_60 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (matrixLinearDef_60 ∘ matrixLinearDef_60 : ConvexMeasureNs106 dep → ConvexMeasureNs106 dep) = id from funext matrix_linear_eq_lem_30, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain matrixLinearDef_60) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, matrix_linear_ne_zero_lem_294] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain matrixLinearDef_60, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← matrix_linear_ne_zero_lem_294, hinv] using hb

private theorem finrank_ncard_eq_lem_2 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

private theorem matrix_linear_eq_lem_5862 {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm

omit [DecidableEq ι] in
private theorem abs_lt_lem_366 (N : ℝ) : {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N}.Finite :=
  (abs_le_lem_1396 (p := p) N).subset fun a (ha : deg_ne_lem p 1 a < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_eq_of_submodule_lem_12 (N : ℝ) (M : Submodule K (CoreArithmeticNs16 K dep)) :
    Module.finrank K ↥(submoduleDef_258 p dep K N ⊓ M) + Module.finrank K (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N M) = Module.finrank K (submoduleDef_258 p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [DecidableEq ι] in
private theorem finrank_ncard_lt_of_submodule_lem {N : ℝ} {M : Submodule K (CoreArithmeticNs16 K dep)} {s : Set (CombinatoricsGraphNs4 dep)}
    (h : Module.finrank K ↥(submoduleDef_258 p dep K N ⊓ M) = Module.finrank K ↥(submoduleDef_258 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N M) = ({a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N} \ s).ncard := by
  have h₁ := finrank_eq_of_submodule_lem_12 (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (abs_lt_lem_366 (p := p) (dep := dep) N)
  have h₃ : submoduleDef_258 p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N} ∩ s) :=
    matrix_linear_eq_lem_5862 _ _
  have h₄ : Module.finrank K (submoduleDef_258 p dep K N) = {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N}.ncard := finrank_ncard_eq_lem_2 _
  rw [h, h₃, h₄, finrank_ncard_eq_lem_2] at h₁
  omega

private theorem finrank_eq_of_submodule_lem_32 {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq

private theorem finrank_eq_of_submodule_lem_4 (N : ℝ) (y : ArtinGaloisNs1088 p ι K) (M : Submodule K (CoreArithmeticNs16 K dep)) :
    Module.finrank K ↥(submoduleDef_258 p dep K N ⊓ M.comap (mvpoly_poly_eq_lem_4 dep K y).toLinearMap) = Module.finrank K ↥(submoduleDef_258 p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : ArtinGaloisNs1088 p ι K), z + z' = 0 → ∀ Q, mvpoly_poly_eq_lem_4 dep K z (mvpoly_poly_eq_lem_4 dep K z' Q) = Q := fun z z' h Q => by
    rw [← artin_galois_eq_zero_lem_142, h, matrix_linear_eq_zero_lem_934, AlgHom.id_apply]
  exact finrank_eq_of_submodule_lem_32 (g := (mvpoly_poly_eq_lem_4 dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => witt_subspace_mem_lem_660 (fun _ => zero_le_one) y)
    (fun _ => witt_subspace_mem_lem_660 (fun _ => zero_le_one) (-y)) M

theorem finrank_ncard_abs_lt_lem (N : ℝ) :
    Module.finrank K (IsSubmoduleAbsLtPred2 p dep K 1 N) = {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N}.ncard :=
  finrank_ncard_eq_lem_2 _

theorem finrank_ncard_abs_lt_lem_2 (N : ℝ) :
    Module.finrank K (SubmoduleStruct50 p dep K N) = {a : CombinatoricsGraphNs4 dep | matrixLinearDef_1512 p 1 a < N}.ncard := by
  rw [Subspace.dual_finrank_eq, finrank_ncard_abs_lt_lem]
  exact ncard_abs_eq_lem_6 1 1 fun x _ => x < N

theorem finrank_ncard_abs_le_lem (N : ℝ) (y : ArtinGaloisNs1088 p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (submoduleDef_36 dep K y ω θ)) =
      {a : CombinatoricsGraphNs4 dep | matrixLinearDef_1512 p 1 a < N ∧ matrixLinearDef_1512 p ω a ≤ θ}.ncard := by
  refine (finrank_ncard_lt_of_submodule_lem (s := {a | θ < deg_ne_lem p ω a}) (finrank_eq_of_submodule_lem_4 N y _)).trans ?_
  rw [← ncard_abs_eq_lem_6 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp

theorem finrank_ncard_abs_le_lem_4 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (IsSubmoduleAbsLtPred2 p dep K τ γ)) =
      {a : CombinatoricsGraphNs4 dep | matrixLinearDef_1512 p 1 a < N ∧ γ ≤ matrixLinearDef_1512 p τ a}.ncard := by
  refine (finrank_ncard_lt_of_submodule_lem (s := {a | deg_ne_lem p τ a < γ}) rfl).trans ?_
  rw [← ncard_abs_eq_lem_6 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp

theorem finrank_card_le_lem_20 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (ConvexMeasureNs106 dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (ConvexMeasureNs106 dep) * Module.finrank K (SubmoduleStruct50 p dep K N) ≤
      Module.finrank K (IsSubmoduleAbsLtPred2 p dep K 1 (θ * N)) := by
  let w : ConvexMeasureNs106 dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * val_iff_lem_160 p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (witt_subspace_le_lem_354 v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (prime_le_lem_34 v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (ConvexMeasureNs106 dep) / ((Fintype.card (ConvexMeasureNs106 dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N}.ncard ≤ {a : CombinatoricsGraphNs4 dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : deg_ne_lem p 1 a < N) => ha.le) (card_ncard_abs_le_lem_4 hw N)
    refine (Nat.cast_le.mpr h₁).trans ((matrix_linear_prop_of_poly_inj_lem hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, finrank_ncard_abs_lt_lem, finrank_ncard_abs_lt_lem]
  refine le_trans ?_ (card_ncard_abs_le_lem_8 hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
