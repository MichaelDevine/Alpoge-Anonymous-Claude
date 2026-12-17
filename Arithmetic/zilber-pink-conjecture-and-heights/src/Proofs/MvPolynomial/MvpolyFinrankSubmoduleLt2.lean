module
public import Proofs.WittVector.WittMvpolyFinrankLt2
public import Proofs.MvPolynomial.MvpolyPolySubmodule18
import Proofs.Finset.FinsetCardFinsuppLe5

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

private theorem aux_lt_lem_7 (hw : ∀ v, 0 < w v) : (0 : ℝ) < (Fintype.card σ).factorial * ∏ v, w v :=
  mul_pos (by exact_mod_cast Nat.factorial_pos _) (Finset.prod_pos fun v _ => hw v)

theorem finsupp_le_lem_16 (hw : ∀ v, 0 < w v) (T : ℝ) :
    {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  AuxNs2834.aux_le_lem_89 hw T

theorem aux_le_lem_6238 (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have h := AuxNs2834.card_prod_le_of_finset_lem_3 hw Finset.univ T hT
  rw [AuxNs2834.finset_finsupp_eq_lem_2, Finset.card_univ] at h
  rwa [div_le_iff₀ (aux_lt_lem_7 hw), mul_comm]

theorem aux_le_lem_100 (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have h := AuxNs2834.aux_le_lem_1155 hw Finset.univ T hT
  rw [AuxNs2834.finset_finsupp_eq_lem_2, Finset.card_univ] at h
  rwa [le_div_iff₀ (aux_lt_lem_7 hw), mul_comm]

end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

def aux_decl_442 (v : aux_sym_384 dep) : aux_sym_384 dep :=
  ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_37 (v : aux_sym_384 dep) : aux_decl_442 (aux_decl_442 v) = v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  exact Subtype.ext (by simp only [aux_decl_442, Prod.mk.injEq, true_and]; omega)

private theorem aux_eq_lem_8657 {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) := by
  rw [Finsupp.mapDomain, map_finsuppSum]
  simp [Finsupp.weight_single]

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_14739 (ω : ι → ℝ) (v : aux_sym_384 dep) :
    ω (aux_decl_442 v).1.1 / (p : ℝ) ^ (aux_decl_442 v).1.2 = ω v.1.1 * aux_sym_3308 p v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1 - k) * (p : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  simp only [aux_decl_442, aux_sym_3308, e]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_5132 (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_10383 p ω (a.mapDomain aux_decl_442) = aux_sym_377 p ω a := by
  rw [aux_sym_10383, aux_eq_lem_8657, aux_sym_377, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v _ => by rw [aux_eq_lem_14739]

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_lem_20410 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : aux_sym_87 dep | P (aux_sym_377 p ω a) (aux_sym_377 p ω' a)}.ncard =
      {a : aux_sym_87 dep | P (aux_sym_10383 p ω a) (aux_sym_10383 p ω' a)}.ncard := by
  have hff : ∀ a : aux_sym_87 dep, (a.mapDomain aux_decl_442).mapDomain aux_decl_442 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show aux_decl_442 ∘ aux_decl_442 = id from funext aux_eq_lem_37, Finsupp.mapDomain_id]
  have e : {a : aux_sym_87 dep | P (aux_sym_377 p ω a) (aux_sym_377 p ω' a)} =
      (·.mapDomain aux_decl_442) ⁻¹' {a | P (aux_sym_10383 p ω a) (aux_sym_10383 p ω' a)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, aux_eq_lem_5132]
  rw [e, Set.ncard_preimage_of_injective_subset_range (Function.LeftInverse.injective hff)
    fun a _ => ⟨_, hff a⟩]

private theorem finrank_eq_lem_43 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard := by
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K s), Nat.card_coe_set_eq]

private theorem aux_eq_lem_6891 {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) := by
  ext Q
  simp only [Submodule.mem_inf, mem_restrictSupport_iff, Set.subset_inter_iff]

omit [DecidableEq ι] in
private theorem aux_lt_lem_912 (N : ℝ) : {a : aux_sym_87 dep | aux_sym_377 p 1 a < N}.Finite :=
  (aux_le_lem_6122 (p := p) N).subset fun _ (ha : aux_sym_377 p 1 _ < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_of_submodule_lem_2 (N : ℝ) (M : Submodule K (AuxStruct4 K dep)) :
    Module.finrank K ↥(aux_sym_8139 p dep K N ⊓ M) + Module.finrank K (aux_decl_558 p dep K N M) =
      Module.finrank K (aux_sym_8139 p dep K N) := by
  have hc : M.comap (aux_sym_8139 p dep K N).subtype = (aux_sym_8139 p dep K N ⊓ M).comap (aux_sym_8139 p dep K N).subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [aux_decl_558, ← Subspace.finrank_add_finrank_dualAnnihilator_eq (M.comap (aux_sym_8139 p dep K N).subtype)]
  congr 1; rw [hc]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq.symm

omit [DecidableEq ι] in
private theorem finrank_lt_of_submodule_lem {N : ℝ} {M : Submodule K (AuxStruct4 K dep)} {s : Set (aux_sym_87 dep)}
    (h : Module.finrank K ↥(aux_sym_8139 p dep K N ⊓ M) =
      Module.finrank K ↥(aux_sym_8139 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (aux_decl_558 p dep K N M) = ({a : aux_sym_87 dep | aux_sym_377 p 1 a < N} \ s).ncard := by
  have h1 := finrank_of_submodule_lem_2 (p := p) N M
  have h2 : Module.finrank K ↥(aux_sym_8139 p dep K N) = {a : aux_sym_87 dep | aux_sym_377 p 1 a < N}.ncard :=
    finrank_eq_lem_43 _
  have h3 : Module.finrank K ↥(aux_sym_8139 p dep K N ⊓ restrictSupport K s) =
      ({a : aux_sym_87 dep | aux_sym_377 p 1 a < N} ∩ s).ncard := by
    rw [aux_sym_8139, submoduleDef_41, aux_eq_lem_6891, finrank_eq_lem_43]
  have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard {a : aux_sym_87 dep | aux_sym_377 p 1 a < N} s
    (aux_lt_lem_912 N)
  omega

private theorem finrank_comap_eq_of_submodule_lem {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  let e : V ≃ₗ[K] V := LinearEquiv.ofLinearMap g f (LinearMap.ext hgf) (LinearMap.ext hfg)
  have hm : (U ⊓ M).map (e : V →ₗ[K] V) = U ⊓ M.comap f := by
    ext x
    rw [Submodule.mem_map_equiv]
    exact ⟨fun h => ⟨hgf x ▸ hg _ h.1, h.2⟩, fun h => ⟨hf x h.1, h.2⟩⟩
  rw [← hm, LinearEquiv.finrank_map_eq]

private theorem finrank_comap_of_submodule_lem (N : ℝ) (y : aux_sym_3628 p ι K) (M : Submodule K (AuxStruct4 K dep)) :
    Module.finrank K ↥(aux_sym_8139 p dep K N ⊓ M.comap (aux_sym_79 dep K y).toLinearMap) =
      Module.finrank K ↥(aux_sym_8139 p dep K N ⊓ M) := by
  have h1 : ∀ z : aux_sym_3628 p ι K, ∀ Q, aux_sym_79 dep K z (aux_sym_79 dep K (-z) Q) = Q := fun z Q => by
    rw [← aux_eq_lem_2881, add_neg_cancel, aux_eq_lem_9178, AlgHom.id_apply]
  have hnn : ∀ l, (0 : ℝ) ≤ (1 : ι → ℝ) l := fun _ => zero_le_one
  refine finrank_comap_eq_of_submodule_lem (g := (aux_sym_79 dep K (-y)).toLinearMap) (h1 y) (fun Q => ?_)
    (fun _ => aux_mem_lem_2768 hnn y) (fun _ => aux_mem_lem_2768 hnn (-y)) M
  have h2 := h1 (-y) Q
  rw [neg_neg] at h2
  exact h2

theorem finrank_lt_lem_3 (N : ℝ) :
    Module.finrank K (submoduleDef_41 p dep K 1 N) = {a : aux_sym_87 dep | aux_sym_377 p 1 a < N}.ncard :=
  finrank_eq_lem_43 _

theorem finrank_lem_2 (N : ℝ) :
    Module.finrank K (aux_sym_5392 p dep K N) = {a : aux_sym_87 dep | aux_sym_10383 p 1 a < N}.ncard := by
  rw [show Module.finrank K (aux_sym_5392 p dep K N) = Module.finrank K (aux_sym_8139 p dep K N) from
    Subspace.dual_finrank_eq, aux_sym_8139, finrank_lt_lem_3]
  exact aux_lem_20410 1 1 fun x _ => x < N

theorem finrank_le_lem_16 (N : ℝ) (y : aux_sym_3628 p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (aux_decl_558 p dep K N (submoduleComapDef dep K y ω θ)) =
      {a : aux_sym_87 dep | aux_sym_10383 p 1 a < N ∧ aux_sym_10383 p ω a ≤ θ}.ncard := by
  rw [finrank_lt_of_submodule_lem (M := submoduleComapDef dep K y ω θ) (s := {a | θ < aux_sym_377 p ω a})
    (finrank_comap_of_submodule_lem N y (submoduleDef_80 p dep K ω θ))]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (aux_lem_20410 1 ω fun x z => x < N ∧ z ≤ θ)

theorem finrank_le_lem_21 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (aux_decl_558 p dep K N (submoduleDef_41 p dep K τ γ)) =
      {a : aux_sym_87 dep | aux_sym_10383 p 1 a < N ∧ γ ≤ aux_sym_10383 p τ a}.ncard := by
  rw [finrank_lt_of_submodule_lem (M := submoduleDef_41 p dep K τ γ) (s := {a | aux_sym_377 p τ a < γ}) rfl]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (aux_lem_20410 1 τ fun x z => x < N ∧ γ ≤ z)

theorem finrank_card_le_lem_3 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N)
    (hb : (Fintype.card (aux_sym_384 dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (aux_sym_384 dep) * Module.finrank K (aux_sym_5392 p dep K N) ≤
      Module.finrank K (submoduleDef_41 p dep K 1 (θ * N)) := by
  set w : aux_sym_384 dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * aux_sym_3308 p v
  have hw : ∀ v, 0 < w v := fun v => by simpa [w] using aux_lt_lem_377 (p := p) v
  have hs : 0 ≤ ∑ v, w v ∧ ∑ v, w v ≤ N := by
    refine ⟨Finset.sum_nonneg fun v _ => (hw v).le,
      (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans (by simpa using hb)⟩
    simpa [w] using aux_le_lem_3304 (p := p) v
  have hA : (Module.finrank K (aux_sym_5392 p dep K N) : ℝ) ≤
      {a : aux_sym_87 dep | Finsupp.weight w a ≤ N}.ncard := by
    rw [show Module.finrank K (aux_sym_5392 p dep K N) = Module.finrank K (aux_sym_8139 p dep K N) from
      Subspace.dual_finrank_eq, aux_sym_8139, finrank_lt_lem_3]
    exact_mod_cast Set.ncard_le_ncard (fun a (ha : aux_sym_377 p 1 a < N) => ha.le)
      (finsupp_le_lem_16 hw N)
  rw [finrank_lt_lem_3]
  set b := Fintype.card (aux_sym_384 dep)
  have hc := (aux_lt_lem_7 hw).le
  calc _ ≤ (θ / 2) ^ b * ((2 * N) ^ b / (b.factorial * ∏ v, w v)) := by
        gcongr
        exact (hA.trans (aux_le_lem_100 hw hN.le)).trans (by gcongr <;> linarith)
    _ = (θ * N) ^ b / (b.factorial * ∏ v, w v) := by
        rw [mul_div_assoc', ← mul_pow]
        congr 2
        ring
    _ ≤ _ := aux_le_lem_6238 hw (mul_pos hθ hN)

end aux_sym_4249.AuxNs4096.aux_sym_9450
