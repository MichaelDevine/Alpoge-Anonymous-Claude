module
public import Proofs.WittVector.WittMvpolyFinrankLt
public import Proofs.MvPolynomial.MvpolyPolySubmodule18
import Proofs.Finset.FinsetCardFinsuppLe

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

theorem finsupp_le_lem_16 (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  AuxNs2834.aux_le_lem_89 hw T

theorem aux_le_lem_6238 (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := AuxNs2834.card_prod_le_of_finset_lem_3 hw Finset.univ T hT
  rw [AuxNs2834.finset_finsupp_eq_lem_2, Finset.card_univ] at h
  rwa [div_le_iff₀' (by positivity)]

theorem aux_le_lem_100 (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := AuxNs2834.aux_le_lem_1155 hw Finset.univ T hT
  rw [AuxNs2834.finset_finsupp_eq_lem_2, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

def aux_decl_442 (v : aux_sym_384 dep) : aux_sym_384 dep := ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_37 (v : aux_sym_384 dep) : aux_decl_442 (aux_decl_442 v) = v := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have := v.2
  show dep v.1.1 - 1 - (dep v.1.1 - 1 - v.1.2) = v.1.2
  omega

private theorem aux_eq_lem_8657 {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) :=
  Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • w v) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_5132 (ω : ι → ℝ) (a : aux_sym_87 dep) : aux_sym_10383 p ω (a.mapDomain aux_decl_442) = aux_sym_377 p ω a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (aux_eq_lem_8657 _ aux_decl_442 a).trans (Finset.sum_congr rfl fun v _ => congrArg (a v • ·) ?_)
  have aux_sym_6589 : dep v.1.1 = v.1.2 + 1 + (dep v.1.1 - 1 - v.1.2) := by have := v.2; omega
  show ω v.1.1 / (p : ℝ) ^ (dep v.1.1 - 1 - v.1.2) = ω v.1.1 * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1)
  conv_rhs => rw [aux_sym_6589, pow_add _ (v.1.2 + 1)]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_lem_20410 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : aux_sym_87 dep | P (aux_sym_377 p ω a) (aux_sym_377 p ω' a)}.ncard = {a : aux_sym_87 dep | P (aux_sym_10383 p ω a) (aux_sym_10383 p ω' a)}.ncard := by
  have hinv : ∀ a : aux_sym_87 dep, (a.mapDomain aux_decl_442).mapDomain aux_decl_442 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (aux_decl_442 ∘ aux_decl_442 : aux_sym_384 dep → aux_sym_384 dep) = id from funext aux_eq_lem_37, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain aux_decl_442) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, aux_eq_lem_5132] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain aux_decl_442, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← aux_eq_lem_5132, hinv] using hb

private theorem finrank_eq_lem_43 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

private theorem aux_eq_lem_6891 {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm

omit [DecidableEq ι] in
private theorem aux_lt_lem_912 (N : ℝ) : {a : aux_sym_87 dep | aux_sym_377 p 1 a < N}.Finite :=
  (aux_le_lem_6122 (p := p) N).subset fun a (ha : aux_sym_377 p 1 a < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_of_submodule_lem_2 (N : ℝ) (M : Submodule K (AuxStruct4 K dep)) :
    Module.finrank K ↥(aux_sym_8139 p dep K N ⊓ M) + Module.finrank K (aux_decl_558 p dep K N M) = Module.finrank K (aux_sym_8139 p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [DecidableEq ι] in
private theorem finrank_lt_of_submodule_lem {N : ℝ} {M : Submodule K (AuxStruct4 K dep)} {s : Set (aux_sym_87 dep)}
    (h : Module.finrank K ↥(aux_sym_8139 p dep K N ⊓ M) = Module.finrank K ↥(aux_sym_8139 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (aux_decl_558 p dep K N M) = ({a : aux_sym_87 dep | aux_sym_377 p 1 a < N} \ s).ncard := by
  have h₁ := finrank_of_submodule_lem_2 (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (aux_lt_lem_912 (p := p) (dep := dep) N)
  have h₃ : aux_sym_8139 p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : aux_sym_87 dep | aux_sym_377 p 1 a < N} ∩ s) :=
    aux_eq_lem_6891 _ _
  have h₄ : Module.finrank K (aux_sym_8139 p dep K N) = {a : aux_sym_87 dep | aux_sym_377 p 1 a < N}.ncard := finrank_eq_lem_43 _
  rw [h, h₃, h₄, finrank_eq_lem_43] at h₁
  omega

private theorem finrank_comap_eq_of_submodule_lem {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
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

private theorem finrank_comap_of_submodule_lem (N : ℝ) (y : aux_sym_3628 p ι K) (M : Submodule K (AuxStruct4 K dep)) :
    Module.finrank K ↥(aux_sym_8139 p dep K N ⊓ M.comap (aux_sym_79 dep K y).toLinearMap) = Module.finrank K ↥(aux_sym_8139 p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : aux_sym_3628 p ι K), z + z' = 0 → ∀ Q, aux_sym_79 dep K z (aux_sym_79 dep K z' Q) = Q := fun z z' h Q => by
    rw [← aux_eq_lem_2881, h, aux_eq_lem_9178, AlgHom.id_apply]
  exact finrank_comap_eq_of_submodule_lem (g := (aux_sym_79 dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => aux_mem_lem_2768 (fun _ => zero_le_one) y)
    (fun _ => aux_mem_lem_2768 (fun _ => zero_le_one) (-y)) M

theorem finrank_lt_lem_3 (N : ℝ) :
    Module.finrank K (submoduleDef_41 p dep K 1 N) = {a : aux_sym_87 dep | aux_sym_377 p 1 a < N}.ncard :=
  finrank_eq_lem_43 _

theorem finrank_lem_2 (N : ℝ) :
    Module.finrank K (aux_sym_5392 p dep K N) = {a : aux_sym_87 dep | aux_sym_10383 p 1 a < N}.ncard := by
  rw [Subspace.dual_finrank_eq, finrank_lt_lem_3]
  exact aux_lem_20410 1 1 fun x _ => x < N

theorem finrank_le_lem_16 (N : ℝ) (y : aux_sym_3628 p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (aux_decl_558 p dep K N (submoduleComapDef dep K y ω θ)) =
      {a : aux_sym_87 dep | aux_sym_10383 p 1 a < N ∧ aux_sym_10383 p ω a ≤ θ}.ncard := by
  refine (finrank_lt_of_submodule_lem (s := {a | θ < aux_sym_377 p ω a}) (finrank_comap_of_submodule_lem N y _)).trans ?_
  rw [← aux_lem_20410 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp

theorem finrank_le_lem_21 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (aux_decl_558 p dep K N (submoduleDef_41 p dep K τ γ)) =
      {a : aux_sym_87 dep | aux_sym_10383 p 1 a < N ∧ γ ≤ aux_sym_10383 p τ a}.ncard := by
  refine (finrank_lt_of_submodule_lem (s := {a | aux_sym_377 p τ a < γ}) rfl).trans ?_
  rw [← aux_lem_20410 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp

theorem finrank_card_le_lem_3 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (aux_sym_384 dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (aux_sym_384 dep) * Module.finrank K (aux_sym_5392 p dep K N) ≤
      Module.finrank K (submoduleDef_41 p dep K 1 (θ * N)) := by
  let w : aux_sym_384 dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * aux_sym_3308 p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (aux_lt_lem_377 v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (aux_le_lem_3304 v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : aux_sym_87 dep | aux_sym_377 p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (aux_sym_384 dep) / ((Fintype.card (aux_sym_384 dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : aux_sym_87 dep | aux_sym_377 p 1 a < N}.ncard ≤ {a : aux_sym_87 dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : aux_sym_377 p 1 a < N) => ha.le) (finsupp_le_lem_16 hw N)
    refine (Nat.cast_le.mpr h₁).trans ((aux_le_lem_100 hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, finrank_lt_lem_3, finrank_lt_lem_3]
  refine le_trans ?_ (aux_le_lem_6238 hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

end aux_sym_4249.AuxNs4096.aux_sym_9450
