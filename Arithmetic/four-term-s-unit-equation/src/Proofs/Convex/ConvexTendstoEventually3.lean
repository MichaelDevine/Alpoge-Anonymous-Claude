module

public import Proofs.Convex.ConvexEventuallyFilter
public import Proofs.Topology.FilterLogFinsetLe3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2354
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : AuxNs6751 B} {ε γ₀ G : ℝ} {R : Set AuxNs119}

def aux_sym_6193 (D : AuxNs6751 B) (t : D.J → ℝ) : auxDef_5908 D → AuxNs119 := Sum.elim (fun a => D.pos a) fun j => D.aux_sym_6637 j (t j)

theorem aux_eq_lem_4194 (t : D.J → ℝ) (b : B) : aux_sym_278 (aux_sym_10268 D) (aux_sym_6193 D t) b = D.aux_sym_3301 t b := by
  ext p
  simp [aux_sym_278, AuxNs6751.aux_sym_3301, aux_sym_10268, aux_sym_6193, and_assoc]

theorem aux_eq_lem_5931 (t : D.J → ℝ) (b : B) : aux_sym_8658 (D.aux_sym_3301 t b) = Flat.aux_sym_9435 fun h : {h // aux_sym_10268 D h = b} => aux_sym_6193 D t h := by
  rw [aux_eq_lem_11216, ← aux_eq_lem_4194, aux_sym_278, Set.image_eq_range]
  rfl

theorem aux_surjective_lem_27 (hD : D.aux_sym_8606 ε γ₀) (hγ : 0 < γ₀) : Function.Surjective (aux_sym_10268 D) := fun b => by
  obtain ⟨a, rfl⟩ := hD.aux_sym_1139 b
  rcases hc : D.aux_sym_3239 a with _ | i
  · exact ⟨.inl ⟨a, hc⟩, rfl⟩
  · obtain ⟨j, hj⟩ := nonempty_of_sum_ne_zero (hγ.trans_le (hD.fld_521 i)).ne'
    refine ⟨.inr j, (hD.fld_213 _ _ (hD.fld_1352 j)).trans ?_⟩
    rw [(mem_filter.1 hj).2, hD.fld_213 a i hc]

section mem
variable (hD : D.aux_sym_8606 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.aux_sym_31 b ⊆ R)

include hR in
theorem aux_sym_5745 (a : D.A) : D.pos a ∈ R := hR (D.node a) ⟨a, rfl, rfl⟩

include hD hc hR in
theorem aux_sym_9379 (j : D.J) : D.aux_sym_6377 j ∈ R := convexHull_min (hR _) hc (hD.aux_sym_9379 j)

include hD hc hR in
theorem aux_mem_lem_1081 (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, aux_sym_6193 D (fun j => t j) h ∈ R
  | .inl a => aux_sym_5745 hR a
  | .inr j => hc.lineMap_mem (aux_sym_5745 hR _) (aux_sym_9379 hD hc hR j) (t j).2

def auxDef_1066 (t : D.J → Set.Icc (0 : ℝ) 1) (h : auxDef_5908 D) : R := ⟨aux_sym_6193 D (fun j => t j) h, aux_mem_lem_1081 hD hc hR t h⟩

def aux_sym_5624 (ψ : AuxNs5882 R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t h) - aux_sym_8658 (D.aux_sym_3301 (fun j => t j) b)

end mem

def auxDef_8751 (D : AuxNs6751 B) (t : D.J → ℝ) : ℝ := ∑ b, (aux_sym_8658 (D.aux_sym_31 b) - aux_sym_8658 (D.aux_sym_3301 t b))

def shift (D : AuxNs6751 B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (aux_sym_6193 D t h) (aux_sym_6193 D t' h)

theorem aux_le_lem_2967 (t t' : D.J → ℝ) : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg

theorem continuous_lem_192 (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finsetSum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact (AffineMap.lineMap_continuous).comp (continuous_apply j)

theorem aux_eq_zero_lem_846 (t : D.J → ℝ) : shift D t t = 0 := by simp [shift]

theorem aux_le_lem_5566 (t t' : D.J → ℝ) (b : B) :
    |aux_sym_8658 (D.aux_sym_3301 t b) - aux_sym_8658 (D.aux_sym_3301 t' b)| ≤ Real.pi * shift D t t' := by
  have h : ∀ h, dist (aux_sym_6193 D t h) (aux_sym_6193 D t' h) ≤ shift D t t' := fun h =>
    single_le_sum (f := fun h => dist (aux_sym_6193 D t h) (aux_sym_6193 D t' h)) (fun _ _ => dist_nonneg) (mem_univ h)
  rw [aux_eq_lem_5931, aux_eq_lem_5931, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨le_of_dist_lem _ _ (aux_le_lem_2967 t t') fun v => h v,
    le_of_dist_lem _ _ (aux_le_lem_2967 t t') fun v => dist_comm (aux_sym_6193 D t v) _ ▸ h v⟩

theorem continuous_lem_151 (b : B) : Continuous fun t : D.J → ℝ => aux_sym_8658 (D.aux_sym_3301 t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => aux_le_lem_5566 t t' b) ?_
  simpa [aux_eq_zero_lem_846] using ((continuous_lem_192 t').tendsto t').const_mul Real.pi

theorem continuous_lem_71 : Continuous (auxDef_8751 D) :=
  continuous_finsetSum _ fun b _ => continuous_const.sub (continuous_lem_151 b)

theorem sum_le_lem_169 (t : D.J → ℝ) : auxDef_8751 D t ≤ ∑ b, aux_sym_8658 (D.aux_sym_31 b) :=
  sum_le_sum fun b _ => sub_le_self _ (aux_eq_lem_5931 t b ▸ aux_sym_7701 _)

variable (F : Flat) (hD : D.aux_sym_8606 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.aux_sym_31 b ⊆ R)

theorem aux_lem_12555 {ψ : AuxNs5882 R B G} (hψ : ψ.AuxNs652 F.toAuxStruct18 Subtype.val id) :
    ψ.AuxNs652 (F.toAuxStruct18.aux_sym_254 Subtype.val) id id := fun T y => hψ T y

theorem aux_le_lem_6842 (hγ : 0 < γ₀) {ψ : AuxNs5882 R B G} (hψ : ψ.AuxNs652 F.toAuxStruct18 Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ aux_sym_5624 hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := aux_surjective_lem_27 hD hγ b
  have : Nonempty {h // aux_sym_10268 D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.aux_le_lem_6114 (aux_lem_12555 F hψ) b fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t h
  rw [AuxStruct18.aux_eq_lem_2955, F.aux_eq_lem_6618] at h1
  rw [aux_sym_5624, aux_eq_lem_5931, sub_nonneg]
  exact h1

theorem aux_le_lem_7011 (hG : 0 < G) {ψ : AuxNs5882 R B G} (hψ : ψ.AuxNs652 F.toAuxStruct18 Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t' h) ≤
      (ψ.I b fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t h) + shift D (fun j => t j) fun j => t' j := by
  refine (ψ.sum_le_lem_262 hG (aux_lem_12555 F hψ) b _ _).trans (add_le_add le_rfl ?_)
  simp only [AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (aux_sym_10268 D · = b) univ)
    fun _ _ _ => dist_nonneg)
  exact (sum_subtype _ (by simp) fun h => dist (aux_sym_6193 D (fun j => t j) h) (aux_sym_6193 D (fun j => t' j) h)).symm

theorem aux_lem_2351 (hγ : 0 < γ₀) (hG : 0 < G) (T : AuxStruct302 B Z W V X) (y : V → R) {κ e₀ η : ℝ} (hκ : 0 ≤ κ)
    (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : AuxNs5882 R B G),
      aux_sym_7570 F (fun b => convexHull ℝ (D.aux_sym_3301 (fun j => t j) b)) ψ → e₀ + κ * auxDef_8751 D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : AuxNs5882 R B G), ψ.AuxNs652 F.toAuxStruct18 Subtype.val id →
      e₀ - η + κ * auxDef_8751 D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, aux_sym_5624 hD hc hR ψ t b := by
  by_contra hcon
  push Not at hcon
  choose t ψ hψ hlt using hcon
  let 𝒰 : Ultrafilter ℕ := .of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ψ', hψ'⟩ := AuxNs5882.aux_lem_21994 hG 𝒰 ψ
  obtain ⟨t', -, ht'⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map t) (by simp)
  have ht : Tendsto (fun n j => (t n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp ht'
  have aux_sym_9549 : ψ'.AuxNs652 F.toAuxStruct18 Subtype.val id := fun S y' =>
    tendsto_nhds_unique (hψ' _ _) (tendsto_const_nhds.congr fun n => (hψ n S y').symm)
  have hnn := fun n => aux_le_lem_6842 F hD hc hR hγ (hψ n) (t n)
  have h_step_41736 : ∀ b, Tendsto (fun n => aux_sym_5624 hD hc hR (ψ n) (t n) b) 𝒰 (𝓝 0) := fun b => by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (e₀ + κ * ∑ b, aux_sym_8658 (D.aux_sym_31 b))).mono_left h𝒰
    refine squeeze_zero' (Eventually.of_forall fun n => hnn n b) (h𝒰 ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := single_le_sum (fun b _ => hnn n b) (mem_univ b)
    have h2 := mul_le_mul_of_nonneg_left (sum_le_lem_169 (D := D) fun j => t n j) hκ
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    linarith [hlt n, (ψ n).aux_sym_189 T y]
  have hI : ∀ b, (ψ'.I b fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t' h) ≤
      aux_sym_8658 (D.aux_sym_3301 (fun j => t' j) b) := fun b => by
    have h1 := ((h_step_41736 b).add (((continuous_lem_151 b).tendsto _).comp ht)).add
      (((continuous_lem_192 fun j => (t' j : ℝ)).tendsto _).comp ht)
    rw [aux_eq_zero_lem_846, zero_add, add_zero] at h1
    refine le_of_tendsto_of_tendsto' ((hψ' _ _).div_const _) h1 fun n => ?_
    have h2 := aux_le_lem_7011 F hD hc hR hG (hψ n) (t n) t' b
    simp only [aux_sym_5624, Function.comp, sub_add_cancel]
    exact h2
  have hadm := convex_lem_17 F hG aux_sym_9549 (aux_surjective_lem_27 hD hγ) (auxDef_1066 hD hc hR t') fun b =>
    (hI b).trans_eq (congrArg aux_sym_8658 (aux_eq_lem_4194 _ b).symm)
  have h_step_46102 : ∀ b, aux_sym_278 (aux_sym_10268 D) (Subtype.val ∘ auxDef_1066 hD hc hR t') b = D.aux_sym_3301 (fun j => t' j) b :=
    aux_eq_lem_4194 _
  simp only [h_step_46102] at hadm
  have hle : ψ'.val T y ≤ e₀ - η + κ * auxDef_8751 D fun j => t' j := by
    refine le_of_tendsto_of_tendsto' (hψ' T y)
      ((((continuous_lem_71.tendsto _).comp ht).const_mul κ).const_add _) fun n => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sum_nonneg fun b (_ : b ∈ univ) => hnn n b)
    simp only [Function.comp]
    linarith [hlt n]
  linarith [h t' ψ' hadm]

end aux_sym_4249.AuxNs65.AuxNs2354
