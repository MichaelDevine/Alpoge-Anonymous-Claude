module

public import Proofs.FlatCostsAndLiouville
public import Proofs.Topology.EventuallyFilterExpLe2
public import Proofs.Scheme.SchemeFilterFinsetLe
public import Proofs.Topology.FilterLogFinsetLe
import Proofs.Convex.ConvexTendstoEventually

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem AuxStruct18.le_of_convex_nhds_lem_2 {P : Type} (G : AuxStruct18 P) (ι : AuxNs119 → P) (H : Set AuxNs119) (hH : Convex ℝ H) (c : AuxNs119) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.AuxNs5223 ∧ (∀ O, G.AuxNs462 O → F.AuxNs462 O) ∧
      ∀ x : AuxNs835 AuxNs119, (∀ v, c + x.y v ∈ H) → F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } :=
  ConvexTendstoNs.le_of_convex_nhds_lem G hH hc hι

private theorem le_of_convex_lem {f : AuxNs119 → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ} (hB : ∀ p, f p ≤ B)
    (a b : AuxNs119) : f a ≤ f b := by
  have hlim : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have h := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b))) (sub_nonneg.2 hr.2) hr.1.le (sub_add_cancel ..)
  rw [smul_add, smul_inv_smul₀ hr.1.ne', show (1 - r) • b + (r • b + (a - b)) = a by module] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB _) hr.1.le))

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr; exact AuxStruct18.ext h

theorem convex_lem (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → AuxNs119 => F.val (aux_sym_2072 T y) := by
  refine ⟨convex_univ, fun y _ y' _ a r ha hr aux_sym_9696 => ?_⟩
  obtain rfl : a = 1 - r := eq_sub_of_add_eq aux_sym_9696
  refine F.aux_decl_448 T y y' _ ⟨hr, sub_nonneg.1 ha⟩ fun v => ?_
  rw [F.aux_sym_8423, F.aux_sym_8423, F.aux_sym_8423, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show y v - ((1 - r) • y v + r • y' v) = r • (y v - y' v) by module,
    show (1 - r) • y v + r • y' v - y' v = (1 - r) • (y v - y' v) by module, norm_smul, norm_smul,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg ha]
  exact ⟨rfl, rfl⟩

theorem aux_decl_183 (x : AuxNs835 AuxNs119) (c : AuxNs119) : F.val { x with y := fun v => x.y v + c } = F.val x := by
  have hconv : ConvexOn ℝ Set.univ fun c : AuxNs119 => F.val (aux_sym_2072 x.T fun v => x.y v + c) :=
    ⟨convex_univ, fun p _ q _ a r ha hr aux_sym_9696 => by
      have h := (F.convex_lem x.T).2 (Set.mem_univ fun v => x.y v + p) (Set.mem_univ fun v => x.y v + q) ha hr aux_sym_9696
      have hy : (a • fun v => x.y v + p) + (r • fun v => x.y v + q) = fun v => x.y v + (a • p + r • q) := by
        obtain rfl : a = 1 - r := eq_sub_of_add_eq aux_sym_9696
        funext v
        simp only [Pi.add_apply, Pi.smul_apply]
        module
      rwa [hy] at h⟩
  have hbdd : ∀ c : AuxNs119, F.val (aux_sym_2072 x.T fun v => x.y v + c) ≤ (∑ v, ‖x.y v‖) * x.sumLogIndexCard := fun c =>
    F.aux_le_lem_2997 (x := aux_sym_2072 x.T fun v => x.y v + c) x.aux_lem_3916 c (sum_nonneg fun _ _ => norm_nonneg _) fun v => by
      rw [F.aux_sym_8423, dist_comm, dist_add_self_left]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  simpa using le_antisymm (le_of_convex_lem hconv hbdd c 0) (le_of_convex_lem hconv hbdd 0 c)

theorem aux_sym_380 (x : AuxNs835 AuxNs119) : Continuous fun G : Flat => G.val x :=
  (continuous_apply x).comp continuous_induced_dom

theorem compact_lem : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hF, -⟩ := AuxStruct18.tendsto_nhds_exists_lem_6 𝒰 (fun G : Flat => G.toAuxStruct18) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.aux_sym_8423 p q).le⟩
  have h_step_28832 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (AuxStruct18.tendsto_nhds_of_filter_lem_4 hF p q) (tendsto_const_nhds.congr fun G => (G.aux_sym_8423 p q).symm)
  refine ⟨⟨F, h_step_28832⟩, Set.mem_univ _, ?_⟩
  rw [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
  exact hF

instance : CompactSpace Flat := compact_lem

theorem eq_of_dist_lem_4 (f : AuxNs119 → AuxNs119) {c : ℝ} (hc : 0 < c) (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : AuxNs835 AuxNs119, c * G.val x = (F.aux_sym_254 f).val x) ∧ ∀ O, F.AuxNs462 O → G.AuxNs462 O :=
  ⟨⟨(F.aux_sym_254 f).aux_sym_226 c⁻¹ (inv_nonneg.2 hc.le), fun p q => by
      rw [AuxStruct18.aux_eq_lem_10586, AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423, hf, inv_mul_cancel_left₀ hc.ne']⟩,
    fun _ => mul_inv_cancel_left₀ hc.ne' _, fun _ hO => AuxStruct18.AuxNs462.aux_sym_226 (AuxStruct18.AuxNs462.aux_sym_254 hO f) _ (inv_nonneg.2 hc.le)⟩

theorem aux_decl_441 : ∃ G : Flat, G.AuxNs5223 ∧ G.AuxNs1162 F.toAuxStruct18 ∧ ∀ O, F.AuxNs462 O → G.AuxNs462 O := by
  obtain ⟨G, h1, h2, h3⟩ := F.toAuxStruct18.le_of_convex_nhds_lem_2 id Set.univ convex_univ 0 univ_mem fun p _ q _ => F.aux_sym_8423 p q
  exact ⟨G, h1, fun x => by simpa using h3 x fun _ => trivial, h2⟩

end Flat

theorem aux_lem_2749 (O : AuxNs5159) : IsClosed {F : Flat | F.AuxNs462 O} := by
  refine isClosed_of_closure_subset fun F hF V X Y _ _ _ _ S T y hS hT hS0 aux_sym_4786 H => ?_
  have hsub : {G : Flat | G.AuxNs462 O} ⊆ {G | G.val (aux_sym_2072 S y) ≤ G.val (aux_sym_2072 T y)} := fun G hG => hG S T y hS hT hS0 aux_sym_4786 H
  exact closure_minimal hsub (isClosed_le (Flat.aux_sym_380 _) (Flat.aux_sym_380 _)) hF

theorem aux_lem_7025 : IsClosed {F : Flat | F.AuxNs5223} := by
  refine isClosed_of_closure_subset fun F hF x t ht => ?_
  have hsub : {G : Flat | G.AuxNs5223} ⊆ {G | G.val { x with y := fun v => t • x.y v } = t * G.val x} :=
    fun G hG => hG x t ht
  exact closure_minimal hsub (isClosed_eq (Flat.aux_sym_380 _) ((Flat.aux_sym_380 x).const_mul t)) hF

private theorem aux_lem_27921 (F : Flat) : IsClosed {G : Flat | G.AuxNs1162 F.toAuxStruct18} := by
  simp only [AuxStruct18.AuxNs1162, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.aux_sym_380 x) continuous_const

theorem aux_eq_lem_6680 {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.AuxNs1162 F.toAuxStruct18 → G = F := by
  let _ : Preorder Flat := Preorder.lift fun F => OrderDual.toDual F.val
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c hc hchain G₀ hG₀ => by
    have : Nonempty c := ⟨⟨G₀, hG₀⟩⟩
    have aux_sym_446 : ∀ G : c, IsClosed (K ∩ {G' : Flat | G'.AuxNs1162 G.1.toAuxStruct18}) := fun G => hK.inter (aux_lem_27921 _)
    obtain ⟨B, hB⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun G : c => K ∩ {G' : Flat | G'.AuxNs1162 G.1.toAuxStruct18})
      (fun G G' : c => by
        obtain ⟨G'', hG'', h₁, h₂⟩ := hchain.directedOn G G.2 G' G'.2
        exact ⟨⟨G'', hG''⟩, fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₁ x)⟩,
          fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₂ x)⟩⟩)
      (fun G => ⟨G.1, hc G.2, fun _ => le_rfl⟩) (fun G => (aux_sym_446 G).isCompact) aux_sym_446
    rw [Set.mem_iInter] at hB
    exact ⟨B, (hB ⟨G₀, hG₀⟩).1, fun G hG => (hB ⟨G, hG⟩).2⟩) F₀ hF₀
  exact ⟨F, hF.1, fun G hG h_step_52251 => Flat.ext (funext fun x => le_antisymm (h_step_52251 x) (hF.2 hG h_step_52251 x))⟩

private theorem of_norm_lem_14 {F G : Flat} (hF : F.AuxNs5223) (hG : G.AuxNs5223)
    (h : ∀ l : AuxNs835 AuxNs119, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.AuxNs1162 F.toAuxStruct18 := fun x => by
  have hR : 0 < 1 + ∑ v, ‖x.y v‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ v, ‖x.y v‖)⁻¹ • x.y v } fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_one₀ hR]
    exact (single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [hF x _ (inv_nonneg.2 hR.le), hG x _ (inv_nonneg.2 hR.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hR)

theorem MinimalFlatLiouvilleBundle.norm_list_le_lem_2 (C : MinimalFlatLiouvilleBundle) (x : AuxNs835 AuxNs119) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (AuxNs835 AuxNs119)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  let I := {i : List (AuxNs835 AuxNs119) × ℝ // (∀ l ∈ i.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < i.2}
  let t : I → Set Flat := fun i => {G | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  have aux_sym_446 : ∀ i, IsClosed (t i) := fun i => by
    simp only [t, Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.aux_sym_380 l) continuous_const
  have hdir : Directed (· ⊇ ·) t := fun i j =>
    ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2), List.forall_mem_append.2 ⟨i.2.1, j.2.1⟩, lt_min i.2.2 j.2.2⟩,
      fun _ hG l hl => (hG l (List.mem_append_left _ hl)).trans (add_le_add le_rfl (min_le_left ..)),
      fun _ hG l hl => (hG l (List.mem_append_right _ hl)).trans (add_le_add le_rfl (min_le_right ..))⟩
  have h_step_21078 : IsClosed (C.K ∩ {G | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.aux_sym_380 x) continuous_const)
  obtain ⟨i, hi⟩ := h_step_21078.isCompact.elim_directed_family_closed t aux_sym_446 (Set.disjoint_left.2 fun G hG h_step_6257 => by
    obtain rfl := C.minimal G hG.1 (of_norm_lem_14 (C.aux_sym_5556 _ C.mem) (C.aux_sym_5556 G hG.1) fun l hl =>
      le_of_forall_pos_le_add fun δ hδ =>
        Set.mem_iInter.1 h_step_6257 ⟨([l], δ), List.forall_mem_singleton.2 hl, hδ⟩ l (List.mem_singleton_self l))
    exact (sub_lt_self _ hε).not_ge hG.2) hdir
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => le_of_not_ge fun hx => Set.disjoint_left.1 hi ⟨hG, hx⟩ h⟩

end aux_sym_4249
