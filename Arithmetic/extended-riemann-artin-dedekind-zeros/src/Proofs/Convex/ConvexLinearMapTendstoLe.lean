module

public import Proofs.FlatCostsAndLiouville
public import Proofs.Topology.EventuallyFilterExpLe4
public import Proofs.Scheme.SchemeFilterFinsetLe2
public import Proofs.Topology.FilterLogFinsetLe4
import Proofs.Convex.ConvexTendstoEventually4

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem AuxStruct18.le_of_convex_nhds_lem_2 {P : Type} (G : AuxStruct18 P) (ι : AuxNs119 → P) (H : Set AuxNs119) (hH : Convex ℝ H) (c : AuxNs119)
    (hc : H ∈ 𝓝 c)     (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.AuxNs5223 ∧ (∀ O, G.AuxNs462 O → F.AuxNs462 O) ∧
      ∀ x : AuxNs835 AuxNs119, (∀ v, c + x.y v ∈ H) →
        F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } := by
  exact ConvexTendstoNs.le_of_convex_nhds_lem G hH hc hι

private theorem le_of_convex_lem {f : AuxNs119 → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ}
    (hB : ∀ p, f p ≤ B)     (a b : AuxNs119) : f a ≤ f b := by
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 → f a ≤ (1 - r) * f b + r * B := by
    intro r hr hr1
    have aux_sym_2202 : (1 - r) • b + r • (b + r⁻¹ • (a - b)) = a := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_smul, one_smul]; abel
    have := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b)))
      (show (0 : ℝ) ≤ 1 - r by linarith) hr.le       (sub_add_cancel 1 r)
    rw [aux_sym_2202, smul_eq_mul, smul_eq_mul] at this
    exact this.trans (by gcongr; exact hB _)
  have ht : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) := by
    have : Continuous fun r : ℝ => (1 - r) * f b + r * B := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht <| by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr using key r hr.1 hr.2

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  rcases F with ⟨⟨⟩⟩; rcases G with ⟨⟨⟩⟩; cases h; rfl

theorem convex_lem (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → AuxNs119 => F.val (aux_sym_2072 T y) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have h := F.toAuxStruct18.aux_decl_448 T y y' ((1 - b) • y + b • y') ⟨hb, by linarith⟩ fun v => by
    simp only [F.aux_sym_8423, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
    constructor
    · rw [show y v - ((1 - b) • y v + b • y' v) = b • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg hb]
    · rw [show (1 - b) • y v + b • y' v - y' v = (1 - b) • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
  simpa only [smul_eq_mul] using h

theorem aux_decl_183 (x : AuxNs835 AuxNs119) (c : AuxNs119) :
    F.val { x with y := fun v => x.y v + c } = F.val x := by
  let φ : AuxNs119 → ℝ := fun c => F.val { x with y := fun v => x.y v + c }
  have hφ : ConvexOn ℝ Set.univ φ :=
    ((F.convex_lem x.T).translate_right x.y).comp_linearMap (LinearMap.pi fun _ => LinearMap.id)
  have hB : ∀ c, φ c ≤ (∑ v, ‖x.y v‖) * x.sumLogIndexCard := fun c =>
    F.aux_le_lem_2997 (x := { x with y := fun v => x.y v + c }) x.aux_lem_3916 c (by positivity) fun v => by
      rw [F.aux_sym_8423, dist_comm, dist_eq_norm, add_sub_cancel_right]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  have h0 : φ 0 = F.val x := by simp only [φ, add_zero]
  exact ((le_of_convex_lem hφ hB c 0).antisymm (le_of_convex_lem hφ hB 0 c)).trans h0

theorem aux_sym_380 (x : AuxNs835 AuxNs119) : Continuous fun G : Flat => G.val x := by
  exact (continuous_apply x).comp continuous_induced_dom

theorem compact_lem : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hlim, -⟩ := AuxStruct18.tendsto_nhds_exists_lem_6 𝒰 (fun G : Flat => G.toAuxStruct18) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.aux_sym_8423 p q).le⟩
  have h_step_28832 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (AuxStruct18.tendsto_nhds_of_filter_lem_4 hlim p q)
      (tendsto_const_nhds.congr fun G => (G.aux_sym_8423 p q).symm)
  refine ⟨⟨F, h_step_28832⟩, Set.mem_univ _, ?_⟩
  have hi : Topology.IsInducing fun F : Flat => F.val := ⟨rfl⟩
  exact Filter.tendsto_id'.1 (hi.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 hlim))

instance : CompactSpace Flat := compact_lem

theorem eq_of_dist_lem_4 (f : AuxNs119 → AuxNs119) {c : ℝ} (hc : 0 < c)
    (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : AuxNs835 AuxNs119, c * G.val x = (F.aux_sym_254 f).val x) ∧ ∀ O, F.AuxNs462 O → G.AuxNs462 O := by
  refine ⟨⟨(F.aux_sym_254 f).aux_sym_226 c⁻¹ (inv_nonneg.2 hc.le), fun p q => ?_⟩, fun x => ?_,
    fun O h => AuxStruct18.AuxNs462.aux_sym_226 (h.aux_sym_254 f) c⁻¹ (inv_nonneg.2 hc.le)⟩
  · rw [AuxStruct18.aux_eq_lem_10586, AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423, hf, inv_mul_cancel_left₀ hc.ne']
  · exact mul_inv_cancel_left₀ hc.ne' _

theorem aux_decl_441 : ∃ G : Flat, G.AuxNs5223 ∧ G.AuxNs1162 F.toAuxStruct18 ∧ ∀ O, F.AuxNs462 O → G.AuxNs462 O := by
  obtain ⟨G, hG, aux_sym_3024, hle⟩ := AuxStruct18.le_of_convex_nhds_lem_2 F.toAuxStruct18 id Set.univ convex_univ 0 Filter.univ_mem
    fun p _ q _ => F.aux_sym_8423 p q
  exact ⟨G, hG, fun x => by simpa using hle x fun _ => Set.mem_univ _, aux_sym_3024⟩

end Flat

theorem aux_lem_2749 (O : AuxNs5159) : IsClosed {F : Flat | F.AuxNs462 O} := by
  refine closure_subset_iff_isClosed.1 fun F hF => ?_
  simp only [Set.mem_setOf_eq]
  intro V X Y _ _ _ _ S T y hS hT hS0 aux_sym_4786 h
  exact closure_minimal (t := {G : Flat | G.val (aux_sym_2072 S y) ≤ G.val (aux_sym_2072 T y)})
    (fun G (hG : G.AuxNs462 O) => hG S T y hS hT hS0 aux_sym_4786 h)
    (isClosed_le (Flat.aux_sym_380 _) (Flat.aux_sym_380 _)) hF

theorem aux_lem_7025 : IsClosed {F : Flat | F.AuxNs5223} := by
  simp only [Flat.AuxNs5223, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (Flat.aux_sym_380 _) (continuous_const.mul (Flat.aux_sym_380 x))

private theorem aux_lem_27921 (F : Flat) : IsClosed {G : Flat | G.AuxNs1162 F.toAuxStruct18} := by
  simp only [AuxStruct18.AuxNs1162, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.aux_sym_380 x) continuous_const

theorem aux_eq_lem_6680 {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.AuxNs1162 F.toAuxStruct18 → G = F := by
  letI : Preorder Flat := Preorder.lift fun F : Flat => OrderDual.toDual F.val
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c h_step_55273 hc y hy => by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨F, hF⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      ((directedOn_iff_directed.1 hc.directedOn).mono_comp _
        (g := fun z : Flat => K ∩ {G : Flat | G.AuxNs1162 z.toAuxStruct18})
        fun a b hab G hG => ⟨hG.1, fun x => (hG.2 x).trans (hab x)⟩)
      (fun z => ⟨z.1, h_step_55273 z.2, fun _ => le_rfl⟩) (fun z => (hK.inter (aux_lem_27921 _)).isCompact)
      fun z => hK.inter (aux_lem_27921 _)
    rw [Set.mem_iInter] at hF
    exact ⟨F, (hF ⟨y, hy⟩).1, fun z hz => (hF ⟨z, hz⟩).2⟩) h.some h.some_mem
  exact ⟨F, hF.prop, fun G hG h_step_52251 => Flat.ext (funext fun x => (h_step_52251 x).antisymm (hF.2 hG h_step_52251 x))⟩

private theorem of_norm_lem_14 {F G : Flat} (hF : F.AuxNs5223) (hG : G.AuxNs5223)
    (h : ∀ l : AuxNs835 AuxNs119, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.AuxNs1162 F.toAuxStruct18 := by
  intro x
  have hs : 0 < 1 + ∑ u, ‖x.y u‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v } fun v => by
    show ‖(1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_le_iff₀ hs, mul_one]
    linarith [single_le_sum (f := fun u => ‖x.y u‖) (fun _ _ => norm_nonneg _) (mem_univ v)]
  rw [hF _ _ (inv_nonneg.2 hs.le), hG _ _ (inv_nonneg.2 hs.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hs)

theorem MinimalFlatLiouvilleBundle.norm_list_le_lem_2 (C : MinimalFlatLiouvilleBundle) (x : AuxNs835 AuxNs119) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (AuxNs835 AuxNs119)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  have aux_sym_5944 : IsClosed (C.K ∩ {G : Flat | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.aux_sym_380 x) continuous_const)
  let I := {p : List (AuxNs835 AuxNs119) × ℝ // (∀ l ∈ p.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < p.2}
  let t : I → Set Flat := fun i => {G : Flat | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  obtain ⟨i, hi⟩ := aux_sym_5944.isCompact.elim_directed_family_closed t (fun i => by
      simp only [t, Set.setOf_forall]
      exact isClosed_iInter fun l => isClosed_iInter fun _ =>
        isClosed_le (Flat.aux_sym_380 l) continuous_const)
    (Set.disjoint_left.2 fun G ⟨hG, h_step_48548⟩ aux_sym_3246 => by
      have h_step_47866 : G.val x ≤ C.F.val x - ε := h_step_48548
      rw [Set.mem_iInter] at aux_sym_3246
      rw [C.minimal G hG (of_norm_lem_14 (C.aux_sym_5556 _ C.mem) (C.aux_sym_5556 _ hG) fun l hl =>
        le_of_forall_pos_le_add fun δ hδ =>
          aux_sym_3246 ⟨([l], δ), by simpa using hl, hδ⟩ l (List.mem_singleton_self l))] at h_step_47866
      linarith)
    fun i j => ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2),
      fun l hl => (List.mem_append.1 hl).elim (i.2.1 l) (j.2.1 l), lt_min i.2.2 j.2.2⟩,
      fun G hG l hl => (hG l (List.mem_append_left _ hl)).trans (by simp),
      fun G hG l hl => (hG l (List.mem_append_right _ hl)).trans (by simp)⟩
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => not_lt.1 fun hlt =>
    Set.disjoint_left.1 hi ⟨hG, hlt.le⟩ h⟩

end aux_sym_4249
