module

public import Proofs.Convex.ConvexEventuallyFilter4
public import Proofs.Topology.FilterLogFinsetLe7

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2354
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : AuxNs6751 B} {ε γ₀ G : ℝ} {R : Set AuxNs119}

def aux_sym_6193 (D : AuxNs6751 B) (t : D.J → ℝ) : auxDef_5908 D → AuxNs119 :=
  Sum.elim (fun a => D.pos a) fun j => D.aux_sym_6637 j (t j)

theorem aux_eq_lem_4194 (t : D.J → ℝ) (b : B) : aux_sym_278 (aux_sym_10268 D) (aux_sym_6193 D t) b = D.aux_sym_3301 t b := by
  ext x
  simp [aux_sym_278, aux_sym_6193, aux_sym_10268, AuxNs6751.aux_sym_3301, AuxNs6751.auxDef_12353, Sum.exists, and_assoc]

theorem aux_eq_lem_5931 (t : D.J → ℝ) (b : B) :
    aux_sym_8658 (D.aux_sym_3301 t b) = Flat.aux_sym_9435 fun h : {h // aux_sym_10268 D h = b} => aux_sym_6193 D t h := by
  rw [aux_eq_lem_11216, ← aux_eq_lem_4194, aux_sym_278, Set.image_eq_range]
  rfl

theorem aux_surjective_lem_27 (hD : D.aux_sym_8606 ε γ₀) (hγ : 0 < γ₀) :
    Function.Surjective (aux_sym_10268 D) := by
  intro b
  obtain ⟨a, rfl⟩ := hD.aux_sym_1139 b
  cases h : D.aux_sym_3239 a with
  | none => exact ⟨.inl ⟨a, h⟩, rfl⟩
  | some i =>
    obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.fld_521 i)).ne'
    exact ⟨.inr j, (hD.fld_213 _ _ (hD.fld_1352 j)).trans (by
      rw [hD.fld_213 _ _ h, (mem_filter.1 hj).2])⟩

section mem
variable (hD : D.aux_sym_8606 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.aux_sym_31 b ⊆ R)

include hR in
theorem aux_sym_5745 (a : D.A) : D.pos a ∈ R :=
  hR _ ⟨a, rfl, rfl⟩

include hD hc hR in
theorem aux_sym_9379 (j : D.J) : D.aux_sym_6377 j ∈ R :=
  convexHull_min (hR _) hc (hD.aux_sym_9379 j)

include hD hc hR in
theorem aux_mem_lem_1081 (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, aux_sym_6193 D (fun j => t j) h ∈ R := by
  rintro (⟨a, -⟩ | j)
  · exact aux_sym_5745 hR a
  · exact hc.lineMap_mem (aux_sym_5745 hR _) (aux_sym_9379 hD hc hR j) (t j).2

def auxDef_1066 (t : D.J → Set.Icc (0 : ℝ) 1) (h : auxDef_5908 D) : R :=
  ⟨aux_sym_6193 D (fun j => t j) h, aux_mem_lem_1081 hD hc hR t h⟩

def aux_sym_5624 (ψ : AuxNs5882 R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t h) - aux_sym_8658 (D.aux_sym_3301 (fun j => t j) b)

end mem

def auxDef_8751 (D : AuxNs6751 B) (t : D.J → ℝ) : ℝ := ∑ b, (aux_sym_8658 (D.aux_sym_31 b) - aux_sym_8658 (D.aux_sym_3301 t b))

def shift (D : AuxNs6751 B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (aux_sym_6193 D t h) (aux_sym_6193 D t' h)

theorem continuous_lem_192 (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finset_sum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact AffineMap.lineMap_continuous.comp (continuous_apply j)

theorem aux_le_lem_5566 (t t' : D.J → ℝ) (b : B) :
    |aux_sym_8658 (D.aux_sym_3301 t b) - aux_sym_8658 (D.aux_sym_3301 t' b)| ≤ Real.pi * shift D t t' := by
  have hle (h) : dist (aux_sym_6193 D t h) (aux_sym_6193 D t' h) ≤ shift D t t' :=
    single_le_sum (fun _ _ => dist_nonneg) (mem_univ h)
  have h0 : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg
  rw [aux_eq_lem_5931, aux_eq_lem_5931, abs_sub_le_iff]
  constructor
  · linarith [le_of_dist_lem _ _ h0 fun h : {h // aux_sym_10268 D h = b} => hle h.1]
  · linarith [le_of_dist_lem _ _ h0 fun h : {h // aux_sym_10268 D h = b} =>
      (dist_comm _ _).trans_le (hle h.1)]

theorem continuous_lem_151 (b : B) : Continuous fun t : D.J → ℝ => aux_sym_8658 (D.aux_sym_3301 t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun t => aux_le_lem_5566 t t' b) ?_
  simpa [shift] using ((continuous_lem_192 (D := D) t').tendsto t').const_mul Real.pi

theorem continuous_lem_71 : Continuous (auxDef_8751 D) := by
  unfold auxDef_8751
  exact continuous_finset_sum _ fun b _ => continuous_const.sub (continuous_lem_151 b)

theorem sum_le_lem_169 (t : D.J → ℝ) : auxDef_8751 D t ≤ ∑ b, aux_sym_8658 (D.aux_sym_31 b) := by
  unfold auxDef_8751
  exact Finset.sum_le_sum fun b _ => sub_le_self _ (by rw [aux_eq_lem_5931]; exact aux_sym_7701 _)

variable (F : Flat) (hD : D.aux_sym_8606 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.aux_sym_31 b ⊆ R)

theorem aux_le_lem_6842 (hγ : 0 < γ₀) {ψ : AuxNs5882 R B G} (hψ : ψ.AuxNs652 F.toAuxStruct18 Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ aux_sym_5624 hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := aux_surjective_lem_27 hD hγ b
  have : Nonempty {h // aux_sym_10268 D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.aux_le_lem_6114 (F := F.toAuxStruct18.aux_sym_254 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t h)
  rw [AuxStruct18.aux_eq_lem_2955, Flat.aux_eq_lem_6618] at h1
  rw [aux_sym_5624, aux_eq_lem_5931]
  exact sub_nonneg.2 h1

theorem aux_le_lem_7011 (hG : 0 < G) {ψ : AuxNs5882 R B G} (hψ : ψ.AuxNs652 F.toAuxStruct18 Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t' h) ≤
      (ψ.I b fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t h) +
        shift D (fun j => t j) fun j => t' j := by
  have hm := ψ.sum_le_lem_262 hG (F := F.toAuxStruct18.aux_sym_254 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t h) (fun h => auxDef_1066 hD hc hR t' h)
  simp only [AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423] at hm
  exact hm.trans (add_le_add le_rfl ((sum_subtype (univ.filter fun h => aux_sym_10268 D h = b)
    (by simp) fun h => dist (aux_sym_6193 D (fun j => t j) h) (aux_sym_6193 D (fun j => t' j) h)).symm.trans_le
    (sum_le_univ_sum_of_nonneg fun _ => dist_nonneg)))

theorem aux_lem_2351 (hγ : 0 < γ₀) (hG : 0 < G) (T : AuxStruct302 B Z W V X) (y : V → R) {κ e₀ η : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : AuxNs5882 R B G),
      aux_sym_7570 F (fun b => convexHull ℝ (D.aux_sym_3301 (fun j => t j) b)) ψ →
        e₀ + κ * auxDef_8751 D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : AuxNs5882 R B G),
      ψ.AuxNs652 F.toAuxStruct18 Subtype.val id →
        e₀ - η + κ * auxDef_8751 D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, aux_sym_5624 hD hc hR ψ t b := by
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  choose aux_sym_7758 h_step_45066 hψs hlt using aux_sym_8036
  set C := e₀ + κ * ∑ b, aux_sym_8658 (D.aux_sym_31 b) with h_step_29206
  have h_step_36500 n : 0 ≤ ∑ b, aux_sym_5624 hD hc hR (h_step_45066 n) (aux_sym_7758 n) b :=
    sum_nonneg fun b _ => aux_le_lem_6842 F hD hc hR hγ (hψs n) (aux_sym_7758 n) b
  have aux_sym_7917 (n : ℕ) : (n : ℝ) * ∑ b, aux_sym_5624 hD hc hR (h_step_45066 n) (aux_sym_7758 n) b < C := by
    linarith [hlt n, (h_step_45066 n).aux_sym_189 T y, h_step_29206,
      mul_le_mul_of_nonneg_left (sum_le_lem_169 (D := D) fun j => (aux_sym_7758 n j : ℝ)) hκ]
  set 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ψ', hlim⟩ := AuxNs5882.aux_lem_21994 hG 𝒰 h_step_45066
  obtain ⟨t', -, aux_sym_1270⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map aux_sym_7758 𝒰) (by simp)
  have hts' : Tendsto (fun n j => (aux_sym_7758 n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp aux_sym_1270
  have h0 : shift D (fun j => (t' j : ℝ)) (fun j => t' j) = 0 := by simp [shift]
  have aux_sym_8738 b : aux_sym_278 (aux_sym_10268 D) (Subtype.val ∘ auxDef_1066 hD hc hR t') b = D.aux_sym_3301 (fun j => t' j) b :=
    aux_eq_lem_4194 _ b
  have hadm := convex_lem_17 F hG (fun T' y' => tendsto_nhds_unique
    ((hlim _ _).congr fun n => hψs n T' y') tendsto_const_nhds) (aux_surjective_lem_27 hD hγ)
    (auxDef_1066 hD hc hR t') fun b => by
    have hf : Tendsto (fun n => (h_step_45066 n).I b fun a : {a // aux_sym_10268 D a = b} => auxDef_1066 hD hc hR t' a)
        𝒰 (𝓝 (ψ'.I b fun a : {a // aux_sym_10268 D a = b} => auxDef_1066 hD hc hR t' a)) :=
      (hlim (AuxStruct302.auxDef_13948 b _) _).div_const _
    have hg := (((tendsto_const_div_atTop_nhds_zero_nat C).mono_left (Ultrafilter.of_le _)).add
      (((continuous_lem_151 b).tendsto _).comp hts')).add
      (((continuous_lem_192 (D := D) fun j => (t' j : ℝ)).tendsto _).comp hts')
    rw [h0, zero_add, add_zero, ← aux_sym_8738] at hg
    refine le_of_tendsto_of_tendsto hf hg
      (Eventually.mono (Ultrafilter.of_le _ (eventually_ge_atTop 1)) fun n hn => ?_)
    have h2 := (single_le_sum (fun b _ => aux_le_lem_6842 F hD hc hR hγ (hψs n) (aux_sym_7758 n) b)
      (mem_univ b)).trans ((le_div_iff₀' (Nat.cast_pos.2 hn)).2 (aux_sym_7917 n).le)
    rw [aux_sym_5624] at h2
    dsimp only [Function.comp_apply]
    linarith [aux_le_lem_7011 F hD hc hR hG (hψs n) (aux_sym_7758 n) t' b]
  simp only [aux_sym_8738] at hadm
  have := le_of_tendsto_of_tendsto' (hlim T y)
    ((((continuous_lem_71.tendsto _).comp hts').const_mul κ).const_add (e₀ - η)) fun n => by
    dsimp only [Function.comp_apply]
    linarith [hlt n, mul_nonneg n.cast_nonneg (h_step_36500 n)]
  linarith [h t' ψ' hadm]

end aux_sym_4249.AuxNs65.AuxNs2354
