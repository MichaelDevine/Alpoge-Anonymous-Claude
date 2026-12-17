module

public import Proofs.Topology.TendstoNhdsFilterEqZero
import Proofs.Convex.ConvexTendstoEventually2
import Proofs.Topology.FilterDistFinsetEq
import Proofs.Topology.TendstoNhdsFilter5

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def aux_decl_649 (y : V → AuxNs119) : Set AuxNs119 := convexHull ℝ (Set.range y)

def aux_sym_2401 (y : V → AuxNs119) (v : V) : aux_decl_649 y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def convexCompactDef (R : Set AuxNs119) (K : B → Set AuxNs119) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def aux_sym_7570 (F : Flat) {R : Set AuxNs119} {G : ℝ} (K : B → Set AuxNs119) (ψ : AuxNs5882 R B G) : Prop :=
  ψ.AuxNs652 F.toAuxStruct18 Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : AuxNs119) ∈ K b) → ψ.I b pos ≤ aux_sym_8658 (K b)

def AuxNs3026 (F : Flat) (T : AuxStruct302 B Z W V X) (y : V → AuxNs119) (K : B → Set AuxNs119) : ℝ :=
  sInf {r | ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), aux_sym_7570 F K ψ ∧ r = ψ.val T (aux_sym_2401 y)}

variable (F : Flat) {T : AuxStruct302 B Z W V X} {y : V → AuxNs119}

omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] in
private theorem aux_eq_lem_12150 {R : Set AuxNs119} (node : A → B) (pos : A → R) (b : B) :
    Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) = aux_sym_278 node (Subtype.val ∘ pos) b :=
  (Set.image_eq_range (Subtype.val ∘ pos) {a | node a = b}).symm

theorem convex_lem_17 {R : Set AuxNs119} {G : ℝ} (hG : 0 < G) {ψ : AuxNs5882 R B G} (h : ψ.AuxNs652 F.toAuxStruct18 Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ aux_sym_8658 (aux_sym_278 node (Subtype.val ∘ pos) b)) :
    aux_sym_7570 F (fun b => convexHull ℝ (aux_sym_278 node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, fun b A' _ _ pos' hp => ?_⟩
  have aux_sym_8036 : Nonempty {a // node a = b} := ⟨⟨_, (hn b).choose_spec⟩⟩
  have hfin : (aux_sym_278 node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h_step_8397 := AuxNs1410.aux_le_lem_5783 hG h b (isBounded_convexHull.2 hfin.isBounded) pos' hp
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a, a.2, rfl⟩
  rw [aux_eq_lem_12150] at h_step_8397
  linarith [hI b]

theorem aux_sym_7570.aux_lem_14160 {R : Set AuxNs119} {G : ℝ} (hG : 0 < G) {K : B → Set AuxNs119} {ψ : AuxNs5882 R B G} (h : aux_sym_7570 F K ψ)
    (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R) (hp : ∀ a, (pos a : AuxNs119) ∈ K (node a)) :
    auxDef_13636 F.toAuxStruct18 T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y) fun b => aux_sym_8658 (K b) := by
  intro M _ aux_sym_8984 u θ aux_sym_8036
  rw [← Sum.comp_elim, ← h.1]
  refine (ψ.aux_le_lem_2032 _ _ u θ).trans ?_
  rw [Function.id_comp, ψ.log_card_eq_of_finset_lem_5 hG h0 y node pos aux_sym_8984 (AuxNs1410.nonempty_of_finset_lem_2 aux_sym_8036)]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right (h.2 b _ _ fun ⟨a, ha⟩ => ha ▸ hp a) (Real.log_natCast_nonneg _)

private theorem aux_sym_7570.mono {R : Set AuxNs119} {G : ℝ} (hG : 0 < G) {K K' : B → Set AuxNs119} {ψ : AuxNs5882 R B G} (h : aux_sym_7570 F K ψ)
    (hK : convexCompactDef R K) (hK' : convexCompactDef R K') (h_step_48209 : ∀ b, K b ⊆ K' b) : aux_sym_7570 F K' ψ := by
  classical
  refine ⟨h.1, fun b A _ _ pos hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨S, hS, hSK, hV⟩ := finset_le_lem_37 (hK b).2.1.isBounded (hK b).1 hε
  have aux_sym_8036 : Nonempty S := hS.coe_sort
  let pos' : S → R := fun p => ⟨p, (hK b).2.2.2 (hSK p.2)⟩
  have h_step_8397 := AuxNs1410.aux_le_lem_5783 hG h.1 b (hK' b).2.1.isBounded pos hp pos' fun p => h_step_48209 b (hSK p.2)
  rw [show Set.range (Subtype.val ∘ pos') = S from Subtype.range_val] at h_step_8397
  linarith [h.2 b S pos' fun p => hSK p.2]

private theorem le_of_eventually_filter_lem_18 {R : Set AuxNs119} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ) (Ψ : ℕ → AuxNs5882 R B G)
    (hΨ : ∀ i, (Ψ i).AuxNs652 F.toAuxStruct18 Subtype.val id) {K : B → Set AuxNs119}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : AuxNs119) ∈ K b) →
      ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ aux_sym_8658 (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : AuxNs5882 R B G, aux_sym_7570 F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hψ⟩ := AuxNs5882.aux_lem_21994 hG 𝒰 Ψ
  refine ⟨ψ, ⟨fun S y' => ?_, fun b A _ _ pos hp => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (hψ _ _) (tendsto_const_nhds.congr fun i => (hΨ i S y').symm)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((hψ _ _).div_const _) (hI b A pos hp ε hε)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hψ _ _) (hs ε hε)

private theorem eventually_filter_le_lem_3 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds hε)).filter_mono
    (Nat.hyperfilter_le_atTop)

theorem aux_le_lem_9703 {K : B → Set AuxNs119} {ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y)} (h : aux_sym_7570 F K ψ) :
    AuxNs3026 F T y K ≤ ψ.val T (aux_sym_2401 y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.aux_sym_189 _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem aux_lem_27158 [Nonempty V] : convexCompactDef (aux_decl_649 y) fun _ : B => aux_decl_649 y := fun _ =>
  ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _), (Set.finite_range y).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem aux_nonempty_lem_10 (hy : 0 < Flat.aux_sym_9435 y) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  rw [Subsingleton.elim y fun _ => 0, aux_eq_zero_lem_1873] at hy
  exact lt_irrefl _ hy

omit [DecidableEq V] in
private theorem aux_sym_6130 (pos : A → aux_decl_649 y) : F.g (Subtype.val ∘ pos) ≤ Flat.aux_sym_9435 y := by
  rw [AuxNs1410.aux_eq_lem_8783, ← aux_eq_lem_11216]
  exact le_of_convex_lem_2 _ _ fun a => (pos a).2

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.aux_sym_9435 y)
include h0 hy

private theorem aux_le_lem_4421 (node : A → B) (pos : A → aux_decl_649 y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, auxDef_13636 F.toAuxStruct18 (T.aux_sym_9569 n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), ψ.AuxNs652 F.toAuxStruct18 Subtype.val id ∧ ψ.val T (aux_sym_2401 y) ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  have := aux_nonempty_lem_10 hy
  aux_le_lem_4574 F.toAuxStruct18 Subtype.val hy (fun _ _ _ => aux_sym_6130 F) h0 (aux_sym_2401 y) node pos s r h

private theorem aux_exists_lem_146 {K : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) :
    ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), aux_sym_7570 F K ψ := by
  choose c hc using fun b => (hK b).1
  let pos : B → aux_decl_649 y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := AuxNs1410.aux_le_lem_6491 F.toAuxStruct18 T y c
  obtain ⟨ψ, hψ, -, hI⟩ := aux_le_lem_4421 F h0 hy id pos (hC B id)
  refine ⟨ψ, hψ, fun b A _ _ pos' hp => ?_⟩
  have aux_sym_8036 : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h_step_8397 := AuxNs1410.aux_le_lem_5783 hy hψ b (hK b).2.1.isBounded pos' hp (fun a : {a // id a = b} => pos a)
    fun ⟨a, ha⟩ => ha ▸ hc a
  have hV := aux_le_lem_9185 (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => pos a)).isBounded
  have hI0 : ψ.I b (fun a : {a // id a = b} => pos a) ≤ 0 := hI b
  linarith

theorem aux_lem_249 {K : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) :
    ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), aux_sym_7570 F K ψ ∧ ψ.val T (aux_sym_2401 y) = AuxNs3026 F T y K := by
  obtain ⟨h_step_36782, h_step_45523⟩ := aux_exists_lem_146 F h0 hy hK
  have hseq : ∀ i : ℕ, ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), aux_sym_7570 F K ψ ∧
      ψ.val T (aux_sym_2401 y) < AuxNs3026 F T y K + 1 / ((i : ℝ) + 1) := fun i => by
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {r | ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y),
      aux_sym_7570 F K ψ ∧ r = ψ.val T (aux_sym_2401 y)}) ⟨_, h_step_36782, h_step_45523, rfl⟩ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact ⟨ψ, hψ, hlt⟩
  choose Ψ hΨ aux_sym_1515 using hseq
  obtain ⟨ψ, hψ, hle⟩ := le_of_eventually_filter_lem_18 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
    (fun b A _ _ pos hp ε hε => Eventually.of_forall fun i => by linarith [(hΨ i).2 b A pos hp]) (aux_sym_2401 y)
    (s := AuxNs3026 F T y K) fun ε hε => (eventually_filter_le_lem_3 hε).mono fun i hi => by linarith [aux_sym_1515 i]
  exact ⟨ψ, hψ, hle.antisymm (aux_le_lem_9703 F hψ)⟩

theorem aux_le_lem_3533 {K K' : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) (hK' : convexCompactDef (aux_decl_649 y) K')
    (h : ∀ b, K b ⊆ K' b) : AuxNs3026 F T y K' ≤ AuxNs3026 F T y K := by
  obtain ⟨ψ, hψ, aux_sym_1515⟩ := aux_lem_249 F h0 hy hK
  exact aux_sym_1515 ▸ aux_le_lem_9703 F (hψ.mono F hy hK hK' h)

theorem aux_ne_zero_lem_605 {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.aux_sym_9569 ν).aux_decl_17 u θ ≠ 0 ∧
    ν * (AuxNs3026 F T y (fun _ => aux_decl_649 y) - ε) ≤ F.val (aux_sym_2072 ((T.aux_sym_9569 ν).aux_decl_17 u θ) y) := by
  by_contra hcon
  push Not at hcon
  have hV := aux_nonempty_lem_10 hy
  have aux_sym_3246 := AuxNs1410.aux_le_lem_4514 F.toAuxStruct18 y fun ν hν u θ hθ aux_sym_8036 => (hcon ν hν u θ hθ aux_sym_8036).le
  let pos : B × V → aux_decl_649 y := fun a => aux_sym_2401 y a.2
  obtain ⟨ψ, hψ, aux_sym_1515, hI⟩ := aux_le_lem_4421 F h0 hy Prod.fst pos fun n =>
    AuxNs1410.aux_lem_29593 F.toAuxStruct18 y Prod.fst (Subtype.val ∘ pos)
      (Sum.comp_elim Subtype.val (aux_sym_2401 y) pos ▸ aux_sym_6130 F (Sum.elim (aux_sym_2401 y) pos)) (aux_sym_3246 n)
  have h_step_46102 : ∀ b, aux_sym_278 Prod.fst (Subtype.val ∘ pos) b = Set.range y := fun b =>
    Set.ext fun p => ⟨fun ⟨a, _, h⟩ => ⟨a.2, h⟩, fun ⟨v, h⟩ => ⟨(b, v), rfl, h⟩⟩
  have hadm := convex_lem_17 F hy hψ Prod.fst_surjective pos fun b => by
    rw [h_step_46102, ← aux_eq_lem_11216]
    exact hI b
  simp only [h_step_46102] at hadm
  have hle : AuxNs3026 F T y (fun _ => aux_decl_649 y) ≤ ψ.val T (aux_sym_2401 y) := aux_le_lem_9703 F hadm
  linarith

private theorem sum_le_lem_303 {L : B → Set AuxNs119} (hL : convexCompactDef (aux_decl_649 y) L) (aux_sym_9807 : ℕ → B → Set AuxNs119)
    (hKs : ∀ i, convexCompactDef (aux_decl_649 y) (aux_sym_9807 i)) (hsub : ∀ i b, aux_sym_9807 i b ⊆ L b) {s m : ℝ}
    (hs : ∀ i : ℕ, AuxNs3026 F T y (aux_sym_9807 i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, aux_sym_8658 (aux_sym_9807 i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, convexCompactDef (aux_decl_649 y) K ∧ (∀ b, K b ⊆ L b) ∧ AuxNs3026 F T y K ≤ s ∧ ∑ b, aux_sym_8658 (K b) ≤ m := by
  choose K hK h_step_42453 using fun b => AuxNs1410.convex_eventually_subset_lem (hyperfilter ℕ) (hL b).2.1 (fun i => aux_sym_9807 i b) fun i =>
    ⟨(hKs i b).1, (hKs i b).2.1, (hKs i b).2.2.1, hsub i b⟩
  refine ⟨K, fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1, (hK b).2.2.2.trans (hL b).2.2.2⟩,
    fun b => (hK b).2.2.2, ?_, ?_⟩
  · choose Ψ hΨ aux_sym_1515 using fun i => aux_lem_249 F h0 hy (hKs i)
    refine (le_of_eventually_filter_lem_18 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
      (fun b A _ _ pos hp ε hε => ?_) (aux_sym_2401 y) (s := s) fun ε hε => (eventually_filter_le_lem_3 hε).mono fun i hi => by
        linarith [aux_sym_1515 i, hs i]).elim fun ψ hψ => (aux_le_lem_9703 F hψ.1).trans hψ.2
    have hc : 0 < Real.pi + Fintype.card A := by positivity
    filter_upwards [h_step_42453 b _ (div_pos hε hc)] with i hi
    choose q hq hd using fun a => hi.1 _ (hp a)
    have h1 := AuxNs1410.card_le_of_dist_lem hy (hΨ i).1 b pos (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hd
    have h2 := (hΨ i).2 b A (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hq
    have h3 := le_of_dist_lem_14 (hK b).2.1.isBounded (div_pos hε hc).le hi.2
    have h4 := mul_div_cancel₀ ε hc.ne'
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < 1 + Fintype.card B * Real.pi := by positivity
    have hδ := div_pos hε hc
    obtain ⟨i, hi, h_step_25721⟩ := ((eventually_filter_le_lem_3 hδ).and (eventually_all.2 fun b => h_step_42453 b _ hδ)).exists
    have h1 := sum_le_sum fun b (_ : b ∈ univ) => le_of_dist_lem_14 (hKs i b).2.1.isBounded hδ.le (h_step_25721 b).1
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := mul_div_cancel₀ ε hc.ne'
    linarith [hm i]

private theorem sum_le_lem_152 : ∃ K : B → Set AuxNs119, convexCompactDef (aux_decl_649 y) K ∧
    AuxNs3026 F T y K ≤ AuxNs3026 F T y (fun _ => aux_decl_649 y) ∧ ∀ K' : B → Set AuxNs119, convexCompactDef (aux_decl_649 y) K' →
      AuxNs3026 F T y K' ≤ AuxNs3026 F T y (fun _ => aux_decl_649 y) → ∑ b, aux_sym_8658 (K b) ≤ ∑ b, aux_sym_8658 (K' b) := by
  have hV := aux_nonempty_lem_10 hy
  let D : Set ℝ := {r | ∃ K : B → Set AuxNs119, convexCompactDef (aux_decl_649 y) K ∧
    AuxNs3026 F T y K ≤ AuxNs3026 F T y (fun _ => aux_decl_649 y) ∧ r = ∑ b, aux_sym_8658 (K b)}
  have aux_sym_8036 : D.Nonempty := ⟨_, _, aux_lem_27158, le_rfl, rfl⟩
  have hbdd : BddBelow D := ⟨0, by
    rintro _ ⟨K, hK, -, rfl⟩
    exact sum_nonneg fun b _ => aux_le_lem_9185 (hK b).2.1.isBounded⟩
  choose r hr hlt using fun i : ℕ => exists_lt_of_csInf_lt aux_sym_8036
    (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose aux_sym_9807 hKs hΦ hsum using hr
  obtain ⟨K, hK, -, h_step_33230, hKV⟩ := sum_le_lem_303 F h0 hy aux_lem_27158 aux_sym_9807 hKs (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)) fun i => hsum i ▸ (hlt i).le
  exact ⟨K, hK, h_step_33230, fun K' hK' h => hKV.trans (csInf_le hbdd ⟨K', hK', h, rfl⟩)⟩

theorem sum_le_lem_373 : ∃ K : B → Set AuxNs119, convexCompactDef (aux_decl_649 y) K ∧
    AuxNs3026 F T y K = AuxNs3026 F T y (fun _ => aux_decl_649 y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set AuxNs119,
      convexCompactDef (aux_decl_649 y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (aux_sym_8658 (K b) - aux_sym_8658 (K' b)) →
      AuxNs3026 F T y K + θ ≤ AuxNs3026 F T y K' := by
  have hV := aux_nonempty_lem_10 hy
  obtain ⟨K, hK, hΦ, h_step_26215⟩ := sum_le_lem_152 F h0 hy
  refine ⟨K, hK, hΦ.antisymm (aux_le_lem_3533 F h0 hy hK aux_lem_27158 fun b => (hK b).2.2.2), fun δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose aux_sym_9807 hKs hsub h_step_45035 hlt using fun i : ℕ => hcon _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K', hK', -, h_step_43071, hV'⟩ := sum_le_lem_303 F h0 hy hK aux_sym_9807 hKs hsub (fun i => (hlt i).le)
    (m := ∑ b, aux_sym_8658 (K b) - δ) fun i => by
      have h := h_step_45035 i
      rw [sum_sub_distrib] at h
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [h_step_26215 K' hK' (h_step_43071.trans hΦ)]

private theorem aux_le_lem_4601 {K P : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) {c : B → AuxNs119} (hc : ∀ b, c b ∈ K b)
    {C τ η : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      auxDef_13636 F.toAuxStruct18 (T.aux_sym_9569 n) y node (c ∘ node) (n * C) 0) (h_step_31128 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hη : 0 < η)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, AuxNs1410.aux_sym_50 (c b) τ '' K b ⊆ P b) :
    ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), ψ.AuxNs652 F.toAuxStruct18 Subtype.val id ∧
      ψ.val T (aux_sym_2401 y) ≤ (1 - τ) * AuxNs3026 F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → aux_decl_649 y), (∀ a, (pos a : AuxNs119) ∈ P b) →
        ψ.I b pos ≤ aux_sym_8658 (P b) + η := by
  classical
  obtain ⟨h_step_36782, h_step_45523, aux_sym_1515⟩ := aux_lem_249 F h0 hy hK
  choose S hS hSK hV using fun b => finset_le_lem_37 (hK b).2.1.isBounded (hK b).1 hη
  have hmem : ∀ a : Σ b, S b, (a.2 : AuxNs119) ∈ K a.1 := fun a => hSK a.1 a.2.2
  let h_step_47278 : (Σ b, S b) → aux_decl_649 y := fun a => ⟨a.2, (hK a.1).2.2.2 (hmem a)⟩
  let pos₁ : (Σ b, S b) → aux_decl_649 y := fun a => ⟨AuxNs1410.aux_sym_50 (c a.1) τ a.2,
    (hK a.1).2.2.2 ((hK a.1).2.2.1 (hmem a) (hc a.1) (sub_nonneg.2 hτ1) h_step_31128 (sub_add_cancel 1 τ))⟩
  obtain ⟨ψ, hψ, hle, hI⟩ := aux_le_lem_4421 F h0 hy Sigma.fst pos₁ (s := (1 - τ) * AuxNs3026 F T y K + τ * C)
    (r := fun b => (1 - τ) * aux_sym_8658 (K b)) fun n => by
      have h := AuxNs1410.aux_lem_2876 (h_step_45523.aux_lem_14160 F hy (AuxNs1410.aux_sym_9249 h0 n) (aux_sym_2401 y) Sigma.fst h_step_47278 hmem)
        (hC _ Sigma.fst n) h_step_31128 hτ1
      rw [h_step_36782.pow, aux_sym_1515, mul_left_comm, mul_left_comm τ, ← mul_add] at h
      simpa only [Pi.zero_apply, mul_zero, add_zero] using! h
  refine ⟨ψ, hψ, hle, fun b A _ _ pos hp => ?_⟩
  have aux_sym_8036 : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, _, (hS b).choose_spec⟩, rfl⟩⟩
  have hrange : Set.range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => pos₁ a) =
      AuxNs1410.aux_sym_50 (c b) τ '' S b := Set.ext fun p =>
    ⟨fun ⟨⟨⟨_, q⟩, rfl⟩, h⟩ => ⟨q, q.2, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨⟨b, q, hq⟩, rfl⟩, h⟩⟩
  have h_step_8397 := AuxNs1410.aux_le_lem_5783 hy hψ b (hP b) pos hp (fun a : {a : Σ b, S b // a.1 = b} => pos₁ a)
    fun a => hKP b (Set.image_mono (hSK b) (hrange.le ⟨a, rfl⟩))
  rw [hrange, AuxNs1410.aux_eq_lem_7358 (S b).finite_toSet.isBounded (hS b) _ hτ1] at h_step_8397
  nlinarith [hI b, hV b, mul_nonneg h_step_31128 hη.le]

private theorem aux_le_lem_763 {K P : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) {c : B → AuxNs119} (hc : ∀ b, c b ∈ K b)
    {C τ : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      auxDef_13636 F.toAuxStruct18 (T.aux_sym_9569 n) y node (c ∘ node) (n * C) 0) (h_step_31128 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, AuxNs1410.aux_sym_50 (c b) τ '' K b ⊆ P b) :
    AuxNs3026 F T y P ≤ (1 - τ) * AuxNs3026 F T y K + τ * C := by
  choose Ψ hΨ aux_sym_1515 hI using fun i : ℕ =>
    aux_le_lem_4601 F h0 hy hK hc hC h_step_31128 hτ1 (Nat.one_div_pos_of_nat (n := i)) hP hKP
  obtain ⟨ψ, hψ, hle⟩ := le_of_eventually_filter_lem_18 F (T := T) (K := P) hy (hyperfilter ℕ) Ψ hΨ
    (fun b A _ _ pos hp ε hε => (eventually_filter_le_lem_3 hε).mono fun i hi => by linarith [hI i b A pos hp])
    (aux_sym_2401 y) fun ε hε => Eventually.of_forall fun i => (aux_sym_1515 i).trans (le_add_of_nonneg_right hε.le)
  exact (aux_le_lem_9703 F hψ).trans hle

theorem convex_finset_le_lem {K : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset AuxNs119, (∀ b, (S b).Nonempty ∧ (S b : Set AuxNs119) ⊆ K b) ∧
      AuxNs3026 F T y (fun b => convexHull ℝ (S b : Set AuxNs119)) ≤ AuxNs3026 F T y K + ε := by
  choose c hc aux_sym_8159 using fun b => AuxNs1410.convex_finset_le_of_compact_lem (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, aux_sym_9176, hC⟩ := AuxNs1410.aux_le_lem_6491 F.toAuxStruct18 T y c
  have h_step_10439 : 0 < C + ε := by positivity
  have h_step_31128 : 0 < ε / (C + ε) := div_pos hε h_step_10439
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one h_step_10439).2 (le_add_of_nonneg_left aux_sym_9176)
  choose S hS hSK h_step_46499 using fun b => aux_sym_8159 b _ h_step_31128 hτ1
  refine ⟨S, fun b => ⟨hS b, hSK b⟩, (aux_le_lem_763 F h0 hy hK hc hC h_step_31128.le hτ1
    (fun b => isBounded_convexHull.2 (S b).finite_toSet.isBounded) h_step_46499).trans ?_⟩
  obtain ⟨ψ, -, aux_sym_1515⟩ := aux_lem_249 F h0 hy hK
  have hΦ : 0 ≤ AuxNs3026 F T y K := aux_sym_1515 ▸ ψ.aux_sym_189 _ _
  have h_step_30055 := div_mul_cancel₀ ε h_step_10439.ne'
  nlinarith [mul_nonneg h_step_31128.le hΦ, mul_pos h_step_31128 hε]
end

end aux_sym_4249.AuxNs65
