module

public import Proofs.Topology.TendstoNhdsFilterEqZero2
import Proofs.Convex.ConvexEventuallyFilter2
import Proofs.Topology.FilterDistFinsetEq2
import Proofs.Topology.TendstoNhdsFilter27

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def aux_decl_649 (y : V → AuxNs119) : Set AuxNs119 := convexHull ℝ (Set.range y)

def aux_sym_2401 (y : V → AuxNs119) (v : V) : aux_decl_649 y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def convexCompactDef (R : Set AuxNs119) (K : B → Set AuxNs119) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def aux_sym_7570 (F : Flat) {R : Set AuxNs119} {G : ℝ} (K : B → Set AuxNs119) (ψ : AuxNs5882 R B G) : Prop :=
  ψ.AuxNs652 F.toAuxStruct18 Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : AuxNs119) ∈ K b) →
      ψ.I b pos ≤ aux_sym_8658 (K b)

def AuxNs3026 (F : Flat) (T : AuxStruct302 B Z W V X) (y : V → AuxNs119) (K : B → Set AuxNs119) : ℝ :=
  sInf {r | ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), aux_sym_7570 F K ψ ∧ r = ψ.val T (aux_sym_2401 y)}

variable (F : Flat) {T : AuxStruct302 B Z W V X} {y : V → AuxNs119}

theorem convex_lem_17 {R : Set AuxNs119} {G : ℝ} (hG : 0 < G) {ψ : AuxNs5882 R B G}
    (h : ψ.AuxNs652 F.toAuxStruct18 Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ aux_sym_8658 (aux_sym_278 node (Subtype.val ∘ pos) b)) :
    aux_sym_7570 F (fun b => convexHull ℝ (aux_sym_278 node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, ?_⟩
  intro b A' _ _ q hq
  obtain ⟨a₀, ha₀⟩ := hn b
  have : Nonempty {a // node a = b} := ⟨⟨a₀, ha₀⟩⟩
  have hfin : (aux_sym_278 node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h1 := AuxNs1410.aux_le_lem_5783 hG h b (hfin.isCompact_convexHull ℝ).isBounded q hq
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a.1, a.2, rfl⟩
  have e : Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) =
      aux_sym_278 node (Subtype.val ∘ pos) b := by
    rw [aux_sym_278, Set.image_eq_range]; rfl
  rw [e, convex_eq_lem_2 hfin.isBounded] at h1
  rw [convex_eq_lem_2 hfin.isBounded]
  linarith [hI b]

theorem aux_sym_7570.aux_lem_14160 {R : Set AuxNs119} {G : ℝ} (hG : 0 < G) {K : B → Set AuxNs119} {ψ : AuxNs5882 R B G}
    (h : aux_sym_7570 F K ψ) (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R)
    (hp : ∀ a, (pos a : AuxNs119) ∈ K (node a)) :
    auxDef_13636 F.toAuxStruct18 T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y)
      fun b => aux_sym_8658 (K b) := by
  intro M _ aux_sym_8984 u θ aux_sym_8036
  have e := h.1 ((T.finsetDef_10 node aux_sym_8984).aux_decl_17 u θ) (Sum.elim y pos)
  rw [Function.id_comp, Sum.comp_elim] at e
  rw [← e]
  refine (ψ.aux_le_lem_2032 _ _ u θ).trans ?_
  rw [ψ.log_card_eq_of_finset_lem_5 hG h0 y node pos aux_sym_8984 fun b => AuxNs1410.nonempty_of_finset_lem_2 aux_sym_8036 b]
  gcongr with b
  exact h.2 b _ _ fun a => by obtain ⟨a, rfl⟩ := a; exact hp a

private theorem aux_sym_7570.mono {R : Set AuxNs119} {G : ℝ} (hG : 0 < G) {K K' : B → Set AuxNs119} {ψ : AuxNs5882 R B G}
    (h : aux_sym_7570 F K ψ) (hK : convexCompactDef R K) (hK' : convexCompactDef R K') (h_step_48209 : ∀ b, K b ⊆ K' b) :
    aux_sym_7570 F K' ψ := by
  refine ⟨h.1, ?_⟩
  intro b A _ _ pos hp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S, h_step_50788, hSK, hS⟩ := finset_le_lem_37 (hK b).2.1.isBounded (hK b).1 hε
  have : Nonempty S := h_step_50788.to_subtype
  let q : S → R := fun s => ⟨s, (hK b).2.2.2 (hSK s.2)⟩
  have h1 := AuxNs1410.aux_le_lem_5783 hG h.1 b (hK' b).2.1.isBounded pos hp q
    fun s => h_step_48209 b (hSK s.2)
  have h2 := h.2 b S q fun s => hSK s.2
  have e : Set.range (Subtype.val ∘ q) = (S : Set AuxNs119) := by ext p; simp [q]
  rw [e] at h1
  linarith

private theorem le_of_eventually_filter_lem_18 {R : Set AuxNs119} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ)
    (Ψ : ℕ → AuxNs5882 R B G) (hΨ : ∀ i, (Ψ i).AuxNs652 F.toAuxStruct18 Subtype.val id) {K : B → Set AuxNs119}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R),
      (∀ a, (pos a : AuxNs119) ∈ K b) → ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ aux_sym_8658 (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : AuxNs5882 R B G, aux_sym_7570 F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hlim⟩ := AuxNs5882.aux_lem_21994 hG 𝒰 Ψ
  refine ⟨ψ, ⟨?_, ?_⟩, le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hlim T y) (hs ε hε)⟩
  · intro V' X' _ _ _ T' y'
    exact tendsto_nhds_unique (hlim _ _) ((tendsto_congr fun i => hΨ i T' y').2 tendsto_const_nhds)
  · intro b A _ _ pos hp
    exact le_of_forall_pos_le_add fun ε hε =>
      le_of_tendsto ((hlim _ pos).div_const _) (hI b A pos hp ε hε)

private theorem eventually_filter_le_lem_3 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  Nat.hyperfilter_le_atTop
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_le_nhds hε))

theorem aux_le_lem_9703 {K : B → Set AuxNs119} {ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y)} (h : aux_sym_7570 F K ψ) :
    AuxNs3026 F T y K ≤ ψ.val T (aux_sym_2401 y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.aux_sym_189 _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem aux_lem_27158 [Nonempty V] : convexCompactDef (aux_decl_649 y) fun _ : B => aux_decl_649 y :=
  fun _ => ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _),
    (Set.finite_range y).isCompact_convexHull ℝ, convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem aux_nonempty_lem_10 (hy : 0 < Flat.aux_sym_9435 y) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim y fun _ => 0, aux_eq_zero_lem_1873] at hy
    exact absurd hy (lt_irrefl 0)
  · exact hV

omit [DecidableEq V] in
private theorem aux_sym_6130 (pos : A → aux_decl_649 y) : F.g (Subtype.val ∘ pos) ≤ Flat.aux_sym_9435 y := by
  rw [AuxNs1410.aux_eq_lem_8783, aux_eq_lem_11216, ← convex_eq_lem_2 (Set.finite_range y).isBounded]
  exact aux_le_lem_2406 (Set.range_subset_iff.2 fun a => (pos a).2)
    ((Set.finite_range y).isCompact_convexHull ℝ).isBounded

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.aux_sym_9435 y)
include h0 hy

private theorem aux_le_lem_4421 (node : A → B) (pos : A → aux_decl_649 y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, auxDef_13636 F.toAuxStruct18 (T.aux_sym_9569 n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), ψ.AuxNs652 F.toAuxStruct18 Subtype.val id ∧
      ψ.val T (aux_sym_2401 y) ≤ s ∧ ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have := aux_nonempty_lem_10 hy
  exact aux_le_lem_4574 F.toAuxStruct18 Subtype.val hy (by intro V' _ _ p; exact aux_sym_6130 F p) h0
    (aux_sym_2401 y) node pos s r h

private theorem aux_exists_lem_146 {K : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) :
    ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), aux_sym_7570 F K ψ := by
  choose c hc using fun b => (hK b).1
  let p : B → aux_decl_649 y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := AuxNs1410.aux_le_lem_6491 F.toAuxStruct18 T y c
  obtain ⟨ψ, hψ, -, hI⟩ := aux_le_lem_4421 F h0 hy id p (s := C) (r := 0) fun n => hC B id n
  refine ⟨ψ, hψ, ?_⟩
  intro b A _ _ pos hq
  have : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h3 := hI b
  simp only [Pi.zero_apply] at h3
  linarith [AuxNs1410.aux_le_lem_5783 hy hψ b (hK b).2.1.isBounded pos hq
    (fun a : {a // id a = b} => p a) fun a => by obtain ⟨a, rfl⟩ := a; exact hc a,
    aux_le_lem_9185 (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => p a)).isBounded]

theorem aux_lem_249 {K : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) :
    ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), aux_sym_7570 F K ψ ∧ ψ.val T (aux_sym_2401 y) = AuxNs3026 F T y K := by
  obtain ⟨h_step_36782, h_step_45523⟩ := aux_exists_lem_146 F h0 hy hK
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt
    (s := {r | ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), aux_sym_7570 F K ψ ∧ r = ψ.val T (aux_sym_2401 y)})
    ⟨_, h_step_36782, h_step_45523, rfl⟩
    (lt_add_of_pos_right (AuxNs3026 F T y K) (Nat.one_div_pos_of_nat (n := i)))
  simp only [Set.mem_setOf_eq] at ht
  choose Ψ hA he using ht
  obtain ⟨ψ, hψ, hle⟩ := le_of_eventually_filter_lem_18 F hy (hyperfilter ℕ) Ψ (fun i => (hA i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      exact .of_forall fun i => ((hA i).2 b A pos hp).trans (le_add_of_nonneg_right hε.le))
    (aux_sym_2401 y) (s := AuxNs3026 F T y K) fun ε hε =>
      (eventually_filter_le_lem_3 hε).mono fun i hi => by linarith [hlt i, he i]
  exact ⟨ψ, hψ, le_antisymm hle (aux_le_lem_9703 F hψ)⟩

theorem aux_le_lem_3533 {K K' : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) (hK' : convexCompactDef (aux_decl_649 y) K')
    (h : ∀ b, K b ⊆ K' b) : AuxNs3026 F T y K' ≤ AuxNs3026 F T y K := by
  obtain ⟨ψ, hψ, e⟩ := aux_lem_249 F h0 hy hK
  exact (aux_le_lem_9703 F (hψ.mono F hy hK hK' h)).trans_eq e

theorem aux_ne_zero_lem_605 {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.aux_sym_9569 ν).aux_decl_17 u θ ≠ 0 ∧
    ν * (AuxNs3026 F T y (fun _ => aux_decl_649 y) - ε) ≤ F.val (aux_sym_2072 ((T.aux_sym_9569 ν).aux_decl_17 u θ) y) := by
  have := aux_nonempty_lem_10 hy
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have h_step_46102 : ∀ b, aux_sym_278 Prod.fst (Subtype.val ∘ fun p : B × V => aux_sym_2401 y p.2) b =
      Set.range y := by
    intro b; ext q; simp [aux_sym_278, aux_sym_2401]
  obtain ⟨ψ, hψ, aux_sym_1515, hI⟩ := aux_le_lem_4421 F h0 hy Prod.fst (fun p : B × V => aux_sym_2401 y p.2)
    (r := fun _ => Flat.aux_sym_9435 y) fun n => AuxNs1410.aux_lem_29593 F.toAuxStruct18 y _ _
      (by
        rw [AuxNs1410.aux_eq_lem_8783, aux_eq_lem_11216]
        refine aux_le_lem_2406 ?_ (Set.finite_range y).isBounded
        rintro _ ⟨v | p, rfl⟩
        exacts [⟨v, rfl⟩, ⟨p.2, rfl⟩])
      (AuxNs1410.aux_le_lem_4514 F.toAuxStruct18 y (fun ν hν u θ hθ hc => (aux_sym_8036 ν hν u θ hθ hc).le) n)
  have hadm := convex_lem_17 F hy hψ Prod.fst_surjective (fun p : B × V => aux_sym_2401 y p.2)
    fun b => (hI b).trans_eq (by rw [h_step_46102, aux_eq_lem_11216])
  simp only [h_step_46102] at hadm
  linarith [(aux_le_lem_9703 F hadm : AuxNs3026 F T y (fun _ => aux_decl_649 y) ≤ _)]

private theorem sum_le_lem_303 {L : B → Set AuxNs119} (hL : convexCompactDef (aux_decl_649 y) L)
    (aux_sym_9807 : ℕ → B → Set AuxNs119) (hKs : ∀ i, convexCompactDef (aux_decl_649 y) (aux_sym_9807 i)) (hsub : ∀ i b, aux_sym_9807 i b ⊆ L b)
    {s m : ℝ} (hs : ∀ i : ℕ, AuxNs3026 F T y (aux_sym_9807 i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, aux_sym_8658 (aux_sym_9807 i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, convexCompactDef (aux_decl_649 y) K ∧ (∀ b, K b ⊆ L b) ∧ AuxNs3026 F T y K ≤ s ∧ ∑ b, aux_sym_8658 (K b) ≤ m := by
  choose K hK h_step_42453 using fun b => AuxNs1410.convex_eventually_subset_lem (hyperfilter ℕ) (hL b).2.1
    (fun i => aux_sym_9807 i b) fun i => (hKs i b).imp_right (And.imp_right (And.imp_right fun _ => hsub i b))
  have aux_sym_3246 := fun δ (hδ : (0 : ℝ) < δ) => Filter.eventually_all.2 fun b => h_step_42453 b δ hδ
  choose h_step_45066 hψs h_step_30256 using fun i => aux_lem_249 F h0 hy (hKs i)
  obtain ⟨ψ, hψ, hle⟩ := le_of_eventually_filter_lem_18 F hy (hyperfilter ℕ) h_step_45066 (fun i => (hψs i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      obtain ⟨δ, aux_sym_6035, h_step_25730⟩ := exists_pos_mul_lt hε (Real.pi + Fintype.card A)
      filter_upwards [aux_sym_3246 δ aux_sym_6035] with i hi
      choose q hq h_step_49406 using fun a => (hi b).1 _ (hp a)
      let q' : A → aux_decl_649 y := fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩
      have h1 := AuxNs1410.card_le_of_dist_lem hy (hψs i).1 b pos q' h_step_49406
      have h2 := (hψs i).2 b A q' hq
      linarith [le_of_dist_lem_14 (hK b).2.1.isBounded aux_sym_6035.le (hi b).2])
    (aux_sym_2401 y) (s := s) fun ε hε => (eventually_filter_le_lem_3 hε).mono fun i hi => by
      rw [h_step_30256 i]; linarith [hs i]
  refine ⟨K, fun b => (hK b).imp_right (And.imp_right (And.imp_right (·.trans (hL b).2.2.2))),
    fun b => (hK b).2.2.2, (aux_le_lem_9703 F hψ).trans hle, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨δ, aux_sym_6035, e⟩ := exists_pos_mul_lt hε (1 + Fintype.card B * Real.pi)
  obtain ⟨i, hi, hn⟩ := ((eventually_filter_le_lem_3 aux_sym_6035).and (aux_sym_3246 δ aux_sym_6035)).exists
  have := sum_le_sum fun b (_ : b ∈ univ) =>
    le_of_dist_lem_14 (hKs i b).2.1.isBounded aux_sym_6035.le (hn b).1
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  linarith [hm i]

private theorem sum_le_lem_152 : ∃ K : B → Set AuxNs119, convexCompactDef (aux_decl_649 y) K ∧
    AuxNs3026 F T y K ≤ AuxNs3026 F T y (fun _ => aux_decl_649 y) ∧ ∀ K' : B → Set AuxNs119, convexCompactDef (aux_decl_649 y) K' →
      AuxNs3026 F T y K' ≤ AuxNs3026 F T y (fun _ => aux_decl_649 y) → ∑ b, aux_sym_8658 (K b) ≤ ∑ b, aux_sym_8658 (K' b) := by
  have := aux_nonempty_lem_10 hy
  let S := {t | ∃ K' : B → Set AuxNs119, convexCompactDef (aux_decl_649 y) K' ∧
    AuxNs3026 F T y K' ≤ AuxNs3026 F T y (fun _ => aux_decl_649 y) ∧ t = ∑ b, aux_sym_8658 (K' b)}
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨K', hK', -, rfl⟩
    exact sum_nonneg fun b _ => aux_le_lem_9185 (hK' b).2.1.isBounded⟩
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt (s := S)
    ⟨_, _, aux_lem_27158, le_rfl, rfl⟩ (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose aux_sym_9807 hKs hΦ he using ht
  obtain ⟨K, hK, -, h_step_33230, h_step_38958⟩ := sum_le_lem_303 F h0 hy aux_lem_27158 aux_sym_9807 hKs
    (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le))
    fun i => (he i).ge.trans (hlt i).le
  exact ⟨K, hK, h_step_33230, fun K' hK' h_step_43071 => h_step_38958.trans (csInf_le hbdd ⟨K', hK', h_step_43071, rfl⟩)⟩

theorem sum_le_lem_373 : ∃ K : B → Set AuxNs119, convexCompactDef (aux_decl_649 y) K ∧
    AuxNs3026 F T y K = AuxNs3026 F T y (fun _ => aux_decl_649 y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set AuxNs119,
      convexCompactDef (aux_decl_649 y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (aux_sym_8658 (K b) - aux_sym_8658 (K' b)) →
      AuxNs3026 F T y K + θ ≤ AuxNs3026 F T y K' := by
  have := aux_nonempty_lem_10 hy
  obtain ⟨K, hK, h_step_33230, h_step_26215⟩ := sum_le_lem_152 F h0 hy
  refine ⟨K, hK, le_antisymm h_step_33230 (aux_le_lem_3533 F h0 hy hK aux_lem_27158 fun b => (hK b).2.2.2),
    fun δ hδ => ?_⟩
  by_contra hno
  push_neg at hno
  choose aux_sym_9807 hKs hsub h_step_353 hΦs using fun i : ℕ => hno _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K'', h_step_32405, -, h_step_49367, h_step_15273⟩ := sum_le_lem_303 F h0 hy hK aux_sym_9807 hKs hsub
    (m := ∑ b, aux_sym_8658 (K b) - δ) (fun i => (hΦs i).le) fun i => by
      have := h_step_353 i
      rw [sum_sub_distrib] at this
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [h_step_26215 K'' h_step_32405 (h_step_49367.trans h_step_33230)]

private theorem aux_le_lem_4601 {K P : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) {c : B → AuxNs119}
    (hc : ∀ b, c b ∈ K b) {C τ η : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      auxDef_13636 F.toAuxStruct18 (T.aux_sym_9569 n) y node (c ∘ node) (n * C) 0) (h_step_31128 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hη : 0 < η) (hP : ∀ b, Bornology.IsBounded (P b))
    (hKP : ∀ b, AuxNs1410.aux_sym_50 (c b) τ '' K b ⊆ P b) :
    ∃ ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y), ψ.AuxNs652 F.toAuxStruct18 Subtype.val id ∧
      ψ.val T (aux_sym_2401 y) ≤ (1 - τ) * AuxNs3026 F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → aux_decl_649 y),
        (∀ a, (pos a : AuxNs119) ∈ P b) → ψ.I b pos ≤ aux_sym_8658 (P b) + η := by
  classical
  obtain ⟨h_step_36782, h_step_45523, e₀⟩ := aux_lem_249 F h0 hy hK
  choose S h_step_50788 hSK h_step_52900 using fun b => finset_le_lem_37 (hK b).2.1.isBounded (hK b).1 hη
  have hm : ∀ a : Σ b, S b, (a.2 : AuxNs119) ∈ K a.1 := fun a => hSK a.1 a.2.2
  have hr : ∀ b, K b ⊆ aux_decl_649 y := fun b => (hK b).2.2.2
  let p : (Σ b, S b) → aux_decl_649 y := fun a => ⟨AuxNs1410.aux_sym_50 (c a.1) τ a.2,
    convex_convexHull ℝ _ (hr _ (hm a)) (hr _ (hc a.1)) (by linarith) h_step_31128 (by ring)⟩
  obtain ⟨ψ, hψ, aux_sym_1515, hI⟩ := aux_le_lem_4421 F h0 hy Sigma.fst p
    (s := (1 - τ) * AuxNs3026 F T y K + τ * C) (r := fun b => (1 - τ) * aux_sym_8658 (K b)) fun n => by
      intro M _ aux_sym_8984 u θ aux_sym_8036
      have h3 := AuxNs1410.aux_lem_2876 (h_step_45523.aux_lem_14160 F hy (AuxNs1410.aux_sym_9249 h0 n)
        (aux_sym_2401 y) Sigma.fst (fun a => ⟨a.2, hr _ (hm a)⟩) hm) (hC _ Sigma.fst n) h_step_31128 hτ1
        M aux_sym_8984 u θ aux_sym_8036
      simp only [h_step_36782.pow, e₀, Pi.zero_apply, mul_zero, add_zero] at h3
      exact h3.trans_eq (by ring)
  refine ⟨ψ, hψ, aux_sym_1515, ?_⟩
  intro b A _ _ q hq
  obtain ⟨s₀, hs₀⟩ := h_step_50788 b
  have : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, s₀, hs₀⟩, rfl⟩⟩
  have h1 := AuxNs1410.aux_le_lem_5783 hy hψ b (hP b) q hq
    (fun a : {a : Σ b, S b // a.1 = b} => p a) fun a => by
      obtain ⟨⟨b', s, hs⟩, rfl⟩ := a
      exact hKP b' ⟨s, hSK b' hs, rfl⟩
  have h3 := aux_le_lem_2406 (K := AuxNs1410.aux_sym_50 (c b) τ '' (S b : Set AuxNs119)) (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨⟨b, s, hs⟩, rfl⟩, rfl⟩)
    (Set.finite_range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => p a)).isBounded
  rw [AuxNs1410.aux_eq_lem_7358 (S b).finite_toSet.isBounded (Finset.coe_nonempty.2 (h_step_50788 b)) _ hτ1]
    at h3
  nlinarith [mul_le_mul_of_nonneg_left (h_step_52900 b) (sub_nonneg.2 hτ1), hI b, mul_nonneg h_step_31128 hη.le]

private theorem aux_le_lem_763 {K P : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) {c : B → AuxNs119}
    (hc : ∀ b, c b ∈ K b) {C τ : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      auxDef_13636 F.toAuxStruct18 (T.aux_sym_9569 n) y node (c ∘ node) (n * C) 0) (h_step_31128 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, AuxNs1410.aux_sym_50 (c b) τ '' K b ⊆ P b) :
    AuxNs3026 F T y P ≤ (1 - τ) * AuxNs3026 F T y K + τ * C := by
  choose Ψ hΨ aux_sym_1515 hI using fun i : ℕ => aux_le_lem_4601 F h0 hy hK hc hC h_step_31128 hτ1
    (η := 1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat hP hKP
  obtain ⟨ψ, hψ, hle⟩ := le_of_eventually_filter_lem_18 F hy (hyperfilter ℕ) Ψ hΨ (K := P)
    (by
      intro b A _ _ pos hp ε hε
      exact (eventually_filter_le_lem_3 hε).mono fun i hi => (hI i b A pos hp).trans (by linarith))
    (aux_sym_2401 y) fun ε hε => .of_forall fun i => (aux_sym_1515 i).trans (le_add_of_nonneg_right hε.le)
  exact (aux_le_lem_9703 F hψ).trans hle

theorem convex_finset_le_lem {K : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset AuxNs119, (∀ b, (S b).Nonempty ∧ (S b : Set AuxNs119) ⊆ K b) ∧
      AuxNs3026 F T y (fun b => convexHull ℝ (S b : Set AuxNs119)) ≤ AuxNs3026 F T y K + ε := by
  choose c hc aux_sym_8159 using fun b =>
    AuxNs1410.convex_finset_le_of_compact_lem (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, aux_sym_9176, hC⟩ := AuxNs1410.aux_le_lem_6491 F.toAuxStruct18 T y c
  have h_step_10439 : 0 < C + ε := by linarith
  have h_step_31128 : 0 < ε / (C + ε) := div_pos hε h_step_10439
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one h_step_10439).2 (by linarith)
  choose S h_step_50788 hSK hsub using fun b => aux_sym_8159 b _ h_step_31128 hτ1
  refine ⟨S, fun b => ⟨h_step_50788 b, hSK b⟩, ?_⟩
  have h1 := aux_le_lem_763 F h0 hy hK hc hC h_step_31128.le hτ1
    (P := fun b => convexHull ℝ (S b : Set AuxNs119))
    (fun b => ((S b).finite_toSet.isCompact_convexHull ℝ).isBounded) hsub
  obtain ⟨ψ, -, e⟩ := aux_lem_249 F h0 hy hK
  have h_step_6692 : 0 ≤ AuxNs3026 F T y K := e ▸ ψ.aux_sym_189 _ _
  have h_step_30055 : ε / (C + ε) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h_step_10439]; nlinarith
  nlinarith [mul_nonneg h_step_31128.le h_step_6692]
end

end aux_sym_4249.AuxNs65
