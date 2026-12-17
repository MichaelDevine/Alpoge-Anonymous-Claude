module

public import Proofs.Topology.FilterExpLog11
import Proofs.Topology.FilterFinset2
import Proofs.Topology.PrimeFilterExpLe5
import Proofs.Polynomial.PolyPrimeFilter2
import Proofs.Polynomial.PolyFinsetCoeff13

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem AuxNs453.aux_lem_5088 {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → AuxNs453 V) :
    ∃ w : AuxNs453 V, AuxNs2333 w.aux_sym_4751 (aux_decl_529 fun i => (z i).aux_sym_4751) :=
  AuxNs2690.aux_decl_529 fun i => AuxNs2690.aux_sym_4751 (z i)

section cl
variable {F : AuxStruct18 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G)
  (h_step_41509 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG h_step_41509

set_option linter.unusedSectionVars false

theorem aux_lem_26977 (hT : Integral T) (h0 : T ≠ 0) : aux_decl_224 F ℓ G T y ≤ F.val (aux_sym_2072 T y) := by
  haveI := Fact.mk hℓ
  exact AuxNs6338.aux_lem_26977 h_step_41509 (n := 1) (AuxNs6338.mono h_step_41509 (AuxNs6338.aux_lem_31009 h_step_41509 (aux_lem_29525 T).1
    (AuxNs6338.aux_sym_227 (AuxNs4433.aux_lem_526 hT))) (by simp)) h0 one_pos

theorem aux_lem_29683 (h : AuxNs2818 S T) (h0 : S ≠ 0) : aux_decl_224 F ℓ G S y ≤ aux_decl_224 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := aux_lt_lem_1156 h_step_41509 (h.aux_sym_81.aux_sym_356 h0) ha
  exact (hd.aux_lem_31009 h_step_41509 (h.aux_sym_9569 n)).aux_lem_26977 h_step_41509 h0 hn

theorem aux_le_lem_8745 (hS : S ≠ 0) (hT : T ≠ 0) :
    aux_decl_224 F ℓ G (aux_sym_6806 S T) y ≤ aux_decl_224 F ℓ G S y + aux_decl_224 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2 := half_pos hε
  obtain ⟨n, hn, hS', hT'⟩ := ((eventually_gt_atTop 0).and
    ((eventually_filter_lem_41 h_step_41509 hS (lt_add_of_pos_right (aux_decl_224 F ℓ G S y) h2)).and
    (eventually_filter_lem_41 h_step_41509 hT (lt_add_of_pos_right (aux_decl_224 F ℓ G T y) h2)))).exists
  have := (AuxNs6338.aux_lem_31009 h_step_41509 (aux_lem_6657 S T n).1 (hS'.aux_sym_6806 h_step_41509 hT')).mono h_step_41509 (mul_add _ _ _).symm.le
  linarith [this.aux_lem_26977 h_step_41509 (aux_ne_zero_lem_132 hS hT) hn]

theorem aux_lem_23215 (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) :
    aux_decl_224 F ℓ G (aux_sym_9569 n T) y = n * aux_decl_224 F ℓ G T y := by
  haveI := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · obtain ⟨m, hm, hd⟩ :=
      aux_lt_lem_1156 h_step_41509 h0 (lt_add_of_pos_right (aux_decl_224 F ℓ G T y) (div_pos hε hn'))
    have := AuxNs6338.aux_lem_31009 h_step_41509 (S := aux_sym_9569 m (aux_sym_9569 n T)) (T := aux_sym_9569 n (aux_sym_9569 m T))
      (AuxNs2818.sub' (fun _ x i j => x j i) fun _ => Finset.prod_comm) (hd.aux_sym_9569 h_step_41509 n)
    have := (this.mono h_step_41509 (mul_left_comm _ _ _).le).aux_lem_26977 h_step_41509 (aux_sym_9249 h0 n) hm
    rwa [mul_add, mul_div_cancel₀ _ hn'.ne'] at this
  · obtain ⟨m, hm, hd⟩ := aux_lt_lem_1156 h_step_41509 (aux_sym_9249 h0 n) ha
    have := (AuxNs6338.aux_lem_31009 h_step_41509 (aux_sym_611 T m n).1 hd).aux_le_lem_4604 h_step_41509 h0
    exact le_of_mul_le_mul_left (by rw [← mul_assoc]; exact_mod_cast this) (Nat.cast_pos.2 hm)

private theorem aux_le_lem_7358 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    aux_decl_224 F ℓ G (c • T) y ≤ aux_decl_224 F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn, hd⟩ := aux_lt_lem_1156 h_step_41509 h0 (lt_add_of_pos_right (aux_decl_224 F ℓ G T y) hε)
  have := (hd.smul h_step_41509 (c ^ n)).mono h_step_41509
    (s := n * (aux_decl_224 F ℓ G T y + ε - padicValRat ℓ c))
    (le_of_eq (by rw [padicValRat.pow]; push_cast; ring))
  rw [show c ^ n • aux_sym_9569 n T = aux_sym_9569 n (c • T) from funext fun _ => by
    simp [aux_sym_9569, Finset.prod_mul_distrib]] at this
  linarith [this.aux_lem_26977 h_step_41509 (smul_ne_zero hc h0) hn]

theorem aux_eq_lem_454 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    aux_decl_224 F ℓ G (c • T) y = aux_decl_224 F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_antisymm (aux_le_lem_7358 hℓ hG h_step_41509 h0 hc) ?_
  have := aux_le_lem_7358 hℓ hG h_step_41509 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv] at this
  push_cast at this
  linarith

private theorem le_of_poly_lem_107 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : AuxNs6087 A e S T)
    (h0 : S ≠ 0) :
    aux_decl_224 F ℓ G S y ≤ aux_decl_224 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := aux_lt_lem_1156 h_step_41509 (h.aux_sym_356 h0) ha
  have := AuxNs6338.le_of_poly_lem_63 hG h_step_41509 (h.aux_sym_9569 n) (aux_sym_9249 h0 n) hd
  rw [aux_lem_23215 hℓ hG h_step_41509 h0 hn] at this
  exact le_of_mul_le_mul_left this (Nat.cast_pos.2 hn)

theorem aux_ne_zero_lem_4 (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧
      (∀ x, ∃ k : ℤ, aux_sym_9569 n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (aux_sym_2072 T y) - aux_decl_224 F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (aux_sym_2072 U y) ≤ n * F.val (aux_sym_2072 T y) - η) := by
  haveI := Fact.mk hℓ
  filter_upwards [eventually_filter_lem_41 h_step_41509 h0 (lt_add_of_pos_right (aux_decl_224 F ℓ G T y) hε)] with n hd η
  exact (hd.aux_ne_zero_lem_4 hG h_step_41509 (hT.aux_sym_9569 n) _).imp fun b ⟨U, hU, hc, hb, aux_sym_6589⟩ =>
    ⟨U, hU, hc, hb, fun h => (aux_sym_6589 h).trans_eq (by ring)⟩

private theorem aux_le_lem_765 (hS : S ≠ 0) (hT : T ≠ 0) (hU : AuxNs2690 U) :
    aux_decl_224 F ℓ G (aux_sym_6806 S (aux_sym_6806 T U)) y ≤ aux_decl_224 F ℓ G (aux_sym_6806 S T) y + F.val (aux_sym_2072 U y) := by
  linarith [aux_lem_29683 hℓ hG h_step_41509 (aux_lem_8321 S T U).2 (aux_ne_zero_lem_132 hS (aux_ne_zero_lem_132 hT hU.aux_sym_356)),
    aux_le_lem_8745 hℓ hG h_step_41509 (aux_ne_zero_lem_132 hS hT) hU.aux_sym_356, aux_lem_26977 hℓ hG h_step_41509 hU.aux_decl_440 hU.aux_sym_356]

omit hℓ hG h_step_41509 in
private theorem aux_le_lem_10557 {a : ℝ}
    (h : ∀ z : AuxNs453 V, a ≤ aux_decl_224 F ℓ G (aux_sym_6806 T z.aux_sym_4751) y - F.val (aux_sym_2072 z.aux_sym_4751 y)) :
    a ≤ auxDef_11726 F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact h z)

private theorem aux_ne_zero_lem_728 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → auxDef_11726 F ℓ G (T i) y < s) :
    ∃ w : AuxNs453 V, ∀ i, T i ≠ 0 →
      aux_decl_224 F ℓ G (aux_sym_6806 (T i) w.aux_sym_4751) y - F.val (aux_sym_2072 w.aux_sym_4751 y) < s := by
  let d : ι → AuxNs453 V → ℝ := fun i z => aux_decl_224 F ℓ G (aux_sym_6806 (T i) z.aux_sym_4751) y - F.val (aux_sym_2072 z.aux_sym_4751 y)
  have hz : ∀ i, ∃ z : AuxNs453 V, T i ≠ 0 → d i z < s := fun i => by
    by_contra! hc
    exact (h i (hc ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (aux_le_lem_10557 fun z => (hc z).2)
  choose z hz using hz
  have key : ∀ i, T i ≠ 0 → ∀ a b w : AuxNs453 V, AuxNs2333 w.aux_sym_4751 (aux_sym_6806 a.aux_sym_4751 b.aux_sym_4751) → d i w ≤ d i a :=
      fun i hi a b w e => by
    simp only [d]
    linarith [aux_lem_29683 hℓ hG h_step_41509 (AuxNs2818.aux_sym_6806 (AuxNs2818.aux_sym_169 (T i)) e.1) (aux_ne_zero_lem_132 hi w.aux_ne_zero_lem_1179),
      aux_le_lem_765 hℓ hG h_step_41509 hi a.aux_ne_zero_lem_1179 (AuxNs2690.aux_sym_4751 b), F.aux_sym_81 e.2.aux_sym_81 y,
      F.mul _ _ y a.aux_ne_zero_lem_1179 b.aux_ne_zero_lem_1179]
  let r : AuxNs453 V → AuxNs453 V → Prop := fun a b => ∀ i, T i ≠ 0 → d i b ≤ d i a
  haveI : IsTrans (AuxNs453 V) r := ⟨fun a b c h1 h2 i hi => (h2 i hi).trans (h1 i hi)⟩
  haveI : Nonempty (AuxNs453 V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed r id := fun a b => by
    obtain ⟨w, e⟩ := AuxNs2690.aux_sym_6806 (AuxNs2690.aux_sym_4751 a) (AuxNs2690.aux_sym_4751 b)
    exact ⟨w, (key · · a b w e),
      (key · · b a w ⟨e.1.trans (aux_lem_21850 _ _).1, (aux_lem_21850 _ _).1.trans e.2⟩)⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : AuxNs5212 F ℓ G y)
include ht

theorem aux_le_lem_7752 (h0 : T ≠ 0) (z : AuxNs453 V) :
    auxDef_11726 F ℓ G T y ≤ aux_decl_224 F ℓ G (aux_sym_6806 T z.aux_sym_4751) y - F.val (aux_sym_2072 z.aux_sym_4751 y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have := aux_lem_29683 hℓ hG h_step_41509 (S := T x • w.aux_sym_4751) (T := aux_sym_6806 T w.aux_sym_4751)
    (AuxNs2818.sub' (fun v a => (x v, a)) fun _ => by simp [aux_sym_6806])
    (smul_ne_zero hx w.aux_ne_zero_lem_1179)
  rw [aux_eq_lem_454 hℓ hG h_step_41509 w.aux_ne_zero_lem_1179 hx] at this
  linarith [ht w]

private theorem aux_le_lem_5055 (h0 : T ≠ 0) (hU : AuxNs2690 U) :
    auxDef_11726 F ℓ G T y ≤ aux_decl_224 F ℓ G (aux_sym_6806 T U) y - F.val (aux_sym_2072 U y) := by
  obtain ⟨w, e⟩ := hU
  linarith [aux_lem_29683 hℓ hG h_step_41509 (AuxNs2818.aux_sym_6806 (AuxNs2818.aux_sym_169 T) e.1) (aux_ne_zero_lem_132 h0 w.aux_ne_zero_lem_1179),
    aux_le_lem_7752 hℓ hG h_step_41509 ht h0 w, F.congr e y]

theorem aux_le_lem_8632 (hT : Integral T) (h0 : T ≠ 0) : auxDef_11726 F ℓ G T y ≤ F.val (aux_sym_2072 T y) := by
  let z : AuxNs453 V := ⟨0, Fin.elim0, Fin.elim0⟩
  linarith [aux_le_lem_7752 hℓ hG h_step_41509 ht h0 z, F.mul T z.aux_sym_4751 y h0 z.aux_ne_zero_lem_1179,
    aux_lem_26977 hℓ hG h_step_41509 (hT.aux_sym_6806 z.aux_decl_440) (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179)]

theorem aux_eq_lem_6289 (h0 : T ≠ 0) : auxDef_11726 F ℓ G ((ℓ : ℚ) • T) y = auxDef_11726 F ℓ G T y - 1 := by
  have h_step_6812 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hk (z : AuxNs453 V) :
      aux_decl_224 F ℓ G (aux_sym_6806 ((ℓ : ℚ) • T) z.aux_sym_4751) y = aux_decl_224 F ℓ G (aux_sym_6806 T z.aux_sym_4751) y - 1 := by
    rw [show aux_sym_6806 ((ℓ : ℚ) • T) z.aux_sym_4751 = (ℓ : ℚ) • aux_sym_6806 T z.aux_sym_4751 from
        funext fun _ => by simp [aux_sym_6806, mul_assoc],
      aux_eq_lem_454 hℓ hG h_step_41509 (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179) h_step_6812, padicValRat.self hℓ.one_lt]
    simp
  refine le_antisymm (le_sub_iff_add_le.2 (aux_le_lem_10557 fun z => ?_)) (aux_le_lem_10557 fun z => ?_) <;>
    linarith [hk z, aux_le_lem_7752 hℓ hG h_step_41509 ht (smul_ne_zero h_step_6812 h0) z, aux_le_lem_7752 hℓ hG h_step_41509 ht h0 z]

theorem aux_le_lem_5223 (h : AuxNs2818 S T) (h0 : S ≠ 0) : auxDef_11726 F ℓ G S y ≤ auxDef_11726 F ℓ G T y :=
  aux_le_lem_10557 fun z => by
    linarith [aux_le_lem_7752 hℓ hG h_step_41509 ht h0 z,
      aux_lem_29683 hℓ hG h_step_41509 (AuxNs2818.aux_sym_6806 h (AuxNs2818.aux_sym_169 z.aux_sym_4751)) (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179)]

theorem aux_le_lem_4984 (hS : S ≠ 0) (hT : T ≠ 0) :
    auxDef_11726 F ℓ G (aux_sym_6806 S T) y ≤ auxDef_11726 F ℓ G S y + auxDef_11726 F ℓ G T y :=
  sub_le_iff_le_add.1 <| aux_le_lem_10557 fun z => sub_le_comm.1 <| aux_le_lem_10557 fun w => by
    linarith [aux_le_lem_5055 hℓ hG h_step_41509 ht (aux_ne_zero_lem_132 hS hT) ((AuxNs2690.aux_sym_4751 z).aux_sym_6806 (AuxNs2690.aux_sym_4751 w)),
      aux_lem_29683 hℓ hG h_step_41509 (S := aux_sym_6806 (aux_sym_6806 S T) (aux_sym_6806 z.aux_sym_4751 w.aux_sym_4751)) (T := aux_sym_6806 (aux_sym_6806 S z.aux_sym_4751) (aux_sym_6806 T w.aux_sym_4751))
        (AuxNs2818.sub' (fun _ p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) fun _ => by simp only [aux_sym_6806]; ring)
        (aux_ne_zero_lem_132 (aux_ne_zero_lem_132 hS hT) (aux_ne_zero_lem_132 z.aux_ne_zero_lem_1179 w.aux_ne_zero_lem_1179)),
      aux_le_lem_8745 hℓ hG h_step_41509 (aux_ne_zero_lem_132 hS z.aux_ne_zero_lem_1179) (aux_ne_zero_lem_132 hT w.aux_ne_zero_lem_1179),
      F.mul z.aux_sym_4751 w.aux_sym_4751 y z.aux_ne_zero_lem_1179 w.aux_ne_zero_lem_1179]

theorem aux_eq_lem_8269 (n : ℕ) (h0 : T ≠ 0) : auxDef_11726 F ℓ G (aux_sym_9569 n T) y = n * auxDef_11726 F ℓ G T y := by
  rcases n with _ | n
  · refine le_antisymm ?_ (aux_le_lem_10557 fun z => ?_)
    · simpa [F.pow] using
        aux_le_lem_8632 hℓ hG h_step_41509 ht (T := aux_sym_9569 0 T) (fun _ => ⟨1, by simp [aux_sym_9569]⟩) (aux_sym_9249 h0 0)
    · push_cast
      linarith [ht z, aux_lem_29683 hℓ hG h_step_41509 (S := z.aux_sym_4751) (T := aux_sym_6806 (aux_sym_9569 0 T) z.aux_sym_4751)
        (AuxNs2818.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [aux_sym_6806, aux_sym_9569]) z.aux_ne_zero_lem_1179]
  have hm' : (0 : ℝ) < ↑(n + 1) := by positivity
  refine le_antisymm ((div_le_iff₀' hm').1 (aux_le_lem_10557 fun z => ?_)) (aux_le_lem_10557 fun z => ?_)
  · rw [div_le_iff₀ hm']
    linarith [aux_le_lem_5055 hℓ hG h_step_41509 ht (aux_sym_9249 h0 (n + 1)) ((AuxNs2690.aux_sym_4751 z).aux_sym_9569 (n + 1)),
      aux_lem_29683 hℓ hG h_step_41509 (aux_lem_6657 T z.aux_sym_4751 (n + 1)).2
        (aux_ne_zero_lem_132 (aux_sym_9249 h0 _) (aux_sym_9249 z.aux_ne_zero_lem_1179 _)),
      aux_lem_23215 hℓ hG h_step_41509 (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179) n.succ_pos, F.pow z.aux_sym_4751 y (n + 1)]
  · have := mul_le_mul_of_nonneg_left (aux_le_lem_7752 hℓ hG h_step_41509 ht h0 z) hm'.le
    have := aux_lem_23215 hℓ hG h_step_41509 (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179) n.succ_pos
    have := aux_lem_29683 hℓ hG h_step_41509 (S := aux_sym_9569 (n + 1) (aux_sym_6806 T z.aux_sym_4751))
      (T := aux_sym_6806 (aux_sym_9569 (n + 1) T) (aux_sym_6806 z.aux_sym_4751 (aux_sym_9569 n z.aux_sym_4751)))
      (AuxNs2818.sub' (fun _ x => (fun i => (x i).1, (x 0).2, fun j => (x j.succ).2)) fun _ => by
        simp only [aux_sym_9569, aux_sym_6806, Fin.prod_univ_succ, Finset.prod_mul_distrib])
      (aux_sym_9249 (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179) _)
    push_cast at *
    linarith [aux_le_lem_765 hℓ hG h_step_41509 (aux_sym_9249 h0 (n + 1)) z.aux_ne_zero_lem_1179 ((AuxNs2690.aux_sym_4751 z).aux_sym_9569 n),
      F.pow z.aux_sym_4751 y n]

theorem log_card_le_lem_44 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → auxDef_11726 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    auxDef_11726 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := aux_ne_zero_lem_728 hℓ hG h_step_41509 T
    fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have := log_card_le_lem_109 h_step_41509 (fun i => aux_sym_6806 (T i) w.aux_sym_4751) (s := s + ε + F.val (aux_sym_2072 w.aux_sym_4751 y))
    (fun i hi => by
      linarith [hw i fun h => hi (by ext; simp [h, aux_sym_6806])])
    (by rw [← sum_eq_lem_529 T w.aux_sym_4751]; exact aux_ne_zero_lem_132 h0 w.aux_ne_zero_lem_1179)
  rw [← sum_eq_lem_529 T w.aux_sym_4751] at this
  linarith [aux_le_lem_7752 hℓ hG h_step_41509 ht h0 w]

theorem le_of_poly_lem_77 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : AuxNs6087 A e S T)
    (h0 : S ≠ 0) :
    auxDef_11726 F ℓ G S y ≤ auxDef_11726 F ℓ G T y :=
  aux_le_lem_10557 fun z => by
    obtain ⟨B, hB⟩ := h.poly_exists_lem z.aux_sym_4751
    linarith [aux_le_lem_7752 hℓ hG h_step_41509 ht h0 z, le_of_poly_lem_107 hℓ hG h_step_41509 hB (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179)]

theorem log_card_of_finset_lem_2 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V)
    (h0 : T ≠ 0) :
    auxDef_11726 F ℓ G (aux_sym_6806 T (finset_aux (A := M) U)) y =
      auxDef_11726 F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hu := F.log_card_eq_of_finset_lem_3 (A := M) U y
  have hu0 := ne_zero_of_finset_lem_31 (A := M) U
  refine le_antisymm ?_ (aux_le_lem_10557 fun z => ?_)
  · linarith [aux_le_lem_4984 hℓ hG h_step_41509 ht h0 hu0, aux_le_lem_8632 hℓ hG h_step_41509 ht (of_finset_lem_158 (A := M) U) hu0]
  · linarith [aux_lem_29683 hℓ hG h_step_41509 (aux_lem_8321 T (finset_aux (A := M) U) z.aux_sym_4751).2
        (aux_ne_zero_lem_132 h0 (aux_ne_zero_lem_132 hu0 z.aux_ne_zero_lem_1179)),
      aux_le_lem_5055 hℓ hG h_step_41509 ht h0 ((AuxNs2690.finset_aux (M := M) U).aux_sym_6806 (AuxNs2690.aux_sym_4751 z)),
      F.mul _ _ y hu0 z.aux_ne_zero_lem_1179]

def auxDef_11981 : AuxNs2581 V where
  val T := auxDef_11726 F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.aux_sym_342 _
  aux_sym_1786 U := ((auxDef_11793 F y).aux_sym_1786 U).trans hG
  mono := aux_le_lem_5223 hℓ hG h_step_41509 ht
  aux_sym_2826 := aux_le_lem_4984 hℓ hG h_step_41509 ht
  pow := aux_eq_lem_8269 hℓ hG h_step_41509 ht
  sum_le T _ := log_card_le_lem_44 hℓ hG h_step_41509 ht T
  aux_sym_10573 := le_of_poly_lem_77 hℓ hG h_step_41509 ht
  unit := log_card_of_finset_lem_2 hℓ hG h_step_41509 ht
end cl

end aux_sym_4249.AuxNs65
