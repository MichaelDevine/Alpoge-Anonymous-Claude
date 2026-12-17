module

public import Proofs.Topology.FilterExpLog2
import Proofs.Topology.FilterFinset
import Proofs.Topology.PrimeFilterExpLe2
import Proofs.Polynomial.PolyPrimeFilter
import Proofs.Polynomial.PolyFinsetCoeff

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem AuxNs453.aux_lem_5088 {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → AuxNs453 V) :
    ∃ w : AuxNs453 V, AuxNs2333 w.aux_sym_4751 (aux_decl_529 fun i => (z i).aux_sym_4751) := AuxNs2690.aux_decl_529 fun i => .aux_sym_4751 (z i)

section cl
variable {F : AuxStruct18 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (h_step_41509 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG h_step_41509

set_option linter.unusedSectionVars false

theorem aux_lem_26977 (hT : Integral T) (h0 : T ≠ 0) : aux_decl_224 F ℓ G T y ≤ F.val (aux_sym_2072 T y) := by
  have := Fact.mk hℓ
  refine AuxNs6338.aux_lem_26977 h_step_41509 ?_ h0 one_pos
  simpa [F.pow] using AuxNs6338.aux_sym_227 (F := F) (G := G) (y := y) (AuxNs4433.aux_lem_526 (ℓ := ℓ) (hT.aux_sym_9569 1))

theorem aux_lem_29683 (h : AuxNs2818 S T) (h0 : S ≠ 0) : aux_decl_224 F ℓ G S y ≤ aux_decl_224 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := aux_lt_lem_1156 h_step_41509 (h.aux_sym_81.aux_sym_356 h0) ha
  exact (hd.aux_lem_31009 h_step_41509 (h.aux_sym_9569 n)).aux_lem_26977 h_step_41509 h0 hn

theorem aux_le_lem_8745 (hS : S ≠ 0) (hT : T ≠ 0) : aux_decl_224 F ℓ G (aux_sym_6806 S T) y ≤ aux_decl_224 F ℓ G S y + aux_decl_224 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_add_of_forall_lt fun a ha b hb => ?_
  obtain ⟨n, hn, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_filter_lem_41 h_step_41509 hS ha).and (eventually_filter_lem_41 h_step_41509 hT hb))).exists
  exact AuxNs6338.aux_lem_26977 h_step_41509 (mul_add (n : ℝ) a b ▸ (h1.aux_sym_6806 h_step_41509 h2).aux_lem_31009 h_step_41509 (aux_lem_6657 S T n).1) (aux_ne_zero_lem_132 hS hT) hn

theorem aux_lem_23215 (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) : aux_decl_224 F ℓ G (aux_sym_9569 n T) y = n * aux_decl_224 F ℓ G T y := by
  have := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀' hn').2 ?_
    obtain ⟨m, hm, hd⟩ := aux_lt_lem_1156 h_step_41509 h0 ha
    refine AuxNs6338.aux_lem_26977 h_step_41509 ?_ (aux_sym_9249 h0 n) hm
    rw [mul_left_comm]
    exact (hd.aux_sym_9569 h_step_41509 n).aux_lem_31009 h_step_41509
      (AuxNs2818.sub' (T := aux_sym_9569 n (aux_sym_9569 m T)) (fun _ x i j => x j i) fun _ => Finset.prod_comm)
  · obtain ⟨m, hm, hd⟩ := aux_lt_lem_1156 h_step_41509 (aux_sym_9249 h0 n) ha
    have := (hd.aux_lem_31009 h_step_41509 (aux_sym_611 T m n).1).aux_le_lem_4604 h_step_41509 h0
    rw [Nat.cast_mul, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by exact_mod_cast hm)

private theorem aux_le_lem_7358 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    aux_decl_224 F ℓ G (c • T) y ≤ aux_decl_224 F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  rw [le_sub_iff_add_le]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_sub_iff_add_le.1 ?_
  obtain ⟨n, hn, hd⟩ := aux_lt_lem_1156 h_step_41509 h0 ha
  refine AuxNs6338.aux_lem_26977 h_step_41509 ?_ (smul_ne_zero hc h0) hn
  rw [show aux_sym_9569 n (c • T) = c ^ n • aux_sym_9569 n T from funext fun _ => by simp [aux_sym_9569, prod_mul_distrib], mul_sub]
  simpa [padicValRat.pow] using hd.smul h_step_41509 (c ^ n)

theorem aux_eq_lem_454 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) : aux_decl_224 F ℓ G (c • T) y = aux_decl_224 F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  refine le_antisymm (aux_le_lem_7358 hℓ hG h_step_41509 h0 hc) ?_
  have := aux_le_lem_7358 hℓ hG h_step_41509 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv, Int.cast_neg] at this
  linarith

private theorem le_of_poly_lem_107 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : AuxNs6087 A e S T) (h0 : S ≠ 0) :
    aux_decl_224 F ℓ G S y ≤ aux_decl_224 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := aux_lt_lem_1156 h_step_41509 (h.aux_sym_356 h0) ha
  have := hd.le_of_poly_lem_63 hG h_step_41509 (h.aux_sym_9569 n) (aux_sym_9249 h0 n)
  rw [aux_lem_23215 hℓ hG h_step_41509 h0 hn] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hn)

theorem aux_ne_zero_lem_4 (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, aux_sym_9569 n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (aux_sym_2072 T y) - aux_decl_224 F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (aux_sym_2072 U y) ≤ n * F.val (aux_sym_2072 T y) - η) := by
  have := Fact.mk hℓ
  filter_upwards [eventually_filter_lem_41 (F := F) (ℓ := ℓ) (y := y) h_step_41509 h0 (lt_add_of_pos_right _ hε)] with n hn η
  obtain ⟨b, U, hU, hc, hb, aux_sym_6589⟩ :=
    hn.aux_ne_zero_lem_4 hG h_step_41509 (hT.aux_sym_9569 n) (n * (F.val (aux_sym_2072 T y) - aux_decl_224 F ℓ G T y - ε) - η)
  exact ⟨b, U, hU, hc, hb, fun h => (aux_sym_6589 h).trans_eq (by ring)⟩

private theorem aux_le_lem_765 (hS : S ≠ 0) (hT : T ≠ 0) (hU : AuxNs2690 U) :
    aux_decl_224 F ℓ G (aux_sym_6806 S (aux_sym_6806 T U)) y ≤ aux_decl_224 F ℓ G (aux_sym_6806 S T) y + F.val (aux_sym_2072 U y) :=
  (aux_lem_29683 hℓ hG h_step_41509 (aux_lem_8321 S T U).2 (aux_ne_zero_lem_132 hS (aux_ne_zero_lem_132 hT hU.aux_sym_356))).trans
    ((aux_le_lem_8745 hℓ hG h_step_41509 (aux_ne_zero_lem_132 hS hT) hU.aux_sym_356).trans
      (add_le_add le_rfl (aux_lem_26977 hℓ hG h_step_41509 hU.aux_decl_440 hU.aux_sym_356)))

omit hℓ hG h_step_41509 in
private theorem aux_le_lem_10557 {a : ℝ} (h : ∀ z : AuxNs453 V, a ≤ aux_decl_224 F ℓ G (aux_sym_6806 T z.aux_sym_4751) y - F.val (aux_sym_2072 z.aux_sym_4751 y)) :
    a ≤ auxDef_11726 F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ h z

private theorem aux_ne_zero_lem_728 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → auxDef_11726 F ℓ G (T i) y < s) :
    ∃ w : AuxNs453 V, ∀ i, T i ≠ 0 → aux_decl_224 F ℓ G (aux_sym_6806 (T i) w.aux_sym_4751) y - F.val (aux_sym_2072 w.aux_sym_4751 y) < s := by
  let d (i : ι) (z : AuxNs453 V) : ℝ := aux_decl_224 F ℓ G (aux_sym_6806 (T i) z.aux_sym_4751) y - F.val (aux_sym_2072 z.aux_sym_4751 y)
  have hz (i : ι) : ∃ z : AuxNs453 V, T i ≠ 0 → d i z < s := by
    by_contra hno
    push Not at hno
    exact (h i (hno ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (aux_le_lem_10557 fun z => (hno z).2)
  choose z hz using hz
  have key {z z' w : AuxNs453 V} (hw : AuxNs2333 w.aux_sym_4751 (aux_sym_6806 z.aux_sym_4751 z'.aux_sym_4751)) (i : ι) (hi : T i ≠ 0) : d i w ≤ d i z := by
    have h1 := aux_lem_29683 hℓ hG h_step_41509 ((AuxNs2818.aux_sym_169 (T i)).aux_sym_6806 hw.1) (aux_ne_zero_lem_132 hi w.aux_ne_zero_lem_1179)
    have h2 := aux_le_lem_765 hℓ hG h_step_41509 hi z.aux_ne_zero_lem_1179 (.aux_sym_4751 z')
    have h3 := (F.congr hw y).trans (F.mul _ _ y z.aux_ne_zero_lem_1179 z'.aux_ne_zero_lem_1179)
    simp only [d]
    linarith
  have : IsTrans (AuxNs453 V) fun z w => ∀ i, T i ≠ 0 → d i w ≤ d i z :=
    ⟨fun _ _ _ h h' i hi => (h' i hi).trans (h i hi)⟩
  have : Nonempty (AuxNs453 V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed (fun z w : AuxNs453 V => ∀ i, T i ≠ 0 → d i w ≤ d i z) id := fun z z' =>
    let ⟨w, hw⟩ := (AuxNs2690.aux_sym_4751 z).aux_sym_6806 (.aux_sym_4751 z')
    ⟨w, key hw, key ⟨hw.1.trans (aux_lem_21850 _ _).1, (aux_lem_21850 _ _).1.trans hw.2⟩⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : AuxNs5212 F ℓ G y)
include ht

theorem aux_le_lem_7752 (h0 : T ≠ 0) (z : AuxNs453 V) :
    auxDef_11726 F ℓ G T y ≤ aux_decl_224 F ℓ G (aux_sym_6806 T z.aux_sym_4751) y - F.val (aux_sym_2072 z.aux_sym_4751 y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have h := aux_lem_29683 hℓ hG h_step_41509 (S := T x • w.aux_sym_4751) (T := aux_sym_6806 T w.aux_sym_4751) (AuxNs2818.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.aux_ne_zero_lem_1179)
  rw [aux_eq_lem_454 hℓ hG h_step_41509 w.aux_ne_zero_lem_1179 hx] at h
  linarith [ht w]

private theorem aux_le_lem_5055 (h0 : T ≠ 0) (hU : AuxNs2690 U) :
    auxDef_11726 F ℓ G T y ≤ aux_decl_224 F ℓ G (aux_sym_6806 T U) y - F.val (aux_sym_2072 U y) := by
  obtain ⟨w, hw⟩ := hU
  rw [← F.congr hw y]
  exact (aux_le_lem_7752 hℓ hG h_step_41509 ht h0 w).trans
    (sub_le_sub_right (aux_lem_29683 hℓ hG h_step_41509 ((AuxNs2818.aux_sym_169 T).aux_sym_6806 hw.1) (aux_ne_zero_lem_132 h0 w.aux_ne_zero_lem_1179)) _)

theorem aux_le_lem_8632 (hT : Integral T) (h0 : T ≠ 0) : auxDef_11726 F ℓ G T y ≤ F.val (aux_sym_2072 T y) := by
  let z : AuxNs453 V := ⟨0, Fin.elim0, Fin.elim0⟩
  have h := aux_lem_26977 hℓ hG h_step_41509 (hT.aux_sym_6806 z.aux_decl_440) (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179)
  rw [F.mul _ _ y h0 z.aux_ne_zero_lem_1179] at h
  linarith [aux_le_lem_7752 hℓ hG h_step_41509 ht h0 z]

theorem aux_eq_lem_6289 (h0 : T ≠ 0) : auxDef_11726 F ℓ G ((ℓ : ℚ) • T) y = auxDef_11726 F ℓ G T y - 1 := by
  have hc : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have key (z : AuxNs453 V) : aux_decl_224 F ℓ G (aux_sym_6806 ((ℓ : ℚ) • T) z.aux_sym_4751) y = aux_decl_224 F ℓ G (aux_sym_6806 T z.aux_sym_4751) y - 1 := by
    rw [show aux_sym_6806 ((ℓ : ℚ) • T) z.aux_sym_4751 = (ℓ : ℚ) • aux_sym_6806 T z.aux_sym_4751 from funext fun _ => mul_assoc _ _ _,
      aux_eq_lem_454 hℓ hG h_step_41509 (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179) hc, padicValRat.self hℓ.one_lt, Int.cast_one]
  refine le_antisymm (le_sub_iff_add_le.2 (aux_le_lem_10557 fun z => ?_)) (aux_le_lem_10557 fun z => ?_)
  · linarith [aux_le_lem_7752 hℓ hG h_step_41509 ht (smul_ne_zero hc h0) z, key z]
  · linarith [aux_le_lem_7752 hℓ hG h_step_41509 ht h0 z, key z]

theorem aux_le_lem_5223 (h : AuxNs2818 S T) (h0 : S ≠ 0) : auxDef_11726 F ℓ G S y ≤ auxDef_11726 F ℓ G T y :=
  aux_le_lem_10557 fun z => (aux_le_lem_7752 hℓ hG h_step_41509 ht h0 z).trans
    (sub_le_sub_right (aux_lem_29683 hℓ hG h_step_41509 (h.aux_sym_6806 (AuxNs2818.aux_sym_169 _)) (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179)) _)

theorem aux_le_lem_4984 (hS : S ≠ 0) (hT : T ≠ 0) :
    auxDef_11726 F ℓ G (aux_sym_6806 S T) y ≤ auxDef_11726 F ℓ G S y + auxDef_11726 F ℓ G T y := by
  refine sub_le_iff_le_add.1 (aux_le_lem_10557 fun z => sub_le_comm.1 (aux_le_lem_10557 fun w => ?_))
  have h1 := aux_le_lem_5055 hℓ hG h_step_41509 ht (aux_ne_zero_lem_132 hS hT) ((AuxNs2690.aux_sym_4751 z).aux_sym_6806 (.aux_sym_4751 w))
  have h2 := aux_lem_29683 hℓ hG h_step_41509 (S := aux_sym_6806 (aux_sym_6806 S T) (aux_sym_6806 z.aux_sym_4751 w.aux_sym_4751)) (T := aux_sym_6806 (aux_sym_6806 S z.aux_sym_4751) (aux_sym_6806 T w.aux_sym_4751))
    (AuxNs2818.sub' (fun _ a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) fun _ => mul_mul_mul_comm _ _ _ _)
    (aux_ne_zero_lem_132 (aux_ne_zero_lem_132 hS hT) (aux_ne_zero_lem_132 z.aux_ne_zero_lem_1179 w.aux_ne_zero_lem_1179))
  have h3 := aux_le_lem_8745 hℓ hG h_step_41509 (aux_ne_zero_lem_132 hS z.aux_ne_zero_lem_1179) (aux_ne_zero_lem_132 hT w.aux_ne_zero_lem_1179)
  rw [F.mul _ _ y z.aux_ne_zero_lem_1179 w.aux_ne_zero_lem_1179] at h1
  linarith

theorem aux_eq_lem_8269 (n : ℕ) (h0 : T ≠ 0) : auxDef_11726 F ℓ G (aux_sym_9569 n T) y = n * auxDef_11726 F ℓ G T y := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (aux_le_lem_10557 fun z => sub_nonneg.2 ((ht z).trans (aux_lem_29683 hℓ hG h_step_41509 ?_ z.aux_ne_zero_lem_1179)))
    · simpa [F.pow] using aux_le_lem_8632 hℓ hG h_step_41509 ht (T := aux_sym_9569 0 T) (fun _ => ⟨1, by simp [aux_sym_9569]⟩) (aux_sym_9249 h0 0)
    · exact AuxNs2818.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [aux_sym_6806, aux_sym_9569]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hp (z : AuxNs453 V) := aux_lem_23215 hℓ hG h_step_41509 (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179) n.succ_pos
  refine le_antisymm ((div_le_iff₀' hn).1 (aux_le_lem_10557 fun z => (div_le_iff₀' hn).2 ?_)) (aux_le_lem_10557 fun z => ?_)
  ·
    have h1 := aux_le_lem_5055 hℓ hG h_step_41509 ht (aux_sym_9249 h0 (n + 1)) ((AuxNs2690.aux_sym_4751 z).aux_sym_9569 (n + 1))
    have h2 := aux_lem_29683 hℓ hG h_step_41509 (aux_lem_6657 T z.aux_sym_4751 (n + 1)).2
      (aux_ne_zero_lem_132 (aux_sym_9249 h0 _) (aux_sym_9249 z.aux_ne_zero_lem_1179 _))
    rw [F.pow] at h1
    linarith [hp z]
  ·
    have h1 := mul_le_mul_of_nonneg_left (aux_le_lem_7752 hℓ hG h_step_41509 ht h0 z) hn.le
    have h2 := aux_lem_29683 hℓ hG h_step_41509 (S := aux_sym_9569 (n + 1) (aux_sym_6806 T z.aux_sym_4751)) (T := aux_sym_6806 (aux_sym_9569 (n + 1) T) (aux_sym_6806 z.aux_sym_4751 (aux_sym_9569 n z.aux_sym_4751)))
      ((aux_lem_6657 T z.aux_sym_4751 (n + 1)).1.trans ((AuxNs2818.aux_sym_169 _).aux_sym_6806
        (AuxNs2818.sub' (fun _ a => (a 0, fun i => a i.succ)) fun _ => Fin.prod_univ_succ _)))
      (aux_sym_9249 (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179) _)
    have h3 := aux_le_lem_765 hℓ hG h_step_41509 (aux_sym_9249 h0 (n + 1)) z.aux_ne_zero_lem_1179 ((AuxNs2690.aux_sym_4751 z).aux_sym_9569 n)
    rw [F.pow] at h3
    have h4 := hp z
    push_cast at h1 h4 ⊢
    linarith

theorem log_card_le_lem_44 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → auxDef_11726 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    auxDef_11726 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := aux_ne_zero_lem_728 hℓ hG h_step_41509 T fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have h1 := aux_le_lem_7752 hℓ hG h_step_41509 ht h0 w
  have h2 := log_card_le_lem_109 (F := F) (ℓ := ℓ) (y := y) h_step_41509 (fun i => aux_sym_6806 (T i) w.aux_sym_4751) (s := s + ε + F.val (aux_sym_2072 w.aux_sym_4751 y))
    (fun i hi => (sub_lt_iff_lt_add.1 (hw i fun h => hi (funext fun _ => by simp [aux_sym_6806, h]))).le)
    (sum_eq_lem_529 T w.aux_sym_4751 ▸ aux_ne_zero_lem_132 h0 w.aux_ne_zero_lem_1179)
  rw [sum_eq_lem_529] at h1
  linarith

theorem le_of_poly_lem_77 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : AuxNs6087 A e S T) (h0 : S ≠ 0) :
    auxDef_11726 F ℓ G S y ≤ auxDef_11726 F ℓ G T y :=
  aux_le_lem_10557 fun z =>
    let ⟨_, hB⟩ := h.poly_exists_lem z.aux_sym_4751
    (aux_le_lem_7752 hℓ hG h_step_41509 ht h0 z).trans
      (sub_le_sub_right (le_of_poly_lem_107 hℓ hG h_step_41509 hB (aux_ne_zero_lem_132 h0 z.aux_ne_zero_lem_1179)) _)

theorem log_card_of_finset_lem_2 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V) (h0 : T ≠ 0) :
    auxDef_11726 F ℓ G (aux_sym_6806 T (finset_aux (A := M) U)) y =
      auxDef_11726 F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hU : AuxNs2690 (finset_aux (A := M) U) := .finset_aux U
  rw [← F.log_card_eq_of_finset_lem_3]
  refine le_antisymm ((aux_le_lem_4984 hℓ hG h_step_41509 ht h0 hU.aux_sym_356).trans
    (add_le_add le_rfl (aux_le_lem_8632 hℓ hG h_step_41509 ht hU.aux_decl_440 hU.aux_sym_356))) (aux_le_lem_10557 fun z => ?_)
  have h1 := aux_le_lem_5055 hℓ hG h_step_41509 ht h0 (hU.aux_sym_6806 (.aux_sym_4751 z))
  have h2 := aux_lem_29683 hℓ hG h_step_41509 (aux_lem_8321 T (finset_aux (A := M) U) z.aux_sym_4751).2
    (aux_ne_zero_lem_132 h0 (aux_ne_zero_lem_132 hU.aux_sym_356 z.aux_ne_zero_lem_1179))
  rw [F.mul _ _ y hU.aux_sym_356 z.aux_ne_zero_lem_1179] at h1
  linarith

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
