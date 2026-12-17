module

public import Proofs.Matrix.MatrixInnerProdTendstoDefs2
import Proofs.Topology.TendstoEventuallyNhdsLe11

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def aux_sym_7026 (ξ e : E) (y : ℝ) : E := ξ + y • e

abbrev AuxNs2179.aux_decl_365 {r : aux_sym_9784 E E} (ρ : AuxNs2179 r) (e : E) (b : ℝ) (a : Tag E) : ρ.Sub Unit :=
  ρ.aux_sym_23 ⟨0, 0⟩ (aux_sym_7026 a.c e) a.h b

namespace AuxNs2179
variable {r : aux_sym_9784 E E} (ρ : AuxNs2179 r)

private theorem aux_le_lem_2754 (e : E) (b : ℝ) (a : Tag E) {y : ℝ} (hy : 0 ≤ y) :
    ρ.aux_decl_365 e b a ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.aux_eq_lem_1104 _ _ _ _).1 ⟨y, hy, rfl⟩

private theorem aux_le_lem_419 {e : E} {b : ℝ} {a : Tag E} {X : ρ.Sub Unit}
    (hX : ∀ y, 0 ≤ y → X ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩) : X ≤ ρ.aux_decl_365 e b a :=
  (ρ.aux_eq_lem_1104 _ _ _ _).2 fun _ ⟨y, hy, hA⟩ => hA ▸ hX y hy

private theorem aux_le_lem_4970 (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.aux_decl_365 e b a :=
  ρ.aux_le_lem_419 fun _ _ => le_sup_right

private theorem aux_le_lem_4735 (e : E) (b : ℝ) (a : Tag E) : ρ.aux_decl_365 e b a ≤ ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.aux_le_lem_2754 e b a le_rfl

private theorem aux_le_lem_7485 (e : E) (b : ℝ) (a : Tag E) :
    ρ.aux_decl_365 e b a ≤ ρ.U ⟨a.c + e, a.h - b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.aux_le_lem_2754 e b a zero_le_one

private theorem aux_lem_1196 (e : E) (a : Tag E) : Antitone fun b => ρ.aux_decl_365 e b a :=
  fun _ _ hb => ρ.aux_sym_3433 _ _ le_rfl hb

private theorem aux_ne_lem_20 (e : E) (a : Tag E) (b b' : ℝ) : ρ.M.rel (ρ.aux_decl_365 e b a) (ρ.aux_decl_365 e b' a) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.aux_lem_178 (ρ.aux_le_lem_4735 e b a) (ρ.aux_le_lem_4970 e b' a))
  rw [ρ.M.aux_eq_lem_15046, ρ.aux_lem_32056]
  exact ENNReal.ofReal_ne_top

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem aux_eq_lem_12478 (k : Tag E) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [low]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem aux_le_lem_3379 {ι : Type} [Fintype ι] (a : ι → Tag E) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  le_sup (f := ρ.U ∘ a) (mem_univ i)
end AuxNs2179

namespace AuxNs3507
variable {r : aux_sym_9784 E E} (h : AuxNs3507 r) (ρ : AuxNs2179 r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

private theorem exp_lem_73 (ξ ζ : E) (c d : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩) (ρ.K ⟨ζ, d⟩) = ENNReal.ofReal (Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2)) := by
  rw [ρ.aux_lem_32056, h.aux_eq_lem_117]

private theorem aux_lem_22757 {α : Type} {l : Filter α} {ξ ζ : α → E} {c d : α → ℝ}
    (hl : Tendsto (fun x => c x - d x + ‖ξ x - ζ x‖ ^ 2 / 2) l atBot) :
    ρ.M.aux_sym_7087 l (fun x => ρ.U ⟨ξ x, c x⟩) fun x => ρ.K ⟨ζ x, d x⟩ := by
  simpa only [AuxStruct318.aux_sym_7087, h.exp_lem_73 ρ, ENNReal.ofReal_zero, Function.comp_apply] using
    ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hl)

private theorem filter_of_finset_lem (e : E) (b : ℝ) (a : Tag E) {x : ℝ} (hx : 0 < x) {Y : Finset ℝ}
    (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ x) :
    ρ.M.aux_sym_7087 atTop
      (fun R : ℝ => (ρ.U a ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨a.c + x • e, a.h - x * b⟩ ⊔ ρ.K ⟨0, -R⟩))
      fun _ => Y.inf fun y => ρ.U ⟨aux_sym_7026 a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  refine .of_finset_lem_91 fun y hy => ?_
  have hθ : y / x ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (hY y hy).1 hx.le, (div_le_one hx).2 (hY y hy).2⟩
  have hc : (1 - y / x) • a.c + (y / x) • (a.c + x • e) = aux_sym_7026 a.c e y := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hx.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul, aux_sym_7026]
  have hh : (1 - y / x) * a.h + y / x * (a.h - x * b) = a.h - y * b := by field_simp; ring
  have hC := h.tendsto_nhds_lem_38 ρ a.c (a.c + x • e) a.h (a.h - x * b) hθ fun _ : Unit => ⟨0, 0⟩
  rw [hc, hh, ρ.aux_eq_lem_12478] at hC
  have hK : ρ.M.aux_sym_7087 atTop (fun R : ℝ => ρ.K ⟨0, -R⟩) fun _ => ρ.U ⟨aux_sym_7026 a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .aux_sym_224 ((eventually_ge_atTop 0).mono fun R hR => le_sup_of_le_right (ρ.fld_1361 ⟨rfl, neg_nonpos.2 hR⟩))
  refine (hK.aux_lem_171 hC).mono (.of_forall fun R => ?_) (.of_forall fun _ => le_rfl)
  rw [inf_comm _ (_ ⊔ ρ.U _), ← sup_inf_assoc_of_le _ (le_inf le_sup_right le_sup_right)]
  refine le_inf (inf_le_left.trans (sup_le ?_ le_sup_left)) le_rfl
  exact le_sup_of_le_right le_sup_left

theorem aux_eq_lem_15607 (e : E) (b : ℝ) (a : Tag E) : ρ.aux_decl_365 e b a ⊔ ρ.aux_decl_365 (-e) (-b) a = ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  refine le_antisymm (sup_le (ρ.aux_le_lem_4735 _ _ _) (ρ.aux_le_lem_4735 _ _ _))
    (sup_le (ρ.M.aux_le_lem_2134 fun ε hε => ?_) (le_sup_of_le_left (ρ.aux_le_lem_4970 _ _ _)))
  obtain ⟨Y, hY, h_step_47049⟩ := ρ.finset_le_of_ennreal_nnreal_lem_2 ⟨0, 0⟩ (aux_sym_7026 a.c e) a.h b (ENNReal.half_pos hε.ne')
  obtain ⟨Z, aux_sym_5944, h_step_5796⟩ := ρ.finset_le_of_ennreal_nnreal_lem_2 ⟨0, 0⟩ (aux_sym_7026 a.c (-e)) a.h (-b) (ENNReal.half_pos hε.ne')
  obtain ⟨x₀, hx₀⟩ := (Y ∪ Z).bddAbove
  have hx : 0 < max x₀ 1 := lt_max_of_lt_right one_pos
  have h_step_4428 := ((h.filter_of_finset_lem ρ e b a hx fun y hy =>
      ⟨hY y hy, le_max_of_le_left (hx₀ (mem_union_left _ hy))⟩).aux_decl_213
    (h.filter_of_finset_lem ρ (-e) (-b) a hx fun y hy =>
      ⟨aux_sym_5944 y hy, le_max_of_le_left (hx₀ (mem_union_right _ hy))⟩)).mono (A := fun _ => ρ.U a)
    (.of_forall fun R => by
      simpa only [ρ.aux_eq_lem_12478, smul_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
        h.aux_le_lem_870 ρ a.c (max x₀ 1 • e) a.h (max x₀ 1 * b) fun _ : Unit => ⟨0, -R⟩)
    (.of_forall fun _ => le_rfl)
  refine (ρ.M.aux_le_lem_5168 (ρ.M.aux_le_lem_1249 h_step_4428) _).trans ((ρ.M.aux_le_lem_1911 _ _ _ _).trans ?_)
  exact (add_le_add h_step_47049 h_step_5796).trans_eq (ENNReal.add_halves ε)

private theorem filter_lem_13 (e : E) {b m : ℝ} (hm : m < b) (a : Tag E) {S : ℝ → ρ.Sub Unit}
    (hS : ∀ y, ρ.U ⟨a.c + y • e, a.h - y * b⟩ ≤ S y) :
    ρ.M.aux_sym_7087 atTop (fun _ => ρ.aux_decl_365 e b a) fun y => S y ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hK : ρ.M.aux_sym_7087 atTop (fun y : ℝ => ρ.U ⟨a.c + y • e, a.h - y * b⟩) fun y => ρ.K ⟨y • e, -(y * m)⟩ := by
    refine h.aux_lem_22757 ρ ?_
    have aux_sym_8385 : Tendsto (fun y : ℝ => y * (m - b) + (a.h + ‖a.c‖ ^ 2 / 2)) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hm))
    refine aux_sym_8385.congr fun y => ?_
    rw [add_sub_cancel_right]
    ring
  exact (((AuxStruct318.aux_sym_7087.aux_sym_224 (.of_forall hS)).aux_lem_382 hK).aux_decl_213 (.aux_sym_224 (.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun _ hy => ρ.aux_le_lem_2754 e b a hy) (.of_forall fun _ => le_rfl)

private theorem filter_lem_19 (e : E) {b m b' : ℝ} (hm : m < b) (hm' : b' < m) (a₀ : Tag E) (a : ι → Tag E)
    (a' : κ → Tag E) :
    ρ.M.aux_sym_7087 atTop (fun y : ℝ => (ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ univ.sup fun i => ρ.aux_decl_365 e b (a i)) ⊓
      univ.sup fun k => ρ.aux_decl_365 (-e) (-b') (a' k)) fun _ => ρ.K ⟨0, 0⟩ := by
  let s (y : ℝ) : Option (ι ⊕ κ) → Tag E := fun o => o.elim a₀
    (Sum.elim (fun i => ⟨(a i).c + y • e, (a i).h - y * b⟩) fun k => ⟨(a' k).c + y • -e, (a' k).h - y * -b'⟩)
  have h₀ : ρ.M.aux_sym_7087 atTop (fun y : ℝ => ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩)
      fun y => ρ.high (s y) ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .aux_sym_224 (.of_forall fun y => le_sup_of_le_left (inf_le_inf_right _ (ρ.aux_le_lem_3379 (s y) none)))
  have hP := h₀.aux_lem_171 (.of_finset_lem_217 (s := univ) fun i _ =>
    h.filter_lem_13 ρ e hm (a i) fun y => ρ.aux_le_lem_3379 (s y) (some (.inl i)))
  have hQ := AuxStruct318.aux_sym_7087.of_finset_lem_217 (s := univ) fun k _ =>
    h.filter_lem_13 ρ (-e) (neg_lt_neg hm') (a' k) fun y => ρ.aux_le_lem_3379 (s y) (some (.inr k))
  refine (hP.aux_decl_208 hQ).trans (.aux_sym_224 (.of_forall fun y => ?_))
  simpa only [zero_add, zero_sub, smul_neg, mul_neg, neg_neg] using h.aux_le_lem_961 ρ 0 (y • e) 0 (y * m) (s y)

theorem aux_le_lem_256 (e : E) {b b' : ℝ} (hb : b' < b) (a : ι → Tag E) (a' : κ → Tag E) :
    (univ.sup fun i => ρ.aux_decl_365 e b (a i)) ⊓ (univ.sup fun k => ρ.aux_decl_365 (-e) (-b') (a' k)) ≤ ρ.K ⟨0, 0⟩ := by
  obtain ⟨m, hm', hm⟩ := exists_between hb
  exact ρ.M.aux_le_lem_1249 ((h.filter_lem_19 ρ e hm hm' ⟨0, 0⟩ a a').mono
    (.of_forall fun _ => inf_le_inf_right _ le_sup_right) (.of_forall fun _ => le_rfl))

theorem aux_le_lem_8537 (e : E) (b : ℝ) (a a' : Tag E) : ρ.aux_decl_365 e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ≤ ρ.aux_decl_365 e b a' := by
  refine (ρ.aux_lt_lem_1037 h.aux_sym_595 _ _ _ _).2 ?_
  rintro _ ⟨b₀, hb₀, rfl⟩
  refine ρ.M.aux_le_lem_2134 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, aux_sym_6589, hε'⟩ :=
    ρ.M.le_of_ennreal_nnreal_lem_12 (ρ.aux_lem_1196 e a') hb₀ (ρ.aux_ne_lem_20 e a' b₀ b) hε
  have hind : (ρ.aux_decl_365 e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ⊔ ρ.aux_decl_365 e v a') ⊓ ρ.aux_decl_365 (-e) (-u) a' ≤ ρ.aux_decl_365 e v a' := by
    have := h.aux_le_lem_256 ρ e huv ![a, a'] fun _ : Unit => a'
    simp only [univ_fin2, sup_insert, sup_singleton, univ_unique, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact ((inf_le_inf_right _ (sup_le_sup_right (inf_le_left.trans (ρ.aux_lem_1196 e a aux_sym_6589)) _)).trans this).trans
      (ρ.aux_le_lem_4970 _ _ _)
  refine (ρ.M.aux_le_lem_9646 _ (ρ.aux_lem_1196 e a' (hu.trans huv.le))).trans
    ((ρ.M.aux_le_lem_8931 (inf_le_right.trans (h.aux_eq_lem_15607 ρ e u a').ge) (ρ.aux_lem_1196 e a' huv.le)).trans ?_)
  rwa [ρ.M.aux_sym_7315 hind, add_zero]

theorem aux_lem_9594 (ξ η : E) (c a b : ℝ) :
    ρ.aux_decl_365 ξ a ⟨0, c⟩ ⊓ ρ.aux_decl_365 η b ⟨0, c⟩ ≤ ρ.aux_decl_365 (ξ + η) (a + b) ⟨0, c⟩ := by
  refine ρ.aux_le_lem_419 fun y hy => ?_
  calc ρ.aux_decl_365 ξ a ⟨0, c⟩ ⊓ ρ.aux_decl_365 η b ⟨0, c⟩
      ≤ ρ.aux_decl_365 η b ⟨0, c⟩ ⊓ (ρ.U ⟨0 + y • ξ, c - y * a⟩ ⊔ ρ.K ⟨0, 0⟩) :=
        le_inf inf_le_right (inf_le_left.trans (ρ.aux_le_lem_2754 ξ a ⟨0, c⟩ hy))
    _ ≤ ρ.aux_decl_365 η b ⟨0 + y • ξ, c - y * a⟩ := h.aux_le_lem_8537 ρ η b _ _
    _ ≤ ρ.U ⟨0 + y • ξ + y • η, c - y * a - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := ρ.aux_le_lem_2754 η b _ hy
    _ = _ := by rw [smul_add, mul_add, add_assoc, sub_sub]

theorem tendsto_nhds_lem_242 (e : E) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    Tendsto (fun y : ℝ => ρ.M.rel (ρ.U ⟨0, c⟩ ⊓ ρ.K ⟨y • e, -(y * b')⟩) (ρ.aux_decl_365 e b ⟨0, c⟩)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, aux_sym_6589, hε'⟩ := ρ.M.le_of_ennreal_nnreal_lem_12 (ρ.aux_lem_1196 e ⟨0, c⟩) hb
    (ρ.aux_ne_lem_20 e _ b b') (ENNReal.half_pos hε.ne')
  obtain ⟨m, hum, h_step_27897⟩ := exists_between huv
  have hind := h.filter_lem_19 ρ e h_step_27897 hum ⟨0, c⟩ (fun _ : Unit => ⟨0, c⟩) fun _ : Unit => ⟨0, c⟩
  simp only [univ_unique, sup_singleton] at hind
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hind _ (ENNReal.half_pos hε.ne'), eventually_ge_atTop 0] with y hy hy₀
  have hK : ρ.K ⟨y • e, -(y * b')⟩ ≤ ρ.K ⟨y • e, -(y * m)⟩ :=
    ρ.fld_1361 ⟨rfl, neg_le_neg (mul_le_mul_of_nonneg_left (h_step_27897.le.trans aux_sym_6589) hy₀)⟩
  refine (ρ.M.aux_lem_178 (inf_le_inf_left _ hK) (ρ.aux_lem_1196 e _ (hu.trans huv.le))).trans
    ((ρ.M.aux_le_lem_8931 ((inf_le_left.trans le_sup_left).trans (h.aux_eq_lem_15607 ρ e u ⟨0, c⟩).ge)
      (ρ.aux_lem_1196 e _ huv.le)).trans ?_)
  exact (add_le_add hε' ((ρ.M.aux_le_lem_9646 _ (ρ.aux_le_lem_4970 _ _ _)).trans hy)).trans_eq (ENNReal.add_halves ε)

theorem exp_ennreal_lem_6 (e : E) (b c : ℝ) : ρ.M.rel (ρ.aux_decl_365 e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) =
    ENNReal.ofReal (Real.exp c) * ρ.M.rel (ρ.aux_decl_365 e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) := by
  let up : Tag E →o Tag E := ⟨Tag.up c, fun _ _ hle => ⟨hle.1, add_le_add_left hle.2 c⟩⟩
  let ρ' := ρ.pull up OrderHom.id
  have h_step_26491 : ρ'.aux_sym_23 ⟨0, 0⟩ (aux_sym_7026 0 e) 0 b = ρ.aux_decl_365 e b ⟨0, c⟩ := by
    have hy : ∀ y : ℝ, c - y * b = 0 - y * b + c := fun y => by ring
    have h_step_38895 := ρ.aux_eq_lem_1104 ⟨0, 0⟩ (aux_sym_7026 0 e) c b
    simp only [hy] at h_step_38895
    exact (ρ'.aux_eq_lem_1104 _ _ _ _).unique h_step_38895
  have aux_sym_5181 := AuxNs2179.AuxNs504.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => ⟨0, 0⟩) (μ := Unit)
    (Empty.elim : Empty → Tag E) (Empty.elim : Empty → Tag E) (0 : Matrix Unit Empty ℚ) 0 0
  simp only [aux_sym_3327, univ_eq_empty, sup_empty, bot_inf_eq, AuxStruct26.Sub.eq_of_matrix_lem_14, bot_sup_eq, AuxStruct26.Sub.aux_eq_lem_16223,
    AuxNs2179.aux_eq_lem_12478] at aux_sym_5181
  have hrel := AuxNs2179.AuxNs504.aux_lem_343 (c := ⟨Real.exp c, (Real.exp_pos c).le⟩)
    (fun b a m => NNReal.eq (h.aux_sym_595.col b a m c)) (ρ.aux_lem_25097 ρ' ⟨0, 0⟩ (aux_sym_7026 0 e) 0 b) aux_sym_5181
  rw [h_step_26491] at hrel
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos c).le]
  exact hrel

private theorem aux_le_lem_8087 (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) :
    ρ.aux_decl_365 e b ⟨e, c - δ⟩ ≤ ρ.aux_decl_365 e (b + δ) ⟨e, c - δ⟩ ⊔ ρ.aux_decl_365 e b ⟨0, c + b⟩ := by
  have hcell : ρ.aux_decl_365 (-e) (-(b + δ)) ⟨e, c - δ⟩ ⊓ ρ.aux_decl_365 e b ⟨e, c - δ⟩ ≤ ρ.aux_decl_365 e b ⟨0, c + b⟩ := by
    refine (le_inf inf_le_right (inf_le_left.trans ?_)).trans (h.aux_le_lem_8537 ρ e b ⟨e, c - δ⟩ ⟨0, c + b⟩)
    have hh : c - δ - -(b + δ) = c + b := by ring
    simpa only [add_neg_cancel, hh] using ρ.aux_le_lem_7485 (-e) (-(b + δ)) ⟨e, c - δ⟩
  refine le_trans ?_ (sup_le_sup_left hcell _)
  rw [← sup_inf_assoc_of_le _ (ρ.aux_lem_1196 e _ (le_add_of_nonneg_right hδ)), h.aux_eq_lem_15607 ρ]
  exact le_inf (ρ.aux_le_lem_4735 _ _ _) le_rfl

private theorem aux_le_lem_2617 (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    ρ.aux_decl_365 e b ⟨e, c - δ⟩ ≤ ρ.aux_decl_365 e (b + n * δ) ⟨e, c - δ⟩ ⊔
      ((range n).image fun j : ℕ => b + j * δ).sup fun t => ρ.aux_decl_365 e t ⟨0, c + t⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, image_insert, sup_insert, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← sup_assoc]
    exact ih.trans (sup_le_sup_right (h.aux_le_lem_8087 ρ e c _ δ hδ) _)

private theorem filter_lem_20 (e : E) (a : Tag E) :
    ρ.M.aux_sym_7087 atTop (fun b : ℝ => ρ.aux_decl_365 e b a) fun _ => ρ.K ⟨0, 0⟩ := by
  have hU : ρ.M.aux_sym_7087 atTop (fun b : ℝ => ρ.U ⟨a.c + e, a.h - b⟩) fun _ => ρ.K ⟨0, 0⟩ :=
    h.aux_lem_22757 ρ (tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _
      (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)))
  exact (hU.aux_lem_171 (.aux_sym_224 (.of_forall fun _ => le_rfl))).mono (.of_forall fun b => ρ.aux_le_lem_7485 e b a)
    (.of_forall fun _ => le_rfl)

private theorem nhds_lem_3 (ξ : E) (c : ℝ) :
    ρ.M.aux_sym_7087 (𝓝[>] 0) (fun _ => ρ.U ⟨ξ, c⟩) fun δ : ℝ => ρ.U ⟨ξ, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hf : Continuous fun δ : ℝ =>
      ENNReal.ofReal (Real.exp (c - 0 + ‖ξ - 0‖ ^ 2 / 2) - Real.exp (c - δ - 0 + ‖ξ - 0‖ ^ 2 / 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  refine .of_tendsto_eventually_lem_3 ((hf.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  have hle : ρ.U ⟨ξ, c - δ⟩ ≤ ρ.U ⟨ξ, c⟩ := ρ.fld_2986 ⟨rfl, sub_le_self c (le_of_lt hδ)⟩
  have aux_sym_1264 := ρ.M.rel_add (le_sup_right : ρ.K ⟨0, 0⟩ ≤ _) (sup_le_sup_right hle (ρ.K ⟨0, 0⟩))
  rw [ρ.M.aux_eq_lem_15046, ρ.M.aux_eq_lem_15046, h.exp_lem_73, h.exp_lem_73] at aux_sym_1264
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, aux_sym_1264, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  exact ρ.M.aux_le_lem_5168 le_sup_left _

theorem finset_le_of_ennreal_nnreal_lem_4 (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨e, c⟩) ((B.sup fun b => ρ.aux_decl_365 e b ⟨0, c + b⟩) ⊔ ρ.K ⟨0, 0⟩) ≤ ε := by
  have h_step_30115 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δ, h_step_25730, hδ⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 (h.nhds_lem_3 ρ e c) _ h_step_30115).and eventually_mem_nhdsWithin).exists
  obtain ⟨b, hb⟩ := (ENNReal.tendsto_nhds_zero.1 (h.filter_lem_20 ρ (-e) ⟨e, c - δ⟩) _ h_step_30115).exists
  have h_step_27836 : Tendsto (fun n : ℕ => -b + n * δ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  obtain ⟨n, hn⟩ := (h_step_27836.eventually (ENNReal.tendsto_nhds_zero.1 (h.filter_lem_20 ρ e ⟨e, c - δ⟩) _ h_step_30115)).exists
  refine ⟨(range n).image fun j : ℕ => -b + j * δ, ?_⟩
  set T := ((range n).image fun j : ℕ => -b + j * δ).sup fun t => ρ.aux_decl_365 e t ⟨0, c + t⟩
  have hcover : ρ.U ⟨e, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ ≤
      T ⊔ (ρ.aux_decl_365 e (-b + n * δ) ⟨e, c - δ⟩ ⊔ ρ.aux_decl_365 (-e) b ⟨e, c - δ⟩) := by
    rw [← h.aux_eq_lem_15607 ρ e (-b), neg_neg, ← sup_assoc, sup_comm T]
    exact sup_le_sup_right (h.aux_le_lem_2617 ρ e c (-b) δ (le_of_lt hδ) n) _
  have h_step_13273 := (ρ.M.aux_le_lem_1911 _ _ _ _).trans (add_le_add hn hb)
  rw [sup_idem] at h_step_13273
  calc ρ.M.rel (ρ.U ⟨e, c⟩) (T ⊔ ρ.K ⟨0, 0⟩)
      ≤ ε / 3 + (ε / 3 + ε / 3) := by
        refine (ρ.M.aux_le_lem_7259 _ _ _).trans (add_le_add h_step_25730 ((ρ.M.aux_le_lem_5168 hcover _).trans ?_))
        refine (ρ.M.aux_le_lem_1911 _ _ _ _).trans ?_
        rwa [ρ.M.aux_eq_zero_lem_1373, zero_add]
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

end AuxNs3507
end aux_sym_4249.AuxNs65
