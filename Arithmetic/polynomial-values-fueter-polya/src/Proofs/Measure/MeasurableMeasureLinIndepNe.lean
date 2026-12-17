module

public import Proofs.Measure.MeasureZmodPrime19

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l : ℝ}

theorem aux_lem_4997 (h : aux_sym_5591 p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) : (a : ZMod p) ≠ b := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (ha.trans_le h.aux_sym_9678), ZMod.val_cast_of_lt (hb.trans_le h.aux_sym_9678)] at this
  exact hab this
theorem card_eq_lem_58 (h : aux_sym_5591 p η l) : (aux_sym_1150 p).card = 3 := by
  have h₁ : (0 : ZMod p) ≠ 2 := by exact_mod_cast aux_lem_4997 h (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h₂ : (0 : ZMod p) ≠ 3 := by exact_mod_cast aux_lem_4997 h (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h₃ : (2 : ZMod p) ≠ 3 := by exact_mod_cast aux_lem_4997 h (a := 2) (b := 3) (by omega) (by omega) (by omega)
  rw [aux_sym_1150, Finset.card_map, Finset.card_eq_three]
  exact ⟨0, 2, 3, h₁, h₂, h₃, rfl⟩
theorem zmod_lem_42 (h : aux_sym_5591 p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ aux_sym_1150 p := by
  have h₁ : (6 : ZMod p) ≠ 0 := by exact_mod_cast aux_lem_4997 h (a := 6) (b := 0) (by omega) (by omega) (by omega)
  have h₂ : (6 : ZMod p) ≠ 2 := by exact_mod_cast aux_lem_4997 h (a := 6) (b := 2) (by omega) (by omega) (by omega)
  have h₃ : (6 : ZMod p) ≠ 3 := by exact_mod_cast aux_lem_4997 h (a := 6) (b := 3) (by omega) (by omega) (by omega)
  simp [aux_sym_1150, h₁, h₂, h₃]
theorem zmod_ne_zero_lem_29 (h : aux_sym_5591 p η l) : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast aux_lem_4997 h (a := 4) (b := 0) (by omega) (by omega) (by omega)
theorem lin_indep_zmod_lem_8 {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : auxDef_270 p), Finsupp.single b 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  exact ⟨by simpa [h, h.symm] using DFunLike.congr_fun e a, by simpa [h, h.symm] using DFunLike.congr_fun e b⟩

def aux_sym_162 (p : ℕ) (l : ℝ) : ℝ≥0 := ((aux_sym_1150 p).card : ℝ≥0) * l.toNNReal
omit [Fact p.Prime] in
theorem aux_eq_lem_15910 (h : aux_sym_5591 p η l) : (aux_sym_153 η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.aux_sym_1247]) (by linarith [h.aux_sym_2271]))
omit [Fact p.Prime] in
theorem aux_eq_lem_608 (h : aux_sym_5591 p η l) : (aux_sym_5292 η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.aux_sym_1247]) (by linarith [h.aux_sym_5940]))
theorem aux_sym_7628 (h : aux_sym_5591 p η l) : aux_sym_162 p l = aux_sym_5292 η l + aux_sym_153 η l := by
  refine NNReal.eq ?_
  rw [aux_sym_162, card_eq_lem_58 h, NNReal.coe_add, aux_eq_lem_15910 h, aux_eq_lem_608 h, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [h.aux_sym_1247])]
  push_cast
  ring

structure AuxNs2234 (p : ℕ) [Fact p.Prime] (η l : ℝ) (h_step_12601 h_step_26546 : ℝ → ℝ≥0) : Prop where
  hp : aux_sym_5666 p h_step_12601
  hm : aux_sym_5666 p h_step_26546
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_step_26546 μ ≤ aux_sym_153 η l ∧ h_step_12601 μ - aux_sym_153 η l = aux_sym_18 η l μ
  aux_sym_5632 : ∀ (M : aux_sym_3844.{0} (aux_sym_7932 p)) (B : AuxNs857 p M) (d d' : auxDef_270 p), LinearIndependent (ZMod p) ![d, d'] →
    ∀ S : Set ℝ, MeasurableSet S →
      aux_sym_312 p (aux_sym_1150 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (zmodDef_303 p d d' v)) (6 : ZMod p) =
        B.F (S.indicator h_step_12601) (zmodDef_303 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_step_26546) (zmodDef_303 p d d' (2 : ZMod p))
theorem aux_exists_lem_449 (h : aux_sym_5591 p η l) : ∃ h_step_12601 h_step_26546, AuxNs2234 p η l h_step_12601 h_step_26546 :=
  let ⟨h_step_12601, h_step_26546, hp, hm, val, aux_sym_5632⟩ := measurable_lin_indep_le_lem h
  ⟨h_step_12601, h_step_26546, hp, hm, fun μ hμ => ⟨(val μ hμ).1, (val μ hμ).2.1⟩, aux_sym_5632⟩

theorem indicator_eq_of_nnreal_lem_3 (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * aux_sym_6937 η l = (S ∩ aux_sym_3054 η l).indicator γ ∧
      S.indicator γ * (1 - aux_sym_6937 η l) = (S \ aux_sym_3054 η l).indicator γ := by
  constructor <;> funext μ <;> by_cases h₁ : μ ∈ S <;> by_cases h₂ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, h₁, h₂]

variable {h_step_12601 h_step_26546 : ℝ → ℝ≥0} {S : Set ℝ}
theorem AuxNs2234.aux_sym_233 (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (h : aux_sym_5591 p η l) (hA : aux_sym_3054 η l ⊆ S) {i : ℕ} (hi : i < j + 1) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    aux_sym_7499 η l j (aux_sym_162 p l) (S.indicator h_step_12601) i μ - aux_sym_153 η l = aux_sym_7499 η l j (aux_sym_5292 η l) (aux_sym_18 η l) i μ ∧
      aux_sym_7499 η l j (aux_sym_162 p l) (S.indicator h_step_26546) i μ - aux_sym_153 η l = aux_sym_7499 η l j (aux_sym_5292 η l) 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have v₃ := tsub_eq_zero_of_le v₁
  rw [aux_sym_7628 h]
  by_cases hw : μ ∈ aux_sym_3054 η l
  · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
    · simp [aux_sym_7499, aux_sym_6937, ite_apply, hw, hA hw, v₂, v₃]
    · simp [aux_sym_7499, aux_sym_6937, ite_apply, hw, lt, lt.ne]
  · have z : aux_sym_18 η l μ = 0 := by simpa [hw] using (h.aux_lem_369 μ).2
    rw [z] at v₂
    by_cases hS : μ ∈ S <;> by_cases  i₀ : i = 0 <;> simp [aux_sym_7499, aux_sym_6937, ite_apply, hw, hS, i₀, z, v₂, v₃]

theorem AuxNs2234.indicator_lem (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (h : aux_sym_5591 p η l) (hA : aux_sym_3054 η l ⊆ S) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator h_step_12601 μ * aux_sym_18 η l μ : ℝ) = aux_sym_18 η l μ * aux_sym_18 η l μ + aux_sym_153 η l * aux_sym_18 η l μ := by
  rcases (zero_le (a := aux_sym_18 η l μ)).eq_or_lt with z | pos
  · simp [← z]
  · have v := (hb.val μ hμ).2
    have le : aux_sym_153 η l ≤ h_step_12601 μ := (tsub_pos_iff_lt.1 (v ▸ pos)).le
    rw [Set.indicator_of_mem (hA ((h.aux_lem_369 μ).2.1 pos)), ← add_mul, ← NNReal.coe_add, ← tsub_add_cancel_of_le le, v]

variable [W.IsDense] (D : AuxNs413 W)
theorem AuxNs2234.aux_sym_2265 (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (hS : MeasurableSet S) {e e' : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e e')) :
    aux_sym_312 p (aux_sym_1150 p) (fun v => D.aux_sym_2265 (S.indicator fun _ => l.toNNReal) (aux_sym_4010 e e' v)) (6 : ZMod p) =
      D.aux_sym_2265 (S.indicator h_step_12601) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂ D.aux_sym_2265 (S.indicator h_step_26546) fun ω => 1 * e ω + 2 * e' ω := by
  obtain ⟨Z, -, i⟩ := aux_lem_9289 Unit (aux_lem_1808 he).1
  obtain ⟨B, hB, -⟩ := (aux_lem_1808 he).aux_lem_17258 i.symm
  obtain ⟨B', -, link, -⟩ := D.zmod_finsupp_ne_zero_lem (aux_lem_1808 he) hB
  have line : ∀ γ, aux_sym_5666 p γ → ∀ v,
      B'.F γ (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = D.aux_sym_2265 γ (aux_sym_4010 e e' v) := fun γ hγ v => by
    cases v with
    | infty =>
      refine (link γ (Finsupp.single 1 1) hγ (by simp) (Finsupp.support_single_subset.trans (by simp))).trans ?_
      simp [aux_sym_4010]
    | coe s =>
      refine (link γ (Finsupp.single 0 1 + s • Finsupp.single 1 1) hγ (fun e => by simpa using DFunLike.congr_fun e 0)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp)))))).trans ?_
      simp [aux_sym_4010]
  have := hb.aux_sym_5632 _ B' _ _ (lin_indep_zmod_lem_8 zero_ne_one) S hS
  simp only [line _ ((aux_sym_5666.const _).aux_decl_155 hS), line _ (hb.hp.aux_decl_155 hS), line _ (hb.hm.aux_decl_155 hS)] at this
  simpa [aux_sym_4010] using this

theorem AuxNs2234.aux_decl_193 (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (h : aux_sym_5591 p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 X Y)) :
    c • zmodDef_213 D η l j X Y ⊞₂ zmodNnrealFinsetDef_14 D η l j (S.indicator fun _ => l.toNNReal) (aux_sym_1150 p) X Y (6 : ZMod p) =
      aux_sym_92 D η l j c (S.indicator h_step_12601) (aux_sym_68 1 6 X Y) ⊞₂ aux_sym_92 D η l j c (S.indicator h_step_26546) (aux_sym_68 1 2 X Y) := by
  have hw : MeasurableSet (aux_sym_3054 η l) := measurableSet_Ioo
  have aux_sym_9707 := of_zmod_lem_124 one_ne_zero 6 hE
  have e : aux_sym_68 (-4) 1 Y (aux_sym_68 1 6 X Y) = aux_sym_68 1 2 X Y := funext fun ω => by
    simp only [aux_sym_68, Equiv.apply_symm_apply]
    congr 1
    module
  have h_step_17841 := of_zmod_lem_124 (neg_ne_zero.2 (zmod_ne_zero_lem_29 h)) 1 (aux_lem_5798 aux_sym_9707)
  rw [e] at h_step_17841
  have h_step_51756 := aux_lem_5798 h_step_17841
  obtain ⟨u, u', -⟩ := aux_sym_3104.1 h_step_51756
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then aux_sym_6937 η l else 0
  have hω : ∀ i, aux_sym_5666 p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [aux_sym_9561 η l, aux_sym_5666.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, aux_sym_5666 p a → ∀ i, aux_sym_5666 p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, aux_sym_5666.const 0]
  have aux_sym_8338 : ∀ a : ℝ → ℝ≥0, aux_sym_7499 η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - aux_sym_6937 η l) else 0) + fun i => if i = j then a * aux_sym_6937 η l else 0) := fun a => by
    funext i
    rw [aux_sym_7499, add_assoc]
    simp [ω]
  have V : zmodDef_213 D η l j X Y = nnreal_aux_3 D (j + 1) ω (aux_sym_68 1 6 X Y) ⊞₂ nnreal_aux_3 D (j + 1) ω (aux_sym_68 1 2 X Y) := by
    rw [zmodDef_213, aux_sym_8376, lt_of_zmod_nnreal_lem_3 j.le_succ (fun _ => aux_sym_9561 η l) (aux_sym_3104.1 hE).1,
      lt_of_zmod_nnreal_lem_3 j.le_succ (fun _ => aux_sym_9561 η l) (aux_sym_3104.1 hE).2.1,
      ← eq_of_zmod_lem_210 D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, aux_sym_7494, aux_sym_7494 (nnreal_aux_3 D _ ω (aux_sym_68 1 6 X Y)),
      ← e, eq_of_zmod_lem_210 D hω hω (fun _ _ _ => le_rfl) (aux_lem_5798 aux_sym_9707) (neg_ne_zero.2 (zmod_ne_zero_lem_29 h)) 1]
  have p₁ := hb.hp.aux_decl_155 (hS.diff hw)
  have p₂ := hb.hm.aux_decl_155 (hS.diff hw)
  have p₃ := hb.hp.aux_decl_155 (hS.inter hw)
  have p₄ := hb.hm.aux_decl_155 (hS.inter hw)
  have hc : ∀ i, aux_sym_5666 p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, aux_sym_5666 p (γ i)) → (∀ i, aux_sym_5666 p (δ i)) → ∀ i, aux_sym_5666 p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [aux_sym_92, aux_sym_92, aux_sym_8338, aux_sym_8338]
  simp only [indicator_eq_of_nnreal_lem_3]
  rw [(aux_lem_18576 D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) h_step_51756).1,
    (aux_lem_18576 D (one p₁) (one p₂) (one p₃) (one p₄) h_step_51756).1,
    (integral_finset_eq_of_zmod_lem hω hω c u).2.1, (integral_finset_eq_of_zmod_lem hω hω c u').2.1, ← aux_sym_7451, ← V,
    eq_of_nnreal_lem_133 D j.succ_pos _ u, eq_of_nnreal_lem_133 D j.succ_pos _ u', eq_of_nnreal_lem_133 D j.lt_succ_self _ u,
    eq_of_nnreal_lem_133 D j.lt_succ_self _ u', zmodNnrealFinsetDef_14, (indicator_eq_of_nnreal_lem_3 _ _).1, (indicator_eq_of_nnreal_lem_3 _ _).2,
    hb.aux_sym_2265 D (hS.diff hw) (aux_sym_1928 hE j.succ_pos), hb.aux_sym_2265 D (hS.inter hw) (aux_sym_1928 hE j.lt_succ_self),
    eq_of_zmod_lem_198 _ _ _ _ j.succ_pos, eq_of_zmod_lem_198 _ _ _ _ j.succ_pos, eq_of_zmod_lem_198 _ _ _ _ j.lt_succ_self, eq_of_zmod_lem_198 _ _ _ _ j.lt_succ_self]
  rfl

end aux_sym_4249.aux_sym_1256.AuxNs2796
