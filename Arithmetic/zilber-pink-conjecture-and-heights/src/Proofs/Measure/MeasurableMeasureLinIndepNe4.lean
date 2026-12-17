module

public import Proofs.Measure.MeasureZmodPrime156

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_14401)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs2796

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l : ℝ}

theorem aux_lem_4997 (h : aux_sym_5591 p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) :
    (a : ZMod p) ≠ b := fun e =>
  hab (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le h.aux_sym_9678)
    (hb.trans_le h.aux_sym_9678))

private theorem aux_decl_458 (h : aux_sym_5591 p η l) {a b : ℕ} (ha : a < 7 := by norm_num)
    (hb : b < 7 := by norm_num) (hab : a ≠ b := by norm_num) : (a : ZMod p) ≠ b :=
  aux_lem_4997 h ha hb hab

theorem card_eq_lem_58 (h : aux_sym_5591 p η l) : (aux_sym_1150 p).card = 3 := by
  rw [aux_sym_1150, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3, by exact_mod_cast aux_decl_458 h (a := 0) (b := 2),
    by exact_mod_cast aux_decl_458 h (a := 0) (b := 3), by exact_mod_cast aux_decl_458 h (a := 2) (b := 3), rfl⟩

theorem zmod_lem_42 (h : aux_sym_5591 p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ aux_sym_1150 p := by
  simp only [aux_sym_1150, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  rintro ⟨x, hx | hx | hx, h_step_15339⟩ <;> subst hx <;> have := OnePoint.coe_injective h_step_15339
  · exact (aux_decl_458 h (a := 0) (b := 6)) (by exact_mod_cast this)
  · exact (aux_decl_458 h (a := 2) (b := 6)) (by exact_mod_cast this)
  · exact (aux_decl_458 h (a := 3) (b := 6)) (by exact_mod_cast this)

theorem zmod_ne_zero_lem_29 (h : aux_sym_5591 p η l) : (4 : ZMod p) ≠ 0 := by exact_mod_cast aux_decl_458 h (a := 4) (b := 0)

theorem lin_indep_zmod_lem_8 {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : auxDef_270 p), Finsupp.single b 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ha := DFunLike.congr_fun hst a
  have hb := DFunLike.congr_fun hst b
  simp [h, h.symm] at ha hb
  exact ⟨ha, hb⟩

def aux_sym_162 (p : ℕ) (l : ℝ) : ℝ≥0 := ((aux_sym_1150 p).card : ℝ≥0) * l.toNNReal

omit [Fact p.Prime] in
theorem aux_eq_lem_15910 (h : aux_sym_5591 p η l) : (aux_sym_153 η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.aux_decl_269]) (by linarith [h.aux_sym_2271]))

omit [Fact p.Prime] in
theorem aux_eq_lem_608 (h : aux_sym_5591 p η l) : (aux_sym_5292 η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.aux_decl_269]) (by linarith [h.aux_sym_5940]))

theorem aux_sym_7628 (h : aux_sym_5591 p η l) : aux_sym_162 p l = aux_sym_5292 η l + aux_sym_153 η l := by
  apply NNReal.eq
  rw [NNReal.coe_add, aux_eq_lem_15910 h, aux_eq_lem_608 h, aux_sym_162, card_eq_lem_58 h]
  push_cast
  rw [Real.coe_toNNReal _ (by linarith [h.aux_decl_269])]
  ring

structure AuxNs2234 (p : ℕ) [Fact p.Prime] (η l : ℝ) (h_step_12601 h_step_26546 : ℝ → ℝ≥0) : Prop where
  hp : aux_sym_5666 p h_step_12601
  hm : aux_sym_5666 p h_step_26546
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_step_26546 μ ≤ aux_sym_153 η l ∧ h_step_12601 μ - aux_sym_153 η l = aux_sym_18 η l μ
  aux_sym_5632 : ∀ (M : aux_sym_3844.{0} (aux_sym_7932 p)) (B : AuxNs857 p M) (d d' : auxDef_270 p),
    LinearIndependent (ZMod p) ![d, d'] → ∀ S : Set ℝ, MeasurableSet S →
      aux_sym_312 p (aux_sym_1150 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (zmodDef_303 p d d' v))
          (6 : ZMod p) =
        B.F (S.indicator h_step_12601) (zmodDef_303 p d d' (6 : ZMod p)) ⊞₂
          B.F (S.indicator h_step_26546) (zmodDef_303 p d d' (2 : ZMod p))

theorem aux_exists_lem_449 (h : aux_sym_5591 p η l) : ∃ h_step_12601 h_step_26546, AuxNs2234 p η l h_step_12601 h_step_26546 := by
  obtain ⟨h_step_12601, h_step_26546, hp, hm, aux_sym_6589, hc⟩ := measurable_lin_indep_le_lem h
  exact ⟨h_step_12601, h_step_26546, hp, hm, fun μ hμ => ⟨(aux_sym_6589 μ hμ).1, (aux_sym_6589 μ hμ).2.1⟩, hc⟩

theorem indicator_eq_of_nnreal_lem_3 (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * aux_sym_6937 η l = (S ∩ aux_sym_3054 η l).indicator γ ∧
      S.indicator γ * (1 - aux_sym_6937 η l) = (S \ aux_sym_3054 η l).indicator γ := by
  constructor <;> funext x <;> by_cases hS : x ∈ S <;> by_cases hW : x ∈ aux_sym_3054 η l <;>
    simp [aux_sym_6937, hS, hW]

variable {h_step_12601 h_step_26546 : ℝ → ℝ≥0} {S : Set ℝ}

private theorem aux_eq_zero_lem_1993 (h : aux_sym_5591 p η l) {μ : ℝ} (hw : μ ∉ aux_sym_3054 η l) : aux_sym_18 η l μ = 0 := by
  by_contra ne
  exact hw ((h.aux_lem_369 μ).2.1 (pos_iff_ne_zero.2 ne))

theorem AuxNs2234.aux_sym_233 (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (h : aux_sym_5591 p η l) (hA : aux_sym_3054 η l ⊆ S)
    {i : ℕ} (hi : i < j + 1) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    aux_sym_7499 η l j (aux_sym_162 p l) (S.indicator h_step_12601) i μ - aux_sym_153 η l =
        aux_sym_7499 η l j (aux_sym_5292 η l) (aux_sym_18 η l) i μ ∧
      aux_sym_7499 η l j (aux_sym_162 p l) (S.indicator h_step_26546) i μ - aux_sym_153 η l =
        aux_sym_7499 η l j (aux_sym_5292 η l) 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have h3 : aux_sym_162 p l - aux_sym_153 η l = aux_sym_5292 η l := by rw [aux_sym_7628 h, add_tsub_cancel_right]
  simp only [aux_sym_7499, Pi.add_apply]
  by_cases hw : μ ∈ aux_sym_3054 η l
  · have hS : μ ∈ S := hA hw
    have hm0 : h_step_26546 μ - aux_sym_153 η l = 0 := tsub_eq_zero_of_le hm
    have o : aux_sym_6937 η l μ = 1 := by simp [aux_sym_6937, hw]
    split_ifs <;> simp_all <;> omega
  · have aux_sym_6886 := aux_eq_zero_lem_1993 h hw
    have gp : h_step_12601 μ ≤ aux_sym_153 η l := by rw [← tsub_eq_zero_iff_le, hp, aux_sym_6886]
    have ind : ∀ γ : ℝ → ℝ≥0, γ μ ≤ aux_sym_153 η l → S.indicator γ μ - aux_sym_153 η l = 0 := fun γ hγ =>
      tsub_eq_zero_of_le ((Set.indicator_le_self' (fun _ _ => bot_le) μ).trans hγ)
    have o : aux_sym_6937 η l μ = 0 := by simp [aux_sym_6937, hw]
    split_ifs <;> simp [o, ind _ gp, ind _ hm, aux_sym_6886]

theorem AuxNs2234.indicator_lem (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (h : aux_sym_5591 p η l)
    (hA : aux_sym_3054 η l ⊆ S) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator h_step_12601 μ * aux_sym_18 η l μ : ℝ) = aux_sym_18 η l μ * aux_sym_18 η l μ + aux_sym_153 η l * aux_sym_18 η l μ := by
  obtain ⟨-, hp⟩ := hb.val μ hμ
  by_cases hw : μ ∈ aux_sym_3054 η l
  · have pos : 0 < aux_sym_18 η l μ := (h.aux_lem_369 μ).2.2 hw
    have e : h_step_12601 μ = aux_sym_18 η l μ + aux_sym_153 η l := by
      rw [← hp]
      exact (tsub_add_cancel_of_le (tsub_pos_iff_lt.1 (hp ▸ pos)).le).symm
    rw [Set.indicator_of_mem (hA hw), e]
    push_cast
    ring
  · simp [aux_eq_zero_lem_1993 h hw]

private theorem of_nnreal_lem_255 {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (c : Prop) [Decidable c] :
    aux_sym_5666 p (if c then γ else 0) := by
  split_ifs
  exacts [hγ, aux_sym_5666.const 0]

variable [W.IsDense] (D : AuxNs413 W)

omit [W.IsDense] in
private theorem aux_lem_20234 (D : AuxNs413 W) {e e' : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e e')) :
    ∃ g : auxDef_4947, ∀ γ, aux_sym_5666 p γ → ∀ v, D.aux_sym_2265 γ (aux_sym_4010 e e' v) =
      g • (D.B (.refl ℕ)).F γ (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) := by
  have hc : AuxNs2909 (aux_sym_352 (aux_sym_271 p 0) (aux_sym_271 p 1)) :=
    (aux_lem_25377 (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2))).comp
      (aux_lem_18682 (finTwoArrowEquiv (ZMod p)))
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : aux_decl_574 g (aux_sym_271 p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : aux_decl_574 g (aux_sym_271 p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, fun γ hγ v => ?_⟩
  have line : aux_sym_198 p (.refl ℕ) (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      aux_sym_4010 (aux_sym_271 p 0) (aux_sym_271 p 1) v := by
    cases v with
    | infty => exact finsupp_eq_lem_8 _ 1
    | coe s =>
      simp only [zmodDef_303, aux_sym_4010, aux_lem_32335, aux_eq_lem_4425, finsupp_eq_lem_8, ZMod.natCast_zmod_val]; rfl
  have ne : zmodDef_303 p (Finsupp.single 0 1 : auxDef_270 p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [zmodDef_303]
    | coe s => exact fun h => by simpa [zmodDef_303] using DFunLike.congr_fun h 0
  rw [D.link _ γ _ hγ ne, line, D.eqv γ hγ g _ (aux_sym_3104.1 (aux_lem_14401 hc v).1).1]
  cases v <;> rfl

private theorem zmod_eq_lem_127 {e e' : aux_sym_1797 → ZMod p} (c : ZMod p) :
    aux_sym_4010 e e' (c : OnePoint (ZMod p)) = fun ω => 1 * e ω + c * e' ω :=
  funext fun ω => by simp [aux_sym_4010]

theorem AuxNs2234.aux_sym_2265 (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (hS : MeasurableSet S)
    {e e' : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e e')) :
    aux_sym_312 p (aux_sym_1150 p) (fun v => D.aux_sym_2265 (S.indicator fun _ => l.toNNReal) (aux_sym_4010 e e' v))
        (6 : ZMod p) =
      D.aux_sym_2265 (S.indicator h_step_12601) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂
        D.aux_sym_2265 (S.indicator h_step_26546) fun ω => 1 * e ω + 2 * e' ω := by
  have hl : aux_sym_5666 p (S.indicator fun _ => l.toNNReal) := (aux_sym_5666.const _).aux_decl_155 hS
  obtain ⟨g, hg⟩ := aux_lem_20234 D he
  have key := hb.aux_sym_5632 W.M (D.B (.refl ℕ)) _ _
    (lin_indep_zmod_lem_8 (p := p) (a := 0) (b := 1) (by norm_num)) S hS
  rw [funext (hg _ hl), ← eq_of_zmod_lem_330, key, aux_sym_5795,
    ← hg _ (hb.hp.aux_decl_155 hS), ← hg _ (hb.hm.aux_decl_155 hS), zmod_eq_lem_127, zmod_eq_lem_127]

theorem AuxNs2234.aux_decl_193 (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (h : aux_sym_5591 p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 X Y)) :
    c • zmodDef_213 D η l j X Y ⊞₂
        zmodNnrealFinsetDef_14 D η l j (S.indicator fun _ => l.toNNReal) (aux_sym_1150 p) X Y (6 : ZMod p) =
      aux_sym_92 D η l j c (S.indicator h_step_12601) (aux_sym_68 1 6 X Y) ⊞₂ aux_sym_92 D η l j c (S.indicator h_step_26546) (aux_sym_68 1 2 X Y) := by
  obtain ⟨hX, hY, -⟩ := aux_sym_3104.1 hE
  have aux_sym_2192 : AuxNs2909 (aux_sym_352 (aux_sym_68 1 2 X Y) Y) := of_zmod_lem_124 one_ne_zero 2 hE
  have eA : aux_sym_68 1 6 X Y = aux_sym_68 4 1 Y (aux_sym_68 1 2 X Y) := funext fun ω => by
    simp only [aux_sym_68, Equiv.apply_symm_apply]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hAB : AuxNs2909 (aux_sym_352 (aux_sym_68 1 6 X Y) (aux_sym_68 1 2 X Y)) := eA ▸ of_zmod_lem_124 (zmod_ne_zero_lem_29 h) 1 (aux_lem_5798 aux_sym_2192)
  obtain ⟨hA, hB, -⟩ := aux_sym_3104.1 hAB
  have aux_sym_776 : aux_sym_5666 p (1 - aux_sym_6937 η l) := (aux_sym_5666.const 1).aux_sym_60 (aux_sym_9561 (p := p) η l).1
  set lo := fun i => if i < j then c • aux_sym_6937 η l else 0 with hlo
  have low : ∀ i, aux_sym_5666 p (lo i) := fun i => of_nnreal_lem_255 ((aux_sym_9561 η l).smul c) _
  have h_step_32077 : ∀ i, aux_sym_5666 p (if i < j then aux_sym_6937 η l else 0) := fun i =>
    of_nnreal_lem_255 (aux_sym_9561 η l) _
  have h_step_13766 : c • zmodDef_213 D η l j X Y =
      nnreal_aux_3 D (j + 1) lo (aux_sym_68 1 6 X Y) ⊞₂ nnreal_aux_3 D (j + 1) lo (aux_sym_68 1 2 X Y) := by
    rw [zmodDef_213, aux_sym_8376, lt_of_zmod_nnreal_lem_3 j.le_succ (fun _ => aux_sym_9561 η l) hX,
      lt_of_zmod_nnreal_lem_3 j.le_succ (fun _ => aux_sym_9561 η l) hY, aux_sym_7451,
      ← (integral_finset_eq_of_zmod_lem (D := D) h_step_32077 h_step_32077 c hX).2.1, ← (integral_finset_eq_of_zmod_lem (D := D) h_step_32077 h_step_32077 c hY).2.1]
    have e : (c • fun i => if i < j then aux_sym_6937 η l else 0) = lo :=
      funext fun i => by by_cases hi : i < j <;> simp [hlo, hi]
    rw [e, eA, eq_of_zmod_lem_210 D low low (fun _ _ _ => le_rfl) (aux_lem_5798 aux_sym_2192) (zmod_ne_zero_lem_29 h) 1,
      aux_sym_7494 (nnreal_aux_3 D (j + 1) lo Y),
      eq_of_zmod_lem_210 D low low (fun _ _ _ => le_rfl) hE one_ne_zero 2]
  have q0 : ∀ {γ}, aux_sym_5666 p γ → ∀ i, aux_sym_5666 p (if i = 0 then γ * (1 - aux_sym_6937 η l) else 0) :=
    fun hγ _ => of_nnreal_lem_255 (hγ.mul aux_sym_776) _
  have aux_sym_9685 : ∀ {γ}, aux_sym_5666 p γ → ∀ i, aux_sym_5666 p (if i = j then γ * aux_sym_6937 η l else 0) :=
    fun hγ _ => of_nnreal_lem_255 (hγ.mul (aux_sym_9561 η l)) _
  have e : ∀ γ, aux_sym_7499 η l j c γ = lo + ((fun i => if i = 0 then γ * (1 - aux_sym_6937 η l) else 0) +
      fun i => if i = j then γ * aux_sym_6937 η l else 0) := fun _ => add_assoc _ _ _
  have hp := hb.hp.aux_decl_155 hS
  have hm := hb.hm.aux_decl_155 hS
  have d : ∀ (c' : ZMod p) i, i < j + 1 →
      (fun ω => 1 * (aux_sym_1611 p i ∘ X) ω + c' * (aux_sym_1611 p i ∘ Y) ω) = aux_sym_1611 p i ∘ aux_sym_68 1 c' X Y :=
    fun c' i hi => (eq_of_zmod_lem_198 1 c' X Y hi).symm
  rw [aux_sym_92, aux_sym_92, e, e, (aux_lem_18576 D (δ := _ + _) (δ' := _ + _) low low (fun i => (q0 hp i).add (aux_sym_9685 hp i))
      (fun i => (q0 hm i).add (aux_sym_9685 hm i)) hAB).1, (aux_lem_18576 D (q0 hp) (q0 hm) (aux_sym_9685 hp) (aux_sym_9685 hm) hAB).1,
    eq_of_nnreal_lem_133 D j.succ_pos _ hA, eq_of_nnreal_lem_133 D j.succ_pos _ hB,
    eq_of_nnreal_lem_133 D j.lt_succ_self _ hA, eq_of_nnreal_lem_133 D j.lt_succ_self _ hB, h_step_13766, zmodNnrealFinsetDef_14,
    (indicator_eq_of_nnreal_lem_3 S _).1, (indicator_eq_of_nnreal_lem_3 S _).2,
    hb.aux_sym_2265 D (S := S \ aux_sym_3054 η l) (hS.diff measurableSet_Ioo) (aux_sym_1928 hE j.succ_pos),
    hb.aux_sym_2265 D (S := S ∩ aux_sym_3054 η l) (hS.inter measurableSet_Ioo) (aux_sym_1928 hE j.lt_succ_self),
    d 6 0 j.succ_pos,
    d 2 0 j.succ_pos, d 6 j j.lt_succ_self, d 2 j j.lt_succ_self,
    (indicator_eq_of_nnreal_lem_3 S h_step_12601).1, (indicator_eq_of_nnreal_lem_3 S h_step_12601).2, (indicator_eq_of_nnreal_lem_3 S h_step_26546).1,
    (indicator_eq_of_nnreal_lem_3 S h_step_26546).2]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
