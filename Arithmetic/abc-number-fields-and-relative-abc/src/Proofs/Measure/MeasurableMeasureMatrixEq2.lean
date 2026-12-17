module

public import Proofs.Measure.MeasurePrimeFilterEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2763
open aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_1256.AuxNs2796
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l η' l' : ℝ} {D : AuxNs413 W} {G : aux_sym_6687 W j}
variable {h_step_12601 h_step_26546 : ℝ → ℝ≥0} {S : Set ℝ}

theorem indicator_lem_2 (hb : AuxNs2234 p η' l' h_step_12601 h_step_26546) (h' : aux_sym_1256.aux_sym_5591 p η' l') (hA : aux_sym_3054 η' l' ⊆ S) (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    aux_sym_7499 η l j (aux_sym_162 p l') (S.indicator h_step_12601) i μ - aux_sym_153 η' l' = aux_sym_7499 η l j (aux_sym_5292 η' l') (aux_sym_18 η' l') i μ ∧
      aux_sym_7499 η l j (aux_sym_162 p l') (S.indicator h_step_26546) i μ - aux_sym_153 η' l' = aux_sym_7499 η l j (aux_sym_5292 η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : S.indicator h_step_12601 μ - aux_sym_153 η' l' = aux_sym_18 η' l' μ := by
    by_cases hS : μ ∈ S
    · rwa [Set.indicator_of_mem hS]
    · have z : aux_sym_18 η' l' μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hS (hA ((h'.aux_lem_369 μ).2.1 e)))
      simp [hS, z]
  have minus : S.indicator h_step_26546 μ - aux_sym_153 η' l' = 0 := by
    by_cases hS : μ ∈ S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [aux_sym_7628 h']
  by_cases hw : μ ∈ aux_sym_3054 η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [aux_sym_7499, aux_sym_6937, ite_apply, hw, lt, lt.ne]
    · simp [aux_sym_7499, aux_sym_6937, ite_apply, hw, plus, minus]
    · simp [aux_sym_7499, aux_sym_6937, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [aux_sym_7499, aux_sym_6937, ite_apply, hw, i₀, plus, minus]

variable [W.IsDense]
variable (D) in
theorem zmod_indicator_of_measurable_lem (hb : AuxNs2234 p η' l' h_step_12601 h_step_26546) (h : aux_sym_1256.aux_sym_5591 p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 X Y)) :
    c • zmodDef_213 D η l j X Y ⊞₂ zmodNnrealFinsetDef_14 D η l j (S.indicator fun _ => l'.toNNReal) (aux_sym_1150 p) X Y (6 : ZMod p) =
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

variable {O : AuxNs5555 D η l G} (h : aux_sym_1256.aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
include h hG
theorem aux_sym_5632 (hb : AuxNs2234 p η' l' h_step_12601 h_step_26546) (hS : MeasurableSet S) {x : aux_sym_6687 W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : aux_sym_2902 p j} (hg : Base g) :
    AuxStruct209 O (aux_sym_162 p l') (S.indicator h_step_12601) (S.indicator h_step_26546) (aux_sym_312 p (aux_sym_1150 p)
      (aux_sym_5829 x (fun E => l'.toNNReal • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))) (6 : ZMod p)) := by
  have hE := aux_lem_33160 g zero_ne_one
  have ny := of_nnreal_lem_113 (O.aux_lem_27726 h hG).aux_sym_2841 l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), aux_sym_34 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)))
      (aux_sym_5829 x (fun E => l'.toNNReal • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) v) := fun v =>
    (aux_lem_10403 hx.aux_sym_2841.eqv ny.eqv (aux_lem_14401 hE v).1).mono (aux_lem_14401 hE v).2.1
  refine ⟨((aux_lem_10354 _).fib _ _ _ fun v _ => fix v).mono hg.aux_decl_1006, aux_lem_23856 h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := AuxNs1563.aux_sym_347 h hG (aux_sym_1150 p) (fun v _ => (hx.finsupp_lem_16 h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [finsupp_eq_of_nnreal_lem_3 zero_ne_one, aux_sym_162, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.of_zmod_finset_lem_17 h hG, hb.aux_sym_5632 _ _ _ _ (aux_lem_21082 g zero_ne_one) S hS, hg.zmod_finsupp_eq_lem, hg.aux_eq_lem_14203,
      aux_eq_lem_11569 O h hG g zero_ne_one, eq_of_submodule_zmod_lem h hG g 1 _ _ hg.sp, ← aux_eq_lem_11569 O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.nnreal_card_lem_3 h hG hE (aux_sym_1150 p) (card_eq_lem_58 h).ge (zmod_lem_42 h)).1
    have n₂ := aux_lem_9134 D (by linarith [h.aux_sym_9678]) hE (aux_lem_9865 h)
      (aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_162 p l') (hb.hp.aux_decl_155 hS))
      (aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_162 p l') (hb.hm.aux_decl_155 hS))
    have e := (finset_eq_of_matrix_zmod_lem (W := W) (aux_lem_1808 hE) _ (aux_lem_9865 h)).1
    rw [zmodFinsetDef_2, zmodFinsetDef_2, finset_eq_lem_94, finset_eq_lem_94, hg.aux_lem_11381, hg.aux_eq_lem_5504] at e
    rw [zmod_indicator_of_measurable_lem D hb h hS _ hE, zmodFinsetDef_2, finset_eq_lem_94] at n₁
    rw [hg.aux_lem_11381, hg.aux_eq_lem_5504] at n₂
    simp only [matrixZmodPrimeDef_11, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, aux_sym_2273, zmod_eq_lem_169] at n₂
    rw [auxDef_1815, e]
    exact aux_lem_17280 n₁ (aux_lem_26128 n₂)
  · obtain ⟨-, aux_sym_9707, iA⟩ := aux_sym_3104.1 (aux_lem_641 (p := p) (j := j))
    have i := iA.mono hg.aux_decl_1006 fun _ _ e => e
    have u₃ := aux_sym_3104.2 ⟨hE, aux_sym_9707, i⟩
    obtain ⟨h_step_15480, -, iX⟩ := aux_sym_3104.1 (u₃.comp (aux_lem_18682 (Equiv.prodAssoc _ _ _)) :
      AuxNs2909 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 1)) (aux_sym_7866 p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := aux_lem_23983 h_step_15480 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, aux_sym_9634 (aux_sym_53 g 0) (τ.1.symm ω) = aux_sym_9634 (aux_sym_53 g 0) ω + aux_sym_7866 p j 2 ω := congrFun t₁
    have aux_sym_4655 : ∀ ω, aux_sym_9634 (aux_sym_53 g 1) (τ.1.symm ω) = aux_sym_9634 (aux_sym_53 g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have aux_sym_6470 : aux_decl_574 τ (aux_sym_7866 p j 2) = aux_sym_7866 p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, aux_sym_6470, ?_⟩
    · rw [hg.zmod_eq_lem_38]; funext ω; simp only [Function.comp_apply, tX, aux_sym_4655]; ring
    · rw [hg.zmod_eq_lem_243]; funext ω; simp only [Function.comp_apply, tX, aux_sym_4655]; ring
    rw [aux_sym_7494, aux_sym_162, ← nnreal_card_eq_of_zmod_lem_5 aux_sym_9707 i.symm _ _ fun v _ => fix v]
    refine (aux_eq_lem_12582 {τ}).fib _ _ _ (fun v aux_sym_6589 _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    obtain ⟨h_step_54936, fL, -⟩ := aux_lem_14401 hE (s : OnePoint (ZMod p))
    obtain ⟨h_step_1997, h_step_17257, -⟩ := aux_sym_3104.1 h_step_54936
    have h_step_53533 : aux_decl_574 τ (aux_sym_4010 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) (s : OnePoint (ZMod p))) =
        fun ω => aux_sym_4010 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) (s : OnePoint (ZMod p)) ω + aux_sym_7866 p j 2 ω := by
      funext ω; simp only [aux_sym_4010, Function.comp_apply, tX, aux_sym_4655]; ring
    rw [e, Function.Embedding.coeFn_mk, aux_sym_5829, aux_sym_5795, aux_sym_5795, hx.aux_sym_2841.eqv τ _ h_step_1997, ny.eqv τ _ h_step_17257, smul_comm, aux_sym_7913 τ aux_sym_9707.1,
      aux_sym_6470, h_step_53533, show aux_decl_574 τ (aux_sym_8286 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) (s : OnePoint (ZMod p))) = _ from funext aux_sym_4655,
      aux_sym_7494 (x _), aux_sym_7494 (x _)]
    exact eq_of_nnreal_lem_101 hx.aux_sym_2841.eqv hx.le (aux_sym_3104.2 ⟨h_step_54936, aux_sym_9707, i.mono fL fun _ _ e => e⟩) (ny.aux_sym_3123 _ h_step_17257)
      (ny.eqv.aux_sym_35 h_step_17257)

end aux_sym_4249.AuxNs4096.AuxNs2763
