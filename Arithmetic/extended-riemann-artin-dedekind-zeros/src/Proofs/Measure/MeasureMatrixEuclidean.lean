module

public import Proofs.Measure.MeasureIntegralInnerProd2
import Proofs.Matrix.MatrixInnerProdFilter2
import Proofs.Measure.MeasureTendstoNhdsLe5

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def AuxNs1711 (r : aux_sym_9784 C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q))
    (r' : aux_sym_9784 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    AuxNs3507 r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ)
      (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
        (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩)
        (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure ExpStruct (r : aux_sym_9784 C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.matrixOptionDef_3 u c₀
  kill : ∀ y ≥ (0 : ℝ), r.aux_sym_62 ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : auxDef_1027 σ b ≤ r.aux_sym_62 ⟨pr 0, 0⟩ ⟨u, 0⟩

structure ExpStruct3 (r : aux_sym_9784 C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.AuxNs1667 τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.aux_sym_62 ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - auxDef_1027 σ b ≤ r.aux_sym_62 ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace AuxNs1711
variable {r : aux_sym_9784 C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : AuxNs1711 r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : AuxNs2179 r)
include h hc hr

private theorem aux_lem_7012 : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : aux_sym_9784 _ _),
    AuxNs4811.AuxStruct121 r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
      (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧ ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h
  have hn : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← hG, real_inner_self_eq_norm_sq]
  refine ⟨q, ξ, r', ⟨hf, hc, hr, fun b a m => hN (fun k => ((b k).c.1, (b k).c.2, (b k).h))
    (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩, hG, hn, fun j => ?_⟩
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

theorem aux_eq_lem_117 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.aux_sym_62 ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := aux_lem_7012 h hc hr
  rw [← hr j, hC.aux_eq_lem_117 j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem exp_ennreal_lem (j : J) (c b : ℝ) : ρ.M.rel (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * auxDef_1027 √(G j j) b) := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := aux_lem_7012 h hc hr
  rw [hC.exp_ennreal_lem, hs]

theorem ennreal_lem_2 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
    (hs : q ^ 2 + s ^ 2 = G j' j') (a b : ℝ) :
    ρ.M.rel (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (prodDef_43 p q s a b) := by
  obtain ⟨n, ξ, r', hC, hG, hn, -⟩ := aux_lem_7012 h hc hr
  exact hC.ennreal_lem_2 ρ j j' (by rw [hn, hp]) (by rw [hG, hq]) (by rw [hn, hs]) a b

theorem aux_lem_22118 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.aux_sym_322 (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      auxDef_10958 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := aux_lem_7012 h hc hr
  rw [hC.aux_lem_22118 j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem aux_lem_30087 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.aux_sym_322 (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      auxDef_10958 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := aux_lem_7012 h hc hr
  rw [hC.aux_lem_30087 j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem exp_eq_lem_105 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.aux_sym_62 ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := aux_lem_7012 h hc hr
  rw [← hc j, hC.aux_eq_lem_117 j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem finset_le_of_ennreal_nnreal_lem (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨q, ξ, r', hC, -⟩ := aux_lem_7012 h hc hr
  exact hC.finset_le_of_ennreal_nnreal_lem ρ j hy c hε

omit h hc hr in
private theorem aux_le_lem_148 (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b :=
  (AuxNs2179.aux_eq_lem_1104 ρ _ _ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

private theorem le_of_exp_lem_45 (hs : r.AuxNs4561) (j : J) {b : ℝ} {u : C} (below : r.matrixOptionDef_3 u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.aux_sym_62 ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', hC, -⟩ := aux_lem_7012 h hc hr
  refine (AuxNs2179.aux_lt_lem_1037 ρ hs _ _ c b).2 ?_
  rintro _ ⟨b'', h_step_30975, rfl⟩
  obtain ⟨b', h1, h2⟩ := exists_between h_step_30975
  have hK : ρ.M.aux_sym_7087 atTop (fun _ : ℝ => ρ.U ⟨u, c⟩) fun y => ρ.K ⟨pr j y, -(y * b')⟩ :=
    AuxNs4811.filter_of_exp_lem ρ (c := c) (sub_pos.2 h2) fun y hy => by
      rw [AuxNs4811.exp_eq_lem_59 hs]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hU : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y =>
    (AuxNs2179.aux_le_lem_1341 ρ below c fun o : Bool =>
      if o then (⟨r₀, 0⟩ : Tag R) else ⟨pr j y, -(y * b')⟩).trans <| sup_le_sup_left (by
        rw [AuxNs2179.low.eq_1]
        exact le_inf (Finset.inf_le (mem_univ true)) (Finset.inf_le (mem_univ false))) _
  exact AuxStruct328.aux_le_lem_1249 ρ.M (l := atTop) <|
    ((AuxStruct318.aux_sym_7087.aux_sym_224 (Eventually.of_forall hU)).aux_lem_382 hK).trans <|
      (AuxStruct318.aux_sym_7087.aux_sym_224 (Eventually.of_forall fun _ => AuxNs4811.aux_le_lem_2668)).trans
        (hC.filter_lem_29 ρ j c h1)

theorem aux_eq_lem_1522 (hs : r.AuxNs4561) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : ExpStruct r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b := by
  have hX : ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ≤ ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b :=
    sup_le (le_of_exp_lem_45 h hc hr ρ hs j hu.below hu.kill c) (aux_le_lem_148 ρ j c b)
  refine le_antisymm hX (AuxStruct328.strict _ ?_)
  have aux_sym_8976 : ρ.M.rel (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) ≤
      ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) := by
    refine (exp_ennreal_lem h hc hr ρ j c b).le.trans
      ((?_ : _ ≤ ρ.M.rel (ρ.U ⟨u, c⟩) _).trans (ρ.M.aux_lem_178 le_sup_left le_rfl))
    rw [AuxNs2179.aux_lem_32056, AuxNs4811.exp_eq_lem_59 hs, sub_zero, ← hr j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le)
  rw [ρ.M.rel_add le_sup_right hX] at aux_sym_8976
  exact le_zero_iff.1 ((ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((ρ.M.aux_lem_178 hX le_rfl).trans (exp_ennreal_lem h hc hr ρ j c b).le))).1 (by rwa [zero_add]))

omit h hr in
private theorem le_of_exp_lem_42 (hs : r.AuxNs4561) (j : J) {b b' : ℝ} (hb : b < b') {τ : R}
    (below : r.AuxNs1667 τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.aux_sym_62 ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have h0 : ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa [hc] using (AuxNs2179.aux_eq_lem_1104 ρ ⟨r₀, 0⟩ (pc j) c b').1 ⟨0, le_rfl, rfl⟩
  have hK : ρ.M.aux_sym_7087 atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ :=
    AuxNs4811.filter_of_exp_lem ρ (c := c) (sub_pos.2 hb) fun y hy => by
      rw [AuxNs4811.exp_eq_lem_59 hs, sub_zero]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hX : ρ.M.aux_sym_7087 atTop (fun _ : ℝ => ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b')
      fun y => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (((AuxStruct318.aux_sym_7087.aux_sym_224 (Eventually.of_forall fun _ => le_rfl)).aux_lem_382 hK).aux_decl_213
    (AuxStruct318.aux_sym_7087.aux_sym_224 (Eventually.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun y hy => (AuxNs2179.aux_eq_lem_1104 ρ _ _ c b').1 ⟨y, hy, rfl⟩)
    (Eventually.of_forall fun _ => le_rfl)
  have aux_sym_6778 : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := by
    intro y
    refine (inf_le_inf_left _ (sup_le ?_ ?_)).trans (AuxNs2179.aux_le_lem_1539 ρ below 0 fun o : Bool =>
      if o then (⟨c₀, c⟩ : Tag C) else ⟨pc j y, c - y * b'⟩)
    all_goals rw [AuxNs2179.high.eq_1]
    exacts [Finset.le_sup_of_le (Finset.mem_univ true) le_rfl,
      Finset.le_sup_of_le (Finset.mem_univ false) le_rfl]
  exact AuxStruct328.aux_le_lem_1249 ρ.M (l := atTop) <|
    ((AuxStruct318.aux_sym_7087.aux_sym_224 (Eventually.of_forall fun _ => h0)).aux_lem_382 hX).trans
      (AuxStruct318.aux_sym_7087.aux_sym_224 (Eventually.of_forall fun y => AuxNs4811.aux_le_lem_10275 (aux_sym_6778 y)))

private theorem nhds_of_exp_ennreal_lem (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * auxDef_1027 √(G j j) b)) :
    ρ.M.aux_sym_7087 (𝓝[>] b) (fun _ => Y) fun b' => ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b' := by
  have ht : Tendsto (fun b' => Real.exp c * auxDef_1027 √(G j j) b - Real.exp c * auxDef_1027 √(G j j) b')
      (𝓝[>] b) (𝓝 0) := by
    have := (tendsto_const_nhds (x := Real.exp c * auxDef_1027 √(G j j) b)).sub
      ((AuxNs4811.tendsto_nhds_lem_131 (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c))
    rwa [sub_self] at this
  refine AuxStruct318.aux_sym_7087.of_tendsto_eventually_lem_3 (by simpa using ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [self_mem_nhdsWithin] with b' hb'
  exact AuxNs4811.ennreal_le_lem_14 ρ.M.toAuxStruct318 (aux_le_lem_148 ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (AuxNs4811.aux_le_lem_8458 _ _)) (exp_ennreal_lem h hc hr ρ j c b')

theorem aux_eq_lem_15776 (hs : r.AuxNs4561) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : ExpStruct3 r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b := by
  have hab := fun b' (hb' : b < b') => le_of_exp_lem_42 hc ρ hs j hb' hτ.below hτ.kill c
  have hcb := fun b' (hb' : b < b') => AuxNs2179.aux_sym_3433 ρ ⟨r₀, 0⟩ (pc j) (c := c) le_rfl hb'.le
  have aux_sym_6778 : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
    simpa [AuxNs2179.high.eq_1] using
      AuxNs2179.aux_le_lem_1539 ρ hτ.below 0 fun _ : Unit => (⟨c₀, c⟩ : Tag C)
  have e := AuxNs4811.aux_eq_lem_15984 ρ.M.toAuxStruct318 aux_sym_6778
  have h1 : r.aux_sym_62 ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using aux_eq_lem_117 h hc hr j le_rfl c 0
  have h2 : ENNReal.ofReal (Real.exp c * (1 - auxDef_1027 √(G j j) b)) ≤
      ρ.M.rel (ρ.U ⟨c₀, c⟩) (ρ.K ⟨τ, 0⟩) := by
    rw [AuxNs2179.aux_lem_32056, AuxNs4811.exp_eq_lem_59 hs, sub_zero, ← hc j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le)
  rw [AuxNs2179.aux_lem_32056, h1] at e
  refine le_antisymm (AuxStruct328.aux_le_lem_1249 ρ.M ((nhds_of_exp_ennreal_lem h hc hr ρ j hj hab ?_).mono
    (Eventually.of_forall fun _ => le_rfl) ?_)) (AuxStruct328.aux_le_lem_1249 ρ.M
    ((nhds_of_exp_ennreal_lem h hc hr ρ j hj hcb (exp_ennreal_lem h hc hr ρ j c b).le).mono
    (Eventually.of_forall fun _ => le_rfl) ?_))
  · refine ((AuxStruct318.aux_le_lem_8931 ρ.M.toAuxStruct318 (sup_comm _ _).le le_rfl).trans ?_).trans
      (ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add h2 le_rfl).trans e.ge)
        |>.trans (tsub_le_iff_right.2 ?_))
    · rw [AuxStruct318.aux_eq_zero_lem_1373, zero_add]; exact AuxStruct318.aux_lem_178 _ inf_le_right le_rfl
    · exact (ENNReal.ofReal_add_le).trans_eq' (by congr 1; ring)
  all_goals filter_upwards [self_mem_nhdsWithin] with b' hb'
  exacts [hcb b' hb', hab b' hb']

end AuxNs1711
end aux_sym_4249.AuxNs65
