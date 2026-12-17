module

public import Proofs.Measure.MeasureIntegralInnerProd
import Proofs.Matrix.MatrixInnerProdFilter
import Proofs.Measure.MeasureTraceTendstoLe

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def AuxNs1711 (r : aux_sym_9784 C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : aux_sym_9784 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    AuxNs3507 r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩) (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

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
    AuxNs4811.AuxStruct121 r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧ (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧
      ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', aux_sym_7556, gram, agree⟩ := h
  have sq : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← gram, real_inner_self_eq_norm_sq]
  exact ⟨q, ξ, r', ⟨aux_sym_7556, hc, hr, fun b a m =>
      agree (fun k => ((b k).c.1, (b k).c.2, (b k).h)) (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩,
    gram, sq, fun j => by rw [← sq, Real.sqrt_sq (norm_nonneg _)]⟩

theorem aux_eq_lem_117 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.aux_sym_62 ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', aux_sym_7565, -, sq, -⟩ := aux_lem_7012 h hc hr
  rw [← hr j, aux_sym_7565.aux_eq_lem_117 j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, sq, Real.norm_eq_abs, sq_abs]

theorem exp_ennreal_lem (j : J) (c b : ℝ) : ρ.M.rel (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * auxDef_1027 √(G j j) b) := by
  obtain ⟨q, ξ, r', aux_sym_7565, -, -, norm⟩ := aux_lem_7012 h hc hr
  rw [aux_sym_7565.exp_ennreal_lem, norm]

theorem ennreal_lem_2 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
    (a b : ℝ) : ρ.M.rel (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (prodDef_43 p q s a b) := by
  obtain ⟨_, ξ, r', aux_sym_7565, gram, sq, -⟩ := aux_lem_7012 h hc hr
  exact aux_sym_7565.ennreal_lem_2 ρ j j' (hp.trans (sq j).symm) (hq.trans (gram j j').symm) (hs.trans (sq j').symm) a b

theorem aux_lem_22118 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.aux_sym_322 (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      auxDef_10958 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', aux_sym_7565, -, -, norm⟩ := aux_lem_7012 h hc hr
  rw [aux_sym_7565.aux_lem_22118 j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem aux_lem_30087 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.aux_sym_322 (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      auxDef_10958 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', aux_sym_7565, -, -, norm⟩ := aux_lem_7012 h hc hr
  rw [aux_sym_7565.aux_lem_30087 j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem exp_eq_lem_105 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.aux_sym_62 ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', aux_sym_7565, -, sq, -⟩ := aux_lem_7012 h hc hr
  rw [← hc j, aux_sym_7565.aux_eq_lem_117 j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, sq, Real.norm_eq_abs,
    sq_abs]

theorem finset_le_of_ennreal_nnreal_lem (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨q, ξ, r', aux_sym_7565, -⟩ := aux_lem_7012 h hc hr
  exact aux_sym_7565.finset_le_of_ennreal_nnreal_lem ρ j hy c hε

omit h hc hr in
private theorem aux_le_lem_148 (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b :=
  (ρ.aux_eq_lem_1104 _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

private theorem le_of_exp_lem_45 (hs : r.AuxNs4561) (j : J) {b : ℝ} {u : C} (below : r.matrixOptionDef_3 u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.aux_sym_62 ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', aux_sym_7565, -⟩ := aux_lem_7012 h hc hr
  refine (ρ.aux_lt_lem_1037 hs _ _ _ _).2 ?_
  rintro _ ⟨b'', h_step_30975, rfl⟩
  obtain ⟨b', hb, hb'⟩ := exists_between h_step_30975
  have aux_sym_2280 : ρ.M.aux_sym_7087 atTop (fun _ => ρ.U ⟨u, c⟩) fun y : ℝ => ρ.K ⟨pr j y, -(y * b')⟩ := by
    refine AuxNs4811.filter_of_exp_lem ρ (c := c) (sub_pos.2 hb') fun y hy => ?_
    rw [AuxNs4811.exp_eq_lem_59 hs, (by ring : c - y * (b - b') = c - -(y * b') + -(y * b)), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have plain : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y => by
    simpa [AuxNs2179.low, univ_fin2] using ρ.aux_le_lem_1341 below c ![⟨r₀, 0⟩, ⟨pr j y, -(y * b')⟩]
  exact ρ.M.aux_le_lem_1249 (((AuxStruct318.aux_sym_7087.aux_sym_224 (.of_forall plain)).aux_lem_382 aux_sym_2280).trans
    ((AuxStruct318.aux_sym_7087.aux_sym_224 (.of_forall fun _ => AuxNs4811.aux_le_lem_2668)).trans (aux_sym_7565.filter_lem_29 ρ j c hb)))

theorem aux_eq_lem_1522 (hs : r.AuxNs4561) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : ExpStruct r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b := by
  have le := sup_le (le_of_exp_lem_45 h hc hr ρ hs j hu.below hu.kill c) (aux_le_lem_148 ρ j c b)
  have len : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (Real.exp c * r.aux_sym_62 ⟨pr j 0, 0⟩ ⟨u, 0⟩) := by
    rw [ρ.M.aux_eq_lem_15046, ρ.aux_lem_32056, AuxNs4811.exp_eq_lem_59 hs, sub_zero, hr]
  have aux_sym_5108 := AuxNs4811.ennreal_le_lem_14 ρ.M.toAuxStruct318 le_sup_right le (exp_ennreal_lem h hc hr ρ j c b).le
    (mul_nonneg (Real.exp_pos c).le (AuxNs4811.aux_le_lem_7805 r _ _)) len
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le))] at aux_sym_5108
  exact le_antisymm le (ρ.M.strict (le_zero_iff.1 aux_sym_5108))

omit h hr in
private theorem le_of_exp_lem_42 (hs : r.AuxNs4561) (j : J) {b b' : ℝ} (hb : b < b') {τ : R} (below : r.AuxNs1667 τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.aux_sym_62 ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have aux_sym_7810 : ∀ y ≥ (0 : ℝ), ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨pc j y, c - y * b'⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    fun y hy => (ρ.aux_eq_lem_1104 _ _ _ _).1 ⟨y, hy, rfl⟩
  have plain : ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa only [hc, zero_mul, sub_zero] using aux_sym_7810 0 le_rfl
  have aux_sym_2280 : ρ.M.aux_sym_7087 atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ := by
    refine AuxNs4811.filter_of_exp_lem ρ (c := c) (sub_pos.2 hb) fun y hy => ?_
    rw [AuxNs4811.exp_eq_lem_59 hs, (by ring : c - y * (b' - b) = c - y * b' - 0 + y * b), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have trace : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := fun y => by
    simpa [AuxNs2179.high, univ_fin2] using ρ.aux_le_lem_1539 below 0 ![⟨c₀, c⟩, ⟨pc j y, c - y * b'⟩]
  have aux_sym_3679 : ρ.M.aux_sym_7087 atTop (fun _ => ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b')
      fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (AuxStruct318.aux_sym_7087.aux_sym_224 ((eventually_ge_atTop 0).mono aux_sym_7810)).trans
      (((AuxStruct318.aux_sym_7087.aux_sym_224 (.of_forall fun _ => le_rfl)).aux_lem_382 aux_sym_2280).aux_decl_213 (.aux_sym_224 (.of_forall fun _ => le_rfl)))
  exact ρ.M.aux_le_lem_1249 (((AuxStruct318.aux_sym_7087.aux_sym_224 (.of_forall fun _ => plain)).aux_lem_382 aux_sym_3679).trans
    (.aux_sym_224 (.of_forall fun y => AuxNs4811.aux_le_lem_10275 (trace y))))

private theorem nhds_of_exp_ennreal_lem (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * auxDef_1027 √(G j j) b)) :
    ρ.M.aux_sym_7087 (𝓝[>] b) (fun _ => Y) fun b' => ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b' := by
  have lim := ((AuxNs4811.tendsto_nhds_lem_131 (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c)).const_sub
    (Real.exp c * auxDef_1027 √(G j j) b)
  refine .of_tendsto_eventually_lem_3 (by simpa using ENNReal.tendsto_ofReal lim) (eventually_mem_nhdsWithin.mono fun b' hb' => ?_)
  exact AuxNs4811.ennreal_le_lem_14 ρ.M.toAuxStruct318 (aux_le_lem_148 ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (AuxNs4811.aux_le_lem_8458 _ _)) (exp_ennreal_lem h hc hr ρ j c b')

theorem aux_eq_lem_15776 (hs : r.AuxNs4561) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : ExpStruct3 r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b := by
  have above := fun b' (hb : b < b') => le_of_exp_lem_42 hc ρ hs j hb hτ.below hτ.kill c
  have mono := fun b' (hb : b < b') => ρ.aux_sym_3433 ⟨r₀, 0⟩ (pc j) (le_refl c) hb.le
  have len : ρ.M.rel (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) ≤
      ENNReal.ofReal (Real.exp c * auxDef_1027 √(G j j) b) := by
    have trace : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
      simpa [AuxNs2179.high] using ρ.aux_le_lem_1539 hτ.below 0 fun _ : Unit => ⟨c₀, c⟩
    have plain : r.aux_sym_62 ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using aux_eq_lem_117 h hc hr j le_rfl c 0
    have split := AuxNs4811.aux_eq_lem_15984 ρ.M.toAuxStruct318 trace
    rw [ρ.aux_lem_32056, ρ.aux_lem_32056, plain, AuxNs4811.exp_eq_lem_59 hs, sub_zero, ← hc j] at split
    rw [ρ.M.aux_eq_lem_15046, ← hc j, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm _ _).trans split.symm),
      ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (AuxNs4811.aux_le_lem_7805 r _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le
    linarith
  exact le_antisymm
    (ρ.M.aux_le_lem_1249 ((nhds_of_exp_ennreal_lem h hc hr ρ j hj above len).trans (.aux_sym_224 (eventually_mem_nhdsWithin.mono mono))))
    (ρ.M.aux_le_lem_1249 ((nhds_of_exp_ennreal_lem h hc hr ρ j hj mono (exp_ennreal_lem h hc hr ρ j c b).le).trans
      (.aux_sym_224 (eventually_mem_nhdsWithin.mono above))))

end AuxNs1711
end aux_sym_4249.AuxNs65
