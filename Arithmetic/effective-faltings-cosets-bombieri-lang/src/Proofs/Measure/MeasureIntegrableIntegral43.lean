module

public import Proofs.Measure.MeasureMatrixTendstoEq3
import Proofs.Measure.MeasureIntegrableIntegral2
import Proofs.Measure.MeasureMatrixTendstoEqZero
import Proofs.Measure.MeasurableMeasureIntegrableLe13
import Proofs.Convex.ConvexMeasurableMeasureEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [AuxClass N] [DecidableEq N]

namespace aux_sym_96
variable {Q : aux_sym_1917 N → Prop} {J : auxDef_6965 N} {Δ : ℕ → auxDef_6965 N} {M : aux_sym_3844.{0} ℚ} {F : aux_sym_1917 N → M.F}
  (r : aux_sym_96 Q J M F) (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ)

omit [DecidableEq N] in
private theorem aux_sym_10654 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (aux_sym_10109.aux_sym_352 x x' ϑ).AuxNs91 Q :=
  ⟨fun b => by cases b <;> assumption, fun _ => ⟨true, fun _ => rfl⟩⟩

include r in
private theorem eq_of_matrix_lem_670 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (aux_sym_6589 : matrixDef_298 v)
    {x : κ → aux_sym_1917 N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) : aux_sym_1282 v (fun i => F (x i)) β = J ⟨v, x, β⟩ :=
  (aux_eq_lem_11755 F ⟨v, x, β⟩).symm.trans (r.deg _ ⟨hx, aux_sym_6589⟩)

include r h in
private theorem aux_sym_8397 {x : aux_sym_1917 N} (hx : Q x) : (F x).aux_sym_181 = 0 := by
  have deg := r.eq_of_matrix_lem_670 (v := (1 : Matrix Unit Unit ℤ)) (fun j => ⟨j, fun _ => rfl⟩) (x := fun _ => x) (fun _ => hx) 0
  have diag := h.aux_sym_8186.diag (fun _ : Unit => x) 0 fun _ => hx
  rw [matrix_sum_eq_lem_22 r.mass] at deg
  simpa using deg.trans diag

include r hQ h
theorem aux_lem_28390 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂aux_sym_6440.aux_decl_825 (F x) (F x') := by
  have snd := aux_sym_6440.integrable_lem_50 (F x) (F x')
  have aux_sym_3663 : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (aux_sym_6440.aux_decl_825 (F x) (F x')) := snd.add (integrable_const ϑ)
  have aux_sym_5624 : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (aux_sym_6440.aux_decl_825 (F x) (F x')) :=
    AuxNs3710.integrable_lem_31 ((aux_sym_6440.integrable_lem_87 (F x) (F x')).sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have deg : J (aux_sym_10109.aux_sym_352 x x' ϑ) = ∫ p, max p.1 (p.2 + ϑ) ∂aux_sym_6440.aux_decl_825 (F x) (F x') := by
    rw [← r.deg _ (aux_sym_10654 hx hx' ϑ), aux_eq_lem_11755, ← integral_lem_16 r.mass]
    simp only [aux_sym_10109.aux_sym_352, apply_ite F]
  simp only [deg, split]
  rw [integral_add aux_sym_3663 aux_sym_5624, integral_add snd (integrable_const ϑ), ← aux_sym_6440.integral_eq_lem_87, r.aux_sym_8397 h hx',
    integral_const, aux_sym_6440.aux_eq_lem_11026, aux_sym_3844.aux_sym_10508, r.mass, one_smul, zero_add]

private theorem norm_eq_lem_133 {x : aux_sym_1917 N} (hx : Q x) :
    (F x).aux_decl_3 = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine AuxNs4004.eq_of_integral_lem fun ϑ => add_left_cancel (a := ϑ) ?_
  rw [← AuxNs4004.integral_eq_lem_110, ← r.zero, ← r.aux_lem_28390 hQ h hx hQ.zero, h.pair I _ _ ϑ hx hQ.zero hI.aux_lem_25131,
    hI.norm_eq_lem_45]

theorem aux_eq_lem_13720 {x : aux_sym_1917 N} (hx : Q x) (b : ℝ) : aux_sym_3844.aux_sym_6360 ((F x).step b) = auxDef_3573 x.norm b := by
  rw [← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_6440.aux_eq_lem_3850, r.norm_eq_lem_133 hQ h hx, AuxNs4004.aux_eq_lem_8694]
theorem aux_eq_zero_lem_937 {x : aux_sym_1917 N} (hx : Q x) (h0 : x ≠ aux_sym_1917.aux_sym_256) (b : ℝ) : (F x).aux_decl_3 {b} = 0 := by
  rw [r.norm_eq_lem_133 hQ h hx, AuxNs4004.aux_eq_zero_lem_2002 (mt (hQ.plus hx).norm_iff_lem.1 h0)]

private theorem aux_lem_13596 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (aux_sym_4395 : 0 ≤ ϑ) :
    J (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ = aux_sym_6440.aux_sym_3447 (F x) (F x') ϑ := by
  rw [r.aux_lem_28390 hQ h hx hx', aux_sym_6440.aux_sym_9886 _ _ _ aux_sym_4395, add_sub_cancel_left]

theorem dist_lem {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ) + (J (aux_sym_10109.aux_sym_352 x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ) + (J (aux_sym_10109.aux_sym_352 x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => aux_sym_6440.aux_sym_3447 (F x) (F x') ϑ + aux_sym_6440.aux_sym_3447 (F x') (F x) ϑ)
      (fun ϑ => (J (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ) + (J (aux_sym_10109.aux_sym_352 x' x ϑ) - ϑ)) (Set.Ioi 0) := fun ϑ aux_sym_4395 => by
    simp only [r.aux_lem_13596 hQ h hx hx' (le_of_lt aux_sym_4395), r.aux_lem_13596 hQ h hx' hx (le_of_lt aux_sym_4395)]
  refine ⟨((aux_sym_6440.integrable_lem_15 _ _).add (aux_sym_6440.integrable_lem_15 _ _)).congr_fun e measurableSet_Ioi, ?_⟩
  have pos : ∀ (y y' : M.F) ϑ, 0 ≤ aux_sym_6440.aux_sym_3447 y y' ϑ := fun _ _ _ => integral_nonneg fun _ => AuxStruct315.aux_le_lem_9282 _ _
  rw [← setIntegral_congr_fun measurableSet_Ioi e, aux_sym_6440.integral_dist_eq_lem_3,
    Real.sq_sqrt (mul_nonneg two_pos.le (integral_nonneg fun _ => add_nonneg (pos ..) (pos ..)))]
theorem aux_le_lem_8278 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') : J (aux_sym_10109.aux_sym_352 x x' 0) ≤ dist (F x) (F x') := by
  have e := r.aux_lem_13596 hQ h hx hx' le_rfl
  simp only [sub_zero, aux_sym_6440.aux_sym_3447] at e
  exact e.trans_le (aux_sym_6440.integral_dist_le_lem_6 (L := M.Sub Unit) r.mass _ _)
theorem dist_eq_of_finset_lem {I : Finset N} {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (hc : aux_sym_1917.AuxNs6159 I x x') :
    dist (F x) (F x') = aux_sym_1917.integralFinsetDef I x x' := by
  have comm : aux_sym_1917.integralFinsetDef I x' x = aux_sym_1917.integralFinsetDef I x x' := by
    simp only [aux_sym_1917.integralFinsetDef, sub_sq_comm (x.aux_sym_217 I _)]
  have sq := (r.dist_lem hQ h hx hx').2
  simp only [h.pair I _ _ _ hx hx' hc, h.pair I _ _ _ hx' hx hc.symm, add_sub_cancel_left, comm,
    AuxNs4004.integral_eq_lem_117] at sq
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 sq
theorem aux_sym_5814 {x : aux_sym_1917 N} (hx : Q x) : (F x).aux_sym_181 = 0 ∧ aux_sym_2804 (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨r.aux_sym_8397 h hx, by rw [aux_sym_2804, ← r.zero, r.dist_eq_of_finset_lem hQ h hx hQ.zero hI.aux_lem_25131, hI.norm_eq_lem_45]⟩
theorem aux_sym_4900 {x : aux_sym_1917 N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.aux_sym_226 ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.aux_lem_26652 pos one_pos
  have aux_sym_6434 := hI.norm_eq_lem_123 pos one_pos
  rw [aux_sym_1917.aux_eq_lem_15952] at chain aux_sym_6434
  refine AuxNs4004.eq_of_dist_nnreal_lem_3 ?_ ?_
  · rw [(r.aux_sym_5814 hQ h (hQ.scale hx pos)).2, (r.aux_sym_5814 hQ h hx).2, (hQ.plus hx).norm_eq_lem_136 pos]
  · rw [r.dist_eq_of_finset_lem hQ h (hQ.scale hx pos) hx chain, aux_sym_6434, (r.aux_sym_5814 hQ h hx).2]
theorem tendsto_nhds_lem_47 {I : Type*} (l : Filter I) (Q' : aux_sym_1917 N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' aux_sym_1917.aux_sym_256)
    (M' : I → aux_sym_3844.{0} ℚ) (hM' : ∀ i, (M' i).aux_sym_127 = 1) (F' : ∀ i, aux_sym_1917 N → (M' i).F)
    (h0 : ∀ i, F' i aux_sym_1917.aux_sym_256 = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ), s.AuxNs91 Q' →
      Tendsto (fun i => integralCardDef (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : AuxNs5377 ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => aux_sym_3844.aux_sym_6360 (M := M' i) (w.eval (auxDef_9356 Q' (F' i)))) l
      (𝓝 (aux_sym_3844.aux_sym_6360 (M := M) (w.eval (auxDef_9356 Q' F)))) := by
  refine AuxNs5377.tendsto_nhds_lem_231 l M' _ M _ (fun v a => ?_) w
  refine AuxNs4004.tendsto_nhds_of_matrix_lem_15 l M' hM' (fun i (x : {x // Q' x}) => F' i x.1) M r.mass (fun x => F x.1)
    (fun x => x.1 = aux_sym_1917.aux_sym_256) (a₀ := ⟨_, z⟩) rfl (fun i x hx => by rw [hx, h0]) (fun x hx => by rw [hx, r.zero])
    (fun x hx => r.aux_eq_zero_lem_937 hQ h (le _ x.2) hx) (fun v c β aux_sym_6589 => ?_) v a
  rw [r.eq_of_matrix_lem_670 aux_sym_6589 fun k => le _ (c k).2]
  simpa only [aux_eq_lem_11755] using lim ⟨v, fun k => (c k).1, β⟩ ⟨fun k => (c k).2, aux_sym_6589⟩

private theorem of_matrix_option_lem {aux_sym_6518 : Type} (x x' : aux_sym_6518 → aux_sym_1917 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    {a₀ : aux_sym_6518} (z : x a₀ = aux_sym_1917.aux_sym_256) (z' : ∀ a, x a = aux_sym_1917.aux_sym_256 → x' a = aux_sym_1917.aux_sym_256)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → aux_sym_6518) (β : κ → ℝ),
      matrixDef_298 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (aux_sym_6518 × ℝ)) :
    aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v fun i => (a i).elim ⊤ (auxDef_2234 fun c => F (x' c))) =
      aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v fun i => (a i).elim ⊤ (auxDef_2234 fun c => F (x c))) := by
  refine tendsto_const_nhds_iff.1 (AuxNs4004.tendsto_nhds_of_matrix_lem_15 (⊤ : Filter Unit) (fun _ => M) (fun _ => r.mass)
    (fun _ c => F (x' c)) M r.mass (fun c => F (x c)) (fun c => x c = aux_sym_1917.aux_sym_256) z
    (fun _ c hc => by rw [z' c hc, r.zero]) (fun c hc => by rw [hc, r.zero])
    (fun c hc => r.aux_eq_zero_lem_937 hQ h (hx c) hc) (fun w c β hw => ?_) v a)
  rw [r.eq_of_matrix_lem_670 hw fun k => hx (c k), r.eq_of_matrix_lem_670 hw fun k => hx' (c k), e w c β hw]
  exact tendsto_const_nhds
theorem of_matrix_lem_166 {aux_sym_6518 : Type} (x x' : aux_sym_6518 → aux_sym_1917 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = aux_sym_1917.aux_sym_256 ∧ x' a = aux_sym_1917.aux_sym_256) (z' : ∀ a, x a = aux_sym_1917.aux_sym_256 ↔ x' a = aux_sym_1917.aux_sym_256)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → aux_sym_6518) (β : κ → ℝ),
      matrixDef_298 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → aux_sym_6518) (b : κ → ℝ) :
    aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v fun i => (F (x' (a i))).step (b i)) =
      aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v fun i => (F (x (a i))).step (b i)) :=
  r.of_matrix_option_lem hQ h x x' hx hx' z.choose_spec.1 (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem aux_lem_7490 : ∃ (M' : aux_sym_3844.{0} ℚ) (F' : aux_sym_1917 N → M'.F), aux_sym_96 Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.aux_sym_995 (aux_decl_694 Q F') ι = Set.univ := by
  have aux_sym_10934 := aux_sym_3844.aux_lem_20558 (M := M) (𝒰 := aux_decl_694 Q F)
  have lift : ∀ x, ∃ y, Q x → aux_sym_3844.aux_decl_926 (M.auxDef_11972 (aux_decl_694 Q F)) (aux_sym_10934 Unit) y = F x := fun x => by
    by_cases hx : Q x
    · obtain ⟨y, hy⟩ := aux_sym_3844.aux_eq_lem_15461.ge fun a =>
        aux_sym_3844.aux_sym_7752 (𝒰 := aux_decl_694 Q F) (.gen ⟨x, a, hx, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose F' hF' using lift
  have step : ∀ x a, Q x → (M.auxDef_11972 (aux_decl_694 Q F)).app Unit ((F' x).step a) = (F x).step a := fun x a hx => by
    rw [← hF' x hx, aux_sym_3844.aux_eq_lem_13902]
  refine ⟨M.gen (aux_decl_694 Q F), F', ⟨r.mass, (aux_sym_3844.aux_lem_16599 _ (aux_sym_10934 Unit)).injective ?_, fun s hs => ?_⟩,
    fun ι _ => ?_⟩
  · rw [hF' _ hQ.zero, r.zero, aux_sym_3844.aux_eq_zero_lem_1355]
  · rw [← r.deg s hs, aux_eq_lem_11755, aux_eq_lem_11755, ← AuxNs4004.eq_of_matrix_lem_473 aux_sym_10934]
    simp only [fun i => hF' _ (hs.1 i)]
  · rw [← aux_sym_3844.aux_eq_lem_15176]
    congr 1
    ext U
    exact ⟨fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, e ▸ step x a hx⟩,
      fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, aux_sym_10934.aux_injective_lem_2 (e.trans (step x a hx).symm)⟩⟩
theorem aux_lem_23046 (gen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (aux_decl_694 Q F) ι = Set.univ) :
    ∃ a : AuxStruct26.AuxStruct247 (aux_sym_4202 N) M.toAuxStruct26,
      (∀ g ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) ((a.hom g).app ι S) = aux_sym_3844.aux_sym_6360 S) ∧
      ∀ (g : aux_sym_4202 N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (aux_sym_4202 N) ({x // Q x} × ℝ) :=
    { smul g p := (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have range : Set.range (auxDef_9356 Q F) = aux_decl_694 Q F :=
    Set.ext fun U => ⟨fun ⟨p, e⟩ => ⟨_, _, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨a, ha⟩ := M.aux_lem_23046 (G := aux_sym_4202 N) (auxDef_9356 Q F) (range ▸ gen) fun g _ _ _ _ c t => by
    rw [← aux_sym_3844.i_sup_eq_of_matrix_lem_4, ← aux_sym_3844.i_sup_eq_of_matrix_lem_4]
    exact (r.of_matrix_option_lem hQ h Subtype.val (fun x : {x // Q x} => x.1.move g.1) Subtype.property
      (fun x => hQ.move x.2 g.2) (a₀ := ⟨_, hQ.zero⟩) rfl (fun x hx => by rw [hx, aux_sym_1917.aux_sym_10017])
      (fun v c β aux_sym_6589 => h.aux_sym_8186.move ⟨v, fun i => (c i).1, β⟩ g.1 ⟨fun i => (c i).2, aux_sym_6589⟩ g.2) t c).symm
  exact ⟨a.toAuxStruct247, a.aux_sym_6360, fun g x b hx => ha g (⟨x, hx⟩, b)⟩
end aux_sym_96

end aux_sym_4249
