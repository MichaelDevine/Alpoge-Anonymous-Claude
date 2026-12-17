module
public import Proofs.Measure.MeasureMatrixTendstoEq7
import Proofs.Measure.MeasureIntegrableIntegral56
import Proofs.Measure.MeasureMatrixTendstoEqZero2
import Proofs.Measure.MeasurableMeasureIntegrableLe64
import Proofs.Convex.ConvexMeasurableMeasureLe3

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
private theorem aux_sym_10654 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    (aux_sym_10109.aux_sym_352 x x' ϑ).AuxNs91 Q :=
  ⟨fun b => by cases b <;> simpa [aux_sym_10109.aux_sym_352], fun _ => ⟨true, fun _ => by simp [aux_sym_10109.aux_sym_352]⟩⟩

include r in
private theorem eq_of_matrix_lem_670 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}
    (aux_sym_6589 : matrixDef_298 v) {x : κ → aux_sym_1917 N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) :
    aux_sym_1282 v (fun i => F (x i)) β = J ⟨v, x, β⟩ := by
  rw [← r.deg (⟨v, x, β⟩ : aux_sym_10109 N ρ κ) ⟨hx, aux_sym_6589⟩, aux_eq_lem_11755]

include r h in
private theorem aux_sym_8397 {x : aux_sym_1917 N} (hx : Q x) : (F x).aux_sym_181 = 0 := by
  have aux_sym_6589 : (aux_sym_10109.aux_decl_431 (fun _ : Unit => x) fun _ => 0).AuxNs91 Q :=
    ⟨fun _ => hx, fun j => ⟨j, fun j' => by simp [aux_sym_10109.aux_decl_431]⟩⟩
  have e := h.aux_sym_8186.diag (fun _ : Unit => x) (fun _ => 0) fun _ => hx
  rw [← r.deg _ aux_sym_6589, aux_eq_lem_11755] at e
  simpa [aux_sym_10109.aux_decl_431, matrix_sum_eq_lem_22 r.mass] using e

include r hQ h
theorem aux_lem_28390 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂aux_sym_6440.aux_decl_825 (F x) (F x') := by
  have hm : (aux_sym_6440.aux_decl_825 (F x) (F x')).real Set.univ = 1 := by rw [aux_sym_6440.aux_eq_lem_11026]; exact r.mass
  have i₂ := aux_sym_6440.integrable_lem_50 (F x) (F x')
  calc J (aux_sym_10109.aux_sym_352 x x' ϑ) = aux_sym_1282 (fun _ _ => 1) (fun b => if b = true then F x' else F x)
        (fun b => if b = true then ϑ else 0) := by
        rw [← r.deg _ (aux_sym_10654 hx hx' ϑ), aux_eq_lem_11755]
        congr 1
        funext b
        cases b <;> rfl
    _ = ∫ p, (p.2 + ϑ + max (p.1 - p.2 - ϑ) 0) ∂aux_sym_6440.aux_decl_825 (F x) (F x') := by
        rw [integral_lem_16 r.mass]
        refine integral_congr_ae (.of_forall fun p =>
          show max p.1 (p.2 + ϑ) = p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 from ?_)
        rw [← max_add_add_left]
        congr 1 <;> ring
    _ = _ := by
        have i₁ : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (aux_sym_6440.aux_decl_825 (F x) (F x')) :=
          i₂.add (integrable_const ϑ)
        have i₃ : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (aux_sym_6440.aux_decl_825 (F x) (F x')) :=
          ((((aux_sym_6440.aux_lem_11108 _ _).sub (aux_sym_6440.aux_lem_1879 _ _)).integrable one_le_two).sub
            (integrable_const ϑ)).pos_part
        rw [integral_add i₁ i₃, integral_add i₂ (integrable_const ϑ), integral_const, hm,
          ← aux_sym_6440.integral_eq_lem_87, aux_sym_8397 r h hx', one_smul, zero_add]

private theorem norm_eq_lem_133 {x : aux_sym_1917 N} (hx : Q x) :
    (F x).aux_decl_3 = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine AuxNs4004.eq_of_integral_lem fun ϑ => ?_
  have e := h.pair I x aux_sym_1917.aux_sym_256 ϑ hx hQ.zero hI.aux_lem_25131
  rw [aux_lem_28390 r hQ h hx hQ.zero, hI.norm_eq_lem_45, r.zero, AuxNs4004.integral_eq_lem_110] at e
  linarith

private theorem aux_lem_13596 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (aux_sym_4395 : 0 ≤ ϑ) :
    J (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ = aux_sym_6440.aux_sym_3447 (F x) (F x') ϑ := by
  rw [aux_lem_28390 r hQ h hx hx', aux_sym_6440.aux_sym_9886 _ _ _ aux_sym_4395]
  ring
theorem aux_eq_lem_13720 {x : aux_sym_1917 N} (hx : Q x) (b : ℝ) : aux_sym_3844.aux_sym_6360 ((F x).step b) = auxDef_3573 x.norm b := by
  rw [← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_6440.aux_eq_lem_3850, norm_eq_lem_133 r hQ h hx, AuxNs4004.aux_eq_lem_8694]
theorem aux_eq_zero_lem_937 {x : aux_sym_1917 N} (hx : Q x) (h0 : x ≠ aux_sym_1917.aux_sym_256) (b : ℝ) : (F x).aux_decl_3 {b} = 0 := by
  rw [norm_eq_lem_133 r hQ h hx]
  exact AuxNs4004.aux_eq_zero_lem_2002 (fun e => h0 ((hQ.plus hx).norm_iff_lem.1 e)) b
theorem dist_lem {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ) + (J (aux_sym_10109.aux_sym_352 x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ) + (J (aux_sym_10109.aux_sym_352 x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => (J (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ) + (J (aux_sym_10109.aux_sym_352 x' x ϑ) - ϑ))
      (fun ϑ => aux_sym_6440.aux_sym_3447 (F x) (F x') ϑ + aux_sym_6440.aux_sym_3447 (F x') (F x) ϑ) (Set.Ioi 0) := fun ϑ aux_sym_4395 => by
    simp only [aux_lem_13596 r hQ h hx hx' (le_of_lt aux_sym_4395), aux_lem_13596 r hQ h hx' hx (le_of_lt aux_sym_4395)]
  have i₁ := aux_sym_6440.integrable_lem_15 (F x) (F x')
  have i₂ := aux_sym_6440.integrable_lem_15 (F x') (F x)
  refine ⟨(i₁.add i₂).congr_fun e.symm measurableSet_Ioi, ?_⟩
  have nn : 0 ≤ ∫ ϑ in Set.Ioi 0, (aux_sym_6440.aux_sym_3447 (F x) (F x') ϑ + aux_sym_6440.aux_sym_3447 (F x') (F x) ϑ) :=
    integral_nonneg fun _ => add_nonneg (integral_nonneg fun _ => AuxStruct315.aux_le_lem_9282 _ _)
      (integral_nonneg fun _ => AuxStruct315.aux_le_lem_9282 _ _)
  rw [setIntegral_congr_fun measurableSet_Ioi e, aux_sym_6440.integral_dist_eq_lem_3,
    Real.sq_sqrt (mul_nonneg zero_le_two nn)]
theorem aux_le_lem_8278 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') : J (aux_sym_10109.aux_sym_352 x x' 0) ≤ dist (F x) (F x') := by
  simp only [aux_lem_28390 r hQ h hx hx', zero_add, sub_zero, aux_sym_6440.integral_eq_lem_107]
  exact aux_sym_6440.integral_dist_le_lem_6 (L := M.Sub Unit) r.mass _ _
theorem dist_eq_of_finset_lem {I : Finset N} {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (hc : aux_sym_1917.AuxNs6159 I x x') :
    dist (F x) (F x') = aux_sym_1917.integralFinsetDef I x x' := by
  have sym : aux_sym_1917.integralFinsetDef I x' x = aux_sym_1917.integralFinsetDef I x x' := by
    simp only [aux_sym_1917.integralFinsetDef, ← neg_sub (x.aux_sym_217 I _), neg_sq]
  have e : Set.EqOn (fun ϑ => (J (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ) + (J (aux_sym_10109.aux_sym_352 x' x ϑ) - ϑ))
      (fun ϑ => integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ + integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ)
      (Set.Ioi 0) := fun ϑ _ => by
    simp only [h.pair I x x' ϑ hx hx' hc, h.pair I x' x ϑ hx' hx hc.symm, sym, add_sub_cancel_left]
  have d := (dist_lem r hQ h hx hx').2
  rw [setIntegral_congr_fun measurableSet_Ioi e, AuxNs4004.integral_eq_lem_117] at d
  exact (pow_left_inj₀ dist_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 d
theorem aux_sym_5814 {x : aux_sym_1917 N} (hx : Q x) : (F x).aux_sym_181 = 0 ∧ aux_sym_2804 (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine ⟨aux_sym_8397 r h hx, ?_⟩
  rw [aux_sym_2804, ← r.zero, dist_eq_of_finset_lem r hQ h hx hQ.zero hI.aux_lem_25131, hI.norm_eq_lem_45]
theorem aux_sym_4900 {x : aux_sym_1917 N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.aux_sym_226 ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have h_step_26704 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hs : Q (x.aux_sym_226 ξ) := hQ.scale hx h_step_26704
  have s₁ : x.aux_sym_226 1 = x := funext fun t => by simp [aux_sym_1917.aux_sym_226]
  have c := hI.aux_lem_26652 h_step_26704 one_pos
  have d := hI.norm_eq_lem_123 h_step_26704 one_pos
  rw [s₁] at c d
  refine AuxNs4004.eq_of_dist_nnreal_lem_3 ?_ ?_
  · rw [(aux_sym_5814 r hQ h hs).2, (aux_sym_5814 r hQ h hx).2, (hQ.plus hx).norm_eq_lem_136 h_step_26704]
  · rw [dist_eq_of_finset_lem r hQ h hs hx c, d, (aux_sym_5814 r hQ h hx).2]
theorem tendsto_nhds_lem_47 {I : Type*} (l : Filter I) (Q' : aux_sym_1917 N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' aux_sym_1917.aux_sym_256)
    (M' : I → aux_sym_3844.{0} ℚ) (hM' : ∀ i, (M' i).aux_sym_127 = 1) (F' : ∀ i, aux_sym_1917 N → (M' i).F)
    (h0 : ∀ i, F' i aux_sym_1917.aux_sym_256 = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ), s.AuxNs91 Q' →
      Tendsto (fun i => integralCardDef (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : AuxNs5377 ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => aux_sym_3844.aux_sym_6360 (M := M' i) (w.eval (auxDef_9356 Q' (F' i)))) l
      (𝓝 (aux_sym_3844.aux_sym_6360 (M := M) (w.eval (auxDef_9356 Q' F)))) := by
  refine AuxNs5377.tendsto_nhds_lem_231 l M' (fun i => auxDef_9356 Q' (F' i)) M (auxDef_9356 Q' F) (fun v a => ?_) w
  refine AuxNs4004.tendsto_nhds_of_matrix_lem_15 l M' hM' (fun i (c : {x // Q' x}) => F' i c.1) M r.mass
    (fun c => F c.1) (fun c => c.1 = aux_sym_1917.aux_sym_256) (a₀ := ⟨aux_sym_1917.aux_sym_256, z⟩) rfl
    (fun i c (hc : c.1 = _) => show F' i c.1 = 0 by rw [hc, h0])
    (fun c (hc : c.1 = _) => show F c.1 = 0 by rw [hc, r.zero])
    (fun c hc b => aux_eq_zero_lem_937 r hQ h (le _ c.2) hc b) (fun v a β aux_sym_6589 => ?_) v a
  have t := lim ⟨v, fun k => (a k).1, β⟩ ⟨fun k => (a k).2, aux_sym_6589⟩
  rw [← eq_of_matrix_lem_670 r aux_sym_6589 (fun k => le _ (a k).2) β] at t
  simpa only [aux_eq_lem_11755] using t

private theorem of_matrix_option_lem {aux_sym_6518 : Type} (x x' : aux_sym_6518 → aux_sym_1917 N) (hx : ∀ a, Q (x a))
    (hx' : ∀ a, Q (x' a)) {a₀ : aux_sym_6518} (z : x a₀ = aux_sym_1917.aux_sym_256)
    (z' : ∀ a, x a = aux_sym_1917.aux_sym_256 → x' a = aux_sym_1917.aux_sym_256)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → aux_sym_6518)
      (β : κ → ℝ), matrixDef_298 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (aux_sym_6518 × ℝ)) :
    aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v fun i => (a i).elim ⊤ (auxDef_2234 fun c => F (x' c))) =
      aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v fun i => (a i).elim ⊤ (auxDef_2234 fun c => F (x c))) := by
  refine tendsto_nhds_unique tendsto_const_nhds (AuxNs4004.tendsto_nhds_of_matrix_lem_15 (⊤ : Filter Unit)
    (fun _ => M) (fun _ => r.mass) (fun _ c => F (x' c)) M r.mass (fun c => F (x c))
    (fun c => x c = aux_sym_1917.aux_sym_256) z
    (fun _ c hc => show F (x' c) = 0 by rw [z' c hc, r.zero])
    (fun c hc => show F (x c) = 0 by rw [hc, r.zero])
    (fun c hc b => aux_eq_zero_lem_937 r hQ h (hx c) hc b) (fun v a β aux_sym_6589 => ?_) v a)
  show Tendsto (fun _ => aux_sym_1282 v (fun k => F (x' (a k))) β) ⊤ (𝓝 (aux_sym_1282 v (fun k => F (x (a k))) β))
  rw [eq_of_matrix_lem_670 r aux_sym_6589 (fun k => hx' (a k)), eq_of_matrix_lem_670 r aux_sym_6589 (fun k => hx (a k)), e v a β aux_sym_6589]
  exact tendsto_const_nhds

theorem of_matrix_lem_166 {aux_sym_6518 : Type} (x x' : aux_sym_6518 → aux_sym_1917 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = aux_sym_1917.aux_sym_256 ∧ x' a = aux_sym_1917.aux_sym_256) (z' : ∀ a, x a = aux_sym_1917.aux_sym_256 ↔ x' a = aux_sym_1917.aux_sym_256)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → aux_sym_6518) (β : κ → ℝ),
      matrixDef_298 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → aux_sym_6518) (b : κ → ℝ) :
    aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v fun i => (F (x' (a i))).step (b i)) =
      aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v fun i => (F (x (a i))).step (b i)) := by
  obtain ⟨a₀, h₀, -⟩ := z
  exact of_matrix_option_lem r hQ h x x' hx hx' h₀ (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem aux_lem_7490 : ∃ (M' : aux_sym_3844.{0} ℚ) (F' : aux_sym_1917 N → M'.F), aux_sym_96 Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.aux_sym_995 (aux_decl_694 Q F') ι = Set.univ := by
  classical
  let φ := aux_sym_3844.aux_decl_926 (M.auxDef_11972 (aux_decl_694 Q F)) (aux_sym_3844.aux_lem_20558 Unit)
  have mem : ∀ x, Q x → F x ∈ Set.range φ := fun x hx => by
    rw [aux_sym_3844.aux_eq_lem_15461]
    exact fun a => aux_sym_3844.aux_sym_7752 (.gen ⟨x, a, hx, rfl⟩)
  let F' : aux_sym_1917 N → (M.gen (aux_decl_694 Q F)).F := fun x => if hx : Q x then (mem x hx).choose else 0
  have hF' : ∀ x, Q x → φ (F' x) = F x := fun x hx => by
    simpa only [F', hx, ↓reduceDIte] using (mem x hx).choose_spec
  refine ⟨_, F', ⟨aux_sym_3844.aux_lem_20558.aux_sym_127.symm.trans r.mass, ?_, fun s hs => ?_⟩, fun ι _ => ?_⟩
  · refine (aux_sym_3844.aux_lem_16599 _ _).injective (?_ : φ (F' aux_sym_1917.aux_sym_256) = φ 0)
    exact (hF' _ hQ.zero).trans (r.zero.trans (aux_sym_3844.aux_eq_zero_lem_1355 _ _).symm)
  · rw [← r.deg s hs, aux_eq_lem_11755, aux_eq_lem_11755,
      ← AuxNs4004.eq_of_matrix_lem_473 aux_sym_3844.aux_lem_20558 s.v (fun i => F' (s.x i)) s.β]
    exact congrArg (aux_sym_1282 s.v · s.β) (funext fun i => hF' _ (hs.1 i))
  · refine Set.eq_univ_of_univ_subset ?_
    rw [← aux_sym_3844.aux_eq_lem_15176 (𝒰 := aux_decl_694 Q F) (ι := ι)]
    refine aux_sym_3844.aux_sym_995.mono fun U hU => aux_sym_3844.aux_sym_7752 (.gen ?_)
    obtain ⟨x, a, hx, e⟩ := hU
    refine ⟨x, a, hx, aux_sym_3844.aux_lem_20558.aux_injective_lem_2 ?_⟩
    rw [e, ← hF' x hx, aux_sym_3844.aux_eq_lem_13902]
theorem aux_lem_23046 (gen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (aux_decl_694 Q F) ι = Set.univ) :
    ∃ a : AuxStruct26.AuxStruct247 (aux_sym_4202 N) M.toAuxStruct26,
      (∀ g ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) ((a.hom g).app ι S) = aux_sym_3844.aux_sym_6360 S) ∧
      ∀ (g : aux_sym_4202 N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (aux_sym_4202 N) ({x // Q x} × ℝ) :=
    { smul := fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have aux_sym_4391 : Set.range (auxDef_9356 Q F) = aux_decl_694 Q F := Set.ext fun U =>
    ⟨fun ⟨p, e⟩ => ⟨p.1.1, p.2, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨b, hb⟩ := aux_sym_3844.aux_lem_23046 (G := aux_sym_4202 N) M (auxDef_9356 Q F)
      (fun ι _ => by rw [aux_sym_4391]; exact gen ι) (by
    intro g ι κ _ _ a t
    rw [← aux_sym_3844.i_sup_eq_of_matrix_lem_4, ← aux_sym_3844.i_sup_eq_of_matrix_lem_4]
    exact (of_matrix_option_lem r hQ h (fun c : {x // Q x} => c.1) (fun c => c.1.move g.1)
      (fun c => c.2) (fun c => hQ.move c.2 g.2) (a₀ := ⟨aux_sym_1917.aux_sym_256, hQ.zero⟩) rfl
      (fun c (hc : c.1 = _) => show c.1.move g.1 = _ by rw [hc, aux_sym_1917.aux_sym_10017])
      (fun v a' β aux_sym_6589 => h.aux_sym_8186.move ⟨v, fun i => (a' i).1, β⟩ g.1 ⟨fun i => (a' i).2, aux_sym_6589⟩ g.2)
      t a).symm)
  exact ⟨b.toAuxStruct247, b.aux_sym_6360, fun g x c hx => hb g (⟨x, hx⟩, c)⟩
end aux_sym_96

end aux_sym_4249
