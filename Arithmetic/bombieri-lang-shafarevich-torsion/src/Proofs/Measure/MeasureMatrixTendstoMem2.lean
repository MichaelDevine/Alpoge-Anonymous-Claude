module

public import Proofs.Measure.MeasureIntegrableMatrixNonempty
import Proofs.Measure.MeasurableMeasureIntegrable36
import Proofs.Matrix.MatrixTendstoNhdsEq2
import Proofs.Measure.MeasureIntegralFilterEq6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [AuxClass N] [DecidableEq N] {Q : aux_sym_1917 N → Prop} {J f : auxDef_6965 N} {Δ : ℕ → auxDef_6965 N}

namespace AuxNs5217
variable (R : AuxNs5217 Q f)
variable (hQ : AuxNs3830 Q) (hf : AuxNs263 Q f) (hp : finsetDef_222 Q f) {x : aux_sym_1917 N}

include hQ in
private theorem aux_sym_2712 : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
include hQ in
private theorem aux_sym_7785 (hx : Q x) (β t : ℝ) : R.expDef_6 x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.aux_sym_2712 hQ) (R.T.aux_sym_7336 _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))

include hQ hf hp
theorem aux_lem_3740 (hx : Q x) (β : ℝ) : Antitone (R.expDef_6 x β) := fun t _ h =>
  le_inf inf_le_left (R.aux_le_lem_6798 hQ hf hp hx (Real.exp_pos t) (Real.exp_le_exp.2 h) β)
private theorem aux_lem_12461 (hx : Q x) (β : ℝ) : R.T.AuxNs4482 (Set.range (R.expDef_6 x β)) (R.aux_sym_7026 x β) :=
  (aux_sym_223.tendsto_nhds_lem_95 (R.aux_sym_7785 hQ hx β) (R.aux_lem_3740 hQ hf hp hx β)).1
private theorem aux_mem_lem_377 (hx : Q x) (β : ℝ) : R.aux_sym_7026 x β ∈ R.T.C Unit := (R.aux_lem_12461 hQ hf hp hx β).1
private theorem aux_le_lem_8291 (hx : Q x) (β t : ℝ) : R.aux_sym_7026 x β ≤ R.expDef_6 x β t := (R.aux_lem_12461 hQ hf hp hx β).2.1 _ ⟨t, rfl⟩
private theorem filter_lem_12 (hx : Q x) (β φ : ℝ) :
    R.T.toAuxStruct318.aux_sym_7087 atTop (R.expDef_6 x β) fun _ => R.T.aux_sym_3054 φ (R.aux_sym_7026 x β) :=
  (aux_sym_223.tendsto_nhds_lem_95 (R.aux_sym_7785 hQ hx β) (R.aux_lem_3740 hQ hf hp hx β)).2 φ
private theorem norm_eq_lem_77 (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.aux_sym_3447 (R.aux_sym_7026 x β) φ = φ * auxDef_3573 x.norm β := by
  refine tendsto_nhds_unique
    (aux_sym_223.tendsto_nhds_of_filter_lem_11 (R.aux_mem_lem_377 hQ hf hp hx β) (R.aux_le_lem_8291 hQ hf hp hx β) (R.filter_lem_12 hQ hf hp hx β φ))
    (((tendsto_nhds_lem_280 x.norm β hφ).comp Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [expDef_6, R.norm_eq_lem_129 hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ, (hQ.plus hx).norm_eq_lem_136 (Real.exp_pos t),
    Function.comp_apply]
theorem aux_lem_23654 (hx : Q x) (β : ℝ) :
    R.T.AuxNs94 (R.aux_sym_7026 x β) ∧ R.T.aux_sym_332 (R.aux_sym_7026 x β) = auxDef_3573 x.norm β := by
  have rk : R.T.aux_sym_332 (R.aux_sym_7026 x β) = auxDef_3573 x.norm β := (R.norm_eq_lem_77 hQ hf hp hx β zero_le_one).trans (one_mul _)
  have ho : R.aux_sym_7026 x β ≤ R.T.o.pow Unit := (R.aux_le_lem_8291 hQ hf hp hx β 0).trans (inf_le_left.trans (AuxStruct26.Sub.aux_eq_lem_16223 _).ge)
  exact ⟨(aux_sym_223.aux_iff_lem_1072 (R.aux_mem_lem_377 hQ hf hp hx β) ho).2 fun φ hφ => rk ▸ R.norm_eq_lem_77 hQ hf hp hx β hφ, rk⟩
theorem aux_lem_6630 (hx : Q x) : Antitone (R.aux_sym_7026 x) := fun β β' h => by
  refine (R.aux_lem_12461 hQ hf hp hx β).2.2 _ (R.aux_mem_lem_377 hQ hf hp hx β') ?_
  rintro _ ⟨t, rfl⟩
  exact (R.aux_le_lem_8291 hQ hf hp hx β' t).trans (inf_le_inf_left _ (aux_sym_223.aux_sym_9837
    (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t)))))
set_option linter.unusedVariables false in
theorem aux_eq_lem_13805 (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.aux_sym_7026 (x.aux_sym_226 ξ) (ξ * β) = R.aux_sym_7026 x β := by
  have e : R.expDef_6 (x.aux_sym_226 ξ) (ξ * β) = R.expDef_6 x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [expDef_6, Function.comp_apply, Real.exp_add, Real.exp_log hξ, aux_sym_1917.aux_eq_lem_7332, mul_assoc]
  rw [aux_sym_7026, aux_sym_7026, e, (add_right_surjective _).range_comp]
theorem aux_lem_24775 (β : ℝ) : R.aux_sym_7026 aux_sym_1917.aux_sym_256 β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨pure, rk⟩ := R.aux_lem_23654 hQ hf hp hQ.zero β
  rw [(hQ.plus hQ.zero).norm_iff_lem.2 rfl, aux_le_lem_5403] at rk
  split_ifs with h
  · rw [ite_eq_left h] at rk
    refine (pure.aux_eq_lem_154 aux_sym_223.aux_lem_29874.1 pure.2.1 ?_).trans (AuxStruct26.Sub.aux_eq_lem_16223 _)
    rw [aux_sym_223.aux_lem_29874.2, rk, Fintype.card_unit, Nat.cast_one]
  · rw [ite_eq_right h] at rk
    exact (aux_sym_223.aux_lem_25738.1.aux_eq_lem_154 pure bot_le (rk.trans aux_sym_223.aux_lem_25738.2.symm).le).symm
theorem aux_lem_27219 (hx : Q x) : R.T.AuxNs1647 (Set.range fun β => R.T.aux_sym_9569 (-β) (R.aux_sym_7026 x β)) (R.U x) := by
  have hC := R.mem x hx
  have rk := fun β => (R.aux_lem_23654 hQ hf hp hx β).2
  obtain ⟨n, hn, sup, aux_sym_10069⟩ := aux_sym_223.integral_card_lt_of_integrable_lem (fun β => (R.aux_lem_23654 hQ hf hp hx β).1)
    (R.aux_lem_6630 hQ hf hp hx) (by simpa only [rk, Fintype.card_unit, Nat.cast_one] using integrable_lt_lem_2 _)
  simp only [rk, Fintype.card_unit, Nat.cast_one, integral_eq_zero_lem_8] at aux_sym_10069
  obtain ⟨-, -, h_step_8486⟩ := R.aux_eq_zero_lem_1985 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hx
  have le : n ≤ R.U x := sup.2.2 _ hC <| by
    rintro _ ⟨β, rfl⟩
    have h : R.aux_sym_7026 x β ≤ R.T.aux_sym_9569 β (R.U x) := by
      simpa only [Real.exp_zero, one_mul, aux_sym_1917.aux_eq_lem_15952] using (R.aux_le_lem_8291 hQ hf hp hx β 0).trans inf_le_right
    have := (aux_sym_223.aux_sym_4375 (-β) (R.aux_mem_lem_377 hQ hf hp hx β) (R.T.aux_sym_7336 _ _ hC)).2 h
    rwa [← aux_sym_223.aux_lem_19528 _ _ hC, neg_add_cancel, aux_sym_223.aux_eq_lem_845 hC] at this
  exact aux_sym_223.aux_eq_lem_8624 hn (R.aux_mem_lem_628 hx) le (h_step_8486.trans aux_sym_10069.symm).le ▸ sup
theorem aux_eq_lem_8881 (a : R.T.AuxStruct247 (aux_sym_4202 N)) (ha : ∀ (g : aux_sym_4202 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : aux_sym_4202 N) (hx : Q x) (β : ℝ) : a.app g (R.aux_sym_7026 x β) = R.aux_sym_7026 (x.move g.1) β := by
  have e : ∀ t, a.app g (R.expDef_6 x β t) = R.expDef_6 (x.move g.1) β t := fun t => by
    have hs := hQ.scale hx (Real.exp_pos t)
    have ho := a.o g Unit
    rw [AuxStruct26.Sub.aux_eq_lem_16223] at ho
    rw [expDef_6, a.aux_decl_208 g (R.aux_sym_2712 hQ) (R.T.aux_sym_7336 _ _ (R.mem _ hs)), ho, a.aux_sym_9569 g _ _ (R.mem _ hs), ha g _ hs,
      aux_sym_1917.aux_lem_23914, expDef_6]
  have := a.aux_lem_1380 g (Set.forall_mem_range.2 (R.aux_sym_7785 hQ hx β)) (R.aux_lem_12461 hQ hf hp hx β)
  rw [← Set.range_comp, show a.app g ∘ R.expDef_6 x β = _ from funext e] at this
  exact this.aux_lem_392 (R.aux_lem_12461 hQ hf hp (hQ.move hx g.2) β)
private theorem tendsto_nhds_of_matrix_lem_14 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → aux_sym_1917 N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.aux_sym_3447 (AuxStruct26.Sub.aux_decl_369 v fun i => R.expDef_6 (y i) (b i) t) φ) atTop
      (𝓝 (R.T.aux_sym_3447 (AuxStruct26.Sub.aux_decl_369 v fun i => R.aux_sym_7026 (y i) (b i)) φ)) :=
  aux_sym_223.tendsto_nhds_of_filter_lem_11 (aux_sym_223.mem_of_matrix_lem_32 v fun i => R.aux_mem_lem_377 hQ hf hp (hy i) _)
    (fun t => Finset.sup_mono_fun fun i _ => AuxStruct26.Sub.aux_lem_25864 _ (R.aux_le_lem_8291 hQ hf hp (hy i) _ t))
    (aux_sym_223.of_matrix_filter_lem v fun i => R.filter_lem_12 hQ hf hp (hy i) _ φ)
set_option linter.unusedVariables false in
theorem of_matrix_lem_10 {aux_sym_6518 : Type} (x x' : aux_sym_6518 → aux_sym_1917 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = aux_sym_1917.aux_sym_256 ∧ x' a = aux_sym_1917.aux_sym_256) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → aux_sym_6518) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → matrixDef_298 v → f ⟨v, fun i => (x' (a i)).aux_sym_226 (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).aux_sym_226 (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → aux_sym_6518) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.aux_sym_3447 (AuxStruct26.Sub.aux_decl_369 v fun i => R.aux_sym_7026 (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.aux_sym_3447 (AuxStruct26.Sub.aux_decl_369 v fun i => R.aux_sym_7026 (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  refine tendsto_nhds_unique (R.tendsto_nhds_of_matrix_lem_14 hQ hf hp v (fun i => hx' (a i)) _ _)
    (((R.tendsto_nhds_of_matrix_lem_14 hQ hf hp v (fun i => hx (a i)) _ _).const_mul c).congr fun t => ?_)
  let y (x : aux_sym_6518 → aux_sym_1917 N) (p : aux_sym_6518 × Set.Ioi (0 : ℝ)) : aux_sym_1917 N := (x p.1).aux_sym_226 p.2
  let U (p : (aux_sym_6518 × Set.Ioi (0 : ℝ)) × ℝ) := R.T.aux_sym_9569 p.2 (R.U (y x p.1))
  let U' (p : (aux_sym_6518 × Set.Ioi (0 : ℝ)) × ℝ) := R.T.aux_sym_9569 (c * p.2) (R.U (y x' p.1))
  have hy : ∀ p, Q (y x p) := fun p => hQ.scale (hx _) p.2.2
  have hy' : ∀ p, Q (y x' p) := fun p => hQ.scale (hx' _) p.2.2
  let p₀ : aux_sym_6518 × Set.Ioi (0 : ℝ) := (a₀, ⟨1, one_pos⟩)
  have z : y x p₀ = aux_sym_1917.aux_sym_256 ∧ y x' p₀ = aux_sym_1917.aux_sym_256 := by simp only [y, p₀, aux_sym_1917.aux_eq_lem_15952, h₀, h₀', and_self]
  have ho := R.aux_sym_2712 hQ
  obtain ⟨B, hB⟩ := aux_sym_8988.aux_lem_5412.{0} (R := ℤ) (p₀, φ) ρ
  obtain ⟨E, hE⟩ := aux_sym_8988.eval_eq_of_matrix_lem.{0} v (fun i => (aux_sym_8988.gen (p₀, 0)).aux_sym_7234 1
    (.gen ((a i, ⟨Real.exp t, Real.exp_pos t⟩), Real.exp t * b i))) B
  have key := (aux_sym_8988.aux_eq_lem_13753 R.T.toAuxStruct262 R.T.toAuxStruct262 U U' (fun p => aux_sym_223.aux_mem_lem_1060 _ (R.aux_mem_lem_628 (hy _)))
    (fun p => aux_sym_223.aux_mem_lem_1060 _ (R.aux_mem_lem_628 (hy' _))) ⟨c, hc.le⟩
    (fun v α aux_sym_6589 => R.of_matrix_lem_351 hQ (y x) (y x') hy hy' ⟨p₀, z⟩ c
      (fun v a β aux_sym_6589 => e v (fun i => (a i).1) (fun i => (a i).2) β (fun i => (a i).2.2) aux_sym_6589) hc v aux_sym_6589
      (fun i => (α i).1) fun i => (α i).2) E B).2
  simp only [hE, hB, aux_sym_8988.eval, AuxStruct318.aux_eq_lem_15046, U, U', z.1, z.2, R.U_zero, mul_zero, aux_sym_223.aux_eq_lem_845 ho,
    AuxStruct26.Sub.aux_lem_27450, ← aux_sym_223.aux_lem_31648 _ ho, mul_left_comm c] at key
  simp only [aux_sym_223.aux_sym_3447, expDef_6]
  rw [key, ENNReal.toReal_mul]
  rfl
end AuxNs5217

end aux_sym_4249
