module
public import Proofs.Measure.MeasureIntegrableMatrixNonempty2
import Proofs.Measure.MeasurableMeasureIntegrable132
import Proofs.Matrix.MatrixTendstoNhdsEq7
import Proofs.Measure.MeasureIntegralFilterEq12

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

include hQ hf hp
private theorem aux_sym_2712 : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
private theorem aux_sym_7785 (hx : Q x) (β t : ℝ) : R.expDef_6 x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.aux_sym_2712 hQ hf hp) (R.T.aux_sym_7336 _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))
theorem aux_lem_3740 (hx : Q x) (β : ℝ) : Antitone (R.expDef_6 x β) := fun s _ hst =>
  le_inf inf_le_left (R.aux_le_lem_6798 hQ hf hp hx (Real.exp_pos s) (Real.exp_le_exp.2 hst) β)
private theorem aux_sym_7658 (hx : Q x) (β : ℝ) : R.T.AuxNs4482 (Set.range (R.expDef_6 x β)) (R.aux_sym_7026 x β) ∧
    ∀ φ, R.T.toAuxStruct318.aux_sym_7087 atTop (R.expDef_6 x β) fun _ => R.T.aux_sym_3054 φ (R.aux_sym_7026 x β) :=
  aux_sym_223.tendsto_nhds_lem_95 (R.aux_sym_7785 hQ hf hp hx β) (R.aux_lem_3740 hQ hf hp hx β)
private theorem aux_mem_lem_377 (hx : Q x) (β : ℝ) : R.aux_sym_7026 x β ∈ R.T.C Unit := (R.aux_sym_7658 hQ hf hp hx β).1.1
private theorem aux_le_lem_8291 (hx : Q x) (β t : ℝ) : R.aux_sym_7026 x β ≤ R.expDef_6 x β t :=
  (R.aux_sym_7658 hQ hf hp hx β).1.2.1 _ ⟨t, rfl⟩
private theorem norm_eq_lem_77 (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.aux_sym_3447 (R.aux_sym_7026 x β) φ = φ * auxDef_3573 x.norm β := by
  refine tendsto_nhds_unique (aux_sym_223.tendsto_nhds_of_filter_lem_11 (R.aux_mem_lem_377 hQ hf hp hx β) (R.aux_le_lem_8291 hQ hf hp hx β)
    ((R.aux_sym_7658 hQ hf hp hx β).2 φ)) (((tendsto_nhds_lem_280 x.norm β hφ).comp
      Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [Function.comp_apply, expDef_6, R.norm_eq_lem_129 hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ,
    (hQ.plus hx).norm_eq_lem_136 (Real.exp_pos t)]
theorem aux_lem_23654 (hx : Q x) (β : ℝ) :
    R.T.AuxNs94 (R.aux_sym_7026 x β) ∧ R.T.aux_sym_332 (R.aux_sym_7026 x β) = auxDef_3573 x.norm β := by
  have e : R.T.aux_sym_332 (R.aux_sym_7026 x β) = auxDef_3573 x.norm β := (R.norm_eq_lem_77 hQ hf hp hx β zero_le_one).trans
      (one_mul _)
  refine ⟨(aux_sym_223.aux_iff_lem_1072 (R.aux_mem_lem_377 hQ hf hp hx β) ?_).2 fun φ hφ => by
    rw [e, R.norm_eq_lem_77 hQ hf hp hx β hφ], e⟩
  rw [aux_sym_223.aux_eq_lem_16223]
  exact (R.aux_le_lem_8291 hQ hf hp hx β 0).trans inf_le_left
theorem aux_lem_6630 (hx : Q x) : Antitone (R.aux_sym_7026 x) := fun β β' h =>
  (R.aux_sym_7658 hQ hf hp hx β).1.2.2 _ (R.aux_mem_lem_377 hQ hf hp hx β') (by
    rintro _ ⟨t, rfl⟩
    exact (R.aux_le_lem_8291 hQ hf hp hx β' t).trans (inf_le_inf_left _ (aux_sym_223.aux_sym_9837
      (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t))))))
set_option linter.unusedVariables false in
theorem aux_eq_lem_13805 (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.aux_sym_7026 (x.aux_sym_226 ξ) (ξ * β) = R.aux_sym_7026 x β := by
  have e : R.expDef_6 (x.aux_sym_226 ξ) (ξ * β) = R.expDef_6 x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [Function.comp_apply, expDef_6, aux_sym_1917.aux_eq_lem_7332, Real.exp_add, Real.exp_log hξ,
        mul_assoc]
  simp only [aux_sym_7026, e, (add_right_surjective (Real.log ξ)).range_comp]
theorem aux_lem_24775 (β : ℝ) : R.aux_sym_7026 aux_sym_1917.aux_sym_256 β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨hP, hr⟩ := R.aux_lem_23654 hQ hf hp hQ.zero β
  rw [aux_sym_1917.norm_eq_zero_lem_5, aux_le_lem_5403] at hr
  split_ifs at hr ⊢
  · refine (hP.aux_eq_lem_154 aux_sym_223.aux_lem_29874.1 ?_ ?_).trans (aux_sym_223.aux_eq_lem_16223 _)
    · rw [aux_sym_223.aux_eq_lem_16223]; exact (R.aux_le_lem_8291 hQ hf hp hQ.zero β 0).trans inf_le_left
    · rw [hr, aux_sym_223.aux_lem_29874.2]; simp
  · exact (aux_sym_223.aux_lem_25738.1.aux_eq_lem_154 hP bot_le (by rw [hr, aux_sym_223.aux_lem_25738.2])).symm
theorem aux_lem_27219 (hx : Q x) : R.T.AuxNs1647 (Set.range fun β => R.T.aux_sym_9569 (-β) (R.aux_sym_7026 x β)) (R.U x) := by
  have hr := R.aux_lem_23654 hQ hf hp hx
  have hi : ∀ b, R.T.aux_sym_332 (R.aux_sym_7026 x b) - (if b < 0 then (Fintype.card Unit : ℝ) else 0) =
      auxDef_3573 x.norm b - if b < 0 then 1 else 0 := fun b => by simp [(hr b).2]
  obtain ⟨n, hn, hs, aux_sym_6589⟩ := aux_sym_223.integral_card_lt_of_integrable_lem (fun b => (hr b).1) (R.aux_lem_6630 hQ hf hp hx)
    ((integrable_lt_lem_2 x.norm).congr (.of_forall fun b => (hi b).symm))
  have hU := R.mem x hx
  have le : n ≤ R.U x := hs.2.2 _ hU (by
    rintro _ ⟨b, rfl⟩
    have h1 : R.aux_sym_7026 x b ≤ R.T.aux_sym_9569 b (R.U x) := by
      simpa [expDef_6, aux_sym_1917.aux_eq_lem_15952] using (R.aux_le_lem_8291 hQ hf hp hx b 0).trans inf_le_right
    calc R.T.aux_sym_9569 (-b) (R.aux_sym_7026 x b) ≤ R.T.aux_sym_9569 (-b) (R.T.aux_sym_9569 b (R.U x)) :=
          (aux_sym_223.aux_sym_4375 _ (R.aux_mem_lem_377 hQ hf hp hx b) (R.T.aux_sym_7336 _ _ hU)).2 h1
      _ = R.U x := by rw [← aux_sym_223.aux_lem_19528 _ _ hU, neg_add_cancel, aux_sym_223.aux_eq_lem_845 hU])
  have h0 := (R.aux_eq_zero_lem_1985 hQ hf (fun I y y' ϑ h h' h'' => (hp I y y' ϑ h h' h'').le)
      hx).choose_spec.2
  have aux_sym_10642 : R.T.toAuxStruct262.aux_sym_10069 n = 0 := by
    rw [aux_sym_6589]; exact (integral_congr_ae (.of_forall hi)).trans (integral_eq_zero_lem_8 _)
  obtain rfl : n = R.U x := by
    by_contra aux_sym_8036
    exact (R.T.toAuxStruct262.aux_lem_13520 Unit (show (⟨n, hn⟩ : R.T.L Unit) < ⟨R.U x, R.aux_mem_lem_628 hx⟩ from
      lt_of_le_of_ne le fun h => aux_sym_8036 (congrArg Subtype.val h))).ne (aux_sym_10642.trans h0.symm)
  exact hs
theorem aux_eq_lem_8881 (a : R.T.AuxStruct247 (aux_sym_4202 N)) (ha : ∀ (g : aux_sym_4202 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : aux_sym_4202 N) (hx : Q x) (β : ℝ) : a.app g (R.aux_sym_7026 x β) = R.aux_sym_7026 (x.move g.1) β := by
  have ho : a.app g R.T.o = R.T.o := by simpa [aux_sym_223.aux_eq_lem_16223] using a.o g Unit
  have e : a.app g '' Set.range (R.expDef_6 x β) = Set.range (R.expDef_6 (x.move g.1) β) := by
    rw [← Set.range_comp]; congr 1; funext t
    have hs := hQ.scale hx (Real.exp_pos t)
    rw [Function.comp_apply, expDef_6, expDef_6, a.aux_decl_208 g (R.aux_sym_2712 hQ hf hp) (R.T.aux_sym_7336 _ _ (R.mem _ hs)),
      a.aux_sym_9569 _ _ _ (R.mem _ hs), ha g _ hs, aux_sym_1917.aux_lem_23914, ho]
  have h := a.aux_lem_1380 g (by rintro _ ⟨t, rfl⟩; exact R.aux_sym_7785 hQ hf hp hx β t) (R.aux_sym_7658 hQ hf
      hp hx β).1
  rw [e] at h
  refine h.aux_lem_392 ?_
  rw [aux_sym_7026, aux_sym_223.aux_sym_9910]
  split_ifs with hc
  exacts [hc.choose_spec, absurd ⟨_, h⟩ hc]
private theorem tendsto_nhds_of_matrix_lem_14 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → aux_sym_1917 N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.aux_sym_3447 (AuxStruct26.Sub.aux_decl_369 v fun i => R.expDef_6 (y i) (b i) t) φ) atTop
      (𝓝 (R.T.aux_sym_3447 (AuxStruct26.Sub.aux_decl_369 v fun i => R.aux_sym_7026 (y i) (b i)) φ)) :=
  aux_sym_223.tendsto_nhds_of_filter_lem_11 (aux_sym_223.mem_of_matrix_lem_32 v fun i => R.aux_mem_lem_377 hQ hf hp (hy i) (b i))
    (fun t => Finset.sup_mono_fun fun i _ => AuxStruct26.Sub.aux_lem_25864 _ (R.aux_le_lem_8291 hQ hf hp (hy i) (b i) t))
    (aux_sym_223.of_matrix_filter_lem v fun i => (R.aux_sym_7658 hQ hf hp (hy i) (b i)).2 φ)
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
  have ho := R.aux_sym_2712 hQ hf hp
  have hs : ∀ {y : aux_sym_1917 N}, Q y → ∀ t, Q (y.aux_sym_226 (Real.exp t)) := fun hy t => hQ.scale hy
      (Real.exp_pos t)
  let V : (aux_sym_6518 × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.aux_sym_9569 p.2 (R.U ((x p.1.1).aux_sym_226 (Real.exp
      p.1.2)))
  let V' : (aux_sym_6518 × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.aux_sym_9569 (c * p.2) (R.U ((x' p.1.1).aux_sym_226 (Real.exp
      p.1.2)))
  have hvol := fun {ι : Type} [Fintype ι] (E P : aux_sym_8988 ℤ _ ι) => aux_sym_8988.aux_eq_lem_13753 R.T.toAuxStruct262
      R.T.toAuxStruct262 V V'
    (fun p => aux_sym_223.aux_mem_lem_1060 _ (R.aux_mem_lem_628 (hs (hx _) _))) (fun p => aux_sym_223.aux_mem_lem_1060 _ (R.aux_mem_lem_628 (hs
        (hx' _) _)))
    (⟨c, hc.le⟩ : ℝ≥0) (fun v α aux_sym_6589 =>
    R.of_matrix_lem_351 hQ (fun p : aux_sym_6518 × ℝ => (x p.1).aux_sym_226 (Real.exp p.2)) (fun p => (x' p.1).aux_sym_226
        (Real.exp p.2))
      (fun p => hs (hx _) _) (fun p => hs (hx' _) _) ⟨(a₀, 0), by simp [h₀, h₀', aux_sym_1917.aux_eq_lem_15952]⟩ c
      (fun v a β aux_sym_6589 => e v (fun i => (a i).1) (fun i => Real.exp (a i).2) β (fun i => Real.exp_pos
          _) aux_sym_6589) hc v aux_sym_6589
      (fun j => (α j).1) (fun j => (α j).2)) E P
  have key : ∀ t, R.T.aux_sym_3447 (AuxStruct26.Sub.aux_decl_369 v fun i => R.expDef_6 (x' (a i)) (c * b i) t) (c * φ) =
      c * R.T.aux_sym_3447 (AuxStruct26.Sub.aux_decl_369 v fun i => R.expDef_6 (x (a i)) (b i) t) φ := fun t => by
    obtain ⟨P, hP⟩ := aux_sym_8988.aux_lem_5412 (R := ℤ) (((a₀, 0), φ) : (aux_sym_6518 × ℝ) × ℝ) ρ
    obtain ⟨E, hE⟩ := aux_sym_8988.eval_eq_of_matrix_lem v
      (fun i => .aux_sym_7234 1 (.gen (((a₀, 0), 0) : (aux_sym_6518 × ℝ) × ℝ)) (.gen ((a i, t), Real.exp t * b
          i))) P
    have h := (hvol E P).2
    have hm : ∀ i, Real.exp t * (c * b i) = c * (Real.exp t * b i) := fun i => mul_left_comm _ _ _
    rw [hE, hE, hP, hP] at h
    simp only [V, V', aux_sym_8988.eval, AuxStruct26.Sub.aux_lem_27450, h₀, h₀', Real.exp_zero, aux_sym_1917.aux_eq_lem_15952, R.U_zero,
      mul_zero, aux_sym_223.aux_eq_lem_845 ho, AuxStruct318.aux_eq_lem_15046] at h
    simp only [aux_sym_223.aux_sym_3447, expDef_6, hm, aux_sym_223.aux_lem_31648 _ ho]
    rw [h, ENNReal.toReal_mul]
    exact congrArg (· * _) (ENNReal.coe_toReal _)
  exact tendsto_nhds_unique (R.tendsto_nhds_of_matrix_lem_14 hQ hf hp v (fun i => hx' (a i)) (fun i => c * b i)
      (c * φ))
    (((R.tendsto_nhds_of_matrix_lem_14 hQ hf hp v (fun i => hx (a i)) b φ).const_mul c).congr fun t => (key
        t).symm)
end AuxNs5217

end aux_sym_4249
