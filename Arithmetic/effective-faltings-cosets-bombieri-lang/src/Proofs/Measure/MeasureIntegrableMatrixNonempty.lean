module

public import Proofs.Measure.MeasurePrimeFilterDefs
import Proofs.Matrix.MatrixFilterEq
import Proofs.Matrix.MatrixSubmodulePrimeEq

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

theorem aux_nonempty_lem_80 (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) (hf : AuxNs144 Q J f) : Nonempty (AuxNs5217 Q f) :=
  (hf.auxDef_6115 hQ h).aux_lem_24384.map AuxNs144.auxDef_4288

namespace AuxNs5217
variable (R : AuxNs5217 Q f) (hQ : AuxNs3830 Q)
theorem aux_mem_lem_628 {x : aux_sym_1917 N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [aux_sym_223.aux_eq_lem_845 (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem aux_eq_lem_2509 {x : aux_sym_1917 N} (hx : Q x) (hf : AuxNs263 Q f) (ϑ : ℝ) :
    R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_9569 (-ϑ) (R.U x)) = ϑ := by
  have := R.value (aux_sym_10109.aux_decl_431 (fun _ : Unit => x) fun _ => ϑ) (aux_sym_10109.aux_lem_4578 (fun _ => hx) _)
  rw [hf.diag _ _ fun _ => hx, Fintype.sum_unique] at this
  simpa only [aux_sym_10109.aux_decl_431, AuxStruct26.Sub.matrix_eq_lem_257] using this
private theorem aux_lem_25892 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_9569 (-β) (R.U x) ⊔ R.T.aux_sym_9569 (-β') (R.U x')) = f (aux_sym_10109.aux_sym_105 x β x' β') := by
  rw [← R.value _ (aux_sym_10109.aux_lem_12895 hx hx' β β'), AuxStruct26.Sub.eq_of_matrix_lem_781]
  exact congrArg _ (congrArg₂ _ (AuxStruct26.Sub.aux_sym_9713 _).symm (AuxStruct26.Sub.aux_sym_9713 _).symm)
theorem aux_eq_lem_293 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (hf : AuxNs263 Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.aux_sym_9569 (-ϑ) (R.U x'))).toReal = f (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ := by
  have := R.aux_lem_25892 hx hx' 0 ϑ
  rw [neg_zero, aux_sym_223.aux_eq_lem_845 (R.mem x hx)] at this
  rw [aux_sym_223.aux_eq_lem_6490 (R.aux_mem_lem_628 hx) (aux_sym_223.aux_mem_lem_1060 _ (R.aux_mem_lem_628 hx')), this, R.aux_eq_lem_2509 hx' hf]
  rfl
private theorem aux_eq_lem_16012 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (hf : AuxNs263 Q f) (r : ℝ) :
    AuxStruct315.rel (⟨_, R.aux_mem_lem_628 hx⟩ : R.T.L Unit) (AuxNs3889.shift r ⟨_, R.aux_mem_lem_628 hx'⟩) = f (aux_sym_10109.aux_sym_352 x x' r) - r := by
  have e : (AuxNs3889.shift r ⟨_, R.aux_mem_lem_628 hx'⟩ : R.T.L Unit) = ⟨_, aux_sym_223.aux_mem_lem_1060 (-r) (R.aux_mem_lem_628 hx')⟩ :=
    Subtype.ext ((R.T.fld_178 (-r) ⟨_, R.aux_mem_lem_628 hx'⟩).trans (by rw [neg_neg]; rfl)).symm
  have := AuxStruct315.aux_sym_4634 (⟨_, R.aux_mem_lem_628 hx⟩ : R.T.L Unit) ⟨_, aux_sym_223.aux_mem_lem_1060 (-r) (R.aux_mem_lem_628 hx')⟩
  rw [← R.aux_eq_lem_293 hx hx' hf, aux_sym_223.aux_eq_lem_6490 (R.aux_mem_lem_628 hx) (aux_sym_223.aux_mem_lem_1060 _ (R.aux_mem_lem_628 hx')), e, AuxStruct315.rel]
  exact sub_eq_sub_iff_add_eq_add.2 this.symm
private theorem integrable_lem_46 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (hf : AuxNs263 Q f) {d : ℝ}
    (h : ∀ r, f (aux_sym_10109.aux_sym_352 x x' r) - r ≤ integralDef_4 d r) : IntegrableOn (fun r =>
      AuxStruct315.rel (⟨_, R.aux_mem_lem_628 hx⟩ : R.T.L Unit) (AuxNs3889.shift r ⟨_, R.aux_mem_lem_628 hx'⟩)) (Set.Ioi 0) := by
  simp only [R.aux_eq_lem_16012 hx hx' hf]
  refine integrable_lem_54 (fun r r' hr => ?_) (fun r => sub_nonneg.2 (hf.aux_le_lem_9179 hx hx' r)) h
  simp only [← R.aux_eq_lem_293 hx hx' hf]
  exact ENNReal.toReal_mono (aux_sym_223.aux_ne_lem_256 (R.aux_mem_lem_628 hx) (aux_sym_223.aux_mem_lem_1060 _ (R.aux_mem_lem_628 hx')))
    (R.T.aux_le_lem_9646 _ (aux_sym_223.aux_sym_9837 (neg_le_neg hr) (R.mem x' hx')))
include hQ in
theorem aux_eq_zero_lem_1985 (hf : AuxNs263 Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → aux_sym_1917.AuxNs6159 I x x' →
      f (aux_sym_10109.aux_sym_352 x x' ϑ) ≤ ϑ + integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ) {x : aux_sym_1917 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toAuxStruct262.aux_sym_10069 (R.U x) = 0 := by
  have e : (AuxNs3889.base : R.T.L Unit) = ⟨_, R.aux_mem_lem_628 hQ.zero⟩ :=
    Subtype.ext ((AuxStruct26.Sub.aux_eq_lem_16223 _).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.aux_mem_lem_628 hx⟩, fun s hs => ?_, ?_, ?_⟩, rfl, ?_⟩
  · have := aux_sym_223.aux_sym_9837 (neg_nonpos.2 hs) (R.mem x hx)
    rwa [aux_sym_223.aux_eq_lem_845 (R.mem x hx), R.T.fld_178 (-s) ⟨_, R.aux_mem_lem_628 hx⟩, neg_neg] at this
  · exact e ▸ R.integrable_lem_46 hx hQ.zero hf fun r => (hQ.aux_le_lem_8278 hp hx r).1
  · exact e ▸ R.integrable_lem_46 hQ.zero hx hf fun r => (hQ.aux_le_lem_8278 hp hx r).2
  · simpa only [neg_zero, aux_sym_223.aux_eq_lem_845 (R.mem x hx)] using R.aux_eq_lem_2509 hx hf 0
include hQ in
theorem aux_lem_27891 (h : AuxNs6188 Q J Δ) (hf : AuxNs144 Q J f) {x : aux_sym_1917 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toAuxStruct262.aux_sym_10069 (R.U x) = 0 :=
  R.aux_eq_zero_lem_1985 hQ hf.aux_sym_8186 (hf.aux_le_lem_1871 h) hx
include hQ in
private theorem aux_eq_lem_850 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_3054 φ (AuxStruct26.Sub.aux_decl_369 s.v fun i => R.T.aux_sym_9569 (-s.β i) (R.U (s.x i)))) = f (s.aux_sym_3054 φ) := by
  rw [← R.value _ (aux_sym_10109.aux_lem_26596 hQ.zero hx φ), aux_sym_223.aux_sym_3054, aux_sym_223.aux_lem_31648 _ (R.U_zero ▸ R.mem _ hQ.zero),
    ← AuxStruct26.Sub.aux_eq_lem_11818, ← AuxStruct26.Sub.eq_of_matrix_lem_54]
  congr 2
  funext i
  cases i <;> simp [aux_sym_10109.aux_sym_3054, R.U_zero]
include hQ in
theorem of_matrix_lem_351 {aux_sym_6518 : Type} (x x' : aux_sym_6518 → aux_sym_1917 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = aux_sym_1917.aux_sym_256 ∧ x' a = aux_sym_1917.aux_sym_256) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → aux_sym_6518) (β : κ → ℝ),
      matrixDef_298 v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (aux_sym_6589 : AuxNs3403 v) (a : κ → aux_sym_6518) (β : κ → ℝ) :
    R.T.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => R.T.aux_sym_9569 (c * β i) (R.U (x' (a i)))) =
      c * R.T.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => R.T.aux_sym_9569 (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have hL := R.T.toAuxStruct262.aux_lem_4523 aux_sym_6589 fun i => aux_sym_223.aux_mem_lem_1060 (β i) (R.aux_mem_lem_628 (hx (a i)))
  have hL' := R.T.toAuxStruct262.aux_lem_4523 aux_sym_6589 fun i => aux_sym_223.aux_mem_lem_1060 (c * β i) (R.aux_mem_lem_628 (hx' (a i)))
  refine tendsto_nhds_unique ((aux_sym_223.tendsto_nhds_lem_41 hL').comp (tendsto_id.const_mul_atTop hc))
    (((aux_sym_223.tendsto_nhds_lem_41 hL).const_mul c).congr fun φ => ?_)
  have h₁ := R.aux_eq_lem_850 hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
  have h₂ := R.aux_eq_lem_850 hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
  have h₃ := e (Matrix.fromCols v 1) (Sum.elim a fun _ => a₀) (Sum.elim (fun i => -β i) fun _ => -φ)
    (aux_sym_10109.aux_lem_26596 (s := ⟨v, fun i => x (a i), β⟩) hQ.zero (fun i => hx _) φ).2
  simp only [neg_neg] at h₁ h₂
  simp only [Function.comp_apply, id, h₁, h₂, aux_sym_10109.aux_sym_3054]
  convert h₃.symm using 5 with i i i <;> cases i <;> simp [h₀, h₀']
include hQ in
theorem aux_lem_23046 (hf : AuxNs263 Q f) :
    ∃ a : R.T.AuxStruct247 (aux_sym_4202 N), ∀ (g : aux_sym_4202 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  obtain ⟨a, ha⟩ := R.T.aux_lem_23046 _ R.gen
    (fun (g : aux_sym_4202 N) (p : {x // Q x} × ℝ) => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun g _ _ _ _ v α aux_sym_6589 => by
      simpa only [one_mul] using R.of_matrix_lem_351 hQ (fun p : {x // Q x} => p.1) (fun p => p.1.move g.1)
        (fun p => p.2) (fun p => hQ.move p.2 g.2) ⟨⟨_, hQ.zero⟩, rfl, aux_sym_1917.aux_sym_10017 _⟩ 1
        (fun v a β aux_sym_6589 => by
          simpa only [one_mul] using! hf.move ⟨v, fun i => (a i).1, β⟩ g.1 ⟨fun i => (a i).2, aux_sym_6589⟩ g.2)
        one_pos v aux_sym_6589 (fun i => (α i).1) fun i => (α i).2)
    ⟨(⟨_, hQ.zero⟩, 0), (aux_sym_223.aux_eq_lem_845 (R.mem _ hQ.zero)).trans R.U_zero, fun g => by
      simp only [aux_sym_1917.aux_sym_10017]
      exact (aux_sym_223.aux_eq_lem_845 (R.mem _ hQ.zero)).trans R.U_zero⟩
    fun t p => ⟨(p.1, t + p.2), aux_sym_223.aux_lem_19528 _ _ (R.mem _ p.1.2),
      fun g => aux_sym_223.aux_lem_19528 _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩
  refine ⟨a, fun g x hx => ?_⟩
  simpa only [aux_sym_223.aux_eq_lem_845 (R.mem _ hx), aux_sym_223.aux_eq_lem_845 (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)

section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : aux_sym_10109 N Unit Bool, s.AuxNs91 Q → (s.aux_decl_835 true q t).AuxNs91 Q → f (s.aux_decl_835 true q t) = f s)
include H
private theorem aux_lem_6699 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_9569 (-β) (R.U x) ⊔ (R.T.aux_sym_9569 (-(β' + t)) (R.U x')).smul q) =
      R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_9569 (-β) (R.U x) ⊔ R.T.aux_sym_9569 (-β') (R.U x')) := by
  have hs := aux_sym_10109.aux_lem_12895 hx hx' β β'
  have hs' : ((aux_sym_10109.aux_sym_105 x β x' β').aux_decl_835 true q t).AuxNs91 Q := ⟨hs.1, fun _ => ⟨false, fun _ => rfl⟩⟩
  rw [R.aux_lem_25892 hx hx', ← H _ hs hs', ← R.value _ hs', AuxStruct26.Sub.eq_of_matrix_lem_781, AuxStruct26.Sub.aux_eq_lem_17, ← AuxStruct26.Sub.matrix_eq_lem_222]
  simp [aux_sym_10109.aux_decl_835, aux_sym_10109.aux_sym_105, AuxStruct26.Sub.aux_sym_9713]
include hQ
private theorem aux_lem_23186 {x : aux_sym_1917 N} (hx : Q x) : R.T.AuxNs4561 q t (R.U x) := by
  have hC := R.mem x hx
  have hL := R.aux_mem_lem_628 hx
  have hA := aux_sym_223.aux_mem_lem_2283 q (R.T.aux_sym_7336 (-t) _ hC)
  have h₁ : (R.T.aux_sym_9569 (-t) (R.U x)).smul q ≤ R.U x := by
    have e := R.aux_lem_6699 H hx hx 0 0
    rw [neg_zero, zero_add, aux_sym_223.aux_eq_lem_845 hC, sup_idem, sup_comm] at e
    exact le_sup_left.trans (aux_sym_223.aux_eq_lem_8624 hL
      (R.T.matrix_fld_12 _ _ (aux_sym_223.aux_mem_lem_1060 _ hL) _ hL) le_sup_right e.le).ge
  have h₂ : R.U x ≤ (R.T.aux_sym_9569 (-t) (R.U x)).smul q := aux_sym_223.aux_le_lem_7928 hC hA fun φ => by
    have e := R.aux_lem_6699 H hQ.zero hx (-φ) 0
    rw [neg_neg, neg_zero, zero_add, aux_sym_223.aux_eq_lem_845 hC, R.U_zero, ← AuxStruct26.Sub.aux_eq_lem_16223 R.T.o, sup_comm,
      sup_comm _ (R.U x)] at e
    exact le_sup_left.trans (aux_sym_223.aux_eq_lem_8624 (aux_sym_223.aux_mem_lem_2583 φ hA) (aux_sym_223.aux_mem_lem_2583 φ hC)
      (sup_le_sup_right h₁ _) e.ge).ge
  refine ⟨hC, ?_⟩
  nth_rw 2 [le_antisymm h₂ h₁]
  rw [aux_sym_223.aux_eq_lem_11501 _ _ (R.T.aux_sym_7336 _ _ hC), ← aux_sym_223.aux_lem_19528 _ _ hC, add_neg_cancel, aux_sym_223.aux_eq_lem_845 hC]
private theorem aux_eq_lem_8577 {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.aux_sym_9569 t S :=
  ((R.U_zero ▸ R.aux_lem_23186 hQ H hQ.zero : R.T.AuxNs4561 q t R.T.o).aux_lem_8700 R.gen
    (fun p => (R.aux_lem_23186 hQ H p.1.2).aux_sym_9569 p.2) hS).eq
end Scalar
end AuxNs5217
theorem AuxNs5217.aux_lem_13515 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : AuxNs5217 Q (Δ ℓ)) (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) :
    R.T.AuxNs4 ℓ :=
  aux_sym_223.of_prime_lem_144 (fun _ hS => R.aux_eq_lem_8577 hQ (fun s => h.aux_sym_1155.prime ℓ hℓ s true) hS) hℓ
theorem AuxNs5217.aux_decl_632 (R : AuxNs5217 Q J) (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) : R.T.matrixDef_262 := by
  intro ι _ _ S hS q hq
  rw [← AuxStruct26.Sub.aux_eq_lem_17, R.aux_eq_lem_8577 hQ (fun s => h.unit s true q hq) hS, aux_sym_223.aux_eq_lem_845 hS]
set_option linter.unusedVariables false in
theorem AuxNs144.aux_lem_490 (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) (hf : AuxNs144 Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ) (x' : κ → aux_sym_1917 N) (hs : s.AuxNs91 Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (aux_sym_10109.aux_sym_352 (s.x i) (x' i) 0) := by
  have := hf.aux_sym_8186.sum_le_lem_314 (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β
  refine sub_le_iff_le_add'.2 (this.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.aux_sym_8186.aux_lem_10216 (hx' i) (hs.1 i), hf.aux_sym_8186.aux_eq_lem_14935 (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (aux_sym_10109.aux_lem_12895 (hs.1 i) (hx' i) _ _)

end aux_sym_4249
