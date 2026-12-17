module
public import Proofs.Measure.MeasurePrimeFilterDefs5
import Proofs.Matrix.MatrixFilterEq2
import Proofs.Matrix.MatrixSubmodulePrimeEq3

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
  ⟨AuxNs144.auxDef_4288 (hf.auxDef_6115 hQ h).aux_lem_24384.some⟩

namespace AuxNs5217
variable (R : AuxNs5217 Q f) (hQ : AuxNs3830 Q)
theorem aux_mem_lem_628 {x : aux_sym_1917 N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [aux_sym_223.aux_eq_lem_845 (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem aux_eq_lem_2509 {x : aux_sym_1917 N} (hx : Q x) (hf : AuxNs263 Q f) (ϑ : ℝ) :
    R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_9569 (-ϑ) (R.U x)) = ϑ := by
  simpa [aux_sym_10109.aux_decl_431, AuxStruct26.Sub.matrix_eq_lem_257] using (R.value (aux_sym_10109.aux_decl_431 (fun _ : Unit => x) fun _ => ϑ)
    (aux_sym_10109.aux_lem_4578 (fun _ => hx) _)).trans (hf.diag _ _ fun _ => hx)
private theorem aux_lem_25892 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_9569 (-β) (R.U x) ⊔ R.T.aux_sym_9569 (-β') (R.U x')) = f (aux_sym_10109.aux_sym_105 x β x' β') := by
  rw [← R.value _ (aux_sym_10109.aux_lem_12895 hx hx' β β'), AuxStruct26.Sub.eq_of_matrix_lem_781]
  simp [aux_sym_10109.aux_sym_105, AuxStruct26.Sub.aux_sym_9713]
theorem aux_eq_lem_293 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (hf : AuxNs263 Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.aux_sym_9569 (-ϑ) (R.U x'))).toReal = f (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ := by
  have e := R.aux_lem_25892 hx hx' 0 ϑ
  rw [neg_zero, aux_sym_223.aux_eq_lem_845 (R.mem x hx), hf.aux_eq_lem_14935 hx hx', sub_zero, add_zero] at e
  rw [aux_sym_223.aux_eq_lem_6490 (R.aux_mem_lem_628 hx) (aux_sym_223.aux_mem_lem_1060 _ (R.aux_mem_lem_628 hx')), e, R.aux_eq_lem_2509 hx' hf]
private theorem aux_eq_lem_16095 {x : aux_sym_1917 N} (hx : Q x) (s : ℝ) :
    (AuxNs3889.shift s (⟨_, R.aux_mem_lem_628 hx⟩ : R.T.L Unit)).1 = R.T.aux_sym_9569 (-s) (R.U x) := by
  have e := R.T.fld_178 (-s) ⟨_, R.aux_mem_lem_628 hx⟩
  rw [neg_neg] at e
  exact e.symm
private theorem aux_lem_359 {x : aux_sym_1917 N} (hx : Q x) {s : ℝ} (hs : 0 ≤ s) :
    (⟨_, R.aux_mem_lem_628 hx⟩ : R.T.L Unit) ≤ AuxNs3889.shift s ⟨_, R.aux_mem_lem_628 hx⟩ := by
  exact ((aux_sym_223.aux_eq_lem_845 (R.mem x hx)).symm.le.trans (aux_sym_223.aux_sym_9837 (neg_nonpos.2 hs) (R.mem x hx))).trans
    (R.aux_eq_lem_16095 hx s).ge
private theorem aux_eq_lem_16012 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (hf : AuxNs263 Q f) (r : ℝ) :
    AuxStruct315.rel (⟨_, R.aux_mem_lem_628 hx⟩ : R.T.L Unit) (AuxNs3889.shift r ⟨_, R.aux_mem_lem_628 hx'⟩) = f (aux_sym_10109.aux_sym_352 x x' r) - r := by
  have m := AuxStruct262.aux_eq_lem_6610 (⟨_, R.aux_mem_lem_628 hx⟩ : R.T.L Unit) (AuxNs3889.shift r ⟨_, R.aux_mem_lem_628 hx'⟩)
  have e := R.aux_eq_lem_293 hx hx' hf r
  rw [aux_sym_223.aux_eq_lem_6490 (R.aux_mem_lem_628 hx) (aux_sym_223.aux_mem_lem_1060 _ (R.aux_mem_lem_628 hx'))] at e
  simp only [Sublattice.coe_sup, Sublattice.coe_inf, R.aux_eq_lem_16095 hx'] at m
  change R.T.toAuxStruct262.aux_sym_10069 (R.U x) - R.T.toAuxStruct262.aux_sym_10069 (R.U x ⊓ (AuxNs3889.shift r _ : R.T.L Unit).1) = _
  rw [R.aux_eq_lem_16095 hx']
  linarith
private theorem integrable_lem_46 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (hf : AuxNs263 Q f) {d : ℝ}
    (h : ∀ r, f (aux_sym_10109.aux_sym_352 x x' r) - r ≤ integralDef_4 d r) : IntegrableOn (fun r =>
      AuxStruct315.rel (⟨_, R.aux_mem_lem_628 hx⟩ : R.T.L Unit) (AuxNs3889.shift r ⟨_, R.aux_mem_lem_628 hx'⟩)) (Set.Ioi 0) := by
  refine integrable_lem_54 (fun r r' hr => ?_) (fun r => ?_) (d := d) fun r => ?_
  · refine sub_le_sub_left (AuxStruct315.aux_sym_5520 (inf_le_inf_left _ ?_)) _
    rw [show r' = r + (r' - r) by ring, AuxNs3889.shift_add]
    exact (AuxNs3889.shift r).monotone (R.aux_lem_359 hx' (sub_nonneg.2 hr))
  · exact sub_nonneg.2 (AuxStruct315.aux_sym_5520 inf_le_left)
  · exact (R.aux_eq_lem_16012 hx hx' hf r).trans_le (h r)
include hQ in
theorem aux_eq_zero_lem_1985 (hf : AuxNs263 Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → aux_sym_1917.AuxNs6159 I x x' →
      f (aux_sym_10109.aux_sym_352 x x' ϑ) ≤ ϑ + integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ) {x : aux_sym_1917 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toAuxStruct262.aux_sym_10069 (R.U x) = 0 := by
  have hb : (AuxNs3889.base : R.T.L Unit) = ⟨_, R.aux_mem_lem_628 hQ.zero⟩ :=
    Subtype.ext ((AuxStruct26.Sub.aux_eq_lem_16223 R.T.o).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.aux_mem_lem_628 hx⟩, fun s hs => R.aux_lem_359 hx hs, ?_, ?_⟩, rfl, ?_⟩
  · exact hb ▸ R.integrable_lem_46 hx hQ.zero hf fun r => (hQ.aux_le_lem_8278 hp hx r).1
  · exact hb ▸ R.integrable_lem_46 hQ.zero hx hf fun r => (hQ.aux_le_lem_8278 hp hx r).2
  · simpa [aux_sym_223.aux_eq_lem_845 (R.mem x hx)] using R.aux_eq_lem_2509 hx hf 0
include hQ in
theorem aux_lem_27891 (h : AuxNs6188 Q J Δ) (hf : AuxNs144 Q J f) {x : aux_sym_1917 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toAuxStruct262.aux_sym_10069 (R.U x) = 0 :=
  R.aux_eq_zero_lem_1985 hQ hf.aux_sym_8186 (fun I x x' ϑ => AuxNs144.aux_le_lem_1871 h hf I x x' ϑ) hx
include hQ in
private theorem aux_eq_lem_850 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_3054 φ (AuxStruct26.Sub.aux_decl_369 s.v fun i => R.T.aux_sym_9569 (-s.β i) (R.U (s.x i)))) = f (s.aux_sym_3054 φ) := by
  rw [← R.value _ (aux_sym_10109.aux_lem_26596 hQ.zero hx φ)]
  have e : (fun i => R.T.aux_sym_9569 (-(s.aux_sym_3054 φ).β i) (R.U ((s.aux_sym_3054 φ).x i))) =
      Sum.elim (fun i => R.T.aux_sym_9569 (-s.β i) (R.U (s.x i))) fun _ => R.T.aux_sym_9569 φ R.T.o := by
    funext i; rcases i with i | i <;> simp [aux_sym_10109.aux_sym_3054, R.U_zero]
  rw [e, show (s.aux_sym_3054 φ).v = Matrix.fromCols s.v 1 from rfl, AuxStruct26.Sub.eq_of_matrix_lem_54, AuxStruct26.Sub.aux_eq_lem_11818, aux_sym_223.aux_sym_3054,
    aux_sym_223.aux_lem_31648 _ (R.U_zero ▸ R.mem _ hQ.zero)]
include hQ in
theorem of_matrix_lem_351 {aux_sym_6518 : Type} (x x' : aux_sym_6518 → aux_sym_1917 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = aux_sym_1917.aux_sym_256 ∧ x' a = aux_sym_1917.aux_sym_256) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → aux_sym_6518) (β : κ → ℝ),
      matrixDef_298 v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (aux_sym_6589 : AuxNs3403 v) (a : κ → aux_sym_6518) (β : κ → ℝ) :
    R.T.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => R.T.aux_sym_9569 (c * β i) (R.U (x' (a i)))) =
      c * R.T.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => R.T.aux_sym_9569 (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨z, hz, hz'⟩ := z
  have mem : ∀ (y : aux_sym_6518 → aux_sym_1917 N), (∀ a, Q (y a)) → ∀ γ : κ → ℝ,
      AuxStruct26.Sub.aux_decl_369 v (fun i => R.T.aux_sym_9569 (γ i) (R.U (y (a i)))) ∈ R.T.L ρ := fun y hy γ =>
    R.T.toAuxStruct262.aux_lem_4523 aux_sym_6589 fun i => aux_sym_223.aux_mem_lem_1060 _ (R.aux_mem_lem_628 (hy _))
  have key : ∀ φ, R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_3054 (c * φ) (AuxStruct26.Sub.aux_decl_369 v fun i => R.T.aux_sym_9569 (c * β i) (R.U (x' (a i))))) =
      c * R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_3054 φ (AuxStruct26.Sub.aux_decl_369 v fun i => R.T.aux_sym_9569 (β i) (R.U (x (a i))))) := fun φ => by
    have h₁ := R.aux_eq_lem_850 hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
    have h₂ := R.aux_eq_lem_850 hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
    simp only [neg_neg] at h₁ h₂
    rw [h₁, h₂]
    have u : matrixDef_298 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j => ⟨Sum.inr j, fun j' => by
      simp [Matrix.one_apply]⟩
    simp only [aux_sym_10109.aux_sym_3054]
    convert e _ (Sum.elim a fun _ => z) (Sum.elim (fun i => -β i) fun _ => -φ) u using 3 <;>
      (try simp only [aux_sym_10109.mk.injEq, true_and, and_true]) <;> funext i <;> rcases i with i | i <;> simp [hz, hz']
  refine tendsto_nhds_unique (((aux_sym_223.tendsto_nhds_lem_41 (mem x' hx' _)).comp
    (tendsto_id.const_mul_atTop hc)).congr key) ((aux_sym_223.tendsto_nhds_lem_41 (mem x hx _)).const_mul c)
include hQ in
theorem aux_lem_23046 (hf : AuxNs263 Q f) :
    ∃ a : R.T.AuxStruct247 (aux_sym_4202 N), ∀ (g : aux_sym_4202 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  classical
  have ho : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have hq : ∀ o : Option {x // Q x}, Q (o.elim aux_sym_1917.aux_sym_256 Subtype.val) := fun o => by
    cases o <;> simp [hQ.zero, Subtype.prop]
  obtain ⟨a, ha⟩ := R.T.aux_lem_23046 _ R.gen (Γ := aux_sym_4202 N)
    (fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun p => by simp [aux_sym_1917.aux_eq_lem_3549])
    (fun g h p => by simp [aux_sym_1917.move_mul]) (fun g ρ κ _ _ v p aux_sym_6589 => by
      simpa using R.of_matrix_lem_351 hQ (fun o : Option {x // Q x} => o.elim aux_sym_1917.aux_sym_256 Subtype.val)
        (fun o => (o.elim aux_sym_1917.aux_sym_256 Subtype.val).move g.1) hq (fun o => hQ.move (hq o) g.2)
        ⟨none, rfl, aux_sym_1917.aux_sym_10017 _⟩ 1 (fun w b γ hw => by
          simp only [one_mul]
          exact hf.move ⟨w, _, γ⟩ g.1 ⟨fun i => hq (b i), hw⟩ g.2)
        one_pos v aux_sym_6589 (fun i => some (p i).1) fun i => (p i).2)
    ⟨(⟨aux_sym_1917.aux_sym_256, hQ.zero⟩, 0), by simp [R.U_zero, aux_sym_223.aux_eq_lem_845 ho], fun g => by
      simp [aux_sym_1917.aux_sym_10017, R.U_zero, aux_sym_223.aux_eq_lem_845 ho]⟩
    (fun t p => ⟨(p.1, t + p.2), aux_sym_223.aux_lem_19528 _ _ (R.mem _ p.1.2),
      fun g => aux_sym_223.aux_lem_19528 _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩)
  exact ⟨a, fun g x hx => by
    simpa [aux_sym_223.aux_eq_lem_845 (R.mem _ hx), aux_sym_223.aux_eq_lem_845 (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)⟩
section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : aux_sym_10109 N Unit Bool, s.AuxNs91 Q → (s.aux_decl_835 true q t).AuxNs91 Q → f (s.aux_decl_835 true q t) = f s)
include H
include hQ
private theorem aux_lem_6699 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_9569 (-β) (R.U x) ⊔ (R.T.aux_sym_9569 (-(β' + t)) (R.U x')).smul q) =
      R.T.toAuxStruct262.aux_sym_10069 (R.T.aux_sym_9569 (-β) (R.U x) ⊔ R.T.aux_sym_9569 (-β') (R.U x')) := by
  have aux_sym_6589 : ((aux_sym_10109.aux_sym_105 x β x' β').aux_decl_835 true q t).AuxNs91 Q :=
    ⟨fun b => by cases b <;> simpa [aux_sym_10109.aux_decl_835, aux_sym_10109.aux_sym_105], fun _ => ⟨false, fun _ => by simp [aux_sym_10109.aux_decl_835, aux_sym_10109.aux_sym_105]⟩⟩
  rw [R.aux_lem_25892 hx hx', ← H _ (aux_sym_10109.aux_lem_12895 hx hx' β β') aux_sym_6589, ← R.value _ aux_sym_6589, AuxStruct26.Sub.eq_of_matrix_lem_781]
  simp [aux_sym_10109.aux_decl_835, aux_sym_10109.aux_sym_105, AuxStruct26.Sub.aux_sym_9713, AuxStruct26.Sub.matrix_eq_lem_222, AuxStruct26.Sub.aux_eq_lem_17]
private theorem aux_lem_23186 {x : aux_sym_1917 N} (hx : Q x) : R.T.AuxNs4561 q t (R.U x) := by
  have hU := R.mem x hx
  have hA : (R.T.aux_sym_9569 (-t) (R.U x)).smul q ∈ R.T.C Unit := aux_sym_223.aux_mem_lem_2283 q (R.T.aux_sym_7336 _ _ hU)
  have le : (R.T.aux_sym_9569 (-t) (R.U x)).smul q ≤ R.U x := by
    have v := R.aux_lem_6699 hQ H hx hx 0 0
    simp only [neg_zero, zero_add, aux_sym_223.aux_eq_lem_845 hU, sup_idem] at v
    have hAB : R.U x ⊔ (R.T.aux_sym_9569 (-t) (R.U x)).smul q ∈ R.T.L Unit := by
      rw [sup_comm, AuxStruct26.Sub.aux_eq_lem_17]
      exact R.T.matrix_fld_12 _ _ (aux_sym_223.aux_mem_lem_1060 _ (R.aux_mem_lem_628 hx)) _ (R.aux_mem_lem_628 hx)
    exact le_sup_right.trans (aux_sym_223.aux_eq_lem_8624 (R.aux_mem_lem_628 hx) hAB le_sup_left v.le).ge
  have e : (R.T.aux_sym_9569 (-t) (R.U x)).smul q = R.U x := le_antisymm le (aux_sym_223.aux_le_lem_7928 hU hA fun φ => by
    refine (aux_sym_223.aux_le_lem_5036 _ _).trans (aux_sym_223.aux_eq_lem_8624 (aux_sym_223.aux_mem_lem_2583 _ hA) (aux_sym_223.aux_mem_lem_2583 _ hU)
      (sup_le_sup_right le _) ?_).ge
    have v := R.aux_lem_6699 hQ H hQ.zero hx (-φ) 0
    simp only [neg_neg, zero_add, neg_zero, aux_sym_223.aux_eq_lem_845 hU, R.U_zero] at v
    simp only [aux_sym_223.aux_sym_3054, AuxStruct26.Sub.aux_eq_lem_16223, sup_comm _ (R.T.aux_sym_9569 (φ : ℝ) R.T.o), v, le_refl])
  refine ⟨hU, ?_⟩
  rw [← congrArg (R.T.aux_sym_9569 t) e, aux_sym_223.aux_eq_lem_11501 t q (R.T.aux_sym_7336 _ _ hU), ← aux_sym_223.aux_lem_19528 _ _ hU, add_neg_cancel,
    aux_sym_223.aux_eq_lem_845 hU]
private theorem aux_eq_lem_8577 {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.aux_sym_9569 t S :=
  (aux_sym_223.AuxNs4561.aux_lem_8700 (R.U_zero ▸ R.aux_lem_23186 hQ H hQ.zero) R.gen
    (fun p => (R.aux_lem_23186 hQ H p.1.2).aux_sym_9569 p.2) hS).eq
end Scalar
end AuxNs5217
theorem AuxNs5217.aux_lem_13515 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : AuxNs5217 Q (Δ ℓ)) (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) :
    R.T.AuxNs4 ℓ :=
  aux_sym_223.of_prime_lem_144 (fun _ hS => R.aux_eq_lem_8577 hQ (q := ℓ) (t := 1)
    (fun s hs hs' => h.aux_sym_1155.prime ℓ hℓ s true hs hs') hS) hℓ
theorem AuxNs5217.aux_decl_632 (R : AuxNs5217 Q J) (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) : R.T.matrixDef_262 := by
  intro ι _ _ S hS q hq
  rw [← AuxStruct26.Sub.aux_eq_lem_17, R.aux_eq_lem_8577 hQ (t := 0) (fun s hs hs' => h.unit s true q hq hs hs') hS, aux_sym_223.aux_eq_lem_845 hS]
set_option linter.unusedVariables false in
theorem AuxNs144.aux_lem_490 (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) (hf : AuxNs144 Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ) (x' : κ → aux_sym_1917 N) (hs : s.AuxNs91 Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (aux_sym_10109.aux_sym_352 (s.x i) (x' i) 0) := by
  refine sub_le_iff_le_add'.2 ((hf.aux_sym_8186.sum_le_lem_314 (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.aux_sym_8186.aux_lem_10216 (hx' i) (hs.1 i), hf.aux_sym_8186.aux_eq_lem_14935 (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (aux_sym_10109.aux_lem_12895 (hs.1 i) (hx' i) 0 0)

end aux_sym_4249
