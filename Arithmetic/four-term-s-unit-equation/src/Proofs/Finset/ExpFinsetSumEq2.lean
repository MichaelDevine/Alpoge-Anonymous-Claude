module

public import Proofs.Topology.TendstoNhdsFilterLe3
public import Proofs.Topology.EventuallyFilterExp2

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs3216
open AuxNs289

theorem sum_eq_lem_509 {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j := by
  rw [← sum_subtype (univ.filter p) (by simp) f, sum_filter_of_ne fun j _ => h j]

structure AuxStruct10 (P Z Ω : Type) [Fintype Ω] where
  O : AuxNs5159
  F : AuxStruct18 P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.AuxNs462 O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace AuxStruct10
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : AuxStruct10 P Z Ω)
  {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (aux_sym_2072 B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else Real.exp (aux_sym_181 D.F D.w D.σ (aux_sym_2072 T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem aux_lt_lem_180 : 0 < D.G := by linarith [D.F.aux_sym_342 (id : P → P), show D.G = D.F.g (id : P → P) + 1 from rfl]

omit [Fintype Z] [DecidableEq Z] in
theorem aux_lt_lem_933 (B : (∀ p, X p) → ℚ) : 0 < D.φ B := Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem aux_eq_lem_12597 {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (aux_sym_6806 B B') = D.φ B * D.φ B' := by
  rw [φ, D.F.mul B B' id h h', add_div, Real.exp_add]
  rfl

theorem aux_lem_29722 : D.u (0 : (∀ v, Y v) → ℚ) = 0 := by simp [u]

theorem exp_eq_lem_96 {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) : D.u T = Real.exp (aux_sym_181 D.F D.w D.σ (aux_sym_2072 T id) / D.G) := by
  simp [u, h]

theorem aux_le_lem_41 (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem aux_le_lem_8865 {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : AuxNs451 S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.aux_lem_29722.trans_le (D.aux_le_lem_41 T)
  rw [D.exp_eq_lem_96 hS, D.exp_eq_lem_96 (h.aux_sym_356 hS), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (AuxStruct18.aux_sym_81 _ h id) (D.nonneg ω)) D.aux_lt_lem_180.le

theorem aux_eq_lem_12242 (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (aux_sym_6806 S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [show aux_sym_6806 (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, aux_lem_29722, aux_lem_29722, zero_mul]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show aux_sym_6806 S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, aux_lem_29722, aux_lem_29722, mul_zero]
  rw [D.exp_eq_lem_96 (aux_ne_zero_lem_132 hS hT), D.exp_eq_lem_96 hS, D.exp_eq_lem_96 hT, aux_eq_lem_7021 _ _ hS hT, add_div, Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem aux_eq_lem_7130 (x : AuxNs835 P) : aux_sym_181 D.F D.w D.σ (aux_sym_2072 x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  rw [← one_mul (D.F.val x), ← D.total, sum_mul]
  rfl

theorem aux_eq_lem_14741 {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.exp_eq_lem_96 (aux_ne_zero_lem_129 h _), aux_eq_lem_11732 D.F D.σ (aux_sym_2072 B Sum.inl), φ, ← D.aux_eq_lem_7130 (aux_sym_2072 B id)]
  rfl

def AuxNs1701 (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧ (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem AuxNs1701.self (h : Integral T) : D.AuxNs1701 T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem AuxNs1701.mono (h : D.AuxNs1701 T r) (hr : r ≤ r') : D.AuxNs1701 T r' :=
  let ⟨ι, _, S, hT, hS, hu⟩ := h
  ⟨ι, _, S, hT, hS, hu.trans hr⟩

theorem AuxNs1701.aux_sym_189 (h : D.AuxNs1701 T r) : 0 ≤ r :=
  let ⟨_, _, _, _, _, hu⟩ := h
  (sum_nonneg fun _ _ => D.aux_le_lem_41 _).trans hu

theorem AuxNs1701.aux_decl_440 (h : D.AuxNs1701 T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hS, -⟩ := h
  intro x
  choose n hn using fun j => hS j x
  exact ⟨∑ j, n j, by simp [hn]⟩

theorem AuxNs1701.add (h : D.AuxNs1701 T r) (h' : D.AuxNs1701 T' r') : D.AuxNs1701 (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨ι', _, S', rfl, hS', hu'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp, Sum.forall.2 ⟨hS, hS'⟩, ?_⟩
  simpa using add_le_add hu hu'

theorem AuxNs1701.aux_lem_31009 (h : D.AuxNs1701 T r) (hW : AuxNs2818 W T) : D.AuxNs1701 W r := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hres : ∀ j, AuxNs2818 (aux_decl_727 (fun v a b => (C v a b : ℚ)) (S j)) (S j) := fun j => ⟨C, fun _ => rfl⟩
  exact ⟨ι, _, _, (funext hC).trans (sum_eq_of_finset_lem_136 ..), fun j => (hres j).aux_decl_440 (hS j),
    (sum_le_sum fun j _ => D.aux_le_lem_8865 (hres j).aux_sym_81).trans hu⟩

protected theorem AuxNs1701.aux_sym_6806 (h : D.AuxNs1701 T r) (hW : Integral W) : D.AuxNs1701 (aux_sym_6806 T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  refine ⟨ι, inferInstance, fun j => aux_sym_6806 (S j) W, funext fun z => by simp [aux_sym_6806, sum_mul], fun j => (hS j).aux_sym_6806 hW, ?_⟩
  simp only [aux_eq_lem_12242, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hu (D.aux_le_lem_41 W)

variable [Nonempty P]

theorem AuxNs1701.le {B : (∀ p, X p) → ℚ} (h : D.AuxNs1701 T r) (hB : B ≠ 0) (hle : AuxNs3436 D.O (push Sum.inl B) T) :
    D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  rw [sum_eq_lem_509 (fun j => S j ≠ 0) fun _ h => h] at hle
  rw [sum_eq_lem_509 (fun j => S j ≠ 0) fun _ h h0 => h (by rw [h0, aux_lem_29722])] at hu
  have hsum := exp_sum_le_lem_5 D.mod D.nonneg D.total (σ := D.σ) hB (S := fun j : {j // S j ≠ 0} => S j)
    (fun j => ⟨hS j.1, j.2⟩) hle (G := D.G) (le_add_of_nonneg_right zero_le_one) D.aux_lt_lem_180
  refine hsum.trans (le_trans (sum_le_sum fun j _ => ?_) hu)
  rw [D.exp_eq_lem_96 j.2]
  rfl

theorem AuxNs1701.aux_lem_9145 {S S' : (∀ v, Y'' v) → ℚ} (h : D.AuxNs1701 T r) (h' : D.AuxNs1701 W r') (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : AuxNs3436 D.O S T) (hS' : AuxNs3436 D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, AuxNs3436 D.O (S + S') U ∧ D.AuxNs1701 U (r + r') := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  obtain ⟨y', hy'⟩ := Function.ne_iff.1 hW
  let R : Bool → (∀ v, Y v × Y' v) → ℚ := fun b z => cond b (T fun v => (z v).1) (W fun v => (z v).2)
  have h₁ : D.AuxNs1701 (R true) r := h.aux_lem_31009 (AuxNs2818.sub' (fun _ => Prod.fst) fun _ => rfl)
  have h₂ : D.AuxNs1701 (R false) r' := h'.aux_lem_31009 (AuxNs2818.sub' (fun _ => Prod.snd) fun _ => rfl)
  have r₁ : AuxNs451 T (R true) := AuxNs451.sub' (fun v a => (a, y' v)) fun _ => rfl
  have r₂ : AuxNs451 W (R false) := AuxNs451.sub' (fun v a => (y v, a)) fun _ => rfl
  have hsum := AuxNs3436.sum_lem_123 (O := D.O) (S := fun b => cond b S S') (T := R)
    (Bool.forall_bool.2 ⟨⟨h₂.aux_decl_440, r₂.aux_sym_356 hW⟩, h₁.aux_decl_440, r₁.aux_sym_356 hT⟩)
    (Bool.forall_bool.2 ⟨hS'.aux_lem_18878 h₂.aux_decl_440 r₂, hS.aux_lem_18878 h₁.aux_decl_440 r₁⟩)
  obtain ⟨R', hR', hres⟩ := sum_eq_lem_366 (W := fun _ : Bool => fun v => Y v × Y' v) R
  rw [Fintype.sum_bool] at hsum hR'
  exact ⟨_, hsum, hR' ▸ (h₁.aux_lem_31009 (hres true)).add (h₂.aux_lem_31009 (hres false))⟩

end AuxStruct10

end aux_sym_4249.AuxNs3216
