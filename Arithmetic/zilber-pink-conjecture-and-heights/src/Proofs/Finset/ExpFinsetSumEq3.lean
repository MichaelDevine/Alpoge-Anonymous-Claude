module

public import Proofs.Topology.TendstoNhdsFilterLe20
public import Proofs.Topology.EventuallyFilterExp7

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs3216
open AuxNs289

theorem sum_eq_lem_509 {ι M : Type} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j :=
  (sum_filter_of_ne fun j _ => h j).symm.trans (sum_subtype _ (fun j => by simp) f)

structure AuxStruct10 (P Z Ω : Type) [Fintype Ω] where
  O : AuxNs5159
  F : AuxStruct18 P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.AuxNs462 O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace AuxStruct10
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : AuxStruct10 P Z Ω) {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (aux_sym_2072 B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else
  Real.exp (aux_sym_181 D.F D.w D.σ (aux_sym_2072 T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem aux_lt_lem_180 : 0 < D.G :=
  add_pos_of_nonneg_of_pos (D.F.aux_sym_342 _) one_pos

omit [Fintype Z] [DecidableEq Z] in
theorem aux_lt_lem_933 (B : (∀ p, X p) → ℚ) : 0 < D.φ B :=
  Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem aux_eq_lem_12597 {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (aux_sym_6806 B B') = D.φ B * D.φ B' := by
  simp only [φ, D.F.mul _ _ _ h h', add_div, Real.exp_add]

theorem aux_lem_29722 : D.u (0 : (∀ v, Y v) → ℚ) = 0 :=
  if_pos rfl

theorem exp_eq_lem_96 {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) :
    D.u T = Real.exp (aux_sym_181 D.F D.w D.σ (aux_sym_2072 T id) / D.G) :=
  if_neg h

theorem aux_le_lem_41 (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u; split_ifs <;> positivity

theorem aux_le_lem_8865 {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : AuxNs451 S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.aux_lem_29722.trans_le (D.aux_le_lem_41 T)
  rw [D.exp_eq_lem_96 hS, D.exp_eq_lem_96 (h.aux_sym_356 hS), Real.exp_le_exp, div_le_div_iff_of_pos_right D.aux_lt_lem_180]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((D.F.aux_sym_254 _).aux_sym_81 h id) (D.nonneg ω)

theorem aux_eq_lem_12242 (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (aux_sym_6806 S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [show aux_sym_6806 (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, aux_lem_29722]
  rcases eq_or_ne T 0 with rfl | hT
  · simp [show aux_sym_6806 S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, aux_lem_29722]
  rw [D.exp_eq_lem_96 (aux_ne_zero_lem_132 hS hT), D.exp_eq_lem_96 hS, D.exp_eq_lem_96 hT, aux_eq_lem_7021 _ _ hS hT, add_div,
    Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem aux_eq_lem_7130 (x : AuxNs835 P) : aux_sym_181 D.F D.w D.σ (aux_sym_2072 x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  show ∑ ω, D.w ω * D.F.val x = _
  rw [← sum_mul, D.total, one_mul]

theorem aux_eq_lem_14741 {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.exp_eq_lem_96 (aux_ne_zero_lem_129 h _)]
  exact congrArg (fun a => Real.exp (a / D.G))
    ((aux_eq_lem_11732 D.F D.σ (aux_sym_2072 B Sum.inl)).trans (D.aux_eq_lem_7130 (aux_sym_2072 B id)))

def AuxNs1701 (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧
    (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem AuxNs1701.self (h : Integral T) : D.AuxNs1701 T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem AuxNs1701.mono (h : D.AuxNs1701 T r) (hr : r ≤ r') : D.AuxNs1701 T r' := by
  obtain ⟨ι, _, S, e, hi, hs⟩ := h
  exact ⟨ι, _, S, e, hi, hs.trans hr⟩

theorem AuxNs1701.aux_sym_189 (h : D.AuxNs1701 T r) : 0 ≤ r := by
  obtain ⟨_, _, _, -, -, hs⟩ := h
  exact (sum_nonneg fun _ _ => D.aux_le_lem_41 _).trans hs

theorem AuxNs1701.aux_decl_440 (h : D.AuxNs1701 T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hi, -⟩ := h
  choose n hn using hi
  exact fun x => ⟨∑ j, n j x, by simp [hn]⟩

theorem AuxNs1701.add (h : D.AuxNs1701 T r) (h' : D.AuxNs1701 T' r') : D.AuxNs1701 (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨ι', _, S', rfl, hi', hs'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp [Fintype.sum_sum_type], Sum.rec hi hi',
    by simpa [Fintype.sum_sum_type] using add_le_add hs hs'⟩

theorem AuxNs1701.aux_lem_31009 (h : D.AuxNs1701 T r) (hW : AuxNs2818 W T) : D.AuxNs1701 W r := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨A, hA⟩ := hW
  refine ⟨ι, inferInstance, fun j => aux_decl_727 (fun v a b => (A v a b : ℚ)) (S j), ?_,
    fun j => AuxNs2818.aux_decl_440 ⟨A, fun _ => rfl⟩ (hi j),
    (sum_le_sum fun j _ => D.aux_le_lem_8865 ⟨_, fun _ => rfl⟩).trans hs⟩
  funext x
  rw [hA x, sum_eq_of_finset_lem_136]

protected theorem AuxNs1701.aux_sym_6806 (h : D.AuxNs1701 T r) (hW : Integral W) :
    D.AuxNs1701 (aux_sym_6806 T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  refine ⟨ι, inferInstance, fun j => aux_sym_6806 (S j) W, funext fun z => ?_, fun j => (hi j).aux_sym_6806 hW, ?_⟩
  · simp [aux_sym_6806, sum_mul]
  · simpa [aux_eq_lem_12242, ← sum_mul] using mul_le_mul_of_nonneg_right hs (D.aux_le_lem_41 W)

variable [Nonempty P]

theorem AuxNs1701.le {B : (∀ p, X p) → ℚ} (h : D.AuxNs1701 T r) (hB : B ≠ 0)
    (hle : AuxNs3436 D.O (push Sum.inl B) T) : D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  rw [sum_eq_lem_509 _ fun j (hj : S j ≠ 0) => hj] at hle
  rw [sum_eq_lem_509 (fun j => S j ≠ 0) (f := fun j => D.u (S j))
    fun j hj h0 => hj (h0 ▸ D.aux_lem_29722)] at hs
  refine (exp_sum_le_lem_5 (σ := D.σ) D.mod D.nonneg D.total hB
    (fun j : {j // S j ≠ 0} => ⟨hi j, j.2⟩) hle
    (lt_add_one _).le D.aux_lt_lem_180).trans (Eq.trans_le ?_ hs)
  exact sum_congr rfl fun j _ => (D.exp_eq_lem_96 j.2).symm

theorem AuxNs1701.aux_lem_9145 {S S' : (∀ v, Y'' v) → ℚ} (h : D.AuxNs1701 T r) (h' : D.AuxNs1701 W r')
    (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : AuxNs3436 D.O S T) (hS' : AuxNs3436 D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, AuxNs3436 D.O (S + S') U ∧ D.AuxNs1701 U (r + r') := by
  classical
  obtain ⟨t₀, -⟩ := Function.ne_iff.1 hT
  obtain ⟨w₀, -⟩ := Function.ne_iff.1 hW
  obtain ⟨T₁, hT₁, h_step_16535⟩ : ∃ T₁ : (∀ v, Y v × Y' v) → ℚ, AuxNs2818 T₁ T ∧ AuxNs451 T T₁ :=
    ⟨_, AuxNs2818.aux_sym_60 (fun v z => if z.2 = w₀ v then 1 else 0) (fun _ => Prod.fst) fun _ => rfl,
      (AuxNs2818.sub' (fun v y => (y, w₀ v)) fun y => by simp).aux_sym_81⟩
  obtain ⟨W₁, hW₁, aux_sym_637⟩ : ∃ W₁ : (∀ v, Y v × Y' v) → ℚ, AuxNs2818 W₁ W ∧ AuxNs451 W W₁ :=
    ⟨_, AuxNs2818.aux_sym_60 (fun v z => if z.1 = t₀ v then 1 else 0) (fun _ => Prod.snd) fun _ => rfl,
      (AuxNs2818.sub' (fun v y => (t₀ v, y)) fun y => by simp).aux_sym_81⟩
  have h_step_43384 := hT₁.aux_decl_440 h.aux_decl_440
  have aux_sym_10936 := hW₁.aux_decl_440 h'.aux_decl_440
  obtain ⟨R, hR, h_step_10338⟩ := sum_eq_lem_366 fun b => cond b T₁ W₁
  refine ⟨aux_sym_3244 fun b => cond b T₁ W₁, ?_, ?_⟩
  · simpa using AuxNs3436.sum_lem_123 (S := fun b => cond b S S') (T := fun b => cond b T₁ W₁)
      (Bool.forall_bool.2 ⟨⟨aux_sym_10936, aux_sym_637.aux_sym_356 hW⟩, h_step_43384, h_step_16535.aux_sym_356 hT⟩)
      (Bool.forall_bool.2 ⟨hS'.aux_lem_18878 aux_sym_10936 aux_sym_637, hS.aux_lem_18878 h_step_43384 h_step_16535⟩)
  · rw [hR, Fintype.sum_bool]
    exact (h.aux_lem_31009 ((h_step_10338 true).trans hT₁)).add (h'.aux_lem_31009 ((h_step_10338 false).trans hW₁))

end AuxStruct10

end aux_sym_4249.AuxNs3216
