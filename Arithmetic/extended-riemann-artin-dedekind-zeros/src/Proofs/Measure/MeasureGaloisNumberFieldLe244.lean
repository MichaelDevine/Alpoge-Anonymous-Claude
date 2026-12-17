module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureZmodNnrealEq5
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs182
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833 aux_sym_9833.Field

theorem sum_le_of_finset_lem_39 {κ : Type} (s : Finset κ) (A : κ → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, aux_sym_297 (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (AuxNs325.aux_eq_zero_lem_490 fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (AuxNs325.aux_le_lem_2945 (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

def zmodDef_209 (k q : ℕ) (x : ZMod q) (u : ZMod k) : ZMod k :=
  if x.val < q / k * k then ((x.val : ℤ) : ZMod k) else u

theorem zmod_finset_eq_lem_12 (m : ℕ) (c : ZMod (m + 1)) (a : ℕ) :
    (∑ i ∈ Finset.range (a * (m + 1)), if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0) = a := by
  classical
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    congr 1
    have h : ∀ i : ℕ, (((a * (m + 1) + i : ℕ) : ZMod (m + 1))) = (i : ZMod (m + 1)) := by
      intro i
      have h0 : ((m : ZMod (m + 1)) + 1) = 0 := by
        rw [← Nat.cast_succ]
        exact ZMod.natCast_self _
      push_cast
      rw [h0, mul_zero, zero_add]
    refine (Finset.sum_congr rfl fun x _ => if_congr (Q := ((x : ℕ) : ZMod (m + 1)) = c)
      ⟨fun e => (h x).symm.trans e, fun e => (h x).trans e⟩ rfl rfl).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0)]
    refine (Finset.sum_congr rfl fun (x : Fin (m + 1)) _ => if_congr (Q := @Eq (ZMod (m + 1)) x c)
      ⟨fun e => (ZMod.natCast_zmod_val (n := m + 1) x).symm.trans e,
        fun e => (ZMod.natCast_zmod_val (n := m + 1) x).trans e⟩ rfl rfl).trans ?_
    simp only [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_eq_one.2 ⟨c, by ext y; simp; exact Finset.mem_singleton.symm⟩

theorem zmod_lem_23 (k q : ℕ) [NeZero k] [NeZero q] (hk : k ≤ q) :
    AuxNs234 (fun z : ZMod q × ZMod k => zmodDef_209 k q z.1 z.2) := by
  classical
  intro c
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hx : ∀ x : ZMod (n + 1), (∑ u : ZMod (m + 1), if zmodDef_209 (m + 1) (n + 1) x u = c then 1 else 0) =
      if x.val < (n + 1) / (m + 1) * (m + 1) then (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0)
      else 1 := by
    intro x
    unfold zmodDef_209
    by_cases h1 : x.val < (n + 1) / (m + 1) * (m + 1)
    · simp only [h1, ite_true, Int.cast_natCast]
      by_cases h2 : ((x.val : ℕ) : ZMod (m + 1)) = c
      · simp [h2]
      · simp only [h2, ite_false, Finset.sum_const_zero]
    · simp only [h1, ite_false]
      exact Finset.sum_ite_eq' Finset.univ c (fun _ => 1) |>.trans (by simp)
  rw [Finset.sum_congr rfl fun x _ => hx x]
  rw [show (∑ x : ZMod (n + 1), if x.val < (n + 1) / (m + 1) * (m + 1) then
      (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) =
      ∑ i ∈ Finset.range (n + 1), if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1 from
    Fin.sum_univ_eq_sum_range (fun i => if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) (n + 1)]
  set a := (n + 1) / (m + 1)
  have ha : a * (m + 1) ≤ n + 1 := Nat.div_mul_le_self _ _
  rw [← Finset.sum_range_add_sum_Ico _ ha]
  have e1 : (∑ i ∈ Finset.range (a * (m + 1)), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = (m + 1) * a := by
    conv_rhs => rw [← zmod_finset_eq_lem_12 m c a]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left_iff.2 fun hn => absurd (Finset.mem_range.1 hi) hn]
    split_ifs <;> simp
  have e2 : (∑ i ∈ Finset.Ico (a * (m + 1)) (n + 1), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = n + 1 - a * (m + 1) := by
    rw [Finset.sum_congr rfl fun i hi => ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.2 (Finset.mem_Ico.1 hi).1))]
    simp
  rw [e1, e2]
  rw [Nat.mul_comm]
  omega

theorem aux_lem_5835 {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → Type} [∀ s, Fintype (A s)]
    [∀ s, Fintype (B s)] (f : ∀ s, A s → B s) (hf : ∀ s, AuxNs234 (f s)) :
    AuxNs234 (fun (x : ∀ s, A s) s => f s (x s)) := by
  intro c
  have e : {x : ∀ s, A s // (fun s => f s (x s)) = c} ≃ ∀ s, {a // f s a = c s} :=
    (Equiv.subtypeEquivRight fun x => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun s a => f s a = c s))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => hf s (c s)

theorem card_le_lem_271 (k q : ℕ) [NeZero k] [NeZero q] :
    (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ k := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ (Finset.Ico (q / k * k) q).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨Nat.le_of_not_lt hx, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at h1
  have h2 := Nat.div_add_mod q k
  have h3 := Nat.mod_lt q hk
  have h4 : q / k * k = k * (q / k) := Nat.mul_comm _ _
  omega

theorem aux_lem_2926 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} (hf : AuxNs234 f) :
    AuxNs234 (fun z : A × C => (f z.1, z.2)) := by
  intro c
  have e : {z : A × C // (f z.1, z.2) = c} ≃ {a // f a = c.1} :=
    { toFun := fun z => ⟨z.1.1, congrArg Prod.fst z.2⟩
      invFun := fun a => ⟨(a.1, c.2), Prod.ext a.2 rfl⟩
      left_inv := fun z => by
        obtain ⟨⟨a, b⟩, h⟩ := z
        obtain rfl : b = c.2 := congrArg Prod.snd h
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf c.1]

theorem zmod_card_le_lem_6 {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : Type} [Fintype Γ] (k : ℕ) [NeZero k] (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 D (q i))
    (V : aux_sym_1797 → Γ) (hk : ∀ i, k ≤ q i) (hX : AuxNs2909 (fun o => ((fun i => X i o), V o))) :
    ∃ Ê : ι → aux_sym_1797 → aux_sym_8728 D k, AuxNs2909 (fun o => ((fun i => Ê i o), V o)) ∧
      ∀ i, aux_sym_297 (fun o => Ê i o ≠ fun j => (((X i o j).val : ℤ) : ZMod k)) ≤ Fintype.card D * (k : ℝ) / q i := by
  classical
  obtain ⟨F, hF, h_step_40983⟩ := aux_lem_9289 (ι → D → ZMod k) (Z := fun o => ((fun i => X i o), V o)) hX.1
  have hP : AuxNs2909 (aux_sym_352 (fun o => ((fun i => X i o), V o)) F) := aux_sym_3104.2 ⟨hX, hF, h_step_40983.symm⟩
  let e : ((∀ i, aux_sym_8728 D (q i)) × Γ) × (ι → D → ZMod k) ≃ (∀ p : ι × D, ZMod (q p.1) × ZMod k) × Γ :=
    { toFun := fun z => (fun p => (z.1.1 p.1 p.2, z.2 p.1 p.2), z.1.2)
      invFun := fun y => ((fun i j => (y.1 (i, j)).1, y.2), fun i j => (y.1 (i, j)).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := aux_sym_1069.aux_lem_17925 hP e
  have h2 := AuxNs2909.comp h1 (aux_lem_2926 (C := Γ)
    (aux_lem_5835 (fun (p : ι × D) (z : ZMod (q p.1) × ZMod k) => zmodDef_209 k (q p.1) z.1 z.2)
      fun (p : ι × D) => zmod_lem_23 k (q p.1) (hk p.1)))
  have h3 := aux_sym_1069.aux_lem_17925 h2 (Equiv.prodCongr (Equiv.curry ι D (ZMod k)) (Equiv.refl Γ))
  refine ⟨fun i o j => zmodDef_209 k (q i) (X i o j) (F o i j), h3, fun i => ?_⟩
  have hsub : ∀ o, (fun j => zmodDef_209 k (q i) (X i o j) (F o i j)) ≠ (fun j => (((X i o j).val : ℤ) : ZMod k)) →
      ∃ j ∈ (Finset.univ : Finset D), ¬ (X i o j).val < q i / k * k := by
    intro o h
    by_contra hn
    push Not at hn
    exact h (funext fun j => by simp [zmodDef_209, hn j (Finset.mem_univ j)])
  refine (AuxNs325.aux_le_lem_3747 hsub).trans ((sum_le_of_finset_lem_39 _ _).trans ?_)
  have h_step_54353 : AuxNs2909 (fun o i => X i o) := aux_sym_1069.aux_sym_9113 (E' := V) hX
  have hj : ∀ j, aux_sym_297 (fun o => ¬ (X i o j).val < q i / k * k) ≤ (k : ℝ) / q i := by
    intro j
    let g : (∀ i, aux_sym_8728 D (q i)) →+ ZMod (q i) := (Pi.evalAddMonoidHom (fun _ => ZMod (q i)) j).comp
      (Pi.evalAddMonoidHom (fun i => aux_sym_8728 D (q i)) i)
    have hg : Function.Surjective g := fun z => ⟨Pi.single i (Pi.single j z), by simp [g]⟩
    have hu : AuxNs2909 (fun o => X i o j) := AuxNs2909.comp h_step_54353 (aux_lem_30302 g hg)
    rw [aux_sym_1069.aux_eq_lem_2616 hu (fun x : ZMod (q i) => ¬ x.val < q i / k * k)]
    unfold aux_sym_10343.aux_sym_297
    rw [ZMod.card]
    gcongr
    have := card_le_lem_271 k (q i)
    convert this
  calc ∑ j ∈ (Finset.univ : Finset D), aux_sym_297 (fun o => ¬ (X i o j).val < q i / k * k)
      ≤ ∑ _j ∈ (Finset.univ : Finset D), (k : ℝ) / q i := Finset.sum_le_sum fun j _ => hj j
    _ = Fintype.card D * (k : ℝ) / q i := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end aux_sym_10207.AuxNs3964.MeasureGaloisNs182

namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs182
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_65 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [AuxNs3964.aux_sym_81, zmodDef_268, AuxNs305.AuxNs1686.algHomDef_175, aux_eq_lem_9834]

theorem aux_le_lem_3929 (E : AuxNs3964 L) (hE : E.AuxNs149 2) : E.Z ≤ E.sc.T :=
  (le_self_pow₀ (le_trans (by norm_num) E.aux_sym_5516) (by norm_num)).trans hE.2.1

theorem card_le_lem_107 (E : AuxNs3964 L) (hcR : 2 ≤ E.aux_sym_2847) (hZT : E.Z ≤ E.sc.T) :
    32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have hW := E.aux_sym_7415.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) hW.2.2.1
  have h_step_45884 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ aux_sym_9572
  have h_step_21650 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ h_step_45884 hcR).trans hW.2.2.2.1
  have h_step_11548 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ h_step_45884) h_step_21650
  have h_step_44419 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [AuxNs3964.Υ, Nat.cast_pow]; exact E.fld_1571
  have h_step_55298 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_step_11548 (by norm_num)).trans h_step_44419
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.aux_sym_10850) _
    exact_mod_cast (h1.le.trans h2)
  have h_step_53920 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have h_step_34208 : E.g.β⁻¹ ≤ E.sc.τ := E.aux_sym_7415.1.1.2
  have h_step_45916 : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul h_step_34208 (h_step_21650.trans h_step_55298) (by positivity) E.sc.aux_sym_3445.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.aux_sym_5686]) (by linarith)
  linarith

theorem card_le_lem_20 (E : AuxNs3964 L) (hd : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ) {r q : ℕ}
    (hq : E.P ^ r * E.Υ ^ 2 ≤ q) : Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have h_step_42166 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have hP0 : 0 < E.P := lt_of_lt_of_le (by norm_num) E.aux_sym_10850
  have h_step_50477 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hP0 r
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hq
  have aux_sym_2439 : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos h_step_50477 (by positivity)) hq'
  have h_step_31128 : 0 ≤ E.sc.τ := E.sc.aux_sym_3445.le
  have h_step_45319 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ h_step_42166 (by norm_num)
  have a1 := mul_le_mul_of_nonneg_right hd h_step_50477.le
  have a2 := mul_le_mul_of_nonneg_left hq' h_step_31128
  rw [div_le_iff₀ aux_sym_2439]
  nlinarith [mul_nonneg (mul_nonneg h_step_31128 h_step_50477.le) (sub_nonneg.2 h_step_45319)]

end aux_sym_10207.AuxNs3964.MeasureGaloisNs182

namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_5675 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Fintype Γ] (r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (Y : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (V : aux_sym_1797 → Γ),
      AuxNs2909 (fun o => ((fun i => Y i o), V o)) → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      ∃ Ê : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r), AuxNs2909 (fun o => ((fun i => Ê i o), V o)) ∧
        ∀ i, aux_sym_297 (fun o => Ê i o ≠ E.aux_sym_81 r (Y i) o) ≤ E.sc.τ / 32 := by
  refine ⟨2, fun E hE ι _ _ Γ _ r q _ Y V hU hq => ?_⟩
  have hd := MeasureGaloisNs182.card_le_lem_107 E hE.1 (MeasureGaloisNs182.aux_le_lem_3929 E hE)
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) (hq i)
  obtain ⟨Ê, h_step_53101, h_step_18966⟩ := MeasureGaloisNs182.zmod_card_le_lem_6 (E.P ^ r) q Y V hk hU
  refine ⟨Ê, h_step_53101, fun i => ?_⟩
  have h1 : ∀ o, E.aux_sym_81 r (Y i) o = fun j => (((Y i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (MeasureGaloisNs182.zmod_eq_lem_65 E r (Y i) o)
  simp only [h1]
  exact (h_step_18966 i).trans (MeasureGaloisNs182.card_le_lem_20 E hd (hq i))

theorem aux_le_lem_647 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {Γ : Type} [Fintype Γ] (r q' : ℕ) [NeZero q'] (Y : aux_sym_1797 → aux_sym_8728 E.w.D q') (V : aux_sym_1797 → Γ),
      AuxNs2909 (fun o => (Y o, V o)) → E.P ^ r * E.Υ ^ 2 ≤ q' →
      ∃ Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r), AuxNs2909 (fun o => (Ê o, V o)) ∧
        aux_sym_297 (fun o => Ê o ≠ E.aux_sym_81 r Y o) ≤ E.sc.τ / 32 := by
  obtain ⟨c, hc⟩ := aux_le_lem_5675 (L := L)
  refine ⟨c, fun E hE Γ _ r q' _ Y V hU hq => ?_⟩
  let e : aux_sym_8728 E.w.D q' × Γ ≃ (Unit → aux_sym_8728 E.w.D q') × Γ :=
    { toFun := fun z => (fun _ => z.1, z.2)
      invFun := fun y => (y.1 (), y.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨Ê, h_step_53101, h_step_18966⟩ := @hc E hE Unit _ _ Γ _ r (fun _ => q') (fun _ => inferInstance) (fun _ => Y) V
    (aux_sym_1069.aux_lem_17925 hU e) (fun _ => hq)
  let e' : (Unit → aux_sym_8728 E.w.D (E.P ^ r)) × Γ ≃ aux_sym_8728 E.w.D (E.P ^ r) × Γ :=
    { toFun := fun y => (y.1 (), y.2)
      invFun := fun z => (fun _ => z.1, z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨Ê (), aux_sym_1069.aux_lem_17925 h_step_53101 e', h_step_18966 ()⟩

theorem aux_le_lem_8171 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (r q q₁ : ℕ) [NeZero q] [NeZero q₁] (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (Y : aux_sym_1797 → aux_sym_8728 E.w.D q₁),
      AuxNs2909 (fun o => (X o, Y o)) → q₁ * E.Υ ≤ q →
      aux_sym_297 (fun o => E.w.algHomDef_175 1 (E.aux_sym_10502 X Y) o ≠ E.w.algHomDef_175 1 X o + E.w.algHomDef_175 1 Y o) ≤ E.sc.τ / 32 ∧
        aux_sym_297 (fun o => E.aux_sym_81 r (E.aux_sym_10502 X Y) o ≠ E.aux_sym_81 r X o + E.aux_sym_81 r Y o) ≤ E.sc.τ / 32 := by
  classical
  refine ⟨2, fun E hE r q q₁ _ _ X Y hU hq => ?_⟩
  have hd := MeasureGaloisNs182.card_le_lem_107 E hE.1 (MeasureGaloisNs182.aux_le_lem_3929 E hE)
  have hX : AuxNs2909 X := aux_sym_1069.aux_sym_9113 (E := X) (E' := Y) hU
  have aux_sym_1386 : q₁ ≤ q := le_trans (Nat.le_mul_of_pos_right q₁ (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) hq
  have aux_sym_6589 : ∀ o, ¬ (∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) →
      ∀ j, (E.aux_sym_10502 X Y o j).val = (X o j).val + (Y o j).val := by
    intro o hn j
    have h1 : (X o j).val < q - q₁ := by
      by_contra h
      exact hn ⟨j, Finset.mem_univ j, Nat.le_of_not_lt h⟩
    have h2 := ZMod.val_lt (Y o j)
    simp only [AuxNs3964.aux_sym_10502]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (Y o j).val < q),
      Nat.mod_eq_of_lt (by omega)]
  have hW : aux_sym_297 (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) ≤ E.sc.τ / 32 := by
    refine (MeasureGaloisNs182.sum_le_of_finset_lem_39 _ _).trans ?_
    have hj : ∀ j, aux_sym_297 (fun o => q - q₁ ≤ (X o j).val) ≤ (q₁ : ℝ) / q := by
      intro j
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod q) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have h_step_22776 : AuxNs2909 (fun o => X o j) := by
        have := AuxNs2909.comp hX (aux_lem_30302 _ hs)
        convert this using 1
        funext o
        rfl
      have := aux_sym_9833.MeasureZmodNs130.le_of_zmod_lem_30 h_step_22776 (q - q₁)
      rwa [Nat.sub_sub_self aux_sym_1386] at this
    have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_step_55426 : (q₁ : ℝ) * E.Υ ≤ q := by exact_mod_cast hq
    calc ∑ j ∈ (Finset.univ : Finset E.w.D), aux_sym_297 (fun o => q - q₁ ≤ (X o j).val)
        ≤ ∑ _j ∈ (Finset.univ : Finset E.w.D), (q₁ : ℝ) / q := Finset.sum_le_sum fun j _ => hj j
      _ = Fintype.card E.w.D * (q₁ : ℝ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ E.sc.τ / 32 := by
        rw [div_le_iff₀ aux_sym_2439]
        have a1 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg q₁ : (0 : ℝ) ≤ q₁)
        have a2 := mul_le_mul_of_nonneg_left h_step_55426 E.sc.aux_sym_3445.le
        nlinarith
  constructor
  · refine (aux_sym_9833.MeasureZmodNs130.aux_le_lem_3112
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    simp only [AuxNs305.AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850, aux_sym_6589 o hn, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  · refine (aux_sym_9833.MeasureZmodNs130.aux_le_lem_3112
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    funext j
    simp only [Pi.add_apply, MeasureGaloisNs182.zmod_eq_lem_65, aux_sym_6589 o hn j, Nat.cast_add, Int.cast_add]

end aux_sym_10207.AuxNs3964

end
