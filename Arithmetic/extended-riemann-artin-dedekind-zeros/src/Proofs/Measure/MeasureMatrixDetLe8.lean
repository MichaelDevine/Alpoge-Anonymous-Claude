module

public import Proofs.ZMod.ZmodNnreal7
public import Proofs.Metric.DistLogNnreal8
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.ZMod.ZmodNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Pair

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem sum_le_lem_240 {ι : Type} (s : Finset ι) (B : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i ∈ s, B i o) ≤ ∑ i ∈ s, aux_sym_297 (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    exact le_of_eq (aux_sym_1069.aux_eq_zero_lem_86 fun _ h => h)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (AuxNs325.aux_le_lem_2945 (B := B a) (C := fun o => ∃ i ∈ s, B i o) ?_).trans (add_le_add le_rfl ih)
    intro o h1 h2 h3
    obtain ⟨i, hi, hb⟩ := h3
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h1 hb
    · exact h2 ⟨i, hi, hb⟩

theorem zmod_lem_126 {m : ℕ} [NeZero m] (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (A : aux_sym_1797 → ∀ α, ZMod (Q α))
    (h_step_27813 : AuxNs2909 (aux_sym_352 X A)) (E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod m) (hE : AuxNs2909 E) {t : ℝ}
    (h_step_37732 : ∀ α, aux_sym_297 (fun o => E o α ≠ aux_sym_4713 m (aux_sym_1850 fun o' => X o' α) o) ≤ t) :
    ∃ E₁ : aux_sym_1797 → Φ × Fin (r + 1) → ZMod m, AuxNs2909 (aux_sym_352 E₁ A) ∧
      (∀ α, aux_sym_297 (fun o => E₁ o α ≠ E o α) ≤ 2 * Fintype.card (Φ × Fin (r + 1)) * t) ∧
      ∀ α, aux_sym_297 (fun o => E₁ o α ≠ aux_sym_4713 m (aux_sym_1850 fun o' => X o' α) o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
  classical
  obtain ⟨-, hA, h_step_18705⟩ := aux_sym_3104.1 h_step_27813
  set V : aux_sym_1797 → Φ × Fin (r + 1) → ZMod m := fun o α => aux_sym_4713 m (aux_sym_1850 fun o' => X o' α) o with h_step_49860
  have hV : auxDef_10189 V X := fun ω ω' h => by
    funext α
    simp only [h_step_49860, aux_sym_4713, aux_sym_1850, h]
  obtain ⟨E₁, h_step_20940, hind, hpr⟩ := AuxNs1721.aux_lem_16378 h_step_18705 hV hE
  have h_step_31769 : Indep E₁ A := AuxNs325.aux_lem_28188 hind (aux_sym_1069.aux_sym_10186 E₁ X)
  have hunion : aux_sym_297 (fun o => E o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
    calc aux_sym_297 (fun o => E o ≠ V o) ≤ aux_sym_297 (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ V o α) :=
          AuxNs325.aux_le_lem_3747 fun o h => by
            by_contra hc
            push Not at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), aux_sym_297 (fun o => E o α ≠ V o α) := sum_le_lem_240 _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), t := Finset.sum_le_sum fun α _ => h_step_37732 α
      _ = Fintype.card (Φ × Fin (r + 1)) * t := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : aux_sym_297 (fun o => E₁ o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := hpr.trans hunion
  refine ⟨E₁, aux_sym_3104.2 ⟨h_step_20940, hA, h_step_31769⟩, fun α => ?_, fun α => ?_⟩
  · refine (AuxNs325.aux_le_lem_2945 (B := fun o => E₁ o ≠ V o) (C := fun o => E o ≠ V o) ?_).trans ?_
    · intro o hb hc ha
      push Not at hb hc
      exact ha (by rw [hb, hc])
    · linarith
  · refine le_trans (AuxNs325.aux_le_lem_3747 (B := fun o => E₁ o ≠ V o) fun o h h' => h ?_) h1
    rw [h']

private theorem det_eq_lem_36 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (matrixDef_314 r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixDef_314]
  · intro i j hij
    simp [matrixDef_314, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]

private theorem aux_injective_lem_233 {R : Type*} [CommRing R] {r : ℕ} (s : R) :
    Function.Injective (aux_sym_8814 (r := r) s) := by
  intro x y h
  have hu : IsUnit (matrixDef_314 r s).det := by rw [det_eq_lem_36]; exact isUnit_one
  have h' := congrArg (fun z => ((matrixDef_314 r s)⁻¹).mulVec z) h
  simp only [aux_sym_8814, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h'
  exact h'

omit [Fintype Φ] [DecidableEq Φ] in
private theorem aux_injective_lem_314 {m : ℕ} (v : AuxNs269) :
    Function.Injective (zmodDef_77 (Φ := Φ) (r := r) (m := m) v) := by
  intro x y h
  funext p
  cases v with
  | none =>
    have h1 := congrFun h (p.1, Fin.rev p.2)
    simpa [zmodDef_77] using h1
  | some u =>
    have hφ : (fun l => x (p.1, l)) = fun l => y (p.1, l) := by
      apply aux_injective_lem_233 (u : ZMod m)
      funext i
      exact congrFun h (p.1, i)
    exact congrFun hφ p.2

private def aux_sym_10482 (m : ℕ) [NeZero m] (v : AuxNs269) :
    (Φ × Fin (r + 1) → ZMod m) ≃ (Φ × Fin (r + 1) → ZMod m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (aux_injective_lem_314 v))

theorem aux_lem_18355 {m : ℕ} [NeZero m] (v : AuxNs269) {Γ : Type} [Fintype Γ]
    {E₁ : aux_sym_1797 → Φ × Fin (r + 1) → ZMod m} {Z : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E₁ Z)) :
    AuxNs2909 (aux_sym_352 (fun o => zmodDef_77 v (E₁ o)) Z) :=
  aux_sym_1069.aux_lem_17925 h ((aux_sym_10482 (Φ := Φ) (r := r) m v).prodCongr (Equiv.refl Γ))

private def auxDef_8849 (m : ℕ) :
    ((Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α))) ≃ (∀ α : Φ × Fin (r + 1), ZMod m × ZMod (Q α)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem of_zmod_lem_133 {m : ℕ} [NeZero m] {F : aux_sym_1797 → Φ × Fin (r + 1) → ZMod m} {A : aux_sym_1797 → ∀ α, ZMod (Q α)}
    (h : AuxNs2909 (aux_sym_352 F A)) :
    AuxNs2970 (fun α => aux_sym_352 (fun o => F o α) (fun o => A o α)) ∧
      ∀ α, AuxNs2909 (aux_sym_352 (fun o => F o α) (fun o => A o α)) := by
  have hu := aux_sym_1069.aux_lem_17925 h (auxDef_8849 (Q := Q) m)
  have h2 := (aux_iff_lem_1763 (E := fun α o => (F o α, A o α))).1 hu
  exact ⟨h2.2, h2.1⟩

omit [Fintype Φ] [DecidableEq Φ] in
private theorem eq_of_zmod_lem_237 {m : ℕ} (v : AuxNs269) {e e' : Φ × Fin (r + 1) → ZMod m} (α : Φ × Fin (r + 1))
    (h : ∀ l, e (α.1, l) = e' (α.1, l)) : zmodDef_77 v e α = zmodDef_77 v e' α := by
  cases v with
  | none => exact h _
  | some u =>
    show aux_sym_8814 (u : ZMod m) (fun l => e (α.1, l)) α.2 = aux_sym_8814 (u : ZMod m) (fun l => e' (α.1, l)) α.2
    congr 1
    funext l
    exact h l

private theorem zmod_eq_lem_251 {m : ℕ} (u : ℤ) (x : Fin (r + 1) → ℤ) (i : Fin (r + 1)) :
    ((aux_sym_8814 u x i : ℤ) : ZMod m) = aux_sym_8814 (u : ZMod m) (fun l => (x l : ZMod m)) i := by
  simp only [aux_sym_8814, Matrix.mulVec, dotProduct, matrixDef_314]
  push_cast
  rfl

omit [Fintype Φ] [DecidableEq Φ] in
private theorem zmod_eq_lem_124 {m : ℕ} (v : AuxNs269) (x : Φ × Fin (r + 1) → ℤ) (α : Φ × Fin (r + 1)) :
    zmodDef_77 v (fun β => (x β : ZMod m)) α = ((aux_decl_980 v x α : ℤ) : ZMod m) := by
  cases v with
  | none => rfl
  | some u => exact (zmod_eq_lem_251 u (fun l => x (α.1, l)) α.2).symm

private theorem aux_le_lem_435 (l i : ℕ) : l.choose i * 2 ^ (l - i) ≤ 3 ^ l := by
  rcases le_or_gt i l with h | h
  · have e := add_pow (2 : ℕ) 1 l
    rw [show (2 : ℕ) + 1 = 3 by norm_num] at e
    rw [e]
    have hk : l - i ∈ Finset.range (l + 1) := Finset.mem_range.2 (by omega)
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => Nat.zero_le _) hk)
    rw [one_pow, mul_one, Nat.choose_symm h, mul_comm, Nat.cast_id]
  · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    exact Nat.zero_le _

omit [Fintype Φ] [DecidableEq Φ] in
private theorem aux_le_lem_5478 (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2) {q₀ : ℝ}
    (x : Φ × Fin (r + 1) → ℤ) (hx0 : ∀ β, 0 ≤ x β) (hx : ∀ β, (x β : ℝ) ≤ q₀) (α : Φ × Fin (r + 1)) :
    |(aux_decl_980 v x α : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := by
  have hq₀ : 0 ≤ q₀ := le_trans (by exact_mod_cast hx0 α) (hx α)
  have h3 : (1 : ℝ) ≤ (r + 1) * 3 ^ r := by
    have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  cases v with
  | none =>
    show |((x (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ _
    rw [abs_of_nonneg (by exact_mod_cast hx0 _)]
    nlinarith [hx (α.1, Fin.rev α.2)]
  | some u =>
    have hu := aux_sym_6589 u rfl
    show |((aux_sym_8814 u (fun l => x (α.1, l)) α.2 : ℤ) : ℝ)| ≤ _
    simp only [aux_sym_8814, Matrix.mulVec, dotProduct, matrixDef_314]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_step_12338 : ∀ l : Fin (r + 1),
        |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)| ≤ 3 ^ r * q₀ := by
      intro l
      have hul : |(u : ℝ)| ≤ 2 := by exact_mod_cast hu
      have hc : (((l : ℕ).choose α.2 : ℕ) : ℝ) * 2 ^ ((l : ℕ) - α.2) ≤ 3 ^ r := by
        have h1 : (((l : ℕ).choose α.2 * 2 ^ ((l : ℕ) - α.2) : ℕ) : ℝ) ≤ ((3 ^ (l : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast aux_le_lem_435 _ _
        push_cast at h1
        exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((l : ℕ).choose α.2 : ℕ) : ℝ)), abs_pow,
        abs_of_nonneg (by exact_mod_cast hx0 _ : (0 : ℝ) ≤ (x (α.1, l) : ℝ))]
      have hp : |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 2 ^ ((l : ℕ) - α.2) := pow_le_pow_left₀ (abs_nonneg _) hul _
      have hcp : (((l : ℕ).choose α.2 : ℕ) : ℝ) * |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 3 ^ r :=
        le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) hc
      exact mul_le_mul hcp (hx _) (by exact_mod_cast hx0 _) (by positivity)
    calc ∑ l : Fin (r + 1), |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)|
        ≤ ∑ _l : Fin (r + 1), 3 ^ r * q₀ := Finset.sum_le_sum fun l _ => h_step_12338 l
      _ = (r + 1) * 3 ^ r * q₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem le_of_zmod_lem_74 {m : ℕ} [NeZero m] (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (A : aux_sym_1797 → ∀ α, ZMod (Q α)) (h_step_27813 : AuxNs2909 (aux_sym_352 X A))
    (E₁ : aux_sym_1797 → Φ × Fin (r + 1) → ZMod m) {s q₀ : ℝ} (hq₀ : ∀ β, (Q' β : ℝ) ≤ q₀)
    (hs : ∀ β, aux_sym_297 (fun o => E₁ o β ≠ aux_sym_4713 m (aux_sym_1850 fun o' => X o' β) o) ≤ s) (α : Φ × Fin (r + 1)) :
    aux_sym_297 (fun o => zmodDef_77 v (E₁ o) α + aux_sym_4713 m (aux_sym_1850 fun o' => A o' α) o ≠
             aux_sym_4713 m (aux_sym_1850 fun o' => zmodDef_66 (A o') (aux_decl_980 v (lift (X o'))) α) o) ≤
      (r + 1) * s + (r + 1) * 3 ^ r * q₀ / Q α := by
  classical
  obtain ⟨-, hA, h_step_18705⟩ := aux_sym_3104.1 h_step_27813
  have h_step_13381 : AuxNs2909 fun o => A o α := ((aux_iff_lem_1763 (E := fun β o => A o β)).1 hA).1 α
  set d : aux_sym_1797 → ℤ := fun o => aux_decl_980 v (lift (X o)) α with hd
  have hI : Indep (fun o => A o α) d :=
    Indep.mono h_step_18705.symm (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [hd, h])
  have hb : ∀ o, |(d o : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := fun o =>
    aux_le_lem_5478 v aux_sym_6589 (lift (X o)) (fun β => Int.natCast_nonneg _) (fun β => by
      have h1 : ((X o β).val : ℝ) < Q' β := by exact_mod_cast ZMod.val_lt (X o β)
      simp only [lift, Int.cast_natCast]
      linarith [hq₀ β]) α
  have hw := aux_sym_4249.aux_sym_1256.aux_le_lem_4354 h_step_13381 hI hb
  have hrows : aux_sym_297 (fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ aux_sym_4713 m (aux_sym_1850 fun o' => X o' (α.1, l)) o) ≤ (r + 1) * s := by
    refine (sum_le_lem_240 _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => hs (α.1, l)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  refine (AuxNs325.aux_le_lem_2945 (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ aux_sym_4713 m (aux_sym_1850 fun o' => X o' (α.1, l)) o)
    (C := fun o => aux_sym_1850 (aux_sym_76 (fun o => A o α) d) o ≠ aux_sym_1850 (fun o => A o α) o + d o) ?_).trans
    (add_le_add hrows ?_)
  · intro o hB hC aux_sym_8036
    apply aux_sym_8036
    push Not at hB hC
    have e1 : zmodDef_77 v (E₁ o) α = ((d o : ℤ) : ZMod m) := by
      rw [eq_of_zmod_lem_237 v α (e' := fun β => (lift (X o) β : ZMod m)) fun l => hB l (Finset.mem_univ _)]
      exact zmod_eq_lem_124 v _ α
    rw [e1]
    change (d o : ZMod m) + ((aux_sym_1850 (fun o => A o α) o : ℤ) : ZMod m) = ((aux_sym_1850 (aux_sym_76 (fun o => A o α) d) o : ℤ) : ZMod m)
    rw [hC]
    push_cast
    ring
  · simpa [mul_div_assoc] using hw

end aux_sym_10207.Pair
