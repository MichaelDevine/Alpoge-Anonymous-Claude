module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldEq135
public import Proofs.Measure.MeasureGaloisNumberFieldLe390
public import Proofs.Measure.MeasurableMeasureIntegralEq50
public import Proofs.Measure.MeasureDistLogLe22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.aux_sym_1256.AuxNs325 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_le_lem_36 (w : AuxNs1686 L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {q : ℕ} [NeZero q] {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (_ : Nonempty Θ) (E : aux_sym_1797 → ZMod ((P : ℕ) ^ n))
      (Q : aux_sym_1797 → Θ) (dec : ZMod ((P : ℕ) ^ n) × Θ → aux_sym_8728 w.D q),
      Function.Injective dec ∧ AuxNs2909 (aux_sym_352 E Q) ∧
        w.AuxNs4512 P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (w.algHomDef_175 β X) ∧
        aux_sym_297 (fun o => X o ≠ dec (E o, Q o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  let aux_sym_1384 : ∀ Γ : Type, Γ ≃ (Unit → Γ) := fun Γ =>
    { toFun := fun x _ => x, invFun := fun g => g (), left_inv := fun _ => rfl,
      right_inv := fun g => funext fun u => by cases u; rfl }
  have h_step_45997 : AuxNs2909 (fun o (_ : Unit) => X o) := aux_lem_17925 hX (aux_sym_1384 _)
  obtain ⟨Θ, hF, hD, hN, E, Q, dec, hinj, h_step_23599, hU, -, hpr⟩ :=
    zmod_le_lem_13 w (β := β) (σ := Unit) (q := fun _ => q) (X := fun _ => X) h_step_45997 (aux_lem_10750 ())
      (aux_lem_29309 h_step_45997.1) hP (n := n) (fun _ => hm)
  have hUp : AuxNs2909 (aux_sym_352 (E ()) (Q ())) := by
    exact aux_lem_17925 hU (Equiv.piUnique fun α : Unit => ZMod ((P : ℕ) ^ n) × Θ α)
  refine ⟨Θ (), hF (), hD (), hN (), E (), Q (), dec (), hinj (), hUp, ⟨aux_sym_9113 hUp, le_trans (aux_le_lem_3747 ?_) (hpr ())⟩,
    hpr ()⟩
  intro o aux_sym_8036 heq
  apply aux_sym_8036
  show E () o = w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (X o))
  rw [heq, h_step_23599]

theorem aux_eq_lem_16071 {K : Type} [Field K] (W : AuxStruct53 K) {Γ Γ' Θ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Θ] [DecidableEq Θ] [Fintype Γ'] [DecidableEq Γ'] (dec : Γ × Θ → Γ') (h_step_31253 : Function.Injective dec)
    (E : aux_sym_1797 → Γ) (Q : aux_sym_1797 → Θ) :
    aux_sym_9505 W (fun o => dec (E o, Q o)) = aux_sym_9505 W (aux_sym_352 E Q) := by
  refine aux_eq_lem_12077 (fun o o' h => ?_) (fun o o' h => ?_)
  · have h' : (E o, Q o) = (E o', Q o') := h
    show dec (E o, Q o) = dec (E o', Q o')
    rw [h']
  · exact h_step_31253 h

theorem AuxNs1686.eq_of_zmod_prime_lem_23 (w : AuxNs1686 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) {Δ : Type} {Z : aux_sym_1797 → Δ}
    (h_step_26938 : Indep E Z) : aux_sym_6129 (aux_sym_9505 (w.A.res P) (aux_sym_352 E Z)) (w.aux_sym_345.aux_decl_194 P n a E) = aux_sym_9833.Cone.aux_sym_127 P n a :=
  w.aux_sym_345.eq_of_zmod_prime_lem_23 P hP ha hE h_step_26938

theorem AuxNs1686.AuxNs3805.zmod_dist_le_of_nnreal_lem_5 (w : AuxNs1686 L) {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q a) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n sc.τ E (w.algHomDef_175 β X) →
      dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a E) ≤ sc.e) :
    ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a E) ≤ sc.e ∧
      |aux_sym_6129 (aux_sym_9505 (w.A.res P) X) (w.aux_sym_345.aux_decl_194 P sc.n a E) - integralNnrealFinsetDef_3 sc.n a| ≤
        (aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.aux_sym_5458 := J.aux_sym_1790 hP
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have he1 := sc.aux_sym_2272
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hτ := sc.aux_sym_3445
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have h_step_344 : sc.lo ≤ P := (sc.aux_sym_7862 P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_43370 _
  have h_step_33655 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (le_trans hP0 h_step_43370) _
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have aux_sym_903 := J.hat
  have h_step_29079 : sc.Y ^ sc.n ≤ sc.τ * q := by
    have h_step_42554 : sc.Y ^ sc.n ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
      have : (1 : ℝ) ≤ 10 * (Fintype.card w.D : ℝ) := by linarith
      nlinarith
    linarith
  have h_step_13443 := sc.fld_2523
  have h_step_14050 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ aux_sym_4786] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have aux_sym_1714 : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, _, _, _, E, aux_sym_4709, dec, hinj, h_step_4984, h_step_29080, h_step_33117⟩ := zmod_le_lem_36 w (β := β) hSp hX aux_sym_1714
  have h_step_31128 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (⟨h_step_29080.1, le_trans h_step_29080.2 h_step_31128⟩), ?_⟩
  have h_step_7542 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  have h_step_9352 : Indep E aux_sym_4709 := (aux_sym_3104.mp h_step_4984).2.2
  have h_step_7890 := w.eq_of_zmod_prime_lem_23 P h_step_7542 J.aux_sym_3831 (aux_sym_9113 h_step_4984) h_step_9352
  rw [eq_of_measurable_prime_lem w.aux_sym_545 P J.aux_sym_3831.1 J.supp h_step_344, ← aux_eq_lem_16071 (w.A.res P) dec hinj E aux_sym_4709] at h_step_7890
  have h_step_16090 : Loc (fun o => dec (E o, aux_sym_4709 o)) := h_step_4984.1.comp dec
  have hcard : Real.log (Fintype.card (aux_sym_8728 w.D q)) ≤ sc.T := by
    rw [w.card_eq_lem_11]; push_cast; rw [Real.log_pow]; exact J.log_fld_15
  have h_step_14999 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ aux_sym_4786]; nlinarith
  have h_step_45546 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_step_14999 4
  have h_step_27691 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have h_step_35405 := dist_le_of_log_card_lem_3 (w.A.res P) hX.1 h_step_16090 h_step_33117 h_step_27691 hcard
  have aux_sym_6822 := aux_le_lem_6175 hT he he1 (by positivity) (le_trans h_step_31128 h_step_13443)
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.aux_sym_345.aux_decl_194 P sc.n a E := ⟨_, rfl⟩
  rw [← hc]
  rw [← hc] at h_step_7890
  have hnc : aux_sym_2804 (c) ≤ aux_sym_2804 (J.Y X) + sc.e := by
    have h_step_35581 := dist_triangle (c) (w.aux_sym_27 P (J.Y X)) 0
    have h_step_48525 : dist (c) (w.aux_sym_27 P (J.Y X)) ≤ sc.e := by
      have h0 := hQ E ⟨h_step_29080.1, le_trans h_step_29080.2 h_step_31128⟩
      rw [← hc] at h0
      exact (dist_comm _ _).le.trans h0
    have hr : aux_sym_2804 (w.aux_sym_27 P (J.Y X)) = aux_sym_2804 (J.Y X) := (w.aux_eq_lem_16468 hSp (J.Y X)).2
    have hr' : dist (w.aux_sym_27 P (J.Y X)) 0 = aux_sym_2804 (J.Y X) := hr
    calc aux_sym_2804 (c) = dist (c) 0 := rfl
      _ ≤ dist (c) (w.aux_sym_27 P (J.Y X)) + dist (w.aux_sym_27 P (J.Y X)) 0 := h_step_35581
      _ ≤ sc.e + aux_sym_2804 (J.Y X) := add_le_add h_step_48525 hr'.le
      _ = aux_sym_2804 (J.Y X) + sc.e := add_comm _ _
  have habs := aux_sym_4249.aux_sym_10020.aux_le_lem_3977 (c) (aux_sym_9505 (w.A.res P) X)
    (aux_sym_9505 (w.A.res P) fun o => dec (E o, aux_sym_4709 o))
  rw [aux_sym_876 (c), aux_sym_876 (c), h_step_7890] at habs
  have hdist : dist (aux_sym_9505 (w.A.res P) X) (aux_sym_9505 (w.A.res P) fun o => dec (E o, aux_sym_4709 o)) ≤ 4 * sc.e / sc.T := by
    have : 2 * aux_sym_2300 ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := h_step_35405
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have h_step_10671 : 0 ≤ aux_sym_2804 (J.Y X) + sc.e := by have := aux_sym_6881 (J.Y X); linarith
  calc _ ≤ aux_sym_2804 (c) * dist (aux_sym_9505 (w.A.res P) X)
        (aux_sym_9505 (w.A.res P) fun o => dec (E o, aux_sym_4709 o)) := habs
    _ ≤ (aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hdist dist_nonneg h_step_10671

end aux_sym_9833.Field.AuxNs305
