module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.ZMod.ZmodNnrealCardLe2
public import Proofs.Measure.MeasureZmodDist67
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureZmodNnreal38
public import Proofs.Measure.MeasurableMeasureZmod62
public import Proofs.Measure.MeasureZmodEventuallyDefs10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs4253

theorem aux_lem_20829 {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Δ} (h : Loc Z) (hY : auxDef_10189 Y Z) : Loc Y := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => hY x y (hI hxy)⟩

theorem aux_exists_lem_75 (q₁ aux_sym_1177 : ℕ) [NeZero q₁] [NeZero aux_sym_1177] :
    ∃ (X : aux_sym_1797 → ZMod q₁) (Y : aux_sym_1797 → ZMod aux_sym_1177), AuxNs2909 (aux_sym_352 X Y) ∧ Loc (aux_sym_352 X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := aux_lem_31689 (ZMod q₁ × ZMod aux_sym_1177) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem aux_lem_14401 {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177] {X : aux_sym_1797 → ZMod q₁} {Y : aux_sym_1797 → ZMod aux_sym_1177}
    (h : AuxNs2909 (aux_sym_352 X Y)) (k : ℤ) : AuxNs2909 (aux_sym_76 X fun ω => k * aux_sym_1850 Y ω) := by
  obtain ⟨hX, -, hXY⟩ := aux_sym_3104.mp h
  refine aux_sym_4249.aux_sym_1256.AuxNs423.of_zmod_lem_130 hX (hXY.mono (aux_sym_1069.aux_lem_22342 X) ?_)
  intro ω ω' he
  simp only [aux_sym_1850, he]

theorem aux_lem_23063 {q₁ aux_sym_1177 : ℕ} {X : aux_sym_1797 → ZMod q₁} {Y : aux_sym_1797 → ZMod aux_sym_1177} (h : Loc (aux_sym_352 X Y)) (k : ℤ) :
    Loc (aux_sym_1850 (aux_sym_76 X fun ω => k * aux_sym_1850 Y ω)) := by
  refine aux_lem_20829 h ?_
  intro ω ω' he
  simp only [aux_sym_352, Prod.mk.injEq] at he
  simp only [aux_sym_1850, aux_sym_76, he.1, he.2]

theorem aux_lem_29076 {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} (h : AuxNs2909 Z) : AuxNs2909 fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact aux_sym_1069.aux_lem_17925 h e

def auxDef_10220 {R : Type} [CommRing R] (u : Rˣ) (c : R) : R ≃ R :=
  (Units.mulLeft u).trans (Equiv.subLeft c)

theorem aux_eq_lem_15924 {R : Type} [CommRing R] (u : Rˣ) (c b : R) :
    auxDef_10220 u c b = c - (u : R) * b := rfl

def aux_decl_324 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : (ZMod ((P : ℕ) ^ 1))ˣ :=
  ZMod.unitOfCoprime 4 (by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4)

theorem zmod_eq_lem_97 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : ((aux_decl_324 P hP : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) = 4 := by
  unfold aux_decl_324
  rw [ZMod.coe_unitOfCoprime]
  norm_num

theorem aux_le_lem_3916 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := by
  unfold aux_sym_297
  exact measureReal_nonneg

theorem zmod_lem_136 {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177] {X : aux_sym_1797 → ZMod q₁} {Y : aux_sym_1797 → ZMod aux_sym_1177}
    (hXY : AuxNs2909 (aux_sym_352 X Y)) {m : ℕ} [NeZero m] {E₆ E' : aux_sym_1797 → ZMod m} (hE : AuxNs2909 (aux_sym_352 E₆ E')) {τ : ℝ}
    (hτ : aux_sym_297 (fun ω => E₆ ω ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω)) ω) + aux_sym_297 (fun ω => E' ω ≠ aux_sym_4713 m (aux_sym_1850 Y) ω) +
      12 * (aux_sym_1177 : ℝ) / q₁ ≤ τ) (v : ℕ) (aux_sym_6589 : v ≤ 6) :
    AuxNs1163 τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ => aux_sym_1850 (aux_sym_76 X fun ω => (v : ℤ) * aux_sym_1850 Y ω)) := by
  obtain ⟨aux_sym_10106, -, h_step_25839⟩ := aux_sym_3104.mp hE
  have hu := (Indep.aux_sym_4519 aux_sym_10106 h_step_25839.symm.symm (fun b => Equiv.subRight (((6 - v : ℕ) : ZMod m) * b))).1
  refine ⟨aux_lem_29076 hu, fun _ => ?_⟩
  exact (zmod_le_lem_43 hXY v aux_sym_6589).trans hτ

theorem of_zmod_lem_121 {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177] {X : aux_sym_1797 → ZMod q₁} {Y : aux_sym_1797 → ZMod aux_sym_1177}
    (hXY : AuxNs2909 (aux_sym_352 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {E₆ E' : aux_sym_1797 → ZMod ((P : ℕ) ^ 1)}
    (hE : AuxNs2909 (aux_sym_352 E₆ E')) (hind : Indep E' (aux_sym_352 (aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω)) E₆)) {τ : ℝ}
    (hτ : aux_sym_297 (fun ω => E₆ ω ≠ aux_sym_4713 ((P : ℕ) ^ 1) (aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω)) ω) +
      aux_sym_297 (fun ω => E' ω ≠ aux_sym_4713 ((P : ℕ) ^ 1) (aux_sym_1850 Y) ω) + 12 * (aux_sym_1177 : ℝ) / q₁ ≤ τ) :
    AuxNs1163 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω))
          (fun (_ : Unit) => aux_sym_1850 (aux_sym_76 X fun ω => ((2 : ℕ) : ℤ) * aux_sym_1850 Y ω))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (aux_sym_352 (fun o (_ : Unit) => aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω) o) (fun o (_ : Unit) => E₆ o)) := by
  set u := aux_decl_324 P hP with hu
  have h_step_14865 : (u : ZMod ((P : ℕ) ^ 1)) = 4 := zmod_eq_lem_97 P hP
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, b⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← h_step_14865, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← h_step_14865, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have h_step_1991 : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (aux_sym_352 E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [h_step_1991]
    exact aux_sym_1069.aux_lem_17925 hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := aux_le_lem_3916 (fun ω => E' ω ≠ aux_sym_4713 ((P : ℕ) ^ 1) (aux_sym_1850 Y) ω)
      have h2 : (0 : ℝ) ≤ 12 * (aux_sym_1177 : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (zmod_le_lem_43 (m := (P : ℕ) ^ 1) (E₆ := E₆) (E' := E') hXY 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      convert h using 4
  ·
    obtain ⟨-, h', -⟩ := aux_sym_3104.mp hE
    have h_step_45126 := (Indep.aux_sym_4519 h' hind fun w => auxDef_10220 u w.2).2
    refine h_step_45126.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [aux_eq_lem_15924, h_step_14865] at h
      exact h
    · intro ω ω' h
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem of_zmod_nnreal_lem_98 {σ : Type} [Fintype σ] [DecidableEq σ] {ω : AuxNs26} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : AuxNs2219 ω S n a) {V : σ → aux_sym_1797 → ℤ} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 (aux_sym_358 S) E V) : AuxNs5212 ω S n a V :=
  ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

theorem of_measurable_log_lem_3 {ω : AuxNs26} {S r : ℝ} (hS : 1 ≤ S) (hrS : r ≤ S)
    (aux_sym_5417 : ∀ P ∈ ω.S, Real.log P ≤ S) {γ : Nat.Primes → ℝ → ℝ≥0}
    (hγ : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ r) :
    AuxNs2219 ω S 1 fun P (_ : Unit) => aux_sym_8013 (γ P) := by
  refine ⟨fun P hP => ⟨fun _ => ?_, fun _ m μ => ?_⟩, by simpa using hS, fun P hP => by simpa using aux_sym_5417 P hP⟩
  · have hr : 0 ≤ r := le_trans (γ P 0).2 ((hγ P hP).2 0)
    exact of_measurable_nnreal_lem_8 (hγ P hP).1 ⟨r.toNNReal, fun μ => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]; exact (hγ P hP).2 μ⟩
  · by_cases hm : m = 0
    · simp only [aux_sym_8013, hm, if_true]
      exact ((hγ P hP).2 μ).trans hrS
    · simp only [aux_sym_8013, hm, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith [(hγ P hP).2 0, (γ P 0).2]

end AuxNs4253

end aux_sym_9833
