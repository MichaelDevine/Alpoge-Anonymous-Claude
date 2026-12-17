module
public import Proofs.ZMod.RingHomZmodFinset2
public import Proofs.ZMod.ZmodFinsetCardLe6
public import Proofs.Measure.MeasureZmodNnreal38
public import Proofs.Measure.MeasureSubgroupFinsetEq

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256 aux_sym_1069

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace MeasureRingHomNs

theorem aux_lem_29076 {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} (h : AuxNs2909 Z) : AuxNs2909 fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact aux_sym_1069.aux_lem_17925 h e

theorem aux_le_lem_8408 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

theorem aux_le_lem_3916 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := by
  unfold aux_sym_297
  exact measureReal_nonneg

theorem aux_eq_lem_9834 (b : Module.Basis D ℤ O) {q : ℕ} (x : aux_sym_8728 D q) (j : D) :
    b.repr (aux_sym_1850 b x) j = ((x j).val : ℤ) := by
  rw [aux_sym_1850, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem aux_le_lem_6498 (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] (n : ℕ) (y : aux_sym_8728 D q) :
    finsetDef_86 b (((n : ℤ) : O) * aux_sym_1850 b y) ≤ n * q := by
  unfold finsetDef_86
  refine Finset.sup_le fun j _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, aux_eq_lem_9834, smul_eq_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (ZMod.val_lt _).le

end MeasureRingHomNs

theorem aux_exists_lem_219 (q₁ aux_sym_1177 : ℕ) [NeZero q₁] [NeZero aux_sym_1177] :
    ∃ (X : aux_sym_1797 → aux_sym_8728 D q₁) (Y : aux_sym_1797 → aux_sym_8728 D aux_sym_1177), AuxNs2909 (aux_sym_352 X Y) ∧ Loc (aux_sym_352 X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := aux_lem_31689 (aux_sym_8728 D q₁ × aux_sym_8728 D aux_sym_1177) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem aux_lem_11775 (b : Module.Basis D ℤ O) {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177] {X : aux_sym_1797 → aux_sym_8728 D q₁}
    {Y : aux_sym_1797 → aux_sym_8728 D aux_sym_1177} (h : AuxNs2909 (aux_sym_352 X Y)) (k : O) :
    AuxNs2909 (fun o => auxDef_3892 b (X o) (k * aux_sym_1850 b (Y o))) := by
  obtain ⟨hX, -, hXY⟩ := aux_sym_3104.mp h
  exact (Indep.aux_sym_4519 hX hXY fun y => Equiv.addRight (zmodDef_268 b q₁ (k * aux_sym_1850 b y))).1

theorem aux_lem_9733 (b : Module.Basis D ℤ O) {q₁ aux_sym_1177 : ℕ} {X : aux_sym_1797 → aux_sym_8728 D q₁} {Y : aux_sym_1797 → aux_sym_8728 D aux_sym_1177}
    (h : Loc (aux_sym_352 X Y)) (k : O) :
    Loc (fun o => aux_sym_1850 b (auxDef_3892 b (X o) (k * aux_sym_1850 b (Y o)))) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, fun x y hxy => ?_⟩
  have he := hI hxy
  simp only [aux_sym_352, Prod.mk.injEq] at he
  simp only [he.1, he.2]

theorem zmod_le_of_ring_hom_lem_2 (b : Module.Basis D ℤ O) {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177]
    {X : aux_sym_1797 → aux_sym_8728 D q₁} {Y : aux_sym_1797 → aux_sym_8728 D aux_sym_1177} (hXY : AuxNs2909 (aux_sym_352 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) (hρ : ∃ j, IsUnit (ρ (b j))) (hm₁ : m ≤ q₁) (h_step_50965 : m ≤ aux_sym_1177) :
    ∃ E₆ E' : aux_sym_1797 → ZMod m, AuxNs2909 (aux_sym_352 E₆ E') ∧
      Indep E' (aux_sym_352 (fun o => aux_sym_1850 b (auxDef_3892 b (X o) (6 * aux_sym_1850 b (Y o)))) E₆) ∧
      aux_sym_297 (fun ω => E₆ ω ≠ ρ (aux_sym_1850 b (auxDef_3892 b (X ω) (6 * aux_sym_1850 b (Y ω))))) ≤ (m : ℝ) / q₁ ∧
      aux_sym_297 (fun ω => E' ω ≠ ρ (aux_sym_1850 b (Y ω))) ≤ (m : ℝ) / aux_sym_1177 := by
  classical
  obtain ⟨hX, hY, h_step_8798⟩ := aux_sym_3104.mp hXY
  set Z : aux_sym_1797 → aux_sym_8728 D q₁ := fun o => auxDef_3892 b (X o) (6 * aux_sym_1850 b (Y o)) with h_step_28647
  have aux_sym_5944 : AuxNs2909 Z ∧ Indep Z Y := Indep.aux_sym_4519 hX h_step_8798 fun y => Equiv.addRight (zmodDef_268 b q₁ (6 * aux_sym_1850 b y))
  obtain ⟨Θ, _, _, _, E, Q, dec, -, h_step_31253, h_step_4984, hind, h_step_1806⟩ :=
    zmod_le_of_ring_hom_lem_3 (σ := Unit) b ρ hρ (q := fun _ => q₁) (X := fun _ => Z)
      (MeasureRingHomNs.aux_lem_29076 aux_sym_5944.1) hY.1 (aux_sym_5944.2.mono (fun ω ω' e => funext fun _ => e) (aux_sym_1069.aux_lem_22342 Y))
      (fun _ => hm₁)
  have h_step_29882 : AuxNs2909 (E ()) := by
    have h1 := aux_sym_1069.aux_lem_17925 h_step_4984 (Equiv.funUnique Unit (ZMod m × Θ ()))
    exact (aux_sym_3104.mp h1).1
  have hYW : Indep Y (aux_sym_352 Z (E ())) := by
    refine hind.symm.mono (aux_sym_1069.aux_lem_22342 Y) ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (congrFun e.1 ()) (congrFun e.2.1 ())
  obtain ⟨aux_sym_2771, _, _, _, E', Q', aux_sym_10547, -, h_step_45849, h_step_53504, h_step_5858, h_step_26848⟩ :=
    zmod_le_of_ring_hom_lem_3 (σ := Unit) b ρ hρ (q := fun _ => aux_sym_1177) (X := fun _ => Y)
      (MeasureRingHomNs.aux_lem_29076 hY) (aux_sym_5944.1.1.aux_sym_352 h_step_29882.1)
      (hYW.mono (fun ω ω' e => funext fun _ => e) (aux_sym_1069.aux_lem_22342 _)) (fun _ => h_step_50965)
  have h_step_42058 : AuxNs2909 (E' ()) := by
    have h1 := aux_sym_1069.aux_lem_17925 h_step_53504 (Equiv.funUnique Unit (ZMod m × aux_sym_2771 ()))
    exact (aux_sym_3104.mp h1).1
  have h_step_43305 : auxDef_10189 (E' ()) (fun o => ((fun _ : Unit => Y o), (fun α => E' α o), (fun α => Q' α o))) := by
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact congrFun e.2.1 ()
  have h_step_44392 : Indep (E' ()) (aux_sym_352 (fun o => aux_sym_1850 b (Z o)) (E ())) := by
    refine h_step_5858.mono h_step_43305 ?_
    intro ω ω' e
    simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1], e.2⟩
  have h_step_25839 : Indep (E ()) (E' ()) :=
    (h_step_5858.mono h_step_43305 (aux_sym_1069.aux_sym_2975 Z (E ()))).symm
  refine ⟨E (), E' (), aux_sym_3104.mpr ⟨h_step_29882, h_step_42058, h_step_25839⟩, h_step_44392, ?_, ?_⟩
  · refine le_trans (MeasureRingHomNs.aux_le_lem_8408 (B := fun o => Z o ≠ dec () (E () o, Q () o)) fun ω h he => h ?_) (h_step_1806 ())
    show E () ω = ρ (aux_sym_1850 b (Z ω))
    rw [he, h_step_31253]
  · refine le_trans (MeasureRingHomNs.aux_le_lem_8408 (B := fun o => Y o ≠ aux_sym_10547 () (E' () o, Q' () o)) fun ω h he => h ?_) (h_step_26848 ())
    rw [he, h_step_45849]

theorem zmod_card_le_of_ring_hom_lem_2 (b : Module.Basis D ℤ O) {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177]
    {X : aux_sym_1797 → aux_sym_8728 D q₁} {Y : aux_sym_1797 → aux_sym_8728 D aux_sym_1177} (hXY : AuxNs2909 (aux_sym_352 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : aux_sym_1797 → ZMod m} (v : ℕ) (aux_sym_6589 : v ≤ 6) :
    aux_sym_297 (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠
             ρ (aux_sym_1850 b (auxDef_3892 b (X ω) (((v : ℤ) : O) * aux_sym_1850 b (Y ω))))) ≤
      aux_sym_297 (fun ω => E₆ ω ≠ ρ (aux_sym_1850 b (auxDef_3892 b (X ω) (6 * aux_sym_1850 b (Y ω))))) +
        aux_sym_297 (fun ω => E' ω ≠ ρ (aux_sym_1850 b (Y ω))) + 12 * Fintype.card D * (aux_sym_1177 : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, h_step_8798⟩ := aux_sym_3104.mp hXY
  have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have wrap : ∀ n : ℕ, n ≤ 6 → aux_sym_297 (fun ω => aux_sym_1850 b (auxDef_3892 b (X ω) (((n : ℤ) : O) * aux_sym_1850 b (Y ω))) ≠
      aux_sym_1850 b (X ω) + ((n : ℤ) : O) * aux_sym_1850 b (Y ω)) ≤ 6 * Fintype.card D * (aux_sym_1177 : ℝ) / q₁ := by
    intro n hn
    refine (card_le_lem_85 b hX (t := fun ω => ((n : ℤ) : O) * aux_sym_1850 b (Y ω))
      (h_step_8798.mono (aux_sym_1069.aux_lem_22342 X) fun ω ω' e => by simp only [e]) (B := n * aux_sym_1177)
      fun ω => MeasureRingHomNs.aux_le_lem_6498 b n (Y ω)).trans ?_
    rw [div_le_div_iff_of_pos_right hq]
    push_cast
    have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
    have h0 : (0 : ℝ) ≤ (Fintype.card D : ℝ) * aux_sym_1177 := by positivity
    nlinarith
  have aux_sym_10106 : (((6 : ℕ) : ℤ) : O) = 6 := by norm_num
  have aux_sym_2875 := wrap 6 le_rfl
  simp only [aux_sym_10106] at aux_sym_2875
  have aux_sym_5312 := wrap v aux_sym_6589
  have key : ∀ ω, ¬(E₆ ω ≠ ρ (aux_sym_1850 b (auxDef_3892 b (X ω) (6 * aux_sym_1850 b (Y ω)))) ∨ E' ω ≠ ρ (aux_sym_1850 b (Y ω))) →
      ¬(aux_sym_1850 b (auxDef_3892 b (X ω) (6 * aux_sym_1850 b (Y ω))) ≠ aux_sym_1850 b (X ω) + 6 * aux_sym_1850 b (Y ω) ∨
        aux_sym_1850 b (auxDef_3892 b (X ω) (((v : ℤ) : O) * aux_sym_1850 b (Y ω))) ≠ aux_sym_1850 b (X ω) + ((v : ℤ) : O) * aux_sym_1850 b (Y ω)) →
      ¬(E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ ρ (aux_sym_1850 b (auxDef_3892 b (X ω) (((v : ℤ) : O) * aux_sym_1850 b (Y ω))))) := by
    intro ω hBC hW
    push_neg at hBC hW ⊢
    rw [hW.2, hBC.1, hW.1, hBC.2]
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    rw [Nat.cast_sub aux_sym_6589]
    push_cast
    ring
  have h1 := aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_2945 key
  have h2 := aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_2945
    (A := fun ω => E₆ ω ≠ ρ (aux_sym_1850 b (auxDef_3892 b (X ω) (6 * aux_sym_1850 b (Y ω)))) ∨ E' ω ≠ ρ (aux_sym_1850 b (Y ω)))
    (B := fun ω => E₆ ω ≠ ρ (aux_sym_1850 b (auxDef_3892 b (X ω) (6 * aux_sym_1850 b (Y ω)))))
    (C := fun ω => E' ω ≠ ρ (aux_sym_1850 b (Y ω))) fun ω hb hc h => h.elim hb hc
  have h3 := aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_2945
    (A := fun ω => aux_sym_1850 b (auxDef_3892 b (X ω) (6 * aux_sym_1850 b (Y ω))) ≠ aux_sym_1850 b (X ω) + 6 * aux_sym_1850 b (Y ω) ∨
        aux_sym_1850 b (auxDef_3892 b (X ω) (((v : ℤ) : O) * aux_sym_1850 b (Y ω))) ≠ aux_sym_1850 b (X ω) + ((v : ℤ) : O) * aux_sym_1850 b (Y ω))
    (B := fun ω => aux_sym_1850 b (auxDef_3892 b (X ω) (6 * aux_sym_1850 b (Y ω))) ≠ aux_sym_1850 b (X ω) + 6 * aux_sym_1850 b (Y ω))
    (C := fun ω => aux_sym_1850 b (auxDef_3892 b (X ω) (((v : ℤ) : O) * aux_sym_1850 b (Y ω))) ≠ aux_sym_1850 b (X ω) + ((v : ℤ) : O) * aux_sym_1850 b (Y ω))
    fun ω hb hc h => h.elim hb hc
  have h_step_46467 : 12 * (Fintype.card D : ℝ) * aux_sym_1177 / q₁ =
      6 * Fintype.card D * (aux_sym_1177 : ℝ) / q₁ + 6 * Fintype.card D * (aux_sym_1177 : ℝ) / q₁ := by ring
  linarith

theorem zmod_of_ring_hom_card_lem (b : Module.Basis D ℤ O) {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177]
    {X : aux_sym_1797 → aux_sym_8728 D q₁} {Y : aux_sym_1797 → aux_sym_8728 D aux_sym_1177} (hXY : AuxNs2909 (aux_sym_352 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : aux_sym_1797 → ZMod m} (hE : AuxNs2909 (aux_sym_352 E₆ E')) {τ : ℝ}
    (hτ : aux_sym_297 (fun ω => E₆ ω ≠ ρ (aux_sym_1850 b (auxDef_3892 b (X ω) (6 * aux_sym_1850 b (Y ω))))) +
      aux_sym_297 (fun ω => E' ω ≠ ρ (aux_sym_1850 b (Y ω))) + 12 * Fintype.card D * (aux_sym_1177 : ℝ) / q₁ ≤ τ) (v : ℕ) (aux_sym_6589 : v ≤ 6) :
    zmodDef_6 ρ τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ ω => aux_sym_1850 b (auxDef_3892 b (X ω) (((v : ℤ) : O) * aux_sym_1850 b (Y ω)))) := by
  obtain ⟨aux_sym_10106, -, h_step_25839⟩ := aux_sym_3104.mp hE
  have hu := (Indep.aux_sym_4519 aux_sym_10106 h_step_25839 fun e => Equiv.subRight (((6 - v : ℕ) : ZMod m) * e)).1
  exact ⟨MeasureRingHomNs.aux_lem_29076 hu, fun _ => (zmod_card_le_of_ring_hom_lem_2 b hXY ρ v aux_sym_6589).trans hτ⟩

theorem of_ring_hom_zmod_lem_3 (b : Module.Basis D ℤ O) {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177]
    {X : aux_sym_1797 → aux_sym_8728 D q₁} {Y : aux_sym_1797 → aux_sym_8728 D aux_sym_1177} (hXY : AuxNs2909 (aux_sym_352 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (ρ : O →+* ZMod ((P : ℕ) ^ 1)) {E₆ E' : aux_sym_1797 → ZMod ((P : ℕ) ^ 1)} (hE : AuxNs2909 (aux_sym_352 E₆ E'))
    (hind : Indep E' (aux_sym_352 (fun o => aux_sym_1850 b (auxDef_3892 b (X o) (6 * aux_sym_1850 b (Y o)))) E₆)) {τ : ℝ}
    (hτ : aux_sym_297 (fun ω => E₆ ω ≠ ρ (aux_sym_1850 b (auxDef_3892 b (X ω) (6 * aux_sym_1850 b (Y ω))))) +
      aux_sym_297 (fun ω => E' ω ≠ ρ (aux_sym_1850 b (Y ω))) + 12 * Fintype.card D * (aux_sym_1177 : ℝ) / q₁ ≤ τ) :
    zmodDef_6 ρ τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) ω => aux_sym_1850 b (auxDef_3892 b (X ω) (6 * aux_sym_1850 b (Y ω))))
          (fun (_ : Unit) ω => aux_sym_1850 b (auxDef_3892 b (X ω) ((((2 : ℕ) : ℤ) : O) * aux_sym_1850 b (Y ω))))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (aux_sym_352 (fun o (_ : Unit) => aux_sym_1850 b (auxDef_3892 b (X o) (6 * aux_sym_1850 b (Y o)))) (fun o (_ : Unit) => E₆ o)) := by
  have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4
  set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with hu
  have h_step_14865 : (u : ZMod ((P : ℕ) ^ 1)) = 4 := by
    rw [hu, ZMod.coe_unitOfCoprime]
    norm_num
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, c⟩ := x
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
    · have h1 := MeasureRingHomNs.aux_le_lem_3916 (fun ω => E' ω ≠ ρ (aux_sym_1850 b (Y ω)))
      have h2 : (0 : ℝ) ≤ 12 * Fintype.card D * (aux_sym_1177 : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (zmod_card_le_of_ring_hom_lem_2 b hXY ρ (E₆ := E₆) (E' := E') 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      have h42 : (((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1))) = 4 := by norm_num
      rw [h42] at h
      exact h
  ·
    obtain ⟨-, h', -⟩ := aux_sym_3104.mp hE
    have h_step_45126 := (Indep.aux_sym_4519 h' hind fun w => (Units.mulLeft u).trans (Equiv.subLeft w.2)).2
    refine h_step_45126.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [Equiv.trans_apply, Units.mulLeft_apply, Equiv.subLeft_apply, h_step_14865] at h
      exact h
    · intro ω ω' h
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem of_zmod_lem_161 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {m : ℕ}
    [NeZero m] {f : O → ZMod m} {τ : ℝ} {E : σ → aux_sym_1797 → ZMod m} {E' : σ' → aux_sym_1797 → ZMod m}
    {V : σ → aux_sym_1797 → O} {V' : σ' → aux_sym_1797 → O} (h : zmodDef_6 f τ (Sum.elim E E') (Sum.elim V V')) :
    zmodDef_6 f τ E V :=
  ⟨aux_lem_2270 (i := Sum.inl) Sum.inl_injective h.1, fun α => h.2 (Sum.inl α)⟩

theorem aux_eq_lem_5411 (b : Module.Basis D ℤ O) {q₀ q' : ℕ} [NeZero q₀] [NeZero q']
    {X : aux_sym_1797 → aux_sym_8728 D q₀} {Y : aux_sym_1797 → aux_sym_8728 D q'} (h : AuxNs2909 (aux_sym_352 X Y)) (k : O) :
    ∃ g : auxDef_4947, aux_decl_574 g X = (fun o => auxDef_3892 b (X o) (-k * aux_sym_1850 b (Y o))) ∧ aux_decl_574 g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := aux_sym_3104.mp h
  obtain ⟨g, hg, h_step_5591⟩ := aux_lem_23983 hX hXY fun y => Equiv.addRight (zmodDef_268 b q₀ (-k * aux_sym_1850 b y))
  exact ⟨g, hg, h_step_5591⟩

end aux_sym_9833.Field
