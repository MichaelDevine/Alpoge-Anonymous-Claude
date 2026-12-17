module
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasurableMeasureGaloisNe2
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureZmodPrime175

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) {sc : AuxStruct286}

theorem AuxNs1686.le_of_zmod_prime_lem (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) (B : aux_sym_788) :
    -aux_sym_9833.Cone.aux_sym_127 P n a ≤ aux_sym_6129 (w.aux_sym_345.aux_decl_194 P n a E) (B.aux_sym_191 (w.A.res P)) :=
  w.aux_sym_345.le_of_zmod_prime_lem P hP ha hE B

theorem AuxNs1686.AuxNs3805.dist_le_lem_321 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc β q a) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (B : aux_sym_788) :
    sc.ω.AuxNs6603 sc.e fun P => dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (B.aux_sym_191 w.W)) ≤
      sc.e + √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + aux_sym_2804 (B.aux_sym_191 w.W) ^ 2 + 2 * integralNnrealFinsetDef_3 sc.n a) := by
  have hN : sc.ω.AuxNs6603 sc.e _ := J.names X hX
  refine AuxNs26.AuxNs6603.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hSp : P ∈ w.aux_sym_5458 := J.aux_sym_1790 (Finset.mem_coe.2 hP)
  obtain ⟨E, h_step_4308⟩ := w.aux_lem_4050 hSp (n := sc.n) (β := β) hX
  have hE : w.AuxNs4512 P sc.n sc.τ E (fun o => aux_sym_1850 (w.aux_decl_33 β) (X o)) := by
    refine AuxNs4512.mono h_step_4308 ?_
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have h_step_43576 : ((P : ℝ) ^ sc.n) ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_43370 _
    have aux_sym_903 := J.hat
    have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
    have h_step_33655 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_step_43576
    rw [div_le_iff₀ hq]
    push_cast
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.aux_sym_345.aux_decl_194 P sc.n a E := ⟨_, rfl⟩
  have h1 : dist (w.aux_sym_27 P (J.Y X)) c ≤ sc.e := by subst hc; exact hQ E hE
  have h_step_23599 : w.aux_sym_27 P (B.aux_sym_191 w.W) = B.aux_sym_191 (w.A.res P) := by
    unfold aux_sym_788.aux_sym_191
    rw [w.aux_eq_lem_7466 hSp, w.eq_of_finset_lem_344 hSp]
  have hnB : aux_sym_2804 (B.aux_sym_191 (w.A.res P)) = aux_sym_2804 (B.aux_sym_191 w.W) := by
    rw [← h_step_23599]; exact (w.aux_eq_lem_16468 hSp _).2
  rw [h_step_23599]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  have h_step_42243 : aux_sym_9833.Cone.aux_sym_127 P sc.n a = integralNnrealFinsetDef_3 sc.n a :=
    eq_of_measurable_prime_lem w.aux_sym_545 P J.aux_sym_3831.1 J.supp (sc.aux_sym_7862 P hP).1
  have hpos : -integralNnrealFinsetDef_3 sc.n a ≤ aux_sym_6129 c (B.aux_sym_191 (w.A.res P)) := by
    subst hc
    have h := w.le_of_zmod_prime_lem P h7 J.aux_sym_3831 (AuxNs4512.aux_sym_4795 hE) B
    rw [h_step_42243] at h
    exact h
  have hnc : aux_sym_2804 c ≤ aux_sym_2804 (J.Y X) + sc.e := by
    have h_step_35581 := dist_triangle c (w.aux_sym_27 P (J.Y X)) 0
    have h_step_48525 : dist c (w.aux_sym_27 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : aux_sym_2804 c = dist c 0 := rfl
    have hr0 : aux_sym_2804 (w.aux_sym_27 P (J.Y X)) = dist (w.aux_sym_27 P (J.Y X)) 0 := rfl
    have hr : aux_sym_2804 (w.aux_sym_27 P (J.Y X)) = aux_sym_2804 (J.Y X) := (w.aux_eq_lem_16468 hSp _).2
    linarith
  have hdc : dist c (B.aux_sym_191 (w.A.res P)) ≤
      √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + aux_sym_2804 (B.aux_sym_191 w.W) ^ 2 + 2 * integralNnrealFinsetDef_3 sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_lem, hnB]
    have h0 := aux_sym_6881 c
    nlinarith
  calc dist (w.aux_sym_27 P (J.Y X)) (B.aux_sym_191 (w.A.res P))
      ≤ dist (w.aux_sym_27 P (J.Y X)) c + dist c (B.aux_sym_191 (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + aux_sym_2804 (B.aux_sym_191 w.W) ^ 2 + 2 * integralNnrealFinsetDef_3 sc.n a) :=
        add_le_add h1 hdc

end aux_sym_9833.Field.AuxNs305
