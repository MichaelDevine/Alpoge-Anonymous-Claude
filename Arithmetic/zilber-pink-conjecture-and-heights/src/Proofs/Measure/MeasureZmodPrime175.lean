module
public import Proofs.Measure.MeasureZmodDistLe80
public import Proofs.Measure.MeasurableMeasureIntegralEq50
public import Proofs.Measure.MeasureZmodPrime180
public import Proofs.Measure.MeasureSubgroupZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686) {sc : AuxStruct286}

theorem aux_lem_18639 {Γ : Type} [Fintype Γ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) : AuxNs2909 (fun ω (_ : Unit) => E ω) := by
  obtain ⟨⟨I, hI⟩, hpr⟩ := hE
  refine ⟨⟨I, ?_⟩, fun c => ?_⟩
  · intro x y h
    funext u
    exact hI h
  · have h_step_10179 : (fun ω => (fun _ : Unit => E ω) = c) = fun ω => E ω = c () := by
      funext ω
      apply propext
      constructor
      · intro h; exact congrFun h ()
      · intro h; funext u; cases u; exact h
    rw [h_step_10179, hpr, Fintype.card_fun, Fintype.card_unit, pow_one]

theorem AuxNs1686.le_of_zmod_prime_lem (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) (B : aux_sym_788) :
    -aux_sym_9833.Cone.aux_sym_127 P n a ≤ aux_sym_6129 (w.aux_decl_194 P n a E) (B.aux_sym_191 (w.A.res P)) := by
  unfold AuxNs1686.aux_decl_194
  rw [dif_pos hP]
  have hneg : B.aux_sym_191 (w.A.res P) = (w.core P).aux_decl_62 (B.aux_sym_191 (w.core P).W') := by
    unfold aux_sym_788.aux_sym_191
    rw [(w.core P).aux_sym_5140, eq_of_finset_lem_386 (w.core P)]
  rw [hneg, ((w.core P).aux_eq_lem_14581 _ _).1]
  have h := aux_sym_9833.Cone.sum_le_lem_65 (w.sys P hP) (σ := Unit) (A := fun _ => a) (F := fun ω _ => E ω)
    (fun _ => ha) (aux_lem_18639 hE) B
  simpa [aux_sym_9833.Cone.aux_decl_413, aux_sym_4518] using h

theorem AuxNs1686.AuxNs3805.dist_le_lem_321 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) (B : aux_sym_788) :
    sc.ω.AuxNs6603 sc.e fun P => dist (w.A.auxDef_6224 P (J.Y X)) (w.A.auxDef_6224 P (B.aux_sym_191 w.A.toAuxStruct53)) ≤
      sc.e + √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) ^ 2 + 2 * integralNnrealFinsetDef_3 sc.n a) := by
  have hN : sc.ω.AuxNs6603 sc.e _ := J.names X hX
  refine AuxNs26.AuxNs6603.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨E, hE⟩ := J.zmod_exists_of_nnreal_lem_3 w hX hP
  have h1 := hQ E hE
  have h_step_23599 : w.A.auxDef_6224 P (B.aux_sym_191 w.A.toAuxStruct53) = B.aux_sym_191 (w.A.res P) := by
    unfold aux_sym_788.aux_sym_191
    rw [aux_eq_lem_8263, eq_of_finset_lem_141]
  have hnB : aux_sym_2804 (B.aux_sym_191 (w.A.res P)) = aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) := by
    rw [← h_step_23599]; exact aux_sym_279.aux_eq_lem_7953 P _
  rw [h_step_23599]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  have hpos := w.le_of_zmod_prime_lem P h7 J.aux_sym_3831 hE.aux_sym_4795 B
  have h_step_42243 : aux_sym_9833.Cone.aux_sym_127 P sc.n a = integralNnrealFinsetDef_3 sc.n a :=
    eq_of_measurable_prime_lem w.aux_sym_545 P J.aux_sym_3831.1 J.supp (sc.aux_sym_7862 P hP).1
  rw [h_step_42243] at hpos
  have hnc : aux_sym_2804 (w.aux_decl_194 P sc.n a E) ≤ aux_sym_2804 (J.Y X) + sc.e := by
    have h_step_35581 := dist_triangle (w.aux_decl_194 P sc.n a E) (w.A.auxDef_6224 P (J.Y X)) 0
    have h_step_48525 : dist (w.aux_decl_194 P sc.n a E) (w.A.auxDef_6224 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : aux_sym_2804 (w.aux_decl_194 P sc.n a E) = dist (w.aux_decl_194 P sc.n a E) 0 := rfl
    have hr0 : aux_sym_2804 (w.A.auxDef_6224 P (J.Y X)) = dist (w.A.auxDef_6224 P (J.Y X)) 0 := rfl
    have hr : aux_sym_2804 (w.A.auxDef_6224 P (J.Y X)) = aux_sym_2804 (J.Y X) := aux_sym_279.aux_eq_lem_7953 P _
    linarith
  have hdc : dist (w.aux_decl_194 P sc.n a E) (B.aux_sym_191 (w.A.res P)) ≤
      √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) ^ 2 + 2 * integralNnrealFinsetDef_3 sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_lem, hnB]
    have h0 := aux_sym_6881 (w.aux_decl_194 P sc.n a E)
    nlinarith
  calc dist (w.A.auxDef_6224 P (J.Y X)) (B.aux_sym_191 (w.A.res P))
      ≤ dist (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n a E) + dist (w.aux_decl_194 P sc.n a E) (B.aux_sym_191 (w.A.res P)) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) ^ 2 + 2 * integralNnrealFinsetDef_3 sc.n a) :=
        add_le_add h1 hdc

end aux_sym_9833
