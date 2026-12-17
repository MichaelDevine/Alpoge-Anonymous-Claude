module

public import Proofs.Measure.MeasureZmodFilter2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

variable {A : aux_sym_279}
abbrev aux_decl_808 (A : aux_sym_279) (y : Fin 3 → A.M.F) : A.M.F := auxDef_205 A.mass (aux_sym_5246 ℚ) y (0, 1)
abbrev zmodDef_288 (A : aux_sym_279) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  aux_decl_254 (K := AlgebraicClosure (ZMod P)) P (aux_sym_5246 _) w (0 : AlgebraicClosure (ZMod P))
def logSumDef_12 (d : AuxNs273 A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))

theorem dist_log_le_lem_47 {d : AuxNs273 A} {C : ℝ} (hA : d.aux_decl_646 C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.AuxNs1526 (y v))
    (hρ : ∀ v, aux_sym_10033.AuxNs2652 (y v) ρ) :
    A.AuxNs1526 (aux_decl_808 A y) ∧ aux_sym_10033.AuxNs2652 (aux_decl_808 A y) (3 * ρ) ∧ d.D (aux_decl_808 A y) ≤ logSumDef_12 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ logSumDef_12 d C y ρ) ∧
      ∀ P, dist (A.auxDef_6224 P (aux_decl_808 A y)) (zmodDef_288 A P fun v => A.auxDef_6224 P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := aux_lem_22550 (M := A.M) aux_injective_lem_281 (ρ := fun _ => ρ) hρ
  let E : aux_sym_279.AuxNs3693 A 3 := ⟨D, matrixDef_90, fun v => (hg v).trans (aux_eq_lem_4589 ℚ v), det_eq_lem_72, hf, 1, aux_le_lem_5720⟩
  have aux_sym_5734 : D.aux_sym_5734 = 3 * ρ := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hR]
  have e : aux_decl_808 A D.z = (D.h A.mass).aux_sym_347 (aux_sym_154 (0, 1)) := by
    rw [show aux_sym_154 (0, 1) = (0, 1) by simp [aux_sym_154]]
    exact aux_eq_lem_15758 _ D hg (aux_ne_zero_lem_1081 ℚ)
  have eβ : d.aux_sym_4591 C E (0, 1) = logSumDef_12 d C D.z ρ := by
    simp [AuxNs273.aux_sym_4591, logSumDef_12, E, aux_sym_5734, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [aux_decl_808, aux_eq_lem_15758 _ D hg (aux_ne_zero_lem_1081 ℚ), ← aux_sym_5734]
    exact D.aux_lem_3719 (aux_ne_zero_lem_1081 ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := aux_lem_22550 (M := (A.res P).M) aux_injective_lem_281 (ρ := fun _ => ρ)
      fun v => aux_sym_279.aux_lem_9393 P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (aux_eq_lem_4589 _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (zmodDef_288 A P fun v => A.auxDef_6224 P (D.z v)) =
        (D'.h (A.res P).mass).aux_sym_347 (((0 : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P)) := by
      rw [Int.cast_zero, Int.cast_one, ← aux_eq_lem_15758 _ D' hg' (aux_ne_zero_lem_1081 _), hz']
      exact aux_eq_lem_7822 (A.res P).mass P aux_injective_lem_281 (fun v => ⟨ρ, aux_sym_279.aux_lem_9393 P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.aux_sym_5734 : ℝ) * _ = _
    rw [aux_sym_5734]
    push_cast
    ring

theorem eq_of_finset_lem_87 {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) ρ) (hf : ∀ v, aux_sym_10033.AuxNs2652 (f v) ρ)
    {I I' : Finset aux_sym_247} (hI' : Disjoint I I')
    (aux_sym_10634 : ∀ v a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I) Unit ((y v).step a))
    (wf : ∀ v a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I') Unit ((f v).step a)) :
    aux_decl_808 A (fun v => y v ⊞₂ f v) = aux_decl_808 A y ⊞₂ aux_decl_808 A f := by
  obtain ⟨D'', h_step_55590, h_step_27525, -⟩ := aux_lem_22550 (M := A.M) aux_injective_lem_281 fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := aux_lem_22550 (M := A.M) aux_injective_lem_281 (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := aux_lem_22550 (M := A.M) aux_injective_lem_281 (ρ := fun _ => ρ) hf
  rw [← h_step_27525, aux_decl_808, aux_decl_808, aux_decl_808, aux_eq_lem_15758 _ D hg (aux_ne_zero_lem_1081 ℚ), aux_eq_lem_15758 _ D' hg' (aux_ne_zero_lem_1081 ℚ),
    aux_eq_lem_15758 _ D'' h_step_55590 (aux_ne_zero_lem_1081 ℚ)]
  exact A.eq_of_finset_lem_179 D D' D'' I I' hI' aux_sym_10634 wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (h_step_55590 v).trans (hg v).symm⟩ (congrFun h_step_27525) _ (aux_ne_zero_lem_1081 ℚ)

theorem sum_le_lem_226 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, aux_sym_10033.AuxNs2652 (f v) ρ) (u : A.M.F) :
    ∑ v, aux_sym_10020.aux_sym_6129 (f v) u ≤ aux_sym_10020.aux_sym_6129 (aux_decl_808 A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := aux_lem_22550 (M := A.M) aux_injective_lem_281 (ρ := fun _ => ρ) hf
  rw [aux_decl_808, aux_eq_lem_15758 _ D hg (aux_ne_zero_lem_1081 ℚ)]
  exact aux_sym_10033.aux_sym_233 D _ (aux_ne_zero_lem_1081 ℚ) u

end aux_sym_4249.AuxNs1028
