module
public import Proofs.Measure.MeasureZmodFilter28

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

private theorem aux_eq_lem_8027 {y : Fin 3 → A.M.F} {ρ : ℕ} (hρ : ∀ v, aux_sym_10033.AuxNs2652 (y v) ρ) :
    ∃ D : aux_sym_10033.AuxStruct29 A.M 3, (∀ v, D.g v = aux_sym_10033.aux_sym_439 (aux_sym_5246 ℚ v)) ∧ D.z = y ∧ D.R = (fun _ => ρ) ∧
      aux_decl_808 A y = (D.h A.mass).aux_sym_347 (0, 1) := by
  obtain ⟨D, hg, hz, hR⟩ := aux_lem_22550 (M := A.M) (aux_injective_lem_281 (K := ℚ)) (ρ := fun _ => ρ) hρ
  exact ⟨D, hg, hz, hR, hz ▸ aux_eq_lem_15758 A.mass D hg (aux_ne_zero_lem_1081 ℚ)⟩

theorem dist_log_le_lem_47 {d : AuxNs273 A} {C : ℝ} (hA : d.aux_decl_646 C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.AuxNs1526 (y v))
    (hρ : ∀ v, aux_sym_10033.AuxNs2652 (y v) ρ) :
    A.AuxNs1526 (aux_decl_808 A y) ∧ aux_sym_10033.AuxNs2652 (aux_decl_808 A y) (3 * ρ) ∧ d.D (aux_decl_808 A y) ≤ logSumDef_12 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ logSumDef_12 d C y ρ) ∧
      ∀ P, dist (A.auxDef_6224 P (aux_decl_808 A y)) (zmodDef_288 A P fun v => A.auxDef_6224 P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, hz, hR, fib⟩ := aux_eq_lem_8027 hρ
  obtain ⟨E, rfl, h_step_5611, hH⟩ : ∃ E : aux_sym_279.AuxNs3693 A 3, E.toAuxStruct29 = D ∧ E.aux_sym_9587 = matrixDef_90 ∧ E.H = 1 :=
    ⟨⟨D, matrixDef_90, fun v => (hg v).trans (aux_eq_lem_4589 ℚ v), det_eq_lem_72, hz ▸ hf, 1,
      fun v => by simpa using aux_le_lem_5720 v⟩, rfl, rfl, rfl⟩
  have aux_sym_5734 : E.aux_sym_5734 = 3 * ρ := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hR]
  have bound : d.aux_sym_4591 C E (0, 1) = logSumDef_12 d C y ρ := by
    simp only [AuxNs273.aux_sym_4591, logSumDef_12, ht, aux_sym_5734, hH, hz]
    norm_num
  obtain ⟨fin, hD, err, h_step_46193, errs, red⟩ := hA.node E (0, 1) isCoprime_one_right
  refine ⟨fib ▸ fin, ?_, fib ▸ bound ▸ hD, err, h_step_46193, fun s => bound ▸ errs s, fun P => ?_⟩
  · rw [fib, ← aux_sym_5734]
    exact E.aux_lem_3719 (by simp)
  obtain ⟨E', hg', hz', hR'⟩ := aux_lem_22550 (K := AlgebraicClosure (ZMod P)) (M := (A.res P).M)
    (aux_injective_lem_281) (ρ := fun _ => ρ) fun v => aux_sym_279.aux_lem_9393 P (hρ v)
  have isRed : E.AuxNs3959 P E' :=
    ⟨fun v => by rw [hg', h_step_5611, aux_eq_lem_4589], fun v => by rw [hz', hz], hR'.trans hR.symm⟩
  have aux_sym_9212 : zmodDef_288 A P (fun v => A.auxDef_6224 P (y v)) = (E'.h (A.res P).mass).aux_sym_347 (0, 1) := by
    rw [zmodDef_288, aux_eq_lem_7822 (A.res P).mass P aux_injective_lem_281 (fun v => ⟨ρ, aux_sym_279.aux_lem_9393 P (hρ v)⟩),
      ← hz']
    exact aux_eq_lem_15758 (A.res P).mass E' hg' (aux_sym_10033.aux_ne_zero_lem_515 _) |>.trans (by simp [aux_sym_10033.aux_sym_283])
  have := red P E' isRed
  simp only [aux_sym_5734, aux_sym_154, Int.cast_zero, Int.cast_one] at this
  rw [fib, aux_sym_9212]
  exact this.trans_eq (by push_cast; ring)

theorem eq_of_finset_lem_87 {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) ρ) (hf : ∀ v, aux_sym_10033.AuxNs2652 (f v) ρ)
    {I I' : Finset aux_sym_247} (hI' : Disjoint I I')
    (aux_sym_10634 : ∀ v a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I) Unit ((y v).step a))
    (wf : ∀ v a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I') Unit ((f v).step a)) :
    aux_decl_808 A (fun v => y v ⊞₂ f v) = aux_decl_808 A y ⊞₂ aux_decl_808 A f := by
  obtain ⟨E, hg, hz, -, e⟩ := aux_eq_lem_8027 hy
  obtain ⟨E', hg', hz', -, e'⟩ := aux_eq_lem_8027 hf
  obtain ⟨E'', h_step_55590, h_step_27525, -, e''⟩ := aux_eq_lem_8027 fun v => (hy v).box (hf v)
  rw [e, e', e'']
  exact A.eq_of_finset_lem_179 E E' E'' I I' hI' (hz ▸ aux_sym_10634) (hz' ▸ wf)
    ⟨funext fun v => (hg' v).trans (hg v).symm, funext fun v => (h_step_55590 v).trans (hg v).symm⟩
    (fun v => by rw [hz, hz', h_step_27525]) _ (aux_ne_zero_lem_1081 ℚ)

theorem sum_le_lem_226 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, aux_sym_10033.AuxNs2652 (f v) ρ) (u : A.M.F) :
    ∑ v, aux_sym_10020.aux_sym_6129 (f v) u ≤ aux_sym_10020.aux_sym_6129 (aux_decl_808 A f) u := by
  obtain ⟨D, -, hz, -, e⟩ := aux_eq_lem_8027 hf
  rw [e, ← hz]
  exact aux_sym_10033.aux_sym_233 D _ (aux_ne_zero_lem_1081 ℚ) u

end aux_sym_4249.AuxNs1028
