module
public import Proofs.Measure.MeasureIntegrableIntegral115
public import Proofs.Measure.MeasureZmodPrime165
public import Proofs.Metric.DistNnrealFinsetEq10
public import Proofs.Measure.MeasurableMeasureIntegralLe51
public import Proofs.Measure.MeasureMatrixZmodEq21

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs1555
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : aux_sym_1797 → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem of_nnreal_lem_9 (ha : AuxNs5949 n a) (θ : ℝ≥0) : AuxNs5949 n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, aux_sym_6647⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hmono m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [aux_sym_6647 m hm']

omit [Fact p.Prime] in
theorem eq_of_nnreal_lem_488 (γ : ℝ → ℝ≥0) (θ : ℝ≥0) :
    aux_sym_9833.aux_sym_23 p (fun μ => γ μ - θ) = fun μ => aux_sym_9833.aux_sym_23 p γ μ - θ := by
  funext μ
  by_cases h : μ ∈ aux_decl_165 p <;> simp [aux_sym_9833.aux_sym_23, Set.indicator, h]

theorem aux_lem_31717 (ha : AuxNs5949 n a) (i : ℕ) : aux_sym_5666 p (aux_sym_9833.aux_sym_23 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem aux_sym_459 {Γ : Type} {Z : aux_sym_1797 → Γ} {x y : W.M.F} (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z y) : aux_sym_34 Z (x ⊞₂ y) :=
  fun g hg => by rw [aux_sym_5795, hx g hg, hy g hg]

omit [W.IsDense] in
theorem aux_eq_zero_lem_1076 (x : W.M.F) : aux_sym_6129 (0 : W.M.F) x = 0 := by
  simp [aux_sym_6129, aux_sym_2804, dist_comm]


theorem aux_sym_10186 {j : ℕ} : auxDef_10189 (AuxNs2796.aux_sym_7866 p j 0) (AuxNs2796.aux_sym_9334 p j 0 1) := fun _ _ h => congrArg Prod.fst h

theorem aux_sym_2975 {j : ℕ} : auxDef_10189 (AuxNs2796.aux_sym_7866 p j 1) (AuxNs2796.aux_sym_9334 p j 0 1) := fun _ _ h => congrArg Prod.snd h

theorem aux_lem_22757 {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 (j + 1) a) (hc : AuxNs5949 (j + 1) c) :
    aux_sym_1256.aux_sym_7087 (AuxNs2796.auxDef_1815 W j)
      (zmodPrimeNnrealDef_6 S (j + 1) a (AuxNs2796.aux_sym_7866 p j 0) ⊞₂ zmodPrimeNnrealDef_6 S (j + 1) c (AuxNs2796.aux_sym_7866 p j 1))
      (nnreal_aux_3 D (j + 1) (fun i => aux_sym_9833.aux_sym_23 p (a i)) (AuxNs2796.aux_sym_7866 p j 0) ⊞₂
        nnreal_aux_3 D (j + 1) (fun i => aux_sym_9833.aux_sym_23 p (c i)) (AuxNs2796.aux_sym_7866 p j 1)) := by
  have aux_sym_6713 := AuxNs2796.aux_lem_10079 (p := p) (j := j) 0
  have g1 := AuxNs2796.aux_lem_10079 (p := p) (j := j) 1
  have aux_sym_4026 : AuxNs2796.AuxStruct27 (AuxNs2796.aux_sym_1563 p j 0 1) (AuxNs2796.aux_sym_9334 p j 0 1) := AuxNs2796.aux_lem_31127 (by norm_num)
  have hd : Disjoint ({AuxNs2796.aux_sym_7388 p j 0} : Finset aux_sym_247) {AuxNs2796.aux_sym_7388 p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (AuxNs2796.aux_iff_lem_757.1 h) (by norm_num)
  have h_step_41029 : Indep (AuxNs2796.aux_sym_7866 p j 0) (AuxNs2796.aux_sym_7866 p j 1) := aux_sym_6713.aux_lem_150 g1 hd
  have aux_sym_9909 : Indep (AuxNs2796.aux_sym_7866 p j 1) (AuxNs2796.aux_sym_7866 p j 0) := g1.aux_lem_150 aux_sym_6713 hd.symm
  have u0 := aux_sym_6713.aux_sym_4795
  have u1 := g1.aux_sym_4795
  obtain ⟨Ξ, h_step_14826, R⟩ := AuxNs2796.aux_exists_lem_588 W j 2
  have ny := of_nnreal_lem_153 (D := D) (j := j + 1) (aux_lem_31717 ha)
  have h_step_26988 := of_nnreal_lem_153 (D := D) (j := j + 1) (aux_lem_31717 hc)
  have fx : aux_sym_34 (AuxNs2796.aux_sym_7866 p j 0) (zmodPrimeNnrealDef_6 S (j + 1) a (AuxNs2796.aux_sym_7866 p j 0)) := (aux_sym_460 S ha).eqv.aux_sym_35 u0
  have fx' : aux_sym_34 (AuxNs2796.aux_sym_7866 p j 1) (zmodPrimeNnrealDef_6 S (j + 1) c (AuxNs2796.aux_sym_7866 p j 1)) := (aux_sym_460 S hc).eqv.aux_sym_35 u1
  have aux_sym_10730 := ny.eqv.aux_sym_35 u0
  have h_step_11047 := h_step_26988.eqv.aux_sym_35 u1
  have aux_sym_2679 := AuxNs2796.of_zmod_lem_156 (W := W) u0
  have aux_sym_8729 := AuxNs2796.of_zmod_lem_156 (W := W) u1
  have aux_sym_4550 : aux_sym_34 (AuxNs2796.aux_sym_7866 p j 1) (0 : W.M.F) := fun g _ => aux_sym_9332 g
  have n0 : aux_sym_1256.aux_sym_7087 Ξ (zmodPrimeNnrealDef_6 S (j + 1) a (AuxNs2796.aux_sym_7866 p j 0))
      (nnreal_aux_3 D (j + 1) (fun i => aux_sym_9833.aux_sym_23 p (a i)) (AuxNs2796.aux_sym_7866 p j 0)) := by
    have h := aux_lem_26495 S ha u0
    unfold aux_sym_1256.aux_sym_7087 at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (aux_sym_4026.aux_sym_7447 (fx.mono aux_sym_10186))
      (aux_sym_4026.aux_sym_7447 (aux_sym_10730.mono aux_sym_10186)), aux_sym_7494, aux_sym_1256.aux_eq_lem_16358 aux_sym_9909 aux_sym_8729.1 aux_sym_8729.2 aux_sym_2679.2 fx aux_sym_10730]
    exact h
  have n1 : aux_sym_1256.aux_sym_7087 Ξ (zmodPrimeNnrealDef_6 S (j + 1) c (AuxNs2796.aux_sym_7866 p j 1))
      (nnreal_aux_3 D (j + 1) (fun i => aux_sym_9833.aux_sym_23 p (c i)) (AuxNs2796.aux_sym_7866 p j 1)) := by
    have h := aux_lem_26495 S hc u1
    unfold aux_sym_1256.aux_sym_7087 at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (aux_sym_4026.aux_sym_7447 (fx'.mono aux_sym_2975))
      (aux_sym_4026.aux_sym_7447 (h_step_11047.mono aux_sym_2975)), aux_sym_1256.aux_eq_lem_16358 h_step_41029 aux_sym_2679.1 aux_sym_2679.2 aux_sym_8729.2 fx' h_step_11047]
    exact h
  have aux_sym_5270 := R.aux_sym_1611 D _ (aux_lem_31717 ha) _ u0 fun i _ ω ω' h => by simpa using congrFun h 0
  have aux_sym_5336 := R.aux_sym_1611 D _ (aux_lem_31717 hc) _ u1 fun i _ ω ω' h => by simpa using congrFun h 1
  have h_step_51524 : aux_sym_6129 (nnreal_aux_3 D (j + 1) (fun i => aux_sym_9833.aux_sym_23 p (a i)) (AuxNs2796.aux_sym_7866 p j 0))
      (nnreal_aux_3 D (j + 1) (fun i => aux_sym_9833.aux_sym_23 p (c i)) (AuxNs2796.aux_sym_7866 p j 1)) = 0 := by
    have h := AuxNs2796.aux_eq_lem_7479 h_step_41029 (ny.aux_sym_3123 _ u0) aux_sym_10730 aux_sym_4550 h_step_11047
    rwa [aux_sym_4274, aux_eq_zero_lem_1076] at h
  have h_step_24105 : aux_sym_6129 (zmodPrimeNnrealDef_6 S (j + 1) a (AuxNs2796.aux_sym_7866 p j 0)) (zmodPrimeNnrealDef_6 S (j + 1) c (AuxNs2796.aux_sym_7866 p j 1)) = 0 := by
    have h := AuxNs2796.aux_eq_lem_7479 h_step_41029 ((aux_sym_460 S ha).aux_sym_3123 _ u0) fx aux_sym_4550 fx'
    rwa [aux_sym_4274, aux_eq_zero_lem_1076] at h
  have hn := (aux_le_lem_9550 R.aux_sym_2786 aux_sym_5270 aux_sym_5336 n0 n1).2 (by rw [h_step_24105, h_step_51524])
  unfold aux_sym_1256.aux_sym_7087 at hn ⊢
  rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _
    (aux_sym_4026.aux_sym_7447 (aux_sym_459 (fx.mono aux_sym_10186) (fx'.mono aux_sym_2975)))
    (aux_sym_4026.aux_sym_7447 (aux_sym_459 (aux_sym_10730.mono aux_sym_10186) (h_step_11047.mono aux_sym_2975)))] at hn
  exact hn

theorem of_nnreal_lem_101 (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₀ E₁ : aux_sym_1797 → ZMod (p ^ n)) :
    aux_decl_413 S n ![a, c] (fun ω => ![E₀ ω, E₁ ω]) = zmodPrimeNnrealDef_6 S n a E₀ ⊞₂ zmodPrimeNnrealDef_6 S n c E₁ := by
  unfold aux_decl_413
  rw [AuxNs2796.finset_eq_lem_94]
  rfl

theorem of_zmod_lem_192 {E₀ E₁ : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 E₀ E₁)) : AuxNs2909 fun ω => ![E₀ ω, E₁ ω] := by
  have h' := (aux_sym_1256.aux_lem_21941 (E₁ := E₀) (E₂ := E₁)).2 h
  convert h' using 2 with ω
  funext α
  fin_cases α <;> rfl

include S in
theorem of_nnreal_lem_315 (ha : AuxNs5949 n a) (θ : ℝ≥0) :
    aux_decl_156 p n a (fun i μ => a i μ - θ) - θ * aux_sym_127 p n (fun i μ => a i μ - θ) =
      aux_decl_156 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.aux_sym_9678
  obtain ⟨hfin, hm, -⟩ := D.log_eq_zero_lem_7
  unfold aux_decl_156 aux_sym_127
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := aux_lem_31717 (p := p) ha i
  have hs : aux_sym_5666 p fun μ => aux_sym_9833.aux_sym_23 p (a i) μ - θ := hi.aux_sym_60 measurable_const
  simp only [eq_of_nnreal_lem_488, integralPrimeNnrealDef, integralPrimeNnrealDef_3]
  rw [← D.aux_sym_3515 hp, ← integral_const_mul, ← integral_sub]
  · congr 1
    funext μ
    rcases le_total (aux_sym_9833.aux_sym_23 p (a i) μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · rw [NNReal.coe_sub h]
      ring
  · simpa using (hi.mul hs).integrable_lem (m := D.m) hm
  · simpa using (hs.integrable_lem (m := D.m) hm).const_mul (θ : ℝ)

theorem of_nnreal_lem_433 {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 (j + 1) a) (hc : AuxNs5949 (j + 1) c) (θ : ℝ≥0) :
    aux_sym_1256.aux_sym_23 W θ (zmodPrimeNnrealDef_6 S (j + 1) a (AuxNs2796.aux_sym_7866 p j 0) ⊞₂ zmodPrimeNnrealDef_6 S (j + 1) c (AuxNs2796.aux_sym_7866 p j 1)) =
      zmodPrimeNnrealDef_6 S (j + 1) (fun i μ => a i μ - θ) (AuxNs2796.aux_sym_7866 p j 0) ⊞₂
        zmodPrimeNnrealDef_6 S (j + 1) (fun i μ => c i μ - θ) (AuxNs2796.aux_sym_7866 p j 1) := by
  have aux_sym_6713 := AuxNs2796.aux_lem_10079 (p := p) (j := j) 0
  have g1 := AuxNs2796.aux_lem_10079 (p := p) (j := j) 1
  have aux_sym_4026 : AuxNs2796.AuxStruct27 (AuxNs2796.aux_sym_1563 p j 0 1) (AuxNs2796.aux_sym_9334 p j 0 1) := AuxNs2796.aux_lem_31127 (by norm_num)
  have h_step_38473 : Disjoint ({AuxNs2796.aux_sym_7388 p j 0} : Finset aux_sym_247) {AuxNs2796.aux_sym_7388 p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (AuxNs2796.aux_iff_lem_757.1 h) (by norm_num)
  have h_step_41029 : Indep (AuxNs2796.aux_sym_7866 p j 0) (AuxNs2796.aux_sym_7866 p j 1) := aux_sym_6713.aux_lem_150 g1 h_step_38473
  have u0 := aux_sym_6713.aux_sym_4795
  have u1 := g1.aux_sym_4795
  have hp : 3 ≤ p := le_trans (by norm_num) S.aux_sym_9678
  have ha' := of_nnreal_lem_9 ha θ
  have hc' := of_nnreal_lem_9 hc θ
  have hA : ∀ α, AuxNs5949 (j + 1) (![a, c] α) := Fin.forall_fin_two.2 ⟨ha, hc⟩
  have hA' : ∀ α, AuxNs5949 (j + 1) (![fun i μ => a i μ - θ, fun i μ => c i μ - θ] α) := Fin.forall_fin_two.2 ⟨ha', hc'⟩
  have hF := of_zmod_lem_192 (n := j + 1) aux_sym_4026.aux_sym_4795
  have hu : aux_sym_34 (AuxNs2796.aux_sym_9334 p j 0 1)
      (zmodPrimeNnrealDef_6 S (j + 1) a (AuxNs2796.aux_sym_7866 p j 0) ⊞₂ zmodPrimeNnrealDef_6 S (j + 1) c (AuxNs2796.aux_sym_7866 p j 1)) :=
    aux_sym_459 (((aux_sym_460 S ha).eqv.aux_sym_35 u0).mono aux_sym_10186) (((aux_sym_460 S hc).eqv.aux_sym_35 u1).mono aux_sym_2975)
  have aux_sym_6589 : aux_sym_34 (AuxNs2796.aux_sym_9334 p j 0 1) (zmodPrimeNnrealDef_6 S (j + 1) (fun i μ => a i μ - θ) (AuxNs2796.aux_sym_7866 p j 0) ⊞₂
      zmodPrimeNnrealDef_6 S (j + 1) (fun i μ => c i μ - θ) (AuxNs2796.aux_sym_7866 p j 1)) :=
    aux_sym_459 (((aux_sym_460 S ha').eqv.aux_sym_35 u0).mono aux_sym_10186) (((aux_sym_460 S hc').eqv.aux_sym_35 u1).mono aux_sym_2975)
  set u := zmodPrimeNnrealDef_6 S (j + 1) a (AuxNs2796.aux_sym_7866 p j 0) ⊞₂ zmodPrimeNnrealDef_6 S (j + 1) c (AuxNs2796.aux_sym_7866 p j 1) with h_step_24134
  set v := zmodPrimeNnrealDef_6 S (j + 1) (fun i μ => a i μ - θ) (AuxNs2796.aux_sym_7866 p j 0) ⊞₂
      zmodPrimeNnrealDef_6 S (j + 1) (fun i μ => c i μ - θ) (AuxNs2796.aux_sym_7866 p j 1) with h_step_50439
  have h_step_26231 : ∀ i : ℕ, ∃ B : aux_sym_788, B.Is (AuxNs2796.aux_sym_9334 p j 0 1) ∧ AuxNs2796.nnrealDef_220 j θ u i = u ⊞₂ θ • B.aux_sym_191 W := by
    intro i
    have aux_sym_7426 : AuxNs2796.AuxStruct27 (AuxNs2796.aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) (AuxNs2796.aux_sym_9334 p j (2 * i + 2) (2 * i + 3)) :=
      AuxNs2796.aux_lem_31127 (by omega)
    have hd : Disjoint (AuxNs2796.aux_sym_1563 p j 0 1) (AuxNs2796.aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) :=
      AuxNs2796.aux_lem_10111 ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨B, hB, hneg⟩ := (AuxNs2796.aux_eq_lem_493 (W := W) aux_sym_4026 aux_sym_7426 hd).1
    exact ⟨B, hB, by rw [hneg]; rfl⟩
  have hK := aux_lem_5172 (X := W.M.F) (AuxNs2796.aux_sym_9334 p j 0 1)
  have h_step_49759 : ∀ i, aux_sym_1256.aux_sym_23 W θ u = aux_decl_921 (AuxNs2796.aux_sym_9334 p j 0 1) (AuxNs2796.nnrealDef_220 j θ u i) := by
    intro i
    obtain ⟨B, hB, hs⟩ := h_step_26231 i
    rw [hs]
    exact aux_eq_lem_11924 hB hu θ
  have h_step_2836 : ∀ i, aux_sym_2804 (aux_sym_1256.aux_sym_23 W θ u) ^ 2 ≤ aux_sym_6129 (AuxNs2796.nnrealDef_220 j θ u (0 + i)) (aux_sym_1256.aux_sym_23 W θ u) := by
    intro i
    have h : aux_sym_6129 (AuxNs2796.nnrealDef_220 j θ u (0 + i)) (aux_decl_921 (AuxNs2796.aux_sym_9334 p j 0 1) (AuxNs2796.nnrealDef_220 j θ u (0 + i))) =
        aux_sym_2804 (aux_decl_921 (AuxNs2796.aux_sym_9334 p j 0 1) (AuxNs2796.nnrealDef_220 j θ u (0 + i))) ^ 2 :=
      (dist_le_lem_121 hK.1 hK.2 (AuxNs2796.nnrealDef_220 j θ u (0 + i))).2.1
    rw [h_step_49759 (0 + i)]
    exact h.ge
  set ξ := nnreal_aux_3 D (j + 1) ((fun i => aux_sym_9833.aux_sym_23 p (a i)) - fun _ _ => θ) (AuxNs2796.aux_sym_7866 p j 0) ⊞₂
      nnreal_aux_3 D (j + 1) ((fun i => aux_sym_9833.aux_sym_23 p (c i)) - fun _ _ => θ) (AuxNs2796.aux_sym_7866 p j 1) with hξ
  obtain ⟨C, hC⟩ := AuxNs2796.aux_decl_293 D hp (aux_lem_31717 (p := p) ha) (aux_lem_31717 (p := p) hc) θ hu
    (aux_lem_22757 S ha hc) hξ
  have aux_sym_10764 : ∀ N : ℕ, aux_sym_2804 (aux_sym_1256.aux_sym_23 W θ u) ^ 2 ≤ aux_sym_2804 ξ ^ 2 + C / (N + 1) := by
    intro N
    obtain ⟨r, -, hr, -⟩ := hC 0 N
    have h1 := AuxNs2796.aux_le_lem_4035 (u := fun i => AuxNs2796.nnrealDef_220 j θ u (0 + i)) h_step_2836 N
    have h2 := (le_abs_self _).trans
      (aux_le_lem_2748 (aux_sym_2528 (fun i => AuxNs2796.nnrealDef_220 j θ u (0 + i)) N) (aux_sym_1256.aux_sym_23 W θ u))
    have aux_sym_1930 : 0 ≤ aux_sym_2804 (aux_sym_1256.aux_sym_23 W θ u) := dist_nonneg
    have aux_sym_989 : 0 ≤ aux_sym_2804 (aux_sym_2528 (fun i => AuxNs2796.nnrealDef_220 j θ u (0 + i)) N) := dist_nonneg
    have hb : aux_sym_2804 (aux_sym_1256.aux_sym_23 W θ u) ≤ aux_sym_2804 (aux_sym_2528 (fun i => AuxNs2796.nnrealDef_220 j θ u (0 + i)) N) := by
      nlinarith
    nlinarith [sq_nonneg r, mul_self_le_mul_self aux_sym_1930 hb]
  have hle : aux_sym_2804 (aux_sym_1256.aux_sym_23 W θ u) ^ 2 ≤ aux_sym_2804 ξ ^ 2 := by
    have ht : Tendsto (fun N : ℕ => aux_sym_2804 ξ ^ 2 + C * (1 / ((N : ℝ) + 1))) atTop (𝓝 (aux_sym_2804 ξ ^ 2 + C * 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    rw [mul_zero, add_zero] at ht
    exact ge_of_tendsto' ht fun N => by rw [mul_one_div]; exact aux_sym_10764 N
  have h_step_40705 : ∀ i, aux_sym_5666 p (((fun i => aux_sym_9833.aux_sym_23 p (a i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (aux_lem_31717 ha i).aux_sym_60 measurable_const
  have h_step_3152 : ∀ i, aux_sym_5666 p (((fun i => aux_sym_9833.aux_sym_23 p (c i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (aux_lem_31717 hc i).aux_sym_60 measurable_const
  have h_step_51869 : aux_sym_2804 v ^ 2 = aux_decl_156 p (j + 1) (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) +
      aux_decl_156 p (j + 1) (fun i μ => c i μ - θ) (fun i μ => c i μ - θ) := by
    rw [← aux_sym_2604, h_step_50439, ← of_nnreal_lem_101 S (j + 1) _ _ (AuxNs2796.aux_sym_7866 p j 0) (AuxNs2796.aux_sym_7866 p j 1), sum_eq_lem_225 S hA' hA' hF,
      Fin.sum_univ_two]
    rfl
  have h_step_2303 : aux_sym_2804 ξ ^ 2 = aux_sym_2804 v ^ 2 := by
    rw [h_step_51869, ← aux_sym_2604, hξ, (AuxNs2796.aux_lem_18576 D h_step_40705 h_step_3152 h_step_40705 h_step_3152 aux_sym_4026.aux_sym_4795).2,
      (integral_finset_eq_of_zmod_lem (D := D) h_step_40705 h_step_40705 0 u0).2.2, (integral_finset_eq_of_zmod_lem (D := D) h_step_3152 h_step_3152 0 u1).2.2, D.aux_sym_3515 hp]
    simp only [aux_decl_156, integralPrimeNnrealDef, eq_of_nnreal_lem_488, Pi.sub_apply]
  obtain ⟨B, hB, hs⟩ := h_step_26231 0
  have htop : B.top W = aux_sym_9505 W (AuxNs2796.aux_sym_9334 p j 0 1) := by
    unfold aux_sym_788.top aux_sym_9505
    rw [show B.aux_sym_353 = Setoid.ker (AuxNs2796.aux_sym_9334 p j 0 1) from Eq.symm hB]
  have hsum : B.top W ⊞₂ B.aux_sym_191 W = 0 := by
    rw [aux_sym_7494]
    exact AuxNs2796.aux_eq_zero_lem_9 B
  have hip : aux_sym_6129 (AuxNs2796.nnrealDef_220 j θ u 0) v = aux_sym_6129 u v - θ * aux_sym_6129 (B.top W) v := by
    rw [hs]
    exact DistNnrealNs3.eq_of_nnreal_lem_138 hsum (AuxNs2796.aux_lem_2025 (AuxNs2796.aux_lem_19688 hB hu))
      (AuxNs2796.aux_lem_2025 (AuxNs2796.aux_lem_19688 hB aux_sym_6589)) θ
  have huv : aux_sym_6129 u v = aux_decl_156 p (j + 1) a (fun i μ => a i μ - θ) + aux_decl_156 p (j + 1) c (fun i μ => c i μ - θ) := by
    rw [h_step_24134, h_step_50439, ← of_nnreal_lem_101 S (j + 1) a c (AuxNs2796.aux_sym_7866 p j 0) (AuxNs2796.aux_sym_7866 p j 1),
      ← of_nnreal_lem_101 S (j + 1) _ _ (AuxNs2796.aux_sym_7866 p j 0) (AuxNs2796.aux_sym_7866 p j 1), sum_eq_lem_225 S hA hA' hF, Fin.sum_univ_two]
    rfl
  have h_step_33782 : aux_sym_6129 (B.top W) v = aux_sym_127 p (j + 1) (fun i μ => a i μ - θ) + aux_sym_127 p (j + 1) (fun i μ => c i μ - θ) := by
    obtain ⟨ℒ, hfl, hmem, -, h_step_6597⟩ :=
      S.eq_zero_of_zmod_lem_25 (n := j + 1) (E := ![AuxNs2796.aux_sym_7866 p j 0, AuxNs2796.aux_sym_7866 p j 1]) (aux_sym_1256.aux_lem_21941.2 aux_sym_4026.aux_sym_4795)
    have hF0 : aux_sym_9505 W (AuxNs2796.aux_sym_7866 p j 0) ∈ ℒ := hmem 0 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have aux_sym_2568 : aux_sym_9505 W (AuxNs2796.aux_sym_7866 p j 1) ∈ ℒ := hmem 1 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have hP0 := hmem 0 _ (aux_sym_6999 S ha' (E := AuxNs2796.aux_sym_7866 p j 0))
    have hP1 := hmem 1 _ (aux_sym_6999 S hc' (E := AuxNs2796.aux_sym_7866 p j 1))
    have h_step_10718 : aux_sym_6129 (aux_sym_9505 W (AuxNs2796.aux_sym_7866 p j 0)) (zmodPrimeNnrealDef_6 S (j + 1) (fun i μ => c i μ - θ) (AuxNs2796.aux_sym_7866 p j 1)) = 0 :=
      h_step_6597 0 1 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (aux_sym_6999 S hc')
    have aux_sym_4072 : aux_sym_6129 (aux_sym_9505 W (AuxNs2796.aux_sym_7866 p j 1)) (zmodPrimeNnrealDef_6 S (j + 1) (fun i μ => a i μ - θ) (AuxNs2796.aux_sym_7866 p j 0)) = 0 :=
      h_step_6597 1 0 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (aux_sym_6999 S ha')
    have e1 := hfl.add _ hF0 _ aux_sym_2568 _ (hfl.box _ hP0 _ hP1)
    have e2 := hfl.add _ hP0 _ hP1 _ hF0
    have aux_sym_7858 := hfl.add _ hP0 _ hP1 _ aux_sym_2568
    rw [htop, show AuxNs2796.aux_sym_9334 p j 0 1 = aux_sym_352 (AuxNs2796.aux_sym_7866 p j 0) (AuxNs2796.aux_sym_7866 p j 1) from rfl, (aux_sym_9780 h_step_41029).1, h_step_50439,
      aux_sym_876 (aux_sym_9505 W (AuxNs2796.aux_sym_7866 p j 0) ⊞₂ aux_sym_9505 W (AuxNs2796.aux_sym_7866 p j 1)), e1, aux_sym_876 _ (aux_sym_9505 W (AuxNs2796.aux_sym_7866 p j 0)), e2,
      aux_sym_876 _ (aux_sym_9505 W (AuxNs2796.aux_sym_7866 p j 1)), aux_sym_7858, aux_eq_lem_10408 S ha' u0, aux_eq_lem_10408 S hc' u1, h_step_10718, aux_sym_4072]
    ring
  have aux_sym_8976 : aux_sym_6129 (AuxNs2796.nnrealDef_220 j θ u 0) v = aux_sym_2804 v ^ 2 := by
    rw [hip, huv, h_step_33782, h_step_51869]
    have ga := of_nnreal_lem_315 S ha θ
    have gc := of_nnreal_lem_315 S hc θ
    linarith
  have hd : dist v (aux_decl_921 (AuxNs2796.aux_sym_9334 p j 0 1) (AuxNs2796.nnrealDef_220 j θ u 0)) ^ 2 ≤
      aux_sym_2804 (aux_decl_921 (AuxNs2796.aux_sym_9334 p j 0 1) (AuxNs2796.nnrealDef_220 j θ u 0)) ^ 2 - (2 * aux_sym_6129 (AuxNs2796.nnrealDef_220 j θ u 0) v - aux_sym_2804 v ^ 2) :=
    (dist_le_lem_121 hK.1 hK.2 (AuxNs2796.nnrealDef_220 j θ u 0)).2.2.2.2 v aux_sym_6589
  rw [← h_step_49759 0, aux_sym_8976] at hd
  have h2 : dist v (aux_sym_1256.aux_sym_23 W θ u) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)).symm

end aux_sym_9833.Cone.AuxNs1555
