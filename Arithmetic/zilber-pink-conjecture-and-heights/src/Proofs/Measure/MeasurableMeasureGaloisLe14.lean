module
public import Proofs.Measure.MeasurableMeasureRingHomLe2
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberField380

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs1649

open Classical in
theorem dist_sum_le_of_measurable_lem (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (h_step_7542 : 7 ≤ (P : ℕ)) {l : ℝ} (aux_sym_7560 : 2 ≤ l)
    {U : ℝ → ℝ≥0} (h_step_14736 : Measurable U) (aux_sym_8118 : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (h_step_39363 : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (h_step_25907 : ∀ e₁ e₂ : aux_sym_1797 → ZMod (P : ℕ), AuxNs2909 (aux_sym_352 e₁ e₂) →
      aux_sym_5944 (P : ℕ) (fun i => ((aux_sym_1186 i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.aux_sym_345.aux_sym_2265 P U fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.aux_sym_345.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.aux_sym_345.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : aux_sym_1797 → ZMod ((P : ℕ) ^ 1)} (hE : AuxNs2909 (aux_sym_352 E₆ E')) {y : Fin 3 → w.W.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.aux_sym_27 P (y v)) (w.aux_sym_345.aux_decl_413 P 1 (fun (_ : Unit) => aux_sym_8013 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - aux_sym_1186 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {aux_sym_5996 : w.W.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (aux_sym_7243 P), Function.Injective nd →
      (∀ v, matrixRingHomDef_4 (w.ι P hP) ((AuxNs4253.matrixDef_176 (aux_sym_1186 v)).map (Int.cast : ℤ → 𝓞 L)) (aux_sym_10033.aux_sym_283 (nd v)) = 0) →
      ∀ s : OnePoint (aux_sym_7243 P), s ∉ Set.range nd →
      (aux_sym_10033.aux_sym_283 s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : aux_sym_7243 P) = (aux_sym_10033.aux_sym_283 s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : aux_sym_7243 P) →
      ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F,
        dist (w.aux_sym_27 P aux_sym_5996) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.aux_sym_27 P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).aux_sym_181|) :
    dist (w.aux_sym_27 P (l⁻¹.toNNReal • aux_sym_5996))
        (w.aux_sym_345.aux_decl_413 P 1 (Sum.elim (fun (_ : Unit) => aux_sym_8013 f) (fun (_ : Unit) => aux_sym_8013 g))
          (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_step_17229 : 0 < l := by linarith
  set χ : ZMod ((P : ℕ) ^ 1) ≃+* ZMod (P : ℕ) := ZMod.ringEquivCongr (pow_one (P : ℕ)) with hχ
  have h_step_24235 : ∀ x : ZMod ((P : ℕ) ^ 1), aux_sym_1611 (P : ℕ) 0 x = χ x := by
    intro x
    rw [zmod_eq_lem_209 (p := (P : ℕ)) (n := 0) x]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod (P : ℕ)))
      (χ : ZMod ((P : ℕ) ^ 1) →+* ZMod (P : ℕ))) x
  set e₁ : aux_sym_1797 → ZMod (P : ℕ) := fun ω => χ (E₆ ω - 6 * E' ω) with he₁
  set e₂ : aux_sym_1797 → ZMod (P : ℕ) := fun ω => χ (E' ω) with he₂
  have h_step_16059 : AuxNs2909 (aux_sym_352 e₁ e₂) := by
    let g : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod (P : ℕ) × ZMod (P : ℕ) :=
      { toFun := fun x => (χ (x.1 - 6 * x.2), χ x.2)
        invFun := fun x => (χ.symm x.1 + 6 * χ.symm x.2, χ.symm x.2)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    exact hE.comp (aux_lem_18682 g)
  have h_step_39849 : ∀ k : ℕ, k ≤ 6 → ∀ ω,
      aux_sym_1611 (P : ℕ) 0 (E₆ ω - ((6 - k : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) = e₁ ω + (k : ZMod (P : ℕ)) * e₂ ω := by
    intro k hk ω
    rw [h_step_24235]
    simp only [he₁, he₂, Nat.cast_sub hk, map_sub, map_mul, map_natCast, map_ofNat]
    ring
  have h_step_39974 : ∀ ω, aux_sym_1611 (P : ℕ) 0 (E₆ ω) = e₁ ω + 6 * e₂ ω := by
    intro ω
    rw [h_step_24235]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have htwo : ∀ ω, aux_sym_1611 (P : ℕ) 0 (E₆ ω - 4 * E' ω) = e₁ ω + 2 * e₂ ω := by
    intro ω
    rw [h_step_24235]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have h_step_56205 : ∀ c : ZMod ((P : ℕ) ^ 1), AuxNs2909 fun ω => E₆ ω - c * E' ω := by
    intro c
    have h := AuxNs4253.aux_lem_21294 hE (-c)
    have e : (fun ω => E₆ ω - c * E' ω) = fun ω => E₆ ω + -c * E' ω := by
      funext ω; ring
    rw [e]; exact h
  have hn3 : ∀ v : Fin 3, aux_sym_1186 v ≤ 6 := by
    intro v; fin_cases v <;> simp [aux_sym_1186]
  have h_step_27897 : ∀ v : Fin 3, w.aux_sym_345.aux_decl_413 P 1 (fun (_ : Unit) => aux_sym_8013 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - aux_sym_1186 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.aux_sym_345.aux_sym_2265 P U (fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_38, aux_sym_9833.AuxNs1686.eq_of_measurable_zmod_lem_3 w.aux_sym_345 h_step_7542 h_step_14736 ⟨1, aux_sym_8118⟩ (h_step_56205 _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact h_step_39849 _ (hn3 v) ω
  have h_step_12474 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast h_step_39363 μ
  have h_step_54804 : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.aux_sym_345.aux_decl_413 P 1 (Sum.elim (fun (_ : Unit) => aux_sym_8013 f) (fun (_ : Unit) => aux_sym_8013 g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.aux_sym_345.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.aux_sym_345.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_78]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [aux_sym_9833.AuxNs1686.eq_of_measurable_zmod_lem_3 w.aux_sym_345 h_step_7542 hfm ⟨3, h_step_12474⟩ (AuxNs2909.aux_decl_90 hE),
      aux_sym_9833.AuxNs1686.eq_of_measurable_zmod_lem_3 w.aux_sym_345 h_step_7542 hgm ⟨3, h_step_54804⟩ (h_step_56205 4)]
    have h_step_46974 : (aux_sym_1611 (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext h_step_39974
    have aux_sym_514 : (aux_sym_1611 (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [h_step_46974, aux_sym_514]
  set nd : Fin 3 → OnePoint (aux_sym_7243 P) := fun v => ((((aux_sym_1186 v : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) with hnd
  set aux_sym_5829 : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.aux_sym_345.aux_sym_2265 P U fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω with aux_sym_9320
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (zmod_injective_lem h_step_7542)
  set z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun x => aux_sym_5829 (Function.invFun nd x) with h_step_4499
  have aux_sym_6080 : ∀ v, z (nd v) = aux_sym_5829 v := by
    intro v
    show aux_sym_5829 (Function.invFun nd (nd v)) = aux_sym_5829 v
    rw [Function.leftInverse_invFun hinj v]
  have aux_sym_10077 : ∀ v, matrixRingHomDef_4 (w.ι P hP) ((AuxNs4253.matrixDef_176 (aux_sym_1186 v)).map (Int.cast : ℤ → 𝓞 L)) (aux_sym_10033.aux_sym_283 (nd v)) = 0 := by
    intro v
    simp [matrixRingHomDef_4, AuxNs4253.matrixDef_176, aux_sym_10033.aux_sym_283, hnd, Matrix.map_apply]
  have h_step_30517 : (((6 : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) ∉ Set.range nd := by
    rintro ⟨v, aux_sym_6589⟩
    have h1 : (((aux_sym_1186 v : ℕ) : ℤ) : aux_sym_7243 P) = ((6 : ℤ) : aux_sym_7243 P) := OnePoint.coe_injective aux_sym_6589
    have h3 : (((6 - ((aux_sym_1186 v : ℕ) : ℤ)) : ℤ) : aux_sym_7243 P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (aux_sym_7243 P) (P : ℕ)] at h3
    have h_step_38136 : aux_sym_1186 v ≤ 3 := by fin_cases v <;> simp [aux_sym_1186]
    have hpos : (0 : ℤ) < 6 - ((aux_sym_1186 v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP' : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast h_step_7542
    omega
  have aux_sym_2202 : (aux_sym_10033.aux_sym_283 (((6 : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : aux_sym_7243 P) =
      (aux_sym_10033.aux_sym_283 (((6 : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : aux_sym_7243 P) := by
    simp [aux_sym_10033.aux_sym_283]
  have h_step_9688 := hF nd hinj aux_sym_10077 _ h_step_30517 aux_sym_2202 z
  have hinf : aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
      l.toNNReal • (w.aux_sym_345.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.aux_sym_345.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, AuxNs4253.finset_lem_57 P aux_sym_5829 z aux_sym_6080]
    exact h_step_25907 e₁ e₂ h_step_16059
  rw [hinf] at h_step_9688
  have hsum : ∑ v, dist (w.aux_sym_27 P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [aux_sym_6080]
    simp only [aux_sym_9320]
    rw [← h_step_27897 v, w.aux_sym_925]
    erw [aux_sym_10020.dist_eq_of_nnreal_lem]
    rw [Real.coe_toNNReal _ h_step_17229.le]
    exact mul_le_mul_of_nonneg_left (hy v) h_step_17229.le
  have h_step_47938 : ∑ v, (z (nd v)).aux_sym_181 = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [aux_sym_6080]
    simp only [aux_sym_9320]
    rw [← h_step_27897 v]
    erw [aux_sym_6440.aux_sym_1080]
    erw [w.aux_sym_345.eq_zero_of_zmod_nnreal_lem_6 P h_step_7542 (fun _ => of_measurable_nnreal_lem_8 h_step_14736 ⟨1, aux_sym_8118⟩) (AuxNs4253.aux_lem_29076 (h_step_56205 _)), mul_zero]
  rw [h_step_47938, abs_zero, add_zero] at h_step_9688
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr h_step_17229.le), inv_mul_cancel₀ h_step_17229.ne', Real.toNNReal_one]
  have h_step_14939 : w.aux_sym_345.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.aux_sym_345.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.aux_sym_345.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.aux_sym_345.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, h_step_14939, w.aux_sym_925]
  erw [aux_sym_10020.dist_eq_of_nnreal_lem]
  rw [Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ h_step_17229.le]
  have key : dist (w.aux_sym_27 P aux_sym_5996) (l.toNNReal • (w.aux_sym_345.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.aux_sym_345.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have aux_sym_10106 : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.aux_sym_27 P aux_sym_5996) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr h_step_17229.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end AuxNs1649

end aux_sym_9833.Field.AuxNs305
