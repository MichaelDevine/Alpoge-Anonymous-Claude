module
public import Proofs.Measure.MeasureZmodPrime74
public import Proofs.Measure.MeasurableMeasureZmod32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}

theorem aux_le_lem_8048 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p)
    {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : nnrealDef_51 n y) (hgy : nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U)) {η : aux_sym_3096 p W.M} (hη : ZmodNnrealStruct2 S n U Z v y η)
    {w : aux_sym_3096 p W.M} (hw : w.AuxNs1207) {z₀ : W.M.F}
    (hz₀ : aux_sym_6129 z₀ (zmodDef_34 S n (aux_sym_10075 y U) Z v) ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ z₀) η) :
    aux_sym_6129 η w ≤ AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p (some v)) (z₀ ⊞₂ zmodDef_34 S n (aux_sym_10075 y U) Z v) w -
      AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p (some v)) z₀ w := by
  have hT : auxDef_3059 n (aux_sym_10075 y U) := AuxNs6437.of_measurable_nnreal_lem_25 hy hU.measurableSet hUI
  have aux_sym_4050 : aux_sym_2804 (zmodDef_34 S n (aux_sym_10075 y U) Z v) ^ 2 = primeSumDef p n (aux_sym_10075 y U) (aux_sym_10075 y U) := by
    rw [← aux_eq_lem_2989 S hT hT aux_sym_5944 (some v)]
    show _ = aux_sym_6129 (zmodDef_34 S n (aux_sym_10075 y U) Z v) (zmodDef_34 S n (aux_sym_10075 y U) Z v)
    unfold aux_sym_6129
    rw [dist_self]
    ring
  have hN : aux_sym_2804 (zmodDef_34 S n (aux_sym_10075 y U) Z v) = aux_sym_2804 η := by
    have e : aux_sym_2804 (zmodDef_34 S n (aux_sym_10075 y U) Z v) ^ 2 = aux_sym_2804 η ^ 2 := aux_sym_4050.trans hη.aux_sym_9005.symm
    have h0 : 0 ≤ aux_sym_2804 (zmodDef_34 S n (aux_sym_10075 y U) Z v) := dist_nonneg
    have h_step_51736 : 0 ≤ aux_sym_2804 η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have aux_sym_903 : AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p (some v)) (zmodDef_34 S n (aux_sym_10075 y U) Z v) η + aux_sym_6129 (AuxNs4528.aux_sym_2745 _ z₀) η ≤
      AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p (some v)) (z₀ ⊞₂ zmodDef_34 S n (aux_sym_10075 y U) Z v) η := by
    rw [aux_sym_7494 z₀]
    exact AuxNs4528.aux_le_lem_10053 (ξ := η) (s := AuxNs269.aux_sym_283 p (some v)) (z := zmodDef_34 S n (aux_sym_10075 y U) Z v) (z' := z₀)
  have hcon := hη.con y hy hgy
  have h_step_23817 : AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p (some v)) z₀ η ≤ aux_sym_6129 z₀ (zmodDef_34 S n (aux_sym_10075 y U) Z v) := by
    have := AuxNs4528.aux_le_lem_9326 (ξ := η) (s := AuxNs269.aux_sym_283 p (some v)) (z := z₀)
    rwa [hη.fib hgy] at this
  have hΔ : aux_sym_2804 η * aux_sym_2804 η ≤ AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p (some v)) (z₀ ⊞₂ zmodDef_34 S n (aux_sym_10075 y U) Z v) η -
      AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p (some v)) z₀ η := by
    have := hη.aux_sym_9005
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ zmodDef_34 S n (aux_sym_10075 y U) Z v) = aux_sym_2804 η := by rw [dist_eq_lem_127, hN]
  have h_step_45986 := AuxNs4528.aux_le_lem_8048 (ξ := η) (η := w) (s := AuxNs269.aux_sym_283 p (some v)) (z := z₀)
    (z' := z₀ ⊞₂ zmodDef_34 S n (aux_sym_10075 y U) Z v) (by rw [hd]; exact hΔ)
  rw [hd] at h_step_45986
  rcases (dist_nonneg : 0 ≤ aux_sym_2804 η).lt_or_eq with hpos | aux_sym_6647
  · exact le_of_mul_le_mul_left h_step_45986 hpos
  · have h_step_25833 : η = 0 := dist_eq_zero.1 aux_sym_6647.symm
    have aux_sym_9449 : zmodDef_34 S n (aux_sym_10075 y U) Z v = 0 := dist_eq_zero.1 (hN.trans aux_sym_6647.symm)
    rw [h_step_25833, aux_sym_9449, aux_sym_4274, sub_self]
    simp [aux_sym_6129, aux_sym_2804, dist_comm]

theorem le_of_zmod_nnreal_lem_11 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p)
    {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : nnrealDef_51 n y) (hfy : AuxNs3837 p (aux_sym_10075 y U)) (hgy : nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U)) {η : aux_sym_3096 p W.M}
    (hη : ZmodNnrealStruct2 S n U Z v y η) {w : aux_sym_3096 p W.M} (hw : w.AuxNs1207) {z₀ : W.M.F}
    (hz₀ : aux_sym_6129 z₀ (zmodDef_173 S n (aux_sym_10075 y U) Z) ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ z₀) η) :
    aux_sym_6129 η w ≤ AuxNs4528.aux_sym_281 OnePoint.infty (z₀ ⊞₂ zmodDef_173 S n (aux_sym_10075 y U) Z) w - AuxNs4528.aux_sym_281 OnePoint.infty z₀ w := by
  have hT : auxDef_3059 n (aux_sym_10075 y U) := AuxNs6437.of_measurable_nnreal_lem_25 hy hU.measurableSet hUI
  have aux_sym_4050 : aux_sym_2804 (zmodDef_173 S n (aux_sym_10075 y U) Z) ^ 2 = primeSumDef p n (aux_sym_10075 y U) (aux_sym_10075 y U) := by
    rw [← aux_eq_lem_2989 S hT hT aux_sym_5944 none]
    show _ = aux_sym_6129 (zmodDef_173 S n (aux_sym_10075 y U) Z) (zmodDef_173 S n (aux_sym_10075 y U) Z)
    unfold aux_sym_6129
    rw [dist_self]
    ring
  have hN : aux_sym_2804 (zmodDef_173 S n (aux_sym_10075 y U) Z) = aux_sym_2804 η := by
    have e : aux_sym_2804 (zmodDef_173 S n (aux_sym_10075 y U) Z) ^ 2 = aux_sym_2804 η ^ 2 := aux_sym_4050.trans hη.aux_sym_9005.symm
    have h0 : 0 ≤ aux_sym_2804 (zmodDef_173 S n (aux_sym_10075 y U) Z) := dist_nonneg
    have h_step_51736 : 0 ≤ aux_sym_2804 η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have aux_sym_903 : AuxNs4528.aux_sym_281 (OnePoint.infty) (zmodDef_173 S n (aux_sym_10075 y U) Z) η + aux_sym_6129 (AuxNs4528.aux_sym_2745 _ z₀) η ≤
      AuxNs4528.aux_sym_281 (OnePoint.infty) (z₀ ⊞₂ zmodDef_173 S n (aux_sym_10075 y U) Z) η := by
    rw [aux_sym_7494 z₀]
    exact AuxNs4528.aux_le_lem_10053 (ξ := η) (s := OnePoint.infty) (z := zmodDef_173 S n (aux_sym_10075 y U) Z) (z' := z₀)
  have hcon := hη.fld_543 hfy y hy hfy hgy
  have h_step_34955 : η.aux_sym_347 OnePoint.infty = zmodDef_173 S n (aux_sym_10075 y U) Z := by
    have h1 := AuxNs4528.aux_le_lem_9326 (ξ := η) (s := OnePoint.infty) (z := zmodDef_173 S n (aux_sym_10075 y U) Z)
    have h2 := AuxNs4528.aux_eq_lem_8989 (ξ := η) (s := OnePoint.infty)
    have hip : aux_sym_6129 (zmodDef_173 S n (aux_sym_10075 y U) Z) (η.aux_sym_347 OnePoint.infty) = (aux_sym_2804 (zmodDef_173 S n (aux_sym_10075 y U) Z) ^ 2 +
        aux_sym_2804 (η.aux_sym_347 OnePoint.infty) ^ 2 - dist (zmodDef_173 S n (aux_sym_10075 y U) Z) (η.aux_sym_347 OnePoint.infty) ^ 2) / 2 := rfl
    have aux_sym_6653 : dist (zmodDef_173 S n (aux_sym_10075 y U) Z) (η.aux_sym_347 OnePoint.infty) ^ 2 ≤ 0 := by
      have := hη.aux_sym_9005
      rw [h2] at hip
      nlinarith
    have hd : dist (zmodDef_173 S n (aux_sym_10075 y U) Z) (η.aux_sym_347 OnePoint.infty) = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).1 (le_antisymm aux_sym_6653 (sq_nonneg _))
    exact (dist_eq_zero.1 hd).symm
  have h_step_23817 : AuxNs4528.aux_sym_281 (OnePoint.infty) z₀ η ≤ aux_sym_6129 z₀ (zmodDef_173 S n (aux_sym_10075 y U) Z) := by
    have := AuxNs4528.aux_le_lem_9326 (ξ := η) (s := OnePoint.infty) (z := z₀)
    rwa [h_step_34955] at this
  have hΔ : aux_sym_2804 η * aux_sym_2804 η ≤ AuxNs4528.aux_sym_281 (OnePoint.infty) (z₀ ⊞₂ zmodDef_173 S n (aux_sym_10075 y U) Z) η -
      AuxNs4528.aux_sym_281 (OnePoint.infty) z₀ η := by
    have := hη.aux_sym_9005
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ zmodDef_173 S n (aux_sym_10075 y U) Z) = aux_sym_2804 η := by rw [dist_eq_lem_127, hN]
  have h_step_45986 := AuxNs4528.aux_le_lem_8048 (ξ := η) (η := w) (s := OnePoint.infty) (z := z₀)
    (z' := z₀ ⊞₂ zmodDef_173 S n (aux_sym_10075 y U) Z) (by rw [hd]; exact hΔ)
  rw [hd] at h_step_45986
  rcases (dist_nonneg : 0 ≤ aux_sym_2804 η).lt_or_eq with hpos | aux_sym_6647
  · exact le_of_mul_le_mul_left h_step_45986 hpos
  · have h_step_25833 : η = 0 := dist_eq_zero.1 aux_sym_6647.symm
    have aux_sym_9449 : zmodDef_173 S n (aux_sym_10075 y U) Z = 0 := dist_eq_zero.1 (hN.trans aux_sym_6647.symm)
    rw [h_step_25833, aux_sym_9449, aux_sym_4274, sub_self]
    simp [aux_sym_6129, aux_sym_2804, dist_comm]

end aux_sym_10207.AuxNs829

