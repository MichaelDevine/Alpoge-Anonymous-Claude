module
public import Proofs.Measure.MeasureZmodPrimeDefs17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {r n : ℕ}
variable (S : aux_sym_10109 D) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} {σ : aux_decl_584 r}

theorem sum_le_lem_197 (aux_sym_5944 : AuxNs2909 Z) (hσ : auxDef_3059 n σ) {J' : Type} {aux_sym_6666 : J' → aux_decl_584 r} {δ' : ℝ}
    (c : AuxNs2557 S n σ Z aux_sym_6666 δ') {t : ℝ≥0} (aux_sym_3336 : J') (hj0 : aux_sym_6666 aux_sym_3336 = t • σ) (h_step_44830 : auxDef_3059 n (t • σ))
    (h_step_53424 : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ aux_decl_165 p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal)
    {g : ℝ} (h_step_25605 : 0 < g) (h_step_41314 : (t : ℝ) = g⁻¹) {A : ℝ} (h_step_37854 : 0 ≤ A)
    (hnA : ∀ v : AuxNs269, aux_sym_2804 (zmodDef_159 S n σ Z v) = A) (aux_sym_6898 : 0 < δ') (h_step_3300 : δ' ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (h_step_5800 : δ' * (2 * g / p + 2 * g + 2 * A + 1) ≤ δ ^ 2) (u : W.M.F) :
    (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, aux_sym_6129 u (zmodDef_34 S n σ Z v) -
        aux_sym_2804 u * (√(2 * g * primeFinsetSumDef_8 p n σ / p) + δ) ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) c.η := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set η := c.η with hη
  set aux_sym_3759 : Finset (OnePoint (ZMod p)) :=
    Finset.univ.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩ with aux_sym_6804
  set z0 : OnePoint (ZMod p) → W.M.F :=
    fun w => OnePoint.elim w 0 (fun x => t • zmodDef_159 S n σ Z (some (x.val : ℤ))) with h_step_18726
  have hinj : Function.Injective (aux_sym_138 (K := aux_sym_7932 p) p) := (aux_sym_138 (K := aux_sym_7932 p) p).injective
  set N' : Finset (OnePoint (aux_sym_7932 p)) := aux_sym_3759.map (aux_sym_138 (K := aux_sym_7932 p) p) with hN'
  set z' : OnePoint (aux_sym_7932 p) → W.M.F := fun w => z0 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) w) with hz'
  have h_step_22641 : ∀ F : OnePoint (aux_sym_7932 p) → ℝ,
      ∑ w ∈ N', F w = ∑ x : ZMod p, F (aux_sym_138 (K := aux_sym_7932 p) p (x : OnePoint (ZMod p))) := fun F => by
    simp only [hN', aux_sym_6804, Finset.sum_map, Function.Embedding.coeFn_mk]
  have h_step_47653 : ∀ x : ZMod p, z' (aux_sym_138 (K := aux_sym_7932 p) p (x : OnePoint (ZMod p))) =
      t • zmodDef_159 S n σ Z (some (x.val : ℤ)) := fun x => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj]
    rfl
  have h_step_22216 : ∀ x : ZMod p, AuxNs269.aux_sym_205 p (some (x.val : ℤ)) = (x : OnePoint (ZMod p)) := fun x => by
    simp only [AuxNs269.aux_sym_205, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h_step_8739 : primeSumDef p n (t • σ) σ = t * A ^ 2 := by
    rw [← aux_eq_lem_2989 S h_step_44830 hσ aux_sym_5944 (some 0), eq_of_nnreal_lem_439 S hσ t aux_sym_5944, aux_sym_1725, aux_sym_2604, hnA]
  have aux_sym_10268 : ∀ x : ZMod p, (t : ℝ) * A ^ 2 - δ' ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p (x : OnePoint (ZMod p))) (t • zmodDef_159 S n σ Z (some (x.val : ℤ))) η := by
    intro x
    have h1 := c.con aux_sym_3336 (by rw [hj0]; exact h_step_53424) (some (x.val : ℤ))
      (fun h => absurd h (Option.some_ne_none _))
    rw [hj0, h_step_22216, eq_of_nnreal_lem_439 S hσ t aux_sym_5944, h_step_8739] at h1
    exact h1
  have h_step_28045 : (p : ℝ) * ((t : ℝ) * A ^ 2 - δ') - η.aux_sym_92 ≤ AuxNs4528.AuxNs6552 N' z' η := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) fun x _ => aux_sym_10268 x
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
    have hD : AuxNs4528.AuxNs6552 N' z' η = ∑ x : ZMod p, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p (x : OnePoint (ZMod p)))
        (t • zmodDef_159 S n σ Z (some (x.val : ℤ))) η - η.aux_sym_92 := by
      simp only [AuxNs4528.AuxNs6552]
      rw [h_step_22641 (fun w => AuxNs4528.aux_sym_281 w (z' w) η)]
      simp only [h_step_47653]
    rw [hD]
    linarith
  set a : ℝ≥0 := (p : ℝ≥0) * t with ha
  have h_step_19706 : (a : ℝ) = p * g⁻¹ := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast, h_step_41314]
  have ha0 : (0 : ℝ) < a := by rw [h_step_19706]; exact mul_pos hp0 (inv_pos.2 h_step_25605)
  have h_step_30175 : (a : ℝ) * g = p := by rw [h_step_19706]; field_simp
  set h := aux_sym_48 p N' z' with hh
  have aux_sym_10033 := aux_lem_17755 p N' z'
  have h_step_49683 : ∀ (w : OnePoint (aux_sym_7932 p)) (aux_sym_5578 : W.M.F), AuxNs4528.aux_sym_281 w aux_sym_5578 h ≤ aux_sym_2804 aux_sym_5578 * aux_sym_2804 h := fun w aux_sym_5578 => by
    have h1 := AuxNs4528.aux_le_lem_9326 (ξ := h) (s := w) (z := aux_sym_5578)
    have h2 := le_abs_self (aux_sym_6129 aux_sym_5578 (h.aux_sym_347 w))
    have h3 := aux_le_lem_2748 aux_sym_5578 (h.aux_sym_347 w)
    rw [AuxNs4528.aux_eq_lem_8989] at h3
    linarith
  have h_step_13461 : aux_sym_2804 h ≤ a * A := by
    have hD : AuxNs4528.AuxNs6552 N' z' h ≤ (a : ℝ) * A * aux_sym_2804 h := by
      simp only [AuxNs4528.AuxNs6552]
      rw [h_step_22641 (fun w => AuxNs4528.aux_sym_281 w (z' w) h)]
      have aux_sym_4448 : 0 ≤ h.aux_sym_92 := ENNReal.toReal_nonneg
      have hs : ∑ x : ZMod p, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p (x : OnePoint (ZMod p)))
          (z' (aux_sym_138 (K := aux_sym_7932 p) p (x : OnePoint (ZMod p)))) h ≤ ∑ _x : ZMod p, (t : ℝ) * A * aux_sym_2804 h :=
        Finset.sum_le_sum fun x _ => by
          rw [h_step_47653]
          have := h_step_49683 (aux_sym_138 (K := aux_sym_7932 p) p (x : OnePoint (ZMod p))) (t • zmodDef_159 S n σ Z (some (x.val : ℤ)))
          rwa [aux_eq_lem_14871, hnA] at this
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
      have aux_sym_9233 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [aux_sym_9233]
      linarith
    rw [aux_sym_10033.eq] at hD
    have hx := aux_sym_6881 h
    have hk : 0 ≤ (a : ℝ) * A := mul_nonneg ha0.le h_step_37854
    by_contra hc
    rw [not_le] at hc
    have hpos : 0 < aux_sym_2804 h := lt_of_le_of_lt hk hc
    have hlt := mul_lt_mul_of_pos_left hc hpos
    rw [_root_.sq] at hD
    linarith
  have h_step_30893 : aux_sym_2804 η ≤ A + δ' := by
    have h1 := c.dist_fld_5 (some 0)
    set q := aux_sym_138 (K := aux_sym_7932 p) p (AuxNs269.aux_sym_205 p (some 0))
    have h2 := dist_triangle (η.aux_sym_347 q) (zmodDef_159 S n σ Z (some 0)) 0
    have e1 : aux_sym_2804 (η.aux_sym_347 q) = dist (η.aux_sym_347 q) 0 := rfl
    have e2 : aux_sym_2804 (zmodDef_159 S n σ Z (some 0)) = dist (zmodDef_159 S n σ Z (some 0)) 0 := rfl
    rw [← AuxNs4528.aux_eq_lem_8989 (ξ := η) (s := q)]
    linarith [hnA (some 0)]
  have h_step_33749 := aux_sym_10033.aux_sym_9212 (c.aux_sym_4288.smul a)
  rw [AuxNs4528.eq_of_nnreal_lem_238, aux_eq_lem_14871] at h_step_33749
  have aux_sym_5488 : dist h (a • η) ^ 2 ≤
      2 * a * η.aux_sym_92 + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) := by
    have e1 : ((a : ℝ) * aux_sym_2804 η) ^ 2 ≤ ((a : ℝ) * (A + δ')) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h_step_30893 ha0.le
      exact pow_le_pow_left₀ (mul_nonneg ha0.le (aux_sym_6881 _)) this 2
    have e2 : aux_sym_2804 h ^ 2 ≤ ((a : ℝ) * A) ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) h_step_13461 2
    have aux_sym_7858 := mul_le_mul_of_nonneg_left h_step_28045 ha0.le
    have aux_sym_755 : (a : ℝ) * ((p : ℝ) * ((t : ℝ) * A ^ 2)) = (a : ℝ) ^ 2 * A ^ 2 := by
      have aux_sym_9233 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [aux_sym_9233]; ring
    rw [dist_comm]
    linarith
  have hip : (t : ℝ) * ∑ x : ZMod p, aux_sym_6129 (zmodDef_159 S n σ Z (some (x.val : ℤ))) u ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) h := by
    have hfc : (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) u).AuxNs1207 := by
      simp [AuxNs4528.AuxNs1207, AuxNs4528.aux_eq_zero_lem_167]
    have h1 := aux_sym_10033.le (AuxNs4528.aux_sym_2745 _ u) hfc
    rw [AuxNs4528.sum_eq_lem_863, h_step_22641 (fun w => aux_sym_6129 (z' w) u)] at h1
    simp only [h_step_47653, aux_sym_1725] at h1
    rw [Finset.mul_sum]
    exact h1
  have hcst : aux_sym_2804 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) u) = aux_sym_2804 u := by
    rw [← AuxNs4528.aux_eq_lem_8989 (ξ := AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) u) (s := OnePoint.infty), AuxNs4528.aux_eq_lem_12057]
  have hlip := aux_le_lem_3977 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) u) h (a • η)
  rw [hcst, eq_of_nnreal_lem_359] at hlip
  have h_step_42919 := (abs_le.1 hlip).2
  set X : ℝ := 2 * g * primeFinsetSumDef_8 p n σ / p with hX
  have aux_sym_7333 : 0 ≤ √X + δ := add_nonneg (Real.sqrt_nonneg _) hδ.le
  have h_step_30511 : X + δ ^ 2 ≤ (√X + δ) ^ 2 := by
    rcases le_or_gt 0 X with h_step_54353 | h_step_54353
    · have e1 := Real.sq_sqrt h_step_54353
      have e2 := mul_nonneg (Real.sqrt_nonneg X) hδ.le
      linarith
    · rw [Real.sqrt_eq_zero'.2 h_step_54353.le]
      linarith
  have h_step_51493 : (a : ℝ) ^ 2 * X = 2 * a * primeFinsetSumDef_8 p n σ := by
    have e : (a : ℝ) ^ 2 * X = 2 * a * primeFinsetSumDef_8 p n σ * ((a * g) / p) := by rw [hX]; ring
    rw [e, h_step_30175, div_self hp0.ne', mul_one]
  have h_step_14396 : 2 * a * δ' + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) ≤ (a : ℝ) ^ 2 * δ ^ 2 := by
    have f1 := mul_le_mul_of_nonneg_left h_step_5800 (sq_nonneg (a : ℝ))
    have f2 : (a : ℝ) ^ 2 * (δ' * (2 * g / p + 2 * g + 2 * A + 1)) =
        2 * a * δ' * ((a * g) / p) + 2 * δ' * ((a : ℝ) * (a * g)) + (a : ℝ) ^ 2 * (2 * A * δ' + δ') := by ring
    rw [f2, h_step_30175, div_self hp0.ne'] at f1
    have aux_sym_2616 : δ' ^ 2 ≤ δ' := by rw [_root_.sq]; exact mul_le_of_le_one_right aux_sym_6898.le h_step_3300
    have aux_sym_9157 := mul_le_mul_of_nonneg_left aux_sym_2616 (sq_nonneg (a : ℝ))
    linarith
  have h_step_2756 : dist h (a • η) ≤ a * (√X + δ) := by
    have aux_sym_4448 := c.aux_sym_4155
    have aux_sym_6595 : 2 * (a : ℝ) * η.aux_sym_92 ≤ 2 * a * (primeFinsetSumDef_8 p n σ + δ') := by
      have := mul_le_mul_of_nonneg_left aux_sym_4448 ha0.le
      linarith
    have aux_sym_8197 : (a : ℝ) ^ 2 * (X + δ ^ 2) ≤ (a : ℝ) ^ 2 * (√X + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left h_step_30511 (sq_nonneg _)
    have hQ : dist h (a • η) ^ 2 ≤ ((a : ℝ) * (√X + δ)) ^ 2 := by linarith
    have hk : 0 ≤ (a : ℝ) * (√X + δ) := mul_nonneg ha0.le aux_sym_7333
    by_contra hc
    rw [not_le] at hc
    have hlt := mul_self_lt_mul_self hk hc
    rw [_root_.sq, _root_.sq] at hQ
    linarith
  have h_step_18371 : ∑ v ∈ Finset.range p, aux_sym_6129 u (zmodDef_34 S n σ Z v) =
      ∑ x : ZMod p, aux_sym_6129 (zmodDef_159 S n σ Z (some (x.val : ℤ))) u := by
    symm
    refine Finset.sum_nbij' (fun x => x.val) (fun v => (v : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
    · intro v _; exact Finset.mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro v aux_sym_6589; exact ZMod.val_cast_of_lt (Finset.mem_range.1 aux_sym_6589)
    · intro x _; rw [aux_sym_876]; rfl
  rw [h_step_18371]
  have key : (a : ℝ) * ((p : ℝ)⁻¹ * ∑ x : ZMod p, aux_sym_6129 (zmodDef_159 S n σ Z (some (x.val : ℤ))) u -
      aux_sym_2804 u * (√X + δ)) ≤ a * aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η := by
    have hap : (a : ℝ) * (p : ℝ)⁻¹ = t := by rw [h_step_19706, h_step_41314]; field_simp
    have h_step_13830 := aux_sym_6881 u
    have hm := mul_le_mul_of_nonneg_left h_step_2756 h_step_13830
    rw [mul_sub, ← mul_assoc, hap]
    linarith
  exact le_of_mul_le_mul_left key ha0

end aux_sym_10207.AuxNs829.AuxNs6437
