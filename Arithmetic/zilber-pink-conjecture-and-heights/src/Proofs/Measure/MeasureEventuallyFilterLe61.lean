module

public import Proofs.Measure.MeasureFilterNnrealLe15
import Proofs.Measure.MeasurableMeasureTendstoLe3

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R) {σ : Type} [Fintype σ] {𝔭 : aux_sym_360}

theorem Top.aux_decl_293 {W : AuxStruct239 R} (h_step_13091 : 𝔭.AuxNs149 R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ aux_sym_6129 w Θ) (x : W.X) : W.aux_sym_5047 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + aux_sym_6129 x Θ := by
  set p := W.ν 𝔭 (w ⊞ Θ)
  have hcol : ∀ y y', (W.aux_sym_5047 𝔭 y p - W.D y) + (W.aux_sym_5047 𝔭 y' p - W.D y') ≤
      W.aux_sym_5047 𝔭 (y ⊞ y') p - W.D (y ⊞ y') := by
    intro y y'
    have := W.col (fun _ : Unit => 𝔭) (fun _ => p) y y' (fun _ => h_step_13091)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
    simp only [Finset.univ_unique, Finset.sum_singleton, hd, one_mul] at this
    linarith
  have aux_sym_989 : ∀ q, W.aux_sym_5047 𝔭 0 q = 0 := fun q => by
    simpa [AuxNs4291.zero_smul'] using W.aux_sym_1544 𝔭 0 x q h_step_13091
  have aux_sym_10764 : ∀ y, W.aux_sym_5047 𝔭 y p - W.D y ≤ aux_sym_2804 y * aux_sym_2804 Θ := by
    intro y
    have hl := W.aux_sym_2541 𝔭 y 0 p (W.ν 𝔭 w) h_step_13091
    rw [aux_sym_989, aux_sym_989, sub_zero, sub_zero] at hl
    have h_step_38512 : dist p (W.ν 𝔭 w) ≤ aux_sym_2804 Θ :=
      (W.dist_fld_9 𝔭 _ _ h_step_13091).trans (by rw [dist_comm]; exact AuxNs4291.dist_le_lem_356 w Θ)
    have := hw y
    nlinarith [mul_le_mul_of_nonneg_left h_step_38512 (dist_nonneg : 0 ≤ dist y 0)]
  have hΘ : aux_sym_2804 Θ ^ 2 ≤ W.aux_sym_5047 𝔭 Θ p - W.D Θ := by
    rw [hD, sub_zero, AuxNs4291.aux_sym_9005]
    refine le_trans ?_ (W.aux_sym_10076 𝔭 Θ _ h_step_13091)
    have := AuxNs4291.fld_1384 Θ w Θ
    rw [AuxNs4291.aux_sym_876 Θ w] at this
    linarith
  refine AuxNs2171.le_of_nnreal_lem_74 (aux_sym_2804 x ^ 2 / 2) fun ς h_step_43546 _ => ?_
  have h1 := hcol Θ (ς • x)
  simp only [W.aux_sym_1544 𝔭 ς x p h_step_13091, W.aux_sym_2338] at h1
  have h2 := aux_sym_10764 (Θ ⊞ ς • x)
  have hn2 : aux_sym_2804 (Θ ⊞ ς • x) ^ 2 = aux_sym_2804 Θ ^ 2 + ς ^ 2 * aux_sym_2804 x ^ 2 + 2 * ς * aux_sym_6129 x Θ := by
    simp only [AuxNs4291.aux_sym_9005, AuxNs4291.fld_2006, AuxNs4291.aux_sym_3973, AuxNs4291.eq_of_nnreal_lem_418,
      AuxNs4291.aux_sym_876 Θ x]
    ring
  have h_step_45420 : aux_sym_2804 (Θ ⊞ ς • x) * aux_sym_2804 Θ ≤ (aux_sym_2804 (Θ ⊞ ς • x) ^ 2 + aux_sym_2804 Θ ^ 2) / 2 := by
    nlinarith [sq_nonneg (aux_sym_2804 (Θ ⊞ ς • x) - aux_sym_2804 Θ)]
  have hm : (ς : ℝ) * (W.aux_sym_5047 𝔭 x p - W.D x) ≤ ς * (aux_sym_6129 x Θ + ς * (aux_sym_2804 x ^ 2 / 2)) := by nlinarith
  have := le_of_mul_le_mul_left hm (NNReal.coe_pos.2 h_step_43546)
  linarith

private theorem dist_eq_of_nnreal_lem_3 (h_step_13091 : 𝔭.AuxNs149 R) {Z : σ → auxDef_6683} (h : AuxStruct302 R Z)
    (hc : W.AuxNs259 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * aux_sym_2804 (W.K Z b) := by
  have ht : a + t • b = (a + s • b) + (t - s) • b := by
    rw [add_assoc, ← add_smul, add_tsub_cancel_of_le hst]
  have hx := W.aux_eq_lem_10984 h (a + s • b) ((t - s) • b)
  rw [W.eq_of_nnreal_lem_186 h, ← ht] at hx
  have hm : ∀ c, W.K Z c ∈ Set.range (W.K Z) := fun c => ⟨c, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (W.dist_fld_9 𝔭 _ _ h_step_13091).trans ?_
    rw [hx, ← NNReal.coe_sub hst, ← AuxNs4291.aux_eq_lem_14871]
    exact AuxNs4291.dist_le_lem_356 _ _
  ·
    have aux_sym_989 : ∀ p, W.aux_sym_5047 𝔭 0 p = 0 := fun p => by
      simpa [AuxNs4291.zero_smul'] using W.aux_sym_1544 𝔭 0 (W.K Z b) p h_step_13091
    have hl := W.aux_sym_2541 𝔭 (W.K Z b) 0 (W.ν 𝔭 (W.K Z (a + t • b))) (W.ν 𝔭 (W.K Z (a + s • b))) h_step_13091
    have c1 := hc _ (hm (a + t • b)) _ (hm b)
    have c2 := hc _ (hm (a + s • b)) _ (hm b)
    simp only [AuxStruct239.aux_decl_368, sub_eq_zero] at c1 c2
    rw [aux_sym_989, aux_sym_989, c1, c2, sub_zero, sub_zero] at hl
    have hip : aux_sym_6129 (W.K Z (a + t • b)) (W.K Z b) - aux_sym_6129 (W.K Z (a + s • b)) (W.K Z b) =
        (t - s) * aux_sym_2804 (W.K Z b) ^ 2 := by
      rw [AuxNs4291.aux_sym_9005, ht]
      simp only [W.sum_lem_44 h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
        NNReal.coe_sub hst, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ring
    have hd : dist (W.K Z b) 0 = aux_sym_2804 (W.K Z b) := rfl
    rw [hip, hd, dist_comm (W.ν 𝔭 _)] at hl
    rcases (dist_nonneg : 0 ≤ dist (W.K Z b) 0).eq_or_lt with h0 | h0
    · rw [hd] at h0; rw [← h0, mul_zero]; exact dist_nonneg
    · rw [sq, ← mul_assoc] at hl
      exact le_of_mul_le_mul_right (by linarith) h0

theorem aux_lem_9497 (h_step_13091 : 𝔭.AuxNs149 R) {Z : σ → auxDef_6683} (h : AuxStruct302 R Z)
    (hc : W.AuxNs259 𝔭 (Set.range (W.K Z))) (a b) :
    W.AuxNs465 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  let γ : ℝ≥0 → W.B 𝔭 := fun u => W.ν 𝔭 (W.K Z (a + u • b))
  have h0 : γ 0 = W.ν 𝔭 (W.K Z a) := by simp [γ]
  have h1 : γ 1 = W.ν 𝔭 (W.K Z a ⊞ W.K Z b) := by simp [γ, W.aux_eq_lem_10984 h]
  have aux_sym_8976 : ∀ T : ℝ≥0, aux_sym_6129 x (W.K Z a) + T * aux_sym_6129 x (W.K Z b) ≤ W.aux_sym_5047 𝔭 x (γ T) := fun T => by
    refine le_trans ?_ (W.aux_sym_10076 𝔭 x _ h_step_13091)
    rw [W.aux_eq_lem_10984 h, W.eq_of_nnreal_lem_186 h, ← AuxNs4291.eq_of_nnreal_lem_418]
    exact AuxNs4291.fld_1384 _ _ _
  have key : W.aux_sym_5047 𝔭 x (γ 0) + aux_sym_6129 x (W.K Z b) ≤ W.aux_sym_5047 𝔭 x (γ 1) := by
    refine AuxNs2171.le_of_nnreal_lem_74 (W.aux_sym_5047 𝔭 x (γ 0) - aux_sym_6129 x (W.K Z a)) fun ε hε aux_sym_3785 => ?_
    have he : (ε : ℝ) * ((ε⁻¹ : ℝ≥0) : ℝ) = 1 := by
      rw [NNReal.coe_inv]; exact mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hε.ne')
    have aux_sym_9572 : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε).2 aux_sym_3785
    have h_step_20299 : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg _, by exact_mod_cast aux_sym_3785⟩
    have hg : γ 1 = AuxNs355.aux_sym_3431 (γ 0) (γ ε⁻¹) ε := by
      refine AuxNs355.eq_of_dist_lem_12 h_step_20299 ?_ ?_
      · show dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) ≤
          ε * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.dist_eq_of_nnreal_lem_3 h_step_13091 h hc a b zero_le_one,
          W.dist_eq_of_nnreal_lem_3 h_step_13091 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, one_mul]
        rw [← mul_assoc, he, one_mul]
      · show dist (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ≤
          (1 - ε) * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.dist_eq_of_nnreal_lem_3 h_step_13091 h hc a b aux_sym_9572, W.dist_eq_of_nnreal_lem_3 h_step_13091 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero]
        exact le_of_eq (by linear_combination (aux_sym_2804 (W.K Z b)) * he)
    have h_step_8070 := W.aux_sym_1938 𝔭 x h_step_13091 (γ 0) (γ ε⁻¹) ε h_step_20299
    rw [← hg] at h_step_8070
    have hm := mul_le_mul_of_nonneg_left (aux_sym_8976 ε⁻¹) (NNReal.coe_nonneg ε)
    rw [mul_add, ← mul_assoc, he, one_mul] at hm
    have ha := W.aux_sym_10076 𝔭 x (W.K Z a) h_step_13091
    linarith
  rwa [h0, h1] at key

end AuxStruct239

namespace AuxNs2914
variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c) {σ : Type} [Fintype σ] {𝔭 : aux_sym_360}

theorem eq_of_nnreal_lem_237 (hn : 0 < R.n) {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.aux_decl_53 (z α)) {w : σ × Fin R.n → ℝ≥0}
    (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = aux_sym_6129 (W.K Z w) (W.K Z (nnrealDef_68 o t)) := by
  rw [W.sum_eq_of_nnreal_lem_15 hn h, W.toAuxStruct239.sum_lem_44 (AuxStruct239.AuxStruct302.aux_lem_28384 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [aux_sym_127, nnrealDef_68, aux_sym_10420, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [hj']) (by simp), ← ht α]
  simp only [↓reduceIte]
  rcases le_or_gt (j : ℕ) (o α) with hj | hj
  · rw [min_eq_left hj]; ring
  · rcases hw α j (Fin.lt_def.2 hj) with h0 | h0 <;> simp [h0]

theorem of_nnreal_lem_415 (hn : 0 < R.n) (h_step_13091 : 𝔭.AuxNs149 R) (hd : 𝔭.depth R = 1) {Z : σ → auxDef_6683} {z}
    (h : R.AuxNs212 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.aux_decl_53 (z α)) :
    W.toAuxStruct239.Top 𝔭 (W.K Z (nnrealDef_68 o t)) := by
  intro x
  set w := W.K Z (nnrealDef_68 o t)
  have h_step_10580 : W.D w = aux_sym_6129 w w := W.eq_of_nnreal_lem_237 hn h o (fun α => (ht α).2) (w := nnrealDef_68 o t)
    fun α j hj => Or.inl (by simp [nnrealDef_68, aux_sym_10420, ne_of_gt hj])
  have h_step_45035 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - aux_sym_6129 x w) := by
    intro ς
    have hl := W.le_of_nnreal_lem_118 h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have hb := AuxNs4291.fld_1384 w w (ς • x)
    rw [AuxNs4291.eq_of_nnreal_lem_418, AuxNs4291.aux_sym_876 w x, AuxNs4291.aux_sym_876 w (w ⊞ ς • x)] at hb
    rw [W.aux_sym_2338, h_step_10580]
    linarith
  have hcd := W.toAuxStruct239.sum_le_of_eventually_nhds_lem (fun _ : Unit => 𝔭) (fun _ => h_step_13091)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) w x _ (Filter.Eventually.of_forall h_step_45035)
    fun _ => 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, hd, one_mul, AuxStruct239.aux_decl_368] at hcd
  rw [AuxNs4291.aux_sym_876 w x] at hcd
  linarith

private theorem dist_le_of_prod_lem (hn : 0 < R.n) (h_step_13091 : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) (o : Fin R.n)
    {Z Y : auxDef_6683} {z}
    (aux_sym_5944 : R.AuxNs131 Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.aux_decl_53 z) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.aux_sym_270 Y) :
    dist (W.ν 𝔭 (W.toAuxStruct239.aux_sym_10063 o ρ Z)) (W.ν 𝔭 (W.toAuxStruct239.aux_sym_10063 o ρ (Z + (𝔭.aux_sym_199 ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toAuxStruct239.aux_sym_619 := by
  have hz : R.AuxNs2477 z := aux_sym_5944.2.1 ()
  have hb' : R.AuxNs1162 Y fun i => Real.exp (AuxNs2171.aux_decl_713 R 𝔭 z ρ i) / R.J i :=
    AuxNs2171.exp_of_tendsto_nhds_lem hb (AuxNs2171.tendsto_nhds_lem_65 h_step_13091 hz ρ) (by nlinarith)
  have hZ' : R.AuxNs131 Z (AuxNs2171.aux_decl_713 R 𝔭 z 0) := by rwa [AuxNs2171.aux_eq_lem_16058]
  exact W.toAuxStruct239.dist_le_of_exp_prod_lem_2 (o := o) h_step_13091 (W.aux_lem_26940 hn h_step_13091 hd)
    (AuxNs2171.aux_sym_1233 W hn h_step_13091 hd hz hρ) hZ' hY hi hb'

private theorem dist_le_of_nnreal_prod_lem (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (aux_sym_360.inf u).AuxNs149 R) {r : ℝ≥0}
    (hd : r * (aux_sym_360.inf u).depth R = 1) (o : Fin R.n) {Z Y : auxDef_6683} {z} (aux_sym_5944 : R.AuxNs131 Z z)
    (hZ' : R.AuxNs131 (Z + Y) z) {t : ℝ≥0} (h_step_16013 : t ≤ R.aux_decl_53 z) (aux_sym_1417 : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.aux_sym_270 Y) :
    dist (W.ν (.inf u) (r • W.toAuxStruct239.aux_sym_10063 o t (Z + Y))) (W.ν (.inf u) (r • W.toAuxStruct239.aux_sym_10063 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toAuxStruct239.aux_sym_619 := by
  have aux_sym_6653 : 0 < (aux_sym_360.inf u).depth R := by
    by_contra hc
    nlinarith [NNReal.coe_nonneg r]
  have aux_sym_3668 : 2 ≤ ⌊r * t⌋₊ := Nat.le_floor (by exact_mod_cast aux_sym_1417)
  set ρ := ⌊r * t⌋₊ - 2 with hρ
  have h_step_33031 : (ρ : ℝ) + 2 = ⌊r * t⌋₊ := by rw [hρ, Nat.cast_sub aux_sym_3668]; push_cast; ring
  have hle : ((⌊r * t⌋₊ : ℝ≥0) : ℝ) ≤ r * t := by
    exact_mod_cast Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ r * t)
  have hlt : (r * t : ℝ) < ⌊r * t⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one (r * t)
  push_cast at hle
  have h_step_51285 : ∀ X, R.AuxNs131 X z → dist (W.ν (.inf u) (r • W.toAuxStruct239.aux_sym_10063 o t X))
      (W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o ρ X)) ≤ 3 * √W.toAuxStruct239.aux_sym_619 := by
    intro X hX
    have e1 := W.toAuxStruct239.eq_of_nnreal_lem_388 (o := o) hX (r * t) 1
    have e2 := W.toAuxStruct239.eq_of_nnreal_lem_388 (o := o) hX ρ 1
    rw [mul_one] at e1 e2
    refine (W.dist_fld_9 _ _ _ hu).trans ?_
    rw [← W.toAuxStruct239.eq_of_nnreal_lem_388 hX r t, e1, e2, AuxNs4291.dist_eq_lem_125]
    have hn1 := W.toAuxStruct239.le_of_nnreal_lem_123 (o := o) hX 1
    rw [NNReal.coe_one, one_mul] at hn1
    have habs : |((r * t : ℝ≥0) : ℝ) - ((ρ : ℝ≥0) : ℝ)| ≤ 3 := by
      rw [abs_le]; push_cast; constructor <;> linarith
    exact mul_le_mul habs hn1 (dist_nonneg) (by norm_num)
  have hmid := W.dist_le_of_prod_lem hn hu aux_sym_6653 o aux_sym_5944 (ρ := ρ) ?_ hY hi hb
  · simp only [aux_sym_360.aux_sym_199, one_pow, one_smul] at hmid
    calc _ ≤ dist (W.ν (.inf u) (r • W.toAuxStruct239.aux_sym_10063 o t (Z + Y)))
            (W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o ρ (Z + Y)))
          + dist (W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o ρ (Z + Y))) (W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o ρ Z))
          + dist (W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o ρ Z)) (W.ν (.inf u) (r • W.toAuxStruct239.aux_sym_10063 o t Z)) :=
          dist_triangle4 _ _ _ _
      _ ≤ 3 * √W.toAuxStruct239.aux_sym_619 + 4 * (o : ℕ) * √W.toAuxStruct239.aux_sym_619 + 3 * √W.toAuxStruct239.aux_sym_619 := by
          refine add_le_add (add_le_add (h_step_51285 _ hZ') ?_) ?_
          · rw [dist_comm]; exact hmid
          · rw [dist_comm]; exact h_step_51285 _ aux_sym_5944
      _ = _ := by ring
  · have e : (r : ℝ) * t * (aux_sym_360.inf u).depth R = t := by rw [mul_right_comm, hd, one_mul]
    have := mul_le_mul_of_nonneg_right (show (ρ : ℝ) + 1      ≤ r * t - 1 by linarith) aux_sym_6653.le
    nlinarith

theorem aux_sym_10801 (hn : 0 < R.n) (hs : W.toAuxStruct239.AuxStruct286) {u : ℕ → ℕ} (hu : (aux_sym_360.inf u).AuxNs149 R)
    (hd : (aux_sym_360.inf u).depth R = 1) (o : Fin R.n) {Z Y : auxDef_6683} {z} (aux_sym_5944 : R.AuxNs131 Z z)
    {t : ℝ≥0} (ht : 0 < t)
    (h_step_16013 : t ≤ R.aux_decl_53 z) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.aux_sym_270 Y) :
    W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o t (Z + Y)) = W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o t Z) := by
  have hZ' : R.AuxNs131 (Z + Y) z :=
    AuxNs2171.of_prod_lem_5 aux_sym_5944 (lt_of_lt_of_le (NNReal.coe_pos.2 ht) h_step_16013) hY hi hb
  set A := W.toAuxStruct239.aux_sym_10063 o t (Z + Y)
  set B := W.toAuxStruct239.aux_sym_10063 o t Z
  have hAB : aux_sym_2804 A ^ 2 = aux_sym_2804 B ^ 2 := by
    rw [W.toAuxStruct239.eq_of_nnreal_lem_125 hZ' t, W.toAuxStruct239.eq_of_nnreal_lem_125 aux_sym_5944 t]
  have aux_sym_989 : ∀ 𝔮 p, 𝔮.AuxNs149 R → W.aux_sym_5047 𝔮 0 p = 0 := fun 𝔮 p h_step_48357 => by
    simpa [AuxNs4291.zero_smul'] using W.aux_sym_1544 𝔮 0 B p h_step_48357
  have key : dist (W.ν (.inf u) A) (W.ν (.inf u) B) ^ 2 ≤ 0 := by
    refine AuxNs2171.le_of_nnreal_lem_74 (aux_sym_2804 B * ((4 * (o : ℕ) + 6) * √W.toAuxStruct239.aux_sym_619) * t)
      fun ε hε aux_sym_3785 => ?_
    have h_step_15519 : 0 < t * ε := mul_pos ht hε
    set r : ℝ≥0 := 2 / (t * ε) with hr
    have hr0 : 0 < r := div_pos two_pos h_step_15519
    have h_step_12771 : (r : ℝ) * (t * ε) = 2 := by
      rw [hr, NNReal.coe_div]; push_cast; field_simp
    obtain ⟨v, aux_sym_6589, h_step_35170⟩ := AuxNs2171.aux_sym_1234 (R := R) (s := 1 / (r : ℝ)) (by positivity)
    have hrd : (r : ℝ) * (aux_sym_360.inf v).depth R = 1 := by rw [h_step_35170]; field_simp
    have aux_sym_1417 : 2 ≤ r * t := by
      have : (2 : ℝ) ≤ r * t := by nlinarith [NNReal.coe_nonneg t, NNReal.coe_nonneg ε]
      exact_mod_cast this
    have aux_sym_9897 := W.dist_le_of_nnreal_prod_lem hn aux_sym_6589 hrd o aux_sym_5944 hZ' h_step_16013 aux_sym_1417 hY hi hb
    have hS : ∀ x w, W.aux_sym_5047 (.inf u) x (W.ν (.inf u) w) =
        (1 / (r : ℝ)) * W.aux_sym_5047 (.inf v) x (W.ν (.inf v) (r • w)) := by
      intro x w
      have := hs u v 1 r x w hu aux_sym_6589 (by rw [hd, h_step_35170, NNReal.coe_one]; field_simp)
      rwa [hd, one_mul, one_smul, h_step_35170] at this
    have hlip := W.aux_sym_2541 (.inf v) B 0 (W.ν (.inf v) (r • B)) (W.ν (.inf v) (r • A)) aux_sym_6589
    rw [aux_sym_989 _ _ aux_sym_6589, aux_sym_989 _ _ aux_sym_6589, sub_zero, sub_zero, dist_comm (W.ν _ (r • B))] at hlip
    have hq : (1 / (r : ℝ)) * (W.aux_sym_5047 (.inf v) B (W.ν (.inf v) (r • B)) -
        W.aux_sym_5047 (.inf v) B (W.ν (.inf v) (r • A))) ≤
        (1 / (r : ℝ)) * (aux_sym_2804 B * ((4 * (o : ℕ) + 6) * √W.toAuxStruct239.aux_sym_619)) :=
      mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left aux_sym_9897 dist_nonneg))
        (by positivity)
    have hsq := W.dist_fld_8 (.inf u) B (W.ν (.inf u) A) hu
    rw [W.dist_fld_11 _ _ hu, hS B A] at hsq
    have h_step_45557 := W.aux_sym_10076 (.inf u) B B hu
    rw [hS B B, ← AuxNs4291.aux_sym_9005] at h_step_45557
    have h_step_16333 : 2 * (1 / (r : ℝ)) = t * ε := by
      field_simp; linarith [h_step_12771]
    nlinarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := W.ν (.inf u) A) (y := W.ν (.inf u) B)])

theorem eq_of_prod_lem_2 {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) (hd : 0 < (aux_sym_360.fin u).depth R) {o : Fin R.n}
    (ho : (o : ℕ) = 0) {Z Y : auxDef_6683} {z} (aux_sym_5944 : R.AuxNs131 Z z) (hz : 2 * (aux_sym_360.fin u).depth R < R.aux_decl_53 z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.aux_sym_270 Y) :
    W.ν (.fin u) (W.toAuxStruct239.aux_sym_10063 o 1 (Z + aux_sym_2745 u • Y)) = W.ν (.fin u) (W.toAuxStruct239.aux_sym_10063 o 1 Z) := by
  have hdist := W.dist_le_of_prod_lem (Fin.pos o) hu hd o aux_sym_5944 (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, Nat.cast_zero, mul_zero, zero_mul] at hdist
  simp only [Nat.cast_one, pow_one, aux_sym_360.aux_sym_199] at hdist
  exact (dist_le_zero.1 hdist).symm

end AuxNs2914
end aux_sym_4249.AuxNs1028
