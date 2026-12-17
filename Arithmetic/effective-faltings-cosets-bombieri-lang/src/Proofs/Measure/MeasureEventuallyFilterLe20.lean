module

public import Proofs.Measure.MeasureFilterNnrealLe
import Proofs.Measure.MeasurableMeasureTendstoLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R) {σ : Type} [Fintype σ] {𝔭 : aux_sym_360}

theorem Top.aux_decl_293 {W : AuxStruct239 R} (h_step_13091 : 𝔭.AuxNs149 R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ aux_sym_6129 w Θ) (x : W.X) : W.aux_sym_5047 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + aux_sym_6129 x Θ := by
  have upper : ∀ y, W.aux_sym_5047 𝔭 y (W.ν 𝔭 (w ⊞ Θ)) - W.D y ≤ aux_sym_2804 y * aux_sym_2804 Θ := fun y => by
    have aux_sym_3679 : dist (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w) ≤ aux_sym_2804 Θ := by
      rw [dist_comm]
      exact (W.dist_fld_9 𝔭 _ _ h_step_13091).trans (AuxNs4291.dist_le_lem_356 w Θ)
    linarith [W.dist_le_lem_37 h_step_13091 y (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left aux_sym_3679 (dist_nonneg : 0 ≤ aux_sym_2804 y)]
  have lower : aux_sym_2804 Θ ^ 2 ≤ W.aux_sym_5047 𝔭 Θ (W.ν 𝔭 (w ⊞ Θ)) := by
    linarith [AuxNs4291.aux_sym_9005 Θ, AuxNs4291.fld_1384 Θ w Θ, W.aux_sym_10076 𝔭 Θ (w ⊞ Θ) h_step_13091, AuxNs4291.aux_sym_876 w Θ]
  refine AuxNs2171.le_of_nnreal_lem_74 (aux_sym_2804 x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 (w ⊞ Θ)) Θ (ς • x) (fun _ => h_step_13091) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.aux_sym_2338, W.aux_sym_1544 𝔭 ς x _ h_step_13091] at col
  have box : aux_sym_2804 (Θ ⊞ ς • x) ^ 2 = aux_sym_2804 Θ ^ 2 + ς ^ 2 * aux_sym_2804 x ^ 2 + 2 * (ς * aux_sym_6129 x Θ) := by
    rw [AuxNs4291.aux_sym_9005, AuxNs4291.fld_2006, ← AuxNs4291.aux_sym_9005, ← AuxNs4291.aux_sym_9005, AuxNs4291.aux_eq_lem_14871, AuxNs4291.eq_of_nnreal_lem_418,
      mul_pow, AuxNs4291.aux_sym_876]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper (Θ ⊞ ς • x), sq_nonneg (aux_sym_2804 (Θ ⊞ ς • x) - aux_sym_2804 Θ)]

private theorem dist_eq_of_nnreal_lem_3 (h_step_13091 : 𝔭.AuxNs149 R) {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) (hc : W.AuxNs259 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * aux_sym_2804 (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * aux_sym_2804 (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.dist_eq_lem_106 h_step_13091 hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, AuxNs4291.aux_sym_9005, W.dist_sum_eq_lem_4 h, W.sum_lem_44 h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem aux_lem_9497 (h_step_13091 : 𝔭.AuxNs149 R) {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) (hc : W.AuxNs259 𝔭 (Set.range (W.K Z))) (a b) :
    W.AuxNs465 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine AuxNs2171.le_of_nnreal_lem_74 (W.aux_sym_5047 𝔭 x (W.ν 𝔭 (W.K Z a)) - aux_sym_6129 x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have aux_sym_545 := W.dist_eq_of_nnreal_lem_3 h_step_13091 h hc a b (zero_le (a := ε⁻¹))
  have first := W.dist_eq_of_nnreal_lem_3 h_step_13091 h hc a b zero_le_one
  have second := W.dist_eq_of_nnreal_lem_3 h_step_13091 h hc a b ((one_le_inv₀ pos).2 le)
  have aux_sym_3431 := AuxNs355.eq_of_dist_lem_12 mem (first.trans (by rw [aux_sym_545]; push_cast; field_simp; ring)).le
    (second.trans (by rw [aux_sym_545]; push_cast; field_simp; ring)).le
  have aux_sym_766 := W.aux_sym_1938 𝔭 x h_step_13091 (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← aux_sym_3431, zero_smul, add_zero, one_smul, W.aux_eq_lem_10984 h a b] at aux_sym_766
  have aux_sym_3399 : aux_sym_6129 x (W.K Z a) + (ε : ℝ)⁻¹ * aux_sym_6129 x (W.K Z b) ≤ W.aux_sym_5047 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.aux_sym_10076 𝔭 x _ h_step_13091)
    rw [W.aux_eq_lem_10984 h, W.eq_of_nnreal_lem_186 h, ← NNReal.coe_inv, ← AuxNs4291.eq_of_nnreal_lem_418]
    exact AuxNs4291.fld_1384 _ _ _
  have h_step_48504 := mul_le_mul_of_nonneg_left aux_sym_3399 ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at h_step_48504
  linarith

end AuxStruct239

namespace AuxNs2914
variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c) {σ : Type} [Fintype σ] {𝔭 : aux_sym_360}

theorem eq_of_nnreal_lem_237 (hn : 0 < R.n) {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.aux_decl_53 (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = aux_sym_6129 (W.K Z w) (W.K Z (nnrealDef_68 o t)) := by
  rw [W.sum_eq_of_nnreal_lem_15 hn h, W.toAuxStruct239.sum_lem_44 (.aux_lem_28384 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aux_sym_127, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [nnrealDef_68, aux_sym_10420, hj']) (by simp)]
  simp only [nnrealDef_68, aux_sym_10420, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]

theorem of_nnreal_lem_415 (hn : 0 < R.n) (h_step_13091 : 𝔭.AuxNs149 R) (hd : 𝔭.depth R = 1) {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.aux_decl_53 (z α)) :
    W.toAuxStruct239.Top 𝔭 (W.K Z (nnrealDef_68 o t)) := by
  intro x
  have height := W.eq_of_nnreal_lem_237 hn h o (fun α => (ht α).2) (w := nnrealDef_68 o t) fun α j hj => by simp [nnrealDef_68, aux_sym_10420, hj.ne']
  set w := W.K Z (nnrealDef_68 o t) with hw
  have aux_sym_3781 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - aux_sym_6129 x w) := fun ς => by
    have low := W.le_of_nnreal_lem_118 h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have add := AuxNs4291.fld_1384 w w (ς • x)
    rw [AuxNs4291.eq_of_nnreal_lem_418, AuxNs4291.aux_sym_876 w x, AuxNs4291.aux_sym_876 w (w ⊞ ς • x)] at add
    rw [W.aux_sym_2338, height]
    linarith
  have bound := W.toAuxStruct239.sum_le_of_eventually_nhds_lem (fun _ : Unit => 𝔭) (fun _ => h_step_13091) Subsingleton.pairwise w x _
    (Eventually.of_forall aux_sym_3781) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, AuxStruct239.aux_decl_368, AuxNs4291.aux_sym_876 w x] at bound
  linarith

private theorem dist_le_of_prod_lem (hn : 0 < R.n) (h_step_13091 : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : auxDef_6683} {z}
    (aux_sym_5944 : R.AuxNs131 Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.aux_decl_53 z) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.aux_sym_270 Y) :
    dist (W.ν 𝔭 (W.toAuxStruct239.aux_sym_10063 o ρ Z)) (W.ν 𝔭 (W.toAuxStruct239.aux_sym_10063 o ρ (Z + (𝔭.aux_sym_199 ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toAuxStruct239.aux_sym_619 :=
  W.toAuxStruct239.dist_le_of_exp_prod_lem_2 h_step_13091 (W.aux_lem_26940 hn h_step_13091 hd) (AuxNs2171.aux_sym_1233 W hn h_step_13091 hd (aux_sym_5944.2.1 ()) hρ) (AuxNs2171.aux_eq_lem_16058.symm ▸ aux_sym_5944) hY hi
    (AuxNs2171.exp_of_tendsto_nhds_lem hb (AuxNs2171.tendsto_nhds_lem_65 h_step_13091 (aux_sym_5944.2.1 ()) ρ) (by linarith))

private theorem dist_le_of_nnreal_prod_lem (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (aux_sym_360.inf u).AuxNs149 R) {r : ℝ≥0}
    (hd : r * (aux_sym_360.inf u).depth R = 1) (o : Fin R.n) {Z Y : auxDef_6683} {z} (aux_sym_5944 : R.AuxNs131 Z z)
    (hZ' : R.AuxNs131 (Z + Y) z) {t : ℝ≥0} (h_step_16013 : t ≤ R.aux_decl_53 z) (aux_sym_1417 : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.aux_sym_270 Y) :
    dist (W.ν (.inf u) (r • W.toAuxStruct239.aux_sym_10063 o t (Z + Y))) (W.ν (.inf u) (r • W.toAuxStruct239.aux_sym_10063 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toAuxStruct239.aux_sym_619 := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast aux_sym_1417))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (aux_sym_360.inf u).depth R < R.aux_decl_53 z := by
    calc (ρ + 1) * (aux_sym_360.inf u).depth R < r * t * (aux_sym_360.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.aux_decl_53 z := h_step_16013
  have step := W.dist_le_of_prod_lem hn hu pos o aux_sym_5944 depth hY hi hb
  rw [aux_sym_360.aux_sym_199, one_pow, one_smul] at step
  have aux_sym_3679 : ∀ {X}, R.AuxNs131 X z → dist (W.ν (.inf u) (r • W.toAuxStruct239.aux_sym_10063 o t X))
      (W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o ρ X)) ≤ 3 * √W.toAuxStruct239.aux_sym_619 := fun {X} hX => by
    refine (W.dist_fld_9 _ _ _ hu).trans ?_
    rw [← W.toAuxStruct239.eq_of_nnreal_lem_388 hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.toAuxStruct239.eq_of_nnreal_lem_388 hX,
      W.toAuxStruct239.eq_of_nnreal_lem_388 hX ρ, AuxNs4291.dist_eq_lem_125]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.toAuxStruct239.le_of_nnreal_lem_123 hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.toAuxStruct239.aux_sym_10063 o t (Z + Y)))
    (W.ν (.inf u) (r • W.toAuxStruct239.aux_sym_10063 o t Z)) (W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o ρ (Z + Y)))
    (W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o ρ Z))
  rw [dist_comm] at step
  linarith [aux_sym_3679 aux_sym_5944, aux_sym_3679 hZ']

theorem aux_sym_10801 (hn : 0 < R.n) (hs : W.toAuxStruct239.AuxStruct286) {u : ℕ → ℕ} (hu : (aux_sym_360.inf u).AuxNs149 R)
    (hd : (aux_sym_360.inf u).depth R = 1) (o : Fin R.n) {Z Y : auxDef_6683} {z} (aux_sym_5944 : R.AuxNs131 Z z) {t : ℝ≥0} (ht : 0 < t)
    (h_step_16013 : t ≤ R.aux_decl_53 z) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.aux_sym_270 Y) :
    W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o t (Z + Y)) = W.ν (.inf u) (W.toAuxStruct239.aux_sym_10063 o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := AuxNs2171.of_prod_lem_5 aux_sym_5944 (ht'.trans_le h_step_16013) hY hi hb
  have norm : aux_sym_2804 (W.toAuxStruct239.aux_sym_10063 o t (Z + Y)) = aux_sym_2804 (W.toAuxStruct239.aux_sym_10063 o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.toAuxStruct239.eq_of_nnreal_lem_125 hZ', W.toAuxStruct239.eq_of_nnreal_lem_125 aux_sym_5944]
  refine W.toAuxStruct239.aux_eq_lem_4009 hu norm ?_
  rw [← norm]
  set x := W.toAuxStruct239.aux_sym_10063 o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.toAuxStruct239.aux_sym_619 with hC
  refine AuxNs2171.le_of_nnreal_lem_74 (t / 2 * (aux_sym_2804 x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, aux_sym_6589, aux_sym_3308⟩ := AuxNs2171.aux_sym_1234 (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (aux_sym_360.inf v).depth R = 1 := by
    rw [aux_sym_3308, hr]
    push_cast
    field_simp
  have aux_sym_9646 : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have aux_sym_3679 := W.dist_le_of_nnreal_prod_lem hn aux_sym_6589 inv o aux_sym_5944 hZ' h_step_16013 aux_sym_9646 hY hi hb
  have aux_sym_10973 := W.toAuxStruct239.dist_le_lem_37 aux_sym_6589 x (W.ν _ (r • x)) (W.ν _ (r • W.toAuxStruct239.aux_sym_10063 o t Z))
  rw [W.toAuxStruct239.eq_of_nnreal_lem_191 aux_sym_6589] at aux_sym_10973
  have low : r * aux_sym_2804 x ^ 2 - aux_sym_2804 x * C ≤ W.aux_sym_5047 _ x (W.ν (.inf v) (r • W.toAuxStruct239.aux_sym_10063 o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left aux_sym_3679 (dist_nonneg : 0 ≤ aux_sym_2804 x)]
  have scale := hs v u r 1 x (W.toAuxStruct239.aux_sym_10063 o t Z) aux_sym_6589 hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have aux_sym_10273 := mul_le_mul_of_nonneg_left low (aux_sym_6589.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, aux_sym_3308] at aux_sym_10273
  linarith

theorem eq_of_prod_lem_2 {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) (hd : 0 < (aux_sym_360.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : auxDef_6683} {z} (aux_sym_5944 : R.AuxNs131 Z z) (hz : 2 * (aux_sym_360.fin u).depth R < R.aux_decl_53 z) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.aux_sym_270 Y) :
    W.ν (.fin u) (W.toAuxStruct239.aux_sym_10063 o 1 (Z + aux_sym_2745 u • Y)) = W.ν (.fin u) (W.toAuxStruct239.aux_sym_10063 o 1 Z) := by
  have step := W.dist_le_of_prod_lem o.pos hu hd o aux_sym_5944 (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, aux_sym_360.aux_sym_199, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm

end AuxNs2914
end aux_sym_4249.AuxNs1028
