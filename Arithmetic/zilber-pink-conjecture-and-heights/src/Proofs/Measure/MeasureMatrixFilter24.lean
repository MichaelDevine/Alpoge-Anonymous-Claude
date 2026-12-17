module

public import Proofs.Measure.MeasureFilterExp11
import Proofs.Measure.MeasureMatrixEventuallyEq
import Proofs.Measure.MeasurableMeasureMatrix18
import Proofs.Finset.NnrealFinsetSumEq18

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028
open AuxNs1524

theorem aux_lem_29020 {n : ℕ} (o : Fin n) (i : ℕ) : aux_sym_437 (nnrealDef_31 o (i + 1)) (nnrealDef_31 o i) :=
    fun l => by
  rw [aux_eq_lem_7721, aux_lem_8687, aux_lem_8687, le_of_nnreal_lem_181, le_of_nnreal_lem_181]
  refine ⟨le_self_add, add_le_add le_rfl ?_, ?_⟩
  · split_ifs <;> simp
  split_ifs with h
  · have hn : l < n := by omega
    have hw : nnrealDef_31 o i ⟨l, hn⟩ = 1 := by
      simp [nnrealDef_31, Fin.ext_iff, Fin.lt_def, show l ≠ (o : ℕ) by omega, show l < (o : ℕ) by omega]
    have := aux_sym_9642 (nnrealDef_31 o i) ⟨l, hn⟩
    rw [Fin.val_mk, hw] at this
    rw [this, add_comm]
  · rw [aux_eq_zero_lem_379 o i (by omega)]
    simp

theorem le_of_nnreal_lem_166 {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) :
    aux_sym_5807 (aux_sym_10420 o t) l ≤ aux_sym_5807 (aux_sym_10420 o t') l := by
  rw [le_of_nnreal_lem_181, le_of_nnreal_lem_181]
  split_ifs
  exacts [h, le_rfl]

namespace AuxStruct239
open AuxNs6363
variable {R : AuxNs6363} (W : AuxStruct239 R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem eq_of_nnreal_lem_388 {X z} (h : R.AuxNs131 X z) (s t : ℝ≥0) : W.aux_sym_10063 o (s * t) X = s • W.aux_sym_10063 o t X := by
  rw [aux_sym_10063, aux_sym_10063, ← W.eq_of_nnreal_lem_186 (AuxStruct302.aux_lem_28384 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp only [aux_sym_10420, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem eq_of_nnreal_lem_125 {X z} (h : R.AuxNs131 X z) (t : ℝ≥0) :
    aux_sym_2804 (W.aux_sym_10063 o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [AuxNs4291.aux_sym_9005, aux_sym_10063, W.sum_lem_44 (AuxStruct302.aux_lem_28384 h), Fintype.sum_unique,
    Finset.sum_eq_single o (fun j _ hj => by simp [aux_sym_10420, hj]) (by simp),
    Finset.sum_eq_single o (fun j _ hj => by simp [aux_sym_10420, hj]) (by simp)]
  simp only [aux_sym_10420, ite_true, min_self]
  ring

theorem le_of_nnreal_lem_123 {X z} (h : R.AuxNs131 X z) (t : ℝ≥0) : aux_sym_2804 (W.aux_sym_10063 o t X) ≤ t * √W.aux_sym_619 := by
  have hz : 0 ≤ W.aux_sym_619 := mul_nonneg (Nat.cast_nonneg _) W.fld_2002.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [W.eq_of_nnreal_lem_125 h, mul_pow, Real.sq_sqrt hz, aux_sym_619]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho W.fld_2002.le) (sq_nonneg _)

theorem mem_of_nnreal_lem {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) (t : ℝ≥0) (α : σ) :
    W.aux_sym_10063 o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.eq_of_nnreal_lem_26 h α (aux_sym_10420 o t)⟩

theorem eq_zero_of_nnreal_lem_53 [DecidableEq σ] {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ)
    {t : ℝ≥0} (ha : ∀ j, a (α, j) = aux_sym_10420 o t j) :
    W.K Z a = W.aux_sym_10063 o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      aux_sym_6129 (W.aux_sym_10063 o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have hs : W.aux_sym_10063 o t (Z α) = W.K Z fun p => if p.1 = α then aux_sym_10420 o t p.2 else 0 :=
    (W.eq_of_nnreal_lem_26 h α _).symm
  have hsum : a = (fun p => if p.1 = α then aux_sym_10420 o t p.2 else 0) +
      fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α
    · subst hβ
      simp [ha]
    · simp [hβ]
  refine ⟨by rw [hs, ← W.aux_eq_lem_10984 h, ← hsum], ?_⟩
  rw [hs, W.sum_lem_44 h]
  refine Finset.sum_eq_zero fun β _ => ?_
  by_cases hβ : β = α <;> simp [hβ]

private theorem dist_le_lem_142 {X Y : auxDef_6683} {x y} (h : R.AuxNs212 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (nnrealDef_158 (nnrealDef_31 o) r)) (W.aux_sym_10063 o r X) ≤ (o : ℕ) * √W.aux_sym_619 := by
  have hF := AuxStruct302.aux_lem_28384 h
  have hs : W.aux_sym_10063 o r X = W.K ![X, Y] fun p => if p.1 = 0 then aux_sym_10420 o r p.2 else 0 :=
    (W.eq_of_nnreal_lem_26 hF 0 _).symm
  have hz : 0 ≤ W.aux_sym_619 := mul_nonneg (Nat.cast_nonneg _) W.fld_2002.le
  have s0 : ∀ j, aux_sym_10420 o ((0 : ℕ) : ℝ≥0) j = 0 := fun j => by simp [aux_sym_10420]
  have e0 := mul_le_mul_of_nonneg_right (sum_le_lem_363 o r) W.fld_2002.le
  have e1 := mul_le_mul_of_nonneg_right (sum_le_lem_363 o 0) W.fld_2002.le
  simp only [Finset.sum_mul, mul_assoc, s0, NNReal.coe_zero, sub_zero] at e0 e1
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [hs, W.dist_sum_eq_lem_4 hF, Fin.sum_univ_two, mul_pow, Real.sq_sqrt hz, aux_sym_619]
  simp only [nnrealDef_158, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, NNReal.coe_zero, sub_zero, Fin.isValue,
    mul_assoc]
  linarith

theorem dist_le_lem_208 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.auxDef_5240 𝔭 𝔖 r z) {Z Y : auxDef_6683} (h : R.AuxNs212 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.aux_sym_10063 o r Z)) (W.ν 𝔭 (W.aux_sym_10063 o r (Z + (𝔭.aux_sym_199 ^ r) • Y))) ≤
      2 * (o : ℕ) * √W.aux_sym_619 := by
  obtain ⟨h', aux_sym_1626⟩ := aux_eq_lem_15083 (W := W) (aux_lem_29020 o) h_step_13091 hc hr hl h
  have d := (W.dist_fld_9 𝔭 _ _ h_step_13091).trans (W.dist_le_lem_142 (o := o) h r)
  have d' := (W.dist_fld_9 𝔭 _ _ h_step_13091).trans (W.dist_le_lem_142 (o := o) h' r)
  rw [← aux_sym_1626] at d'
  exact (dist_triangle_left _ _ _).trans ((add_le_add d d').trans_eq (by ring))

theorem dist_le_of_exp_prod_lem_2 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖) {r z}
    (hl : W.auxDef_5240 𝔭 𝔖 r z) {Z Y : auxDef_6683} (aux_sym_5944 : R.AuxNs131 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.AuxNs1162 Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.aux_sym_10063 o r Z)) (W.ν 𝔭 (W.aux_sym_10063 o r (Z + (𝔭.aux_sym_199 ^ r) • Y))) ≤
      4 * (o : ℕ) * √W.aux_sym_619 := by
  have small : R.AuxNs1162 ((𝔭.aux_sym_199 ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine MeasureEventuallyNs.aux_lem_31464 hb _ ?_
    filter_upwards [MeasureEventuallyNs.exp_le_lem_59 hl r le_rfl, AuxNs594.eventually_filter_lt_lem_3]
      with i hi aux_sym_5952
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (MeasureEventuallyNs.aux_sym_7805 𝔭 i) r),
      one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) aux_sym_5952.le
  have hZ' : R.AuxNs131 (Z + (𝔭.aux_sym_199 ^ r) • Y) (z 0) :=
    (of_exp_lem_12 aux_sym_5944 (fun _ => hY) (of_prod_lem_6 (aux_sym_5944.1 ()) hY hi)
      (fun i y => (𝔭.aux_sym_199 ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul (1 : ℝ≥0), W.eq_of_nnreal_lem_388 aux_sym_5944, W.eq_of_nnreal_lem_388 hZ', AuxNs4291.zero_smul',
      AuxNs4291.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [aux_sym_5944.1 (), hY]
  obtain ⟨T, hT, hind⟩ := aux_sym_2695 l (hl.1 r le_rfl).2
  have hTi := aux_lem_14241 (R := R) (hT.1 ()) l hind
  obtain ⟨hT', h_step_35602⟩ := of_exp_lem_12 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.AuxNs212 ![Z, T + Y] ![z 0, z r] :=
    aux_lem_4318 aux_sym_5944 hT' (h_step_35602.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.AuxNs212 ![Z + (𝔭.aux_sym_199 ^ r) • Y, T] ![z 0, z r] :=
    aux_lem_4318 hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.aux_sym_199 ^ r) i * x 1)
  have d₁ := W.dist_le_lem_208 h_step_13091 hc hr hl c₁ (o := o)
  have d₂ := W.dist_le_lem_208 h_step_13091 hc hr hl c₂ (o := o)
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  exact (dist_triangle_right _ _ _).trans ((add_le_add d₁ d₂).trans_eq (by ring))

theorem dist_le_of_nnreal_lem_84 [DecidableEq σ] {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖)
    {Z : σ → auxDef_6683} {z} (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : auxDef_6683} (h : R.AuxNs212 Z z)
    (h' : R.AuxNs212 (Function.update Z α Z') z) (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = aux_sym_10420 o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.aux_sym_10063 o t (Z α))) (W.ν 𝔭 (W.aux_sym_10063 o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤
      8 * δ * aux_sym_2804 (W.K Z a) + 4 * δ ^ 2 := by
  have hF := AuxStruct302.aux_lem_28384 h
  have hF' := AuxStruct302.aux_lem_28384 h'
  obtain ⟨e, o₁⟩ := W.eq_zero_of_nnreal_lem_53 hF a α ha
  obtain ⟨e', o₂⟩ := W.eq_zero_of_nnreal_lem_53 hF' a α ha
  rw [Function.update_self] at e' o₂
  have aux_sym_5108 : W.K (Function.update Z α Z') (fun p => if p.1 = α then 0 else a p) =
      W.K Z fun p => if p.1 = α then 0 else a p := by
    refine (W.aux_eq_lem_13452 hF hF' _ fun β ⟨j, hj⟩ => ?_).symm
    have hβ : β ≠ α := fun hβ => hj (by simp [hβ])
    rw [Function.update_of_ne hβ]
  rw [aux_sym_5108] at e' o₂
  have clean : W.aux_decl_368 𝔭 (W.K Z fun p => if p.1 = α then 0 else a p) (W.aux_sym_10063 o t (Z α)) = 0 :=
    hc Z z h hz _ (W.mem_of_nnreal_lem hF t α) _ ⟨_, rfl⟩
  have key := AuxNs2210.dist_le_lem_170 W h_step_13091 (by rw [o₁, o₂]) hδ
  rw [clean, mul_zero, add_zero, ← e, ← e'] at key
  have aux_sym_6035 : 0 ≤ δ := dist_nonneg.trans hδ
  have hn : aux_sym_2804 (W.K Z fun p => if p.1 = α then 0 else a p) ≤ aux_sym_2804 (W.K Z a) := by
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [e, AuxNs4291.aux_sym_9005, AuxNs4291.aux_sym_9005, AuxNs4291.fld_2006, o₁]
    nlinarith [AuxNs4291.aux_sym_9005 (W.aux_sym_10063 o t (Z α)), sq_nonneg (aux_sym_2804 (W.aux_sym_10063 o t (Z α)))]
  nlinarith [mul_le_mul_of_nonneg_left hn aux_sym_6035]

end AuxStruct239
end aux_sym_4249.AuxNs1028
