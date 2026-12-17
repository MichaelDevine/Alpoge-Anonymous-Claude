module

public import Proofs.Measure.MeasurePrimeFilter2
public import Proofs.Measure.MeasureIntegrableIntegral14

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

namespace AuxNs3348
variable [W.IsDense] {ϱ h_step_25787 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
  {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L)
include hγ hL
theorem aux_eq_lem_8576 (c : ℝ≥0) : aux_sym_92 D η l j (c * ϱ) (c • γ) L = c • aux_sym_92 D η l j ϱ γ L := by
  have aux_sym_8338 := aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := ϱ) hγ
  rw [aux_sym_92, aux_sym_92, ← (integral_finset_eq_of_zmod_lem aux_sym_8338 aux_sym_8338 c hL).2.1]
  congr 1
  funext i μ
  simp only [aux_sym_7499, Pi.smul_apply, Pi.add_apply]
  split_ifs <;> simp [mul_add, mul_assoc]
include hγ'
theorem aux_lem_14571 : aux_sym_92 D η l j (ϱ + h_step_25787) (γ + γ') L = aux_sym_92 D η l j ϱ γ L ⊞₂ aux_sym_92 D η l j h_step_25787 γ' L := by
  rw [aux_sym_92, aux_sym_92, aux_sym_92, ← (integral_finset_eq_of_zmod_lem (aux_sym_10382 hγ) (aux_sym_10382 hγ') 0 hL).1]
  congr 1
  funext i μ
  simp only [aux_sym_7499, Pi.add_apply]
  split_ifs <;> simp <;> ring
theorem integral_dist_eq_lem_8 (h : aux_sym_5591 p η l) :
    dist (aux_sym_92 D η l j ϱ γ L) (aux_sym_92 D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂measureEnnrealDef p := by
  have m := D.log_eq_zero_lem_7
  rw [D.aux_sym_3515 (by have := h.aux_sym_9678; omega)] at m
  have := m.1
  rw [hγ.integral_lem_12 m.2.1 hγ', dist_lem, ← aux_sym_2604, ← aux_sym_2604, integral_of_zmod_nnreal_lem_2 h hγ hγ hL, integral_of_zmod_nnreal_lem_2 h hγ' hγ' hL,
    integral_of_zmod_nnreal_lem_2 h hγ hγ' hL]
  ring
end AuxNs3348

private theorem integral_eq_zero_of_measure_nnreal_lem {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 :=
  integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])

section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_nhds_of_dist_lem {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [← hx] using hr.sqrt
variable [aux_sym_10020 X]
private theorem tendsto_nhds_lem_260 (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => aux_sym_6129 (x n) b) atTop (𝓝 (aux_sym_6129 a b)) := by
  simpa only [Function.comp_def] using (continuous_lem_125.tendsto (a, b)).comp (hx.prodMk_nhds tendsto_const_nhds)
private theorem tendsto_nhds_lem_123 [AuxNs355 X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  simpa only [Function.comp_def] using (continuous_lem_69.tendsto (a, b)).comp (hx.prodMk_nhds hy)
private theorem of_tendsto_nhds_lem_23 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, aux_sym_7087 Ξ (x n) (y n)) : aux_sym_7087 Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => dist (x n) a + dist (y n) b) ?_ fun n => ?_)
    (aux_le_lem_8617 _ _ _)
  · simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)
  · have h₁ := aux_le_lem_4739 Ξ a (x n) b
    have h₂ := aux_le_lem_4739 Ξ (x n) (y n) b
    rw [h n] at h₂
    linarith [dist_le_lem_277 Ξ a (x n), dist_le_lem_277 Ξ (y n) b, dist_comm a (x n)]
end Limits

namespace AuxNs5555
open AuxNs1518 hiding aux_eq_lem_8576
open AuxNs3348
variable [W.IsDense] (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
include h hG
theorem aux_lem_27726 : O.Lift 1 0 (G.up (j + 1)) where
  aux_sym_8338 := aux_sym_5666.const 0
  aux_sym_2841 := (hG.zmod_lt_lem_8 h j.le_succ).1
  le := by simpa using (hG.zmod_lt_lem_8 h j.le_succ).2.2.1
  fld_1682 L hL := by simpa using eq_of_zmod_lem_354 h hG hL
  aux_sym_8744 := by rw [O.Z.aux_sym_7334 (by simp), one_smul, aux_sym_4274]
  aux_sym_3679 L hL := (hG.aux_lem_12730 h hL).2
theorem aux_lem_468 : O.Lift 1 1 (auxDef_6216 G) where
  aux_sym_8338 := aux_sym_5666.const 1
  aux_sym_2841 := hG.aux_sym_7143 h
  le := by simpa using hG.aux_sym_3726 h
  fld_1682 L hL := by simpa using (hG.nnreal_eq_zero_lem_8 h hL).1
  aux_sym_8744 := by rw [O.aux_lem_20000 h hG (aux_ne_zero_lem_203 0), finsupp_eq_lem_118, one_smul]
  aux_sym_3679 L hL := (hG.aux_lem_12730 h hL).1
variable {O} {ϱ h_step_25787 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : aux_sym_6687 W (j + 1)}
theorem Lift.aux_eq_lem_10386 (hq : O.Lift ϱ γ q) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    O.aux_sym_8744 (q (aux_sym_9634 a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (zmodDef_53 a) := by
  obtain ⟨g, rfl⟩ := aux_eq_lem_1669 ha
  have move : ∀ {x : aux_sym_6687 W (j + 1)}, Eqv x → O.T.b.aux_sym_4638 g (O.aux_sym_8744 (x (aux_sym_9634 (aux_sym_253 0)))) = O.aux_sym_8744 (x (aux_sym_9634 (aux_sym_53 g 0))) :=
    fun hx => by rw [O.T.aux_eq_lem_4487, aux_eq_lem_8247, hx.aux_eq_lem_6401 g (aux_ne_zero_lem_203 0)]
  rw [← move hq.aux_sym_2841.eqv, hq.aux_sym_8744, ← O.aux_sym_9433 h hG hq.aux_sym_8338 g (aux_ne_zero_lem_203 0), finsupp_eq_lem_118, G',  G',
    ← move (O.aux_lem_27726 h hG).aux_sym_2841.eqv, AuxStruct247.aux_sym_4638, aux_sym_1736, aux_sym_10195]
  rfl
theorem Lift.aux_sym_4902 (hq : O.Lift ϱ γ q) (g : aux_sym_2902 p j) (i : ℕ) : AuxNs1563 G g (Finsupp.single i ϱ) (q (aux_sym_9634 (aux_sym_53 g i))) :=
  finsupp_of_nnreal_lem_3 h hG g i hq.aux_sym_2841.eqv hq.le hq.fld_1682
theorem Lift.aux_sym_4277 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') {L} (hL : AuxNs2909 L) :
    aux_sym_6129 (q L) (q' L) = ϱ * h_step_25787 * (j * aux_sym_197 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂measureEnnrealDef p := by
  have d := aux_ne_zero_lem_581 (1 : aux_sym_2902 p j) 0
  rw [hq.aux_sym_2841.eqv.aux_sym_4277 hq'.aux_sym_2841.eqv (aux_lem_17204 d) hL, ← O.aux_eq_lem_15780 h hG (hq.aux_sym_4902 h hG 1 0).aux_sym_208 (hq'.aux_sym_4902 h hG 1 0).aux_sym_208,
    hq.aux_eq_lem_10386 h hG d, hq'.aux_eq_lem_10386 h hG d,
    (O.eq_of_nnreal_lem_550 h hG (O.aux_lem_24441 h hG 1 hq.aux_sym_8338 d) (O.aux_lem_24441 h hG 1 hq'.aux_sym_8338 d) _ _).1,
    O.Z.aux_eq_lem_7142 hq.aux_sym_8338 hq'.aux_sym_8338 d, O.aux_decl_3 h hG]
theorem Lift.aux_lem_575 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : AuxNs2909 L) :
    dist (q L) (q' L) = dist (aux_sym_92 D η l j ϱ γ L) (aux_sym_92 D η l j ϱ γ' L) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_lem, dist_lem, ← aux_sym_2604, ← aux_sym_2604, ← aux_sym_2604, ← aux_sym_2604,
    hq.aux_sym_4277 h hG hq hL, hq'.aux_sym_4277 h hG hq' hL, hq.aux_sym_4277 h hG hq' hL, integral_of_zmod_nnreal_lem_2 h hq.aux_sym_8338 hq.aux_sym_8338 hL,
    integral_of_zmod_nnreal_lem_2 h hq'.aux_sym_8338 hq'.aux_sym_8338 hL, integral_of_zmod_nnreal_lem_2 h hq.aux_sym_8338 hq'.aux_sym_8338 hL]
theorem Lift.aux_lem_392 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[measureEnnrealDef p] γ') {L} (hL : AuxNs2909 L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.aux_lem_575 h hG hq' hL, ← sq_eq_zero_iff, integral_dist_eq_lem_8 hq.aux_sym_8338 hq'.aux_sym_8338 hL h,
    integral_eq_zero_of_measure_nnreal_lem e]
theorem Lift.aux_sym_303 (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : AuxNs2909 L) :
    q (fun ω => β * L ω) = q L := by
  have eqv : Eqv fun E : aux_sym_1797 → ZMod (p ^ (j + 1)) => q (β.mulLeft ∘ E) := hq.aux_sym_2841.eqv.comp (aux_lem_18682 _)
  have d := aux_ne_zero_lem_581 (1 : aux_sym_2902 p j) 0
  obtain ⟨σ, rfl⟩ := (aux_lem_17204 d).conj hL
  refine (eqv σ _ (aux_lem_17204 d)).symm.trans (.trans (congrArg (σ • ·) ?_) (hq.aux_sym_2841.eqv σ _ (aux_lem_17204 d)))
  have hβ : aux_sym_1611 p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := (aux_sym_8872 _).1 β.isUnit
  have d' : zmodDef_53 ((β : ZMod (p ^ (j + 1))) • aux_sym_53 (1 : aux_sym_2902 p j) 0) ≠ 0 := by
    rw [eq_of_zmod_lem_286]
    exact smul_ne_zero hβ d
  obtain ⟨g, hg⟩ := aux_eq_lem_1669 d'
  have form : aux_sym_9634 (aux_sym_53 g 0) = β.mulLeft ∘ aux_sym_9634 (aux_sym_53 1 0) := by rw [hg]; exact aux_eq_lem_4425 _ _ _
  have theta : aux_sym_318 W aux_sym_5913 g (Finsupp.single 0 (ϱ : ℝ)) = aux_sym_318 W aux_sym_5913 (1 : aux_sym_2902 p j) (Finsupp.single 0 (ϱ : ℝ)) := by
    rw [aux_lem_7888, aux_lem_7888, form]
    exact congrArg _ (aux_eq_lem_12077 (fun _ _ e => congrArg β.mulLeft e) fun _ _ e => β.mulLeft.injective e)
  have unit : O.G' (aux_sym_53 g 0) = O.G' (aux_sym_53 1 0) := by
    rw [G', form]
    exact congrArg O.aux_sym_8744 ((hG.zmod_lt_lem_8 h j.le_succ).2.2.2.1 β _ (aux_lem_17204 d))
  beta_reduce
  rw [← form]
  refine O.aux_eq_lem_3793 h hG ((hq.aux_sym_4902 h hG g 0).congr h hG theta).aux_sym_208 (hq.aux_sym_4902 h hG 1 0).aux_sym_208 ?_
  rw [hq.aux_eq_lem_10386 h hG (aux_ne_zero_lem_581 g 0), hq.aux_eq_lem_10386 h hG d, unit, hg, eq_of_zmod_lem_286, O.Z.eq_of_zmod_lem_299 hq.aux_sym_8338 hβ]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E where
  aux_sym_8338 := hq.aux_sym_8338.smul c
  aux_sym_2841 := ⟨hq.aux_sym_2841.eqv.smul c, fun E hE => (hq.aux_sym_2841.aux_sym_3123 E hE).smul c⟩
  le := by simpa only [mul_smul] using hq.le.smul c
  fld_1682 L hL := by rw [aux_sym_1725, hq.fld_1682 L hL, NNReal.coe_mul, mul_assoc]
  aux_sym_8744 := by rw [O.eq_of_nnreal_lem_456, hq.aux_sym_8744, aux_sym_7451, mul_smul, O.Z.aux_sym_3689 hq.aux_sym_8338 c (by simp)]
  aux_sym_3679 L hL := by rw [aux_eq_lem_8576 hq.aux_sym_8338 hL, aux_sym_7087, eq_of_nnreal_lem_303, hq.aux_sym_3679 L hL, mul_zero]
private theorem Lift.aux_lem_14911 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') {L} (hL : AuxNs2909 L) :
    aux_sym_7087 (aux_sym_6141 W (j + 1) L) (q L ⊞₂ q' L) (aux_sym_92 D η l j (ϱ + h_step_25787) (γ + γ') L) := by
  obtain ⟨B, hB⟩ := hL.aux_exists_lem_448
  obtain ⟨aux_sym_2786, -, -, aux_sym_4773, -⟩ := nnreal_of_zmod_lem_9 (D := D) hL hB
  rw [aux_lem_14571 hq.aux_sym_8338 hq'.aux_sym_8338 hL]
  exact (aux_le_lem_9550 aux_sym_2786 (aux_sym_4773 _ (aux_sym_10382 hq.aux_sym_8338)) (aux_sym_4773 _ (aux_sym_10382 hq'.aux_sym_8338)) (hq.aux_sym_3679 L hL)
    (hq'.aux_sym_3679 L hL)).2 (by rw [hq.aux_sym_4277 h hG hq' hL, ← aux_sym_92, ← aux_sym_92, integral_of_zmod_nnreal_lem_2 h hq.aux_sym_8338 hq'.aux_sym_8338 hL])
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') : O.Lift (ϱ + h_step_25787) (γ + γ') fun E => q E ⊞₂ q' E := by
  have aux_sym_8338 := hq.aux_sym_8338.add hq'.aux_sym_8338
  have eqv := hq.aux_sym_2841.eqv.box hq'.aux_sym_2841.eqv
  have aux_sym_3123 : ∀ L, AuxNs2909 L → AuxNs3846 (q L ⊞₂ q' L) := fun L hL => by
    simpa using (aux_sym_7087.aux_sym_1611 hL (by have := h.aux_sym_9678; omega) (aux_sym_10382 aux_sym_8338) (hq.aux_lem_14911 h hG hq' hL)).1 0
  have d := aux_ne_zero_lem_581 (1 : aux_sym_2902 p j) 0
  have aux_sym_8744 : O.aux_sym_8744 (q (aux_sym_9634 (aux_sym_53 1 0)) ⊞₂ q' (aux_sym_9634 (aux_sym_53 1 0))) =
      (ϱ + h_step_25787) • O.G' (aux_sym_53 1 0) ⊞₂ O.Z.F (γ + γ') (zmodDef_53 (aux_sym_53 (1 : aux_sym_2902 p j) 0)) := by
    rw [O.aux_eq_lem_8526 h hG (hq.aux_sym_4902 h hG 1 0).aux_sym_208 (hq'.aux_sym_4902 h hG 1 0).aux_sym_208, hq.aux_eq_lem_10386 h hG d, hq'.aux_eq_lem_10386 h hG d,
      (O.eq_of_nnreal_lem_550 h hG (O.aux_lem_24441 h hG 1 hq.aux_sym_8338 d) (O.aux_lem_24441 h hG 1 hq'.aux_sym_8338 d) _ _).2,
      O.Z.aux_sym_8892 hq.aux_sym_8338 hq'.aux_sym_8338 d]
  refine ⟨aux_sym_8338, ⟨eqv, aux_sym_3123⟩, fun E E' hE => ?_, fun L hL => ?_, finsupp_eq_lem_118 (p := p) (j := j) 0 ▸ aux_sym_8744,
    fun L hL => hq.aux_lem_14911 h hG hq' hL⟩
  ·
    have split : ∀ L, AuxNs2909 (aux_sym_352 L E') → (q L ⊞₂ q' L) ⊞₂ (ϱ + h_step_25787) • aux_sym_9505 W E' =
        (q L ⊞₂ ϱ • aux_sym_9505 W E') ⊞₂ (q' L ⊞₂ h_step_25787 • aux_sym_9505 W E') := fun L hL => by
      have fix : ∀ c : ℝ≥0, aux_sym_34 E' (c • aux_sym_9505 W E') := fun c => (aux_lem_5172 E').1.smul c _ (aux_sym_9660 hL.snd.1)
      rw [(dist_eq_lem_155 hL.aux_lem_150 (hq.aux_sym_2841.aux_sym_3123 L hL.aux_decl_90) (hq'.aux_sym_2841.aux_sym_3123 L hL.aux_decl_90) (aux_sym_3123 L hL.aux_decl_90) (hq.aux_sym_2841.eqv.aux_sym_35 hL.aux_decl_90)
        (hq'.aux_sym_2841.eqv.aux_sym_35 hL.aux_decl_90) (fix ϱ) (fix h_step_25787)).2.2, aux_sym_2792]
    exact (split _ (hE.aux_lem_5600 id)).trans
      ((congrArg₂ (· ⊞₂ ·) (hq.le E E' hE) (hq'.le E E' hE)).trans (split E hE).symm)
  · have mem := ((hq.aux_sym_4902 h hG 1 0).box h hG (hq'.aux_sym_4902 h hG 1 0)).aux_sym_208
    have prod := (O.eq_of_nnreal_lem_550 h hG (O.aux_lem_24441 h hG 1 aux_sym_8338 d) (O.aux_lem_25009 h hG 1).zero (ϱ + h_step_25787) 1).1
    rw [eqv.aux_sym_4277 (O.aux_lem_27726 h hG).aux_sym_2841.eqv (aux_lem_17204 d) hL, ← O.aux_eq_lem_15780 h hG mem (nnreal_finsupp_lem h hG 1 0).aux_sym_208, aux_sym_8744]
    simpa using prod
theorem exists_of_integral_tendsto_lem {h_step_7962 : ℕ → ℝ → ℝ≥0} {qs : ℕ → aux_sym_6687 W (j + 1)} (hq : ∀ n, O.Lift ϱ (h_step_7962 n) (qs n))
    (hγ : aux_sym_5666 p γ) (e : Tendsto (fun n => ∫ μ, ((h_step_7962 n μ : ℝ) - γ μ) ^ 2 ∂measureEnnrealDef p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have aux_sym_2642 : ∀ L, AuxNs2909 L → Tendsto (fun n => aux_sym_92 D η l j ϱ (h_step_7962 n) L) atTop (𝓝 (aux_sym_92 D η l j ϱ γ L)) :=
    fun L hL => tendsto_nhds_of_dist_lem e fun n => integral_dist_eq_lem_8 (hq n).aux_sym_8338 hγ hL h
  obtain ⟨q, lim⟩ : ∃ q : aux_sym_6687 W (j + 1), ∀ L, AuxNs2909 L → Tendsto (fun n => qs n L) atTop (𝓝 (q L)) := by
    refine ⟨fun L => limUnder atTop fun n => qs n L, fun L hL => CauchySeq.tendsto_limUnder ?_⟩
    have := (aux_sym_2642 L hL).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [fun m n => (hq m).aux_lem_575 h hG (hq n) hL] using this
  refine ⟨q, hγ, ⟨fun g E hE => ?_, fun E hE => ?_⟩, fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => ?_⟩
  · refine tendsto_nhds_unique ((lim E hE).const_smul g) ?_
    simpa only [fun n => (hq n).aux_sym_2841.eqv g E hE] using lim _ (hE.aux_decl_574 g)
  · exact aux_lem_21211.mem_of_tendsto (lim E hE) (.of_forall fun n => (hq n).aux_sym_2841.aux_sym_3123 E hE)
  · refine tendsto_nhds_unique (tendsto_nhds_lem_123 (lim _ (hE.aux_lem_5600 id).aux_decl_90) tendsto_const_nhds) ?_
    exact (tendsto_nhds_lem_123 (lim E hE.aux_decl_90) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm
  · refine tendsto_nhds_unique (tendsto_nhds_lem_260 (lim L hL) _) ?_
    exact tendsto_const_nhds.congr fun n => ((hq n).fld_1682 L hL).symm
  · refine tendsto_nhds_unique (((aux_lem_23895 O.T.aux_sym_8744).continuous.tendsto _).comp (lim _ (aux_lem_19671 0))) ?_
    refine (tendsto_nhds_lem_123 tendsto_const_nhds (tendsto_nhds_of_dist_lem e fun n => ?_)).congr fun n => (hq n).aux_sym_8744.symm
    rw [O.Z.integral_dist_eq_lem_4 (hq n).aux_sym_8338 hγ (by simp), O.aux_decl_3 h hG]
  · exact of_tendsto_nhds_lem_23 (lim L hL) (aux_sym_2642 L hL) fun n => (hq n).aux_sym_3679 L hL
theorem Lift.aux_sym_127 (hq : O.Lift ϱ γ q) {L} (hL : AuxNs2909 L) :
    aux_sym_6129 (aux_sym_9505 W L) (q L) = ϱ * (j * aux_sym_197 η) + ∫ μ, (γ μ : ℝ) ∂measureEnnrealDef p := by
  have d := aux_ne_zero_lem_581 (1 : aux_sym_2902 p j) 0
  have up := hG.zmod_lt_lem_8 h j.le_succ
  have is := aux_lem_1318 (1 : aux_sym_2902 p j) 0
  have low : ∀ u ∈ auxDef_14229 G 1, ϱ * aux_sym_6129 u (G.up (j + 1) (aux_sym_9634 (aux_sym_53 1 0))) +
      aux_sym_6129 (O.aux_sym_8744 u) (O.Z.F γ (zmodDef_53 (aux_sym_53 (1 : aux_sym_2902 p j) 0))) ≤ aux_sym_6129 u (q (aux_sym_9634 (aux_sym_53 1 0))) := fun u hu => by
    rw [← O.aux_eq_lem_15780 h hG hu (hq.aux_sym_4902 h hG 1 0).aux_sym_208, ← O.aux_eq_lem_15780 h hG hu (nnreal_finsupp_lem h hG 1 0).aux_sym_208, hq.aux_eq_lem_10386 h hG d,
      ← eq_of_nnreal_lem_359]
    exact aux_lem_27896 _ _ _
  have top := low _ (finsupp_lem_52 h hG 1 0).aux_sym_208
  have neg := low _ (aux_eq_lem_1237 (W := W) (1 : aux_sym_2902 p j) 0 ▸ (aux_lem_17804 h hG 1 _).aux_sym_208)
  have aux_sym_2786 := (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) 0).aux_sym_2786 (W := W)
  have aux_sym_4773 := (aux_sym_2786.aux_sym_6701 _).1 (aux_sym_788.aux_lem_21342 ((up.1.eqv.aux_sym_35 (aux_lem_17204 d)).on is.ge))
  have le := aux_sym_2786.aux_le_lem_6218 (q (aux_sym_9634 (aux_sym_53 1 0)))
  obtain ⟨m₁, m₂⟩ := O.aux_sym_127 h hG hq.aux_sym_8338 1 0 0
  have mG := up.2.2.2.2.1 _ (aux_lem_17204 d)
  rw [ite_eq_left rfl, O.aux_decl_3 h hG] at m₁ m₂
  rw [is.top] at m₁ aux_sym_4773 le
  rw [aux_sym_876 (G.up _ _), aux_sym_876 (G.up _ _), mG] at aux_sym_4773
  rw [aux_sym_876 (q _), aux_sym_876 (q _)] at le
  rw [m₁, mG] at top
  rw [m₂, eq_neg_of_add_eq_zero_right aux_sym_4773] at neg
  rw [aux_lem_13833.aux_sym_4277 hq.aux_sym_2841.eqv (aux_lem_17204 d) hL]
  linarith
end AuxNs5555

end aux_sym_4249.aux_sym_1256
