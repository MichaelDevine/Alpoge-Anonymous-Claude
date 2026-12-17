module

public import Proofs.Measure.MeasurePrimeFilter23
public import Proofs.Measure.MeasureIntegrableIntegral110

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (dist_le_lem_277 aux_le_lem_8617 aux_le_lem_4739)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

namespace AuxNs3348
variable [W.IsDense] {ϱ h_step_25787 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
  {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L)
include hγ hL
theorem aux_eq_lem_8576 (c : ℝ≥0) : aux_sym_92 D η l j (c * ϱ) (c • γ) L = c • aux_sym_92 D η l j ϱ γ L := by
  have e : aux_sym_7499 η l j (c * ϱ) (c • γ) = c • aux_sym_7499 η l j ϱ γ := by
    funext i μ; simp only [Pi.smul_apply, aux_sym_7499]; split_ifs <;> simp [mul_add] <;> ring
  rw [aux_sym_92, aux_sym_92, e]; exact (integral_finset_eq_of_zmod_lem (aux_sym_10382 hγ) (fun _ => aux_sym_5666.const 0) c hL).2.1
include hγ'
theorem aux_lem_14571 : aux_sym_92 D η l j (ϱ + h_step_25787) (γ + γ') L = aux_sym_92 D η l j ϱ γ L ⊞₂ aux_sym_92 D η l j h_step_25787 γ' L := by
  have e : aux_sym_7499 η l j (ϱ + h_step_25787) (γ + γ') = aux_sym_7499 η l j ϱ γ + aux_sym_7499 η l j h_step_25787 γ' := by
    funext i μ; simp only [Pi.add_apply, aux_sym_7499]; split_ifs <;> simp [add_mul] <;> ring
  rw [aux_sym_92, aux_sym_92, aux_sym_92, e]; exact (integral_finset_eq_of_zmod_lem (aux_sym_10382 hγ) (aux_sym_10382 hγ') 0 hL).1
theorem integral_dist_eq_lem_8 (h : aux_sym_5591 p η l) :
    dist (aux_sym_92 D η l j ϱ γ L) (aux_sym_92 D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂measureEnnrealDef p := by
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, integral_of_zmod_nnreal_lem_2 h hγ hγ hL, integral_of_zmod_nnreal_lem_2 h hγ' hγ' hL, integral_of_zmod_nnreal_lem_2 h hγ hγ' hL,
    ← (D.aux_sym_5494 aux_sym_5913).trans (D.aux_sym_3515 (by have := h.aux_sym_9678; omega)), aux_sym_5666.integral_lem_12
        (D.B aux_sym_5913).aux_eq_zero_lem_292 hγ hγ']
  ring
end AuxNs3348

private theorem integral_eq_zero_of_measure_nnreal_lem {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 := by
  exact integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])
section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_nhds_of_dist_lem {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist
    (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]; simpa [← hx] using hr.sqrt
variable [aux_sym_10020 X]
private theorem tendsto_nhds_lem_260 (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => aux_sym_6129 (x n) b) atTop (𝓝 (aux_sym_6129 a b)) := by
  exact (((aux_sym_10020.continuous_lem_125 (X := X)).comp
      (continuous_id.prodMk continuous_const)).tendsto a).comp hx
private theorem tendsto_nhds_lem_123 [AuxNs355 X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop
    (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => aux_sym_10020.dist_lem_19 _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)))
private theorem of_tendsto_nhds_lem_23 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, aux_sym_7087 Ξ (x n)
        (y n)) : aux_sym_7087 Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b))))
    fun n => ?_) (aux_le_lem_8617 _ _ _)
  linarith [aux_le_lem_4739 Ξ a (x n) b, aux_le_lem_4739 Ξ (x n) (y n) b, dist_le_lem_277 Ξ a (x n), dist_le_lem_277 Ξ
      (y n) b,
    show distNnrealIInfDef Ξ (x n) (y n) = 0 from h n]
end Limits

section Helpers
variable [W.IsDense] {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L)
private theorem aux_ne_zero_lem_403 : (Finsupp.single 0 1 : auxDef_270 p) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
include hL
private theorem aux_lem_19415 (h : aux_sym_5591 p η l) {ϱ γ} (hγ : aux_sym_5666 p γ) {x : W.M.F}
    (hx : aux_sym_7087 (aux_sym_6141 W (j + 1) L) x (aux_sym_92 D η l j ϱ γ L)) : AuxNs3846 x := by
  have := (aux_sym_7087.aux_sym_1611 hL (by have := h.aux_sym_9678; omega) (aux_sym_10382 hγ) hx).1 0
  rwa [aux_sym_10020.zero_smul', aux_sym_4274] at this
end Helpers

namespace AuxNs5555
open _root_.aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1518 hiding aux_eq_lem_8576
open AuxNs3348
variable [W.IsDense] (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
include h hG
theorem aux_lem_27726 : O.Lift 1 0 (G.up (j + 1)) := by
  exact ⟨aux_sym_5666.const 0, (hG.zmod_lt_lem_8 h j.le_succ).1, by simpa using (hG.zmod_lt_lem_8 h j.le_succ).2.2.1,
    fun L hL => by simp [eq_of_zmod_lem_354 h hG hL], by rw [O.Z.aux_sym_7334 aux_ne_zero_lem_403, aux_sym_4274, one_smul],
    fun L hL => (hG.aux_lem_12730 h hL).2⟩
theorem aux_lem_468 : O.Lift 1 1 (auxDef_6216 G) := by
  exact ⟨aux_sym_5666.const 1, hG.aux_sym_7143 h, by simpa using hG.aux_sym_3726 h,
      fun L hL => by simp [(hG.nnreal_eq_zero_lem_8 h hL).1],
    by rw [O.aux_lem_20000 h hG (aux_ne_zero_lem_203 0), finsupp_eq_lem_118, one_smul], fun L hL => (hG.aux_lem_12730 h hL).1⟩
variable {O} {ϱ h_step_25787 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : aux_sym_6687 W (j + 1)}
theorem Lift.aux_eq_lem_10386 (hq : O.Lift ϱ γ q) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    O.aux_sym_8744 (q (aux_sym_9634 a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (zmodDef_53 a) := by
  obtain ⟨g, rfl⟩ := aux_eq_lem_1669 ha
  have e := fun {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) => ((O.T.aux_eq_lem_4487 g _).trans (congrArg O.T.aux_sym_8744.aux_sym_4638
    ((aux_eq_lem_8247 g _).trans (hx.aux_eq_lem_6401 g (aux_ne_zero_lem_203 0))))).symm
  exact (e hq.aux_sym_2841.eqv).trans ((congrArg _ hq.aux_sym_8744).trans ((aux_sym_1736 _ _ _ _).trans (congrArg₂
      (· ⊞₂ ·) ((aux_sym_10195 _ _ _ _).trans
    (congrArg _ (e (hG.zmod_lt_lem_8 h j.le_succ).1.eqv).symm))
    (by rw [← finsupp_eq_lem_118 (j := j) 0]; exact O.aux_sym_9433 h hG hq.aux_sym_8338 g (aux_ne_zero_lem_203 0)))))
theorem Lift.aux_sym_4902 (hq : O.Lift ϱ γ q) (g : aux_sym_2902 p j) (i : ℕ) : AuxNs1563 G g (Finsupp.single i ϱ) (q (aux_sym_9634
    (aux_sym_53 g i))) := by
  exact finsupp_of_nnreal_lem_3 h hG g i hq.aux_sym_2841.eqv hq.le hq.fld_1682
private theorem Lift.aux_sym_208 (hq : O.Lift ϱ γ q) : q (aux_sym_9634 (aux_sym_253 0)) ∈ auxDef_14229 G 1 := by
  simpa only [aux_lem_32901] using (hq.aux_sym_4902 h hG 1 0).aux_sym_208
theorem Lift.aux_sym_4277 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') {L} (hL : AuxNs2909 L) :
    aux_sym_6129 (q L) (q' L) = ϱ * h_step_25787 * (j * aux_sym_197 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂measureEnnrealDef p := by
  have pl := O.eq_of_nnreal_lem_550 h hG (O.aux_lem_24441 h hG 1 hq.aux_sym_8338 aux_ne_zero_lem_403) (O.aux_lem_24441 h hG 1 hq'.aux_sym_8338 aux_ne_zero_lem_403) ϱ h_step_25787
  simp only [aux_lem_32901] at pl
  rw [Eqv.aux_sym_4277 hq.aux_sym_2841.eqv hq'.aux_sym_2841.eqv (aux_lem_19671 0) hL, ← O.aux_eq_lem_15780 h hG (hq.aux_sym_208 h hG) (hq'.aux_sym_208 h hG),
    hq.aux_sym_8744, hq'.aux_sym_8744, pl.1, O.Z.aux_eq_lem_7142 hq.aux_sym_8338 hq'.aux_sym_8338 aux_ne_zero_lem_403, O.aux_decl_3 h hG]
theorem Lift.aux_lem_575 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : AuxNs2909 L) :
    dist (q L) (q' L) = dist (aux_sym_92 D η l j ϱ γ L) (aux_sym_92 D η l j ϱ γ' L) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [dist_lem, ← aux_sym_2604, hq.aux_sym_4277 h hG hq hL, hq'.aux_sym_4277 h hG hq' hL,
      hq.aux_sym_4277 h hG hq' hL,
    integral_of_zmod_nnreal_lem_2 h hq.aux_sym_8338 hq.aux_sym_8338 hL, integral_of_zmod_nnreal_lem_2 h hq'.aux_sym_8338 hq'.aux_sym_8338 hL, integral_of_zmod_nnreal_lem_2 h hq.aux_sym_8338 hq'.aux_sym_8338 hL]
theorem Lift.aux_lem_392 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[measureEnnrealDef p] γ') {L}
    (hL : AuxNs2909 L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.aux_lem_575 h hG hq' hL, ← pow_eq_zero_iff two_ne_zero,
    integral_dist_eq_lem_8 hq.aux_sym_8338 hq'.aux_sym_8338 hL h, integral_eq_zero_of_measure_nnreal_lem e]
theorem Lift.aux_sym_303 (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : AuxNs2909 L) :
    q (fun ω => β * L ω) = q L := by
  have hd : aux_sym_1611 p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := by
    rw [eq_of_zmod_lem_220]; exact (β.isUnit.map (ZMod.castHom _ (ZMod p))).ne_zero
  set a : aux_sym_7019 p j := (β : ZMod (p ^ (j + 1))) • aux_sym_253 0 with aux_sym_10896
  have ha : zmodDef_53 a ≠ 0 := by rw [aux_sym_10896, eq_of_zmod_lem_286, finsupp_eq_lem_118]; exact smul_ne_zero hd aux_ne_zero_lem_403
  have fa : aux_sym_9634 a = fun ω => β * aux_sym_9634 (aux_sym_253 0 : aux_sym_7019 p j) ω := by rw [aux_sym_10896]; exact aux_eq_lem_4425 (ι := aux_sym_5913) _ _
  obtain ⟨g, hg⟩ := aux_eq_lem_1669 ha
  have aux_sym_9440 : q (aux_sym_9634 a) ∈ auxDef_14229 G 1 := hg ▸ (AuxNs1563.congr h hG (hq.aux_sym_4902 h hG g 0) (by
    rw [aux_lem_7888, aux_lem_7888, hg, aux_lem_32901, fa, aux_eq_lem_12077 (fun _ _ e => congrArg (β.1 * ·) e)
      fun _ _ e => (Units.mul_right_inj β).1 e] : _ = aux_sym_318 W aux_sym_5913 1 (Finsupp.single 0 ϱ))).aux_sym_208
  obtain ⟨σ, rfl⟩ := AuxNs2909.conj (aux_lem_19671 (j := j) 0) hL
  rw [← hq.aux_sym_2841.eqv σ _ (aux_lem_19671 0), show (fun ω => β.1 * aux_decl_574 σ (aux_sym_9634 (aux_sym_253 0 : aux_sym_7019 p j)) ω) = aux_decl_574 σ
      (aux_sym_9634 a) by
    rw [fa]; rfl, ← hq.aux_sym_2841.eqv σ _ (aux_lem_17204 ha), O.aux_eq_lem_3793 h hG aux_sym_9440 (hq.aux_sym_208 h hG) (by
    rw [hq.aux_eq_lem_10386 h hG ha, hq.aux_sym_8744, AuxNs5555.G', AuxNs5555.G', fa,
      (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.1 β _ (aux_lem_19671 0), aux_sym_10896, eq_of_zmod_lem_286, finsupp_eq_lem_118,
          O.Z.eq_of_zmod_lem_299 hq.aux_sym_8338 hd])]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E := by
  exact ⟨hq.aux_sym_8338.smul c, ⟨hq.aux_sym_2841.eqv.smul c, fun E hE u hu =>
      (aux_sym_1725 c _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (hq.aux_sym_2841.aux_sym_3123 E hE u hu))⟩,
    by simpa only [smul_smul] using hq.le.smul c,
    fun L hL => by rw [aux_sym_1725, hq.fld_1682 L hL]; push_cast; ring,
    by beta_reduce; rw [O.eq_of_nnreal_lem_456 c, hq.aux_sym_8744, aux_sym_7451, smul_smul, O.Z.aux_sym_3689 hq.aux_sym_8338 c aux_ne_zero_lem_403],
    fun L hL => by
      rw [aux_eq_lem_8576 hq.aux_sym_8338 hL c]
      exact (eq_of_nnreal_lem_303 _ _ _ c).trans (by rw [(hq.aux_sym_3679 L hL : distNnrealIInfDef _ _ _ = 0), mul_zero])⟩
private theorem Lift.aux_lem_14911 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') {L} (hL : AuxNs2909 L) :
    aux_sym_7087 (aux_sym_6141 W (j + 1) L) (q L ⊞₂ q' L) (aux_sym_92 D η l j (ϱ + h_step_25787) (γ + γ') L) := by
  obtain ⟨_, hB⟩ := hL.aux_exists_lem_448
  have k := nnreal_of_zmod_lem_9 (D := D) hL hB
  rw [aux_lem_14571 hq.aux_sym_8338 hq'.aux_sym_8338 hL]
  exact (aux_le_lem_9550 k.1 (k.2.2.2.1 _ (aux_sym_10382 hq.aux_sym_8338)) (k.2.2.2.1 _
      (aux_sym_10382 hq'.aux_sym_8338))
    (hq.aux_sym_3679 L hL) (hq'.aux_sym_3679 L hL)).2 ((integral_of_zmod_nnreal_lem_2 h hq.aux_sym_8338 hq'.aux_sym_8338 hL).trans
        (hq.aux_sym_4277 h hG hq' hL).symm).le
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') : O.Lift (ϱ + h_step_25787)
    (γ + γ') fun E => q E ⊞₂ q' E := by
  have hN : ∀ L, AuxNs2909 L → AuxNs3846 (q L ⊞₂ q' L) := fun L hL =>
    aux_lem_19415 hL h (hq.aux_sym_8338.add hq'.aux_sym_8338) (hq.aux_lem_14911 h hG hq' hL)
  have pl := O.eq_of_nnreal_lem_550 h hG (O.aux_lem_24441 h hG 1 hq.aux_sym_8338 aux_ne_zero_lem_403) (O.aux_lem_24441 h hG 1 hq'.aux_sym_8338 aux_ne_zero_lem_403) ϱ h_step_25787
  simp only [aux_lem_32901] at pl
  refine ⟨hq.aux_sym_8338.add hq'.aux_sym_8338, ⟨hq.aux_sym_2841.eqv.box hq'.aux_sym_2841.eqv, hN⟩, fun E E' hE => ?_, fun L hL => ?_,
    ?_, fun L hL => hq.aux_lem_14911 h hG hq' hL⟩
  · have hS : AuxNs2909 (aux_sym_352 (fun ω => E ω + E' ω) E') := hE.aux_lem_5600 id
    have pr := fun {Z} (aux_sym_5944 : AuxNs2909 (aux_sym_352 Z E')) => dist_eq_lem_155 aux_sym_5944.aux_lem_150 (hq.aux_sym_2841.aux_sym_3123 _ aux_sym_5944.aux_decl_90)
      (hq'.aux_sym_2841.aux_sym_3123 _ aux_sym_5944.aux_decl_90) (hN _ aux_sym_5944.aux_decl_90) (hq.aux_sym_2841.eqv.aux_sym_35 aux_sym_5944.aux_decl_90) (hq'.aux_sym_2841.eqv.aux_sym_35 aux_sym_5944.aux_decl_90)
      ((aux_lem_13833.smul ϱ).aux_sym_35 hE.snd) ((aux_lem_13833.smul h_step_25787).aux_sym_35 hE.snd)
    beta_reduce
    rw [← aux_sym_2792, ← (pr hS).2.2, ← (pr hE).2.2, hq.le E E' hE, hq'.le E E' hE]
  · obtain ⟨_, hB⟩ := hL.aux_exists_lem_448
    have k := nnreal_of_zmod_lem_9 (D := D) hL hB
    have u := (aux_le_lem_9550 k.1 (k.2.2.2.1 _ (aux_sym_10382 (hq.aux_sym_8338.add hq'.aux_sym_8338)))
      (k.2.2.2.1 _ (aux_sym_10382 (ϱ := 1) (aux_sym_5666.const 0)))
      (hq.aux_lem_14911 h hG hq' hL) (hG.aux_lem_12730 h hL).2).1.trans_eq
      (integral_of_zmod_nnreal_lem_2 (γ' := 0) h (hq.aux_sym_8338.add hq'.aux_sym_8338) (aux_sym_5666.const 0) hL)
    have lo := aux_lem_27896 (G.up (j + 1) L) (q L) (q' L)
    rw [aux_sym_876 (G.up _ L) (q L), aux_sym_876 (G.up _ L) (q' L), aux_sym_876 (G.up _ L), hq.fld_1682 L hL,
      hq'.fld_1682 L hL] at lo
    simp at u; push_cast; ring_nf at u lo ⊢; linarith
  · beta_reduce
    rw [O.aux_eq_lem_8526 h hG (hq.aux_sym_208 h hG) (hq'.aux_sym_208 h hG), hq.aux_sym_8744, hq'.aux_sym_8744, pl.2,
        O.Z.aux_sym_8892 hq.aux_sym_8338 hq'.aux_sym_8338 aux_ne_zero_lem_403]
theorem exists_of_integral_tendsto_lem {h_step_7962 : ℕ → ℝ → ℝ≥0} {qs : ℕ → aux_sym_6687 W (j + 1)} (hq : ∀ n, O.Lift ϱ (h_step_7962 n)
    (qs n))
    (hγ : aux_sym_5666 p γ) (e : Tendsto (fun n => ∫ μ, ((h_step_7962 n μ : ℝ) - γ μ) ^ 2 ∂measureEnnrealDef p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have dl := fun {L} (hL : AuxNs2909 L) => tendsto_nhds_of_dist_lem e fun n => integral_dist_eq_lem_8 (D := D) (ϱ := ϱ)
      (j := j) (hq n).aux_sym_8338 hγ hL h
  have ql := fun {L} (hL : AuxNs2909 L) => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.2 fun ε hε => (Metric.cauchySeq_iff.1 (dl hL).cauchySeq ε hε).imp
      fun _ hN m hm n hn => ((hq m).aux_lem_575 h hG (hq n) hL).trans_lt (hN m hm n hn)))
  have aux_sym_10648 := fun {L} (hL : AuxNs2909 L) => of_tendsto_nhds_lem_23 (ql hL) (dl hL) fun n => (hq n).aux_sym_3679 _ hL
  refine ⟨fun L => limUnder atTop (qs · L), hγ, ⟨fun g E hE => ?_, fun E hE => aux_lem_19415 hE h hγ
      (aux_sym_10648 hE)⟩,
    fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => aux_sym_10648 hL⟩
  · exact ((((isometry_smul _ g).continuous.tendsto _).comp (ql hE)).congr
      fun n => (hq n).aux_sym_2841.eqv g E hE).limUnder_eq.symm
  · exact tendsto_nhds_unique (tendsto_nhds_lem_123 (ql (hE.aux_lem_5600 id).aux_decl_90) tendsto_const_nhds)
      ((tendsto_nhds_lem_123 (ql hE.aux_decl_90) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm)
  · exact tendsto_nhds_unique (tendsto_nhds_lem_260 (ql hL) _)
      (tendsto_const_nhds.congr fun n => ((hq n).fld_1682 L hL).symm)
  · exact tendsto_nhds_unique (O.T.aux_sym_8744.aux_lem_6366.continuous.tendsto _ |>.comp (ql (aux_lem_19671 0)))
      ((tendsto_nhds_lem_123 tendsto_const_nhds (tendsto_nhds_of_dist_lem e fun n => by
        rw [O.Z.integral_dist_eq_lem_4 (hq n).aux_sym_8338 hγ aux_ne_zero_lem_403, O.aux_decl_3 h hG])).congr fun n => (hq n).aux_sym_8744.symm)
theorem Lift.aux_sym_127 (hq : O.Lift ϱ γ q) {L} (hL : AuxNs2909 L) :
    aux_sym_6129 (aux_sym_9505 W L) (q L) = ϱ * (j * aux_sym_197 η) + ∫ μ, (γ μ : ℝ) ∂measureEnnrealDef p := by
  have top := (aux_lem_1318 (p := p) (j := j) 1 0).top (W := W)
  have aux_sym_4469 := (finsupp_lem_52 h hG 1 0).aux_sym_208
  have aux_sym_1412 := (aux_lem_17804 h hG 1 (Finsupp.single 0 (-1))).aux_sym_208
  have mG := (nnreal_finsupp_lem h hG 1 0).aux_sym_208
  have aux_sym_1403 := O.aux_sym_1852 h hG hq.aux_sym_8338 0 0
  rw [aux_eq_lem_1237] at aux_sym_1412
  simp only [aux_lem_32901] at top aux_sym_4469 mG
  rw [← top] at aux_sym_4469
  have o := O.aux_eq_lem_8526 h hG aux_sym_1412 aux_sym_4469
  rw [aux_eq_zero_lem_812] at o
  rw [Eqv.aux_sym_4277 aux_lem_13833 hq.aux_sym_2841.eqv (aux_lem_19671 0) hL, ← top, ← O.aux_eq_lem_15780 h hG aux_sym_4469 (hq.aux_sym_208 h hG), hq.aux_sym_8744,
    aux_sym_10020.aux_sym_5591.aux_eq_lem_12972 ((aux_sym_7494 _ _).trans (o.symm.trans O.T.aux_sym_8744.aux_eq_zero_lem_919))
        (aux_sym_10020.aux_sym_5591.smul ?_ ϱ) ?_, eq_of_nnreal_lem_359,
    O.aux_eq_lem_15780 h hG aux_sym_4469 mG, aux_sym_1403.1, if_pos rfl, top, (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.2.1 _ (aux_lem_19671 0),
        O.aux_decl_3 h hG]
  · rw [aux_sym_10020.aux_sym_5591, O.aux_eq_lem_15780 h hG mG aux_sym_4469, O.aux_eq_lem_15780 h hG mG aux_sym_1412, add_comm]
    exact aux_lem_10161 (((hG.zmod_lt_lem_8 h j.le_succ).1.eqv.aux_sym_35 (aux_lem_19671 0)).on (le_of_eq
        (aux_lem_1318 1 0).symm))
  · rw [aux_sym_10020.aux_sym_5591, aux_sym_876, aux_sym_876 _ (O.aux_sym_8744 _), aux_sym_1403.1, aux_sym_1403.2, add_neg_cancel]
end AuxNs5555

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
