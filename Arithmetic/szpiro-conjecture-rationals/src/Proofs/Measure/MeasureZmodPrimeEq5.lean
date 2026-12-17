module

public import Proofs.Measure.MeasureZmodPrime43
public import Proofs.Measure.MeasureZmodPrimeLe3
public import Proofs.Measure.MeasureSubgroupZmod
import Proofs.Measure.MeasureIntegralFilterLe3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

section aux_sym_7357
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem zmod_eq_lem_112 {s : Sc} (B : Box q q') {E₀ : aux_sym_1797 → ZMod m} (h₀ : aux_sym_7357 s E₀ (aux_sym_1850 B.Y)) :
    ∃ E : aux_sym_1797 → ZMod m, aux_sym_7357 s E (aux_sym_1850 B.Y) ∧ Indep B.X (aux_sym_352 B.Y E) ∧ ∀ v, aux_decl_574 (B.g v) E = E := by
  classical
  have aux_sym_5191 : Loc B.Y := ⟨_, finset_lem_55 _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [aux_sym_297]⟩
  obtain ⟨E, U, hd, hE, -, aux_sym_3679, aux_sym_9634⟩ := finset_le_lem_22 (V := aux_sym_4713 m (aux_sym_1850 B.Y))
    (aux_sym_5191.aux_decl_1006 fun _ _ e => by simp only [aux_sym_4713, aux_sym_1850, e]) h₀.1 unit B.I
  have h_step_43305 : auxDef_10189 E (aux_sym_352 B.Y (aux_sym_9859 U)) := fun _ _ e => aux_sym_9634 _ _ <| by
    simp only [aux_sym_352, aux_sym_4713, aux_sym_1850, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, aux_sym_3679.trans h₀.2⟩, ?_, fun v => aux_eq_lem_15845 h_step_43305 (funext fun ω => Prod.ext
    (congrFun (B.aux_sym_2423 v) ω) (congrFun (Renaming.eq_of_finset_lem_117 (B.aux_sym_9758 v) hd (of_finset_lem_354 U)) ω))⟩
  refine (of_finset_lem_76 (Z' := aux_sym_352 B.Y (aux_sym_9859 U)) (I' := insert (aux_sym_225 q' B.aux_sym_4378) U) (finset_lem_55 _ _)
    (fun ω ω' h => Prod.ext (finset_lem_55 _ _ fun n hn => h n ?_) (of_finset_lem_354 U fun n hn => h n ?_)) ?_).mono
    aux_lem_22342 (aux_lem_27302 aux_sym_10186 h_step_43305)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩

theorem aux_le_lem_2945 {A B C : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : aux_sym_297 A ≤ aux_sym_297 B + aux_sym_297 C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem zmod_le_lem_21 {X : aux_sym_1797 → ZMod q} {Y : aux_sym_1797 → ZMod q'} {E : aux_sym_1797 → ZMod m} (hX : AuxNs2909 X) (hi : Indep X Y) (v : ℕ) :
    aux_sym_297 (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((aux_sym_76 X (fun ω => v * aux_sym_1850 Y ω) ω).val : ZMod m)) ≤
      aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 Y) ω) + v * q' / q := by
  have wrap := aux_le_lem_4354 (V := fun ω => v * aux_sym_1850 Y ω) (m := v * q') hX
    (hi.mono aux_lem_22342 fun _ _ e => by simp only [aux_sym_1850, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [aux_sym_1850, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (aux_le_lem_2945 fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [aux_sym_1850, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, aux_sym_4713, aux_sym_1850, Int.cast_natCast, cast])
end aux_sym_7357

theorem zmod_eventually_lem (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.aux_decl_53 n C₀ (k + 1)) (s.aux_decl_53 n C₀ k), ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), aux_sym_7357 s E (aux_sym_1850 B.Y) ∧
      Indep B.X (aux_sym_352 B.Y E) ∧ (∀ v, aux_decl_574 (B.g v) E = E) ∧ ∀ v ≤ s.aux_sym_3125 C₀ + 1,
      aux_sym_297 (fun ω => aux_sym_81 p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ aux_sym_81 p.1 n (aux_sym_76 B.X (fun ω => v * aux_sym_1850 B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [zmod_eventually_le_lem_11 n (C₀ := C₀) (by omega), AuxNs2627.hat, eventually_le_lem_34 n h₀, eventually_le_lem_14 2] with s aux_sym_1480 hat wrap aux_sym_5952 p k hk B
  obtain ⟨hX, hY, hi⟩ := aux_sym_3104.1 (B.aux_sym_4795 (s.aux_le_lem_3922 _ _ _) (s.aux_le_lem_3922 _ _ _))
  obtain ⟨E₀, h_step_35869⟩ := hat (aux_sym_1480 _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, h_step_38355, aux_sym_3303⟩ := zmod_eq_lem_112 B h_step_35869
  refine ⟨E, hE, h_step_38355, aux_sym_3303, fun v aux_sym_6589 => (zmod_le_lem_21 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.aux_sym_3125 C₀ + 1 : ℕ) * (s.aux_decl_53 n C₀ k : ℝ)) / s.aux_decl_53 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)

theorem eventually_dist_le_lem_14 (n C₀ : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (T : AuxStruct14 W n s.lam s.aux_sym_36), ∀ j < n, ∀ L L', AuxNs2909 L → AuxNs2909 L' → aux_sym_297 (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [eventually_le_lem_22 2, eventually_log_le_lem_2 n C₀, eventually_le_lem_11, eventually_le_lem_19 8, eventually_le_lem_14 2] with s aux_sym_2300 log ⟨_, hi⟩ hl aux_sym_5952 p W _
    T j hj L L' hL hL' h
  have aux_sym_8482 : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have aux_sym_3679 := dist_log_le_of_nnreal_lem_4 (T.fld_474 j hj).eqv (aux_sym_85.1 (T.aux_sym_2672 j hj)) hL hL' h aux_sym_8482
  have aux_sym_4185 := aux_sym_2300 _ _ (by positivity) le_rfl (log p)
  have small : s.aux_sym_1530 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at aux_sym_3679
  refine aux_sym_3679.trans (le_trans ?_ (aux_sym_4185.trans small))
  gcongr
  nlinarith

theorem eventually_dist_le_lem_17 (n C₀ : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (T : AuxStruct14 W n s.lam s.aux_sym_36), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, AuxNs2909 (aux_sym_352 E₁ E₂) →
    dist (AuxNs3026 T j E₁ E₂ c) ((AuxNs3026 T j E₁ E₂ c).aux_decl_133 a) ≤ s.aux_sym_1530 17 := by
  filter_upwards [eventually_dist_le_lem_2 17, eventually_le_lem_11, eventually_lem_13, aux_lem_1510 (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := aux_lem_31063 hE c
  obtain ⟨h₁, h₂, -⟩ := aux_sym_3104.1 hL
  have hG : aux_sym_2804 (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.fld_2418 j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : aux_sym_2804 (AuxNs3026 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (aux_sym_6881 _) (by linarith)
    linarith [aux_le_lem_3726 (T.q j (aux_decl_292 E₁ E₂ c)) (aux_sym_11024 s.aux_sym_36 s.lam • T.G j E₂), aux_eq_lem_14871 (aux_sym_11024 s.aux_sym_36 s.lam) (T.G j E₂),
      T.fld_686 j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.fld_1160 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]

theorem eventually_dist_le_lem_21 : ∀ᶠ s : Sc in aux_decl_282, ∀ {L : Type} [aux_sym_7861 L] (x : aux_sym_6440 L) (a : ℝ≥0), AuxNs3858 x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * aux_sym_2804 x ^ 2 ≤ a ^ 2 → aux_sym_11024 s.aux_sym_36 s.lam * dist x (x.aux_decl_133 a) ≤ s.aux_sym_1530 17 := by
  filter_upwards [eventually_dist_le_lem_2 19, eventually_le_lem_50 2 1 17, eventually_le_lem_11, eventually_lem_13] with s clip aux_sym_1530 ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have aux_sym_3679 := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi aux_sym_3679 dist_nonneg (by linarith)).trans (by simpa using aux_sym_1530)

theorem aux_decl_49 {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n : ℕ} {lam η : ℝ} (S : AuxNs2966 aux_sym_1473 n lam η)
    (L : AuxNs2646 S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → auxDef_4947) {w : S.W.M.F} (hw : aux_sym_740 w R) {aux_sym_10669 : aux_sym_1473.M.F} (hz : auxDef_4865 aux_sym_10669 ϑ (r * ϑ))
    {ξ : aux_sym_6440 L.S} (hξ : L.AuxNs83 ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (nnrealDef_183 aux_sym_1473.mass ν ϑ r (fun i => g i • aux_sym_10669) σ 0) (S.aux_decl_62 (L.aux_sym_7362 0 ξ)) ≤
        √(err σ) + dist aux_sym_10669 (S.aux_decl_62 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := aux_nonempty_lem_65 aux_sym_1473.M aux_sym_1473.mass
  have pos : (0 : ℝ) < ϑ := aux_sym_4395
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have aux_sym_5647 : ∀ i, auxDef_4865 (g i • aux_sym_10669) ϑ (r * ϑ) := fun i => (aux_lem_28232 (g i)).2 hz
  have range : ∀ i, aux_sym_740 (g i • w) R := fun i => (aux_lem_28232 (δ := 0) (g i)).1 hw
  have range' : ∀ i, aux_sym_740 (S.aux_decl_62 (g i • w)) (r * ϑ) := fun i => aux_sym_740.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.aux_lem_249 hν pos (by positivity) width _ fun i => (aux_sym_5647 i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.aux_lem_249 hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := dist_le_lem_58 aux_sym_1473.mass L' aux_sym_4395 hν hπ aux_sym_5647 h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have aux_sym_10973 : dist ξ₁ ξ₂ ≤ dist aux_sym_10669 (S.aux_decl_62 w) := (h₁.aux_sym_10973 h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.aux_eq_lem_13208, _root_.dist_smul]
  have compare : dist (S.aux_decl_62 (L.aux_sym_7362 0 ξ)) (L'.aux_sym_7362 0 ξ₂) ≤ 9 * √r * ϑ :=
    dist_le_lem_97 S.W.mass aux_sym_1473.mass S.φ S.aux_sym_6360 L L' aux_sym_4395 hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (nnrealDef_183 aux_sym_1473.mass ν ϑ r (fun i => g i • aux_sym_10669) σ 0) (S.aux_decl_62 (L.aux_sym_7362 0 ξ)) (L'.aux_sym_7362 0 ξ₁)
    (L'.aux_sym_7362 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.dist_le_lem_216 0 ξ₁ ξ₂]

end aux_sym_4249.aux_sym_1256.AuxNs4126
