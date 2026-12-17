module

public import Proofs.Measure.MeasureZmodPrime184
public import Proofs.Measure.MeasureZmodPrimeLe76
public import Proofs.Measure.MeasureSubgroupZmod8
import Proofs.Measure.MeasureIntegralFilterLe5

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_lem_1273)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Loc
export _root_.aux_sym_4249.aux_sym_1256.Loc (aux_decl_1006)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Loc
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1721
export _root_.aux_sym_4249.aux_sym_1256.AuxNs1721 (le_of_zmod_lem_42 aux_sym_10186 aux_lem_22720)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1721
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (auxDef_4865 eventually_le_lem_50 aux_nonempty_lem_65 finset_le_lem_22 nnrealDef_183 dist_le_lem_97)
export _root_.aux_sym_4249.aux_sym_1256 (dist_le_lem_58 aux_lem_23010)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
export _root_.aux_sym_4249.aux_sym_1256.AuxNs4126 (of_finset_lem_354 aux_le_lem_3726)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

section aux_sym_7357
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem zmod_eq_lem_112 {s : Sc} (B : Box q q') {E₀ : aux_sym_1797 → ZMod m} (h₀ : aux_sym_7357 s E₀ (aux_sym_1850 B.Y)) :
    ∃ E : aux_sym_1797 → ZMod m, aux_sym_7357 s E (aux_sym_1850 B.Y) ∧ Indep B.X (aux_sym_352 B.Y E) ∧ ∀ v, aux_decl_574 (B.g v) E = E := by
  obtain ⟨E, U, hd, hu, -, hp, hf⟩ := finset_le_lem_22 (Z := fun _ => ()) (V := aux_sym_4713 m (aux_sym_1850 B.Y))
    (Loc.aux_decl_1006 (Z := B.Y) ⟨_, finset_lem_55 _ _⟩ fun ω ω' h => by simp [aux_sym_4713, aux_sym_1850, h]) h₀.1
    ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun _ _ => by simp [aux_sym_297]⟩ B.I
  have hF : auxDef_10189 E (aux_sym_352 B.Y (aux_sym_9859 U)) := fun ω ω' h => hf ω ω' (by simp_all [aux_sym_4713, aux_sym_1850, Prod.ext_iff])
  have h_step_37235 : Disjoint {aux_sym_225 q B.aux_sym_7812} ({aux_sym_225 q' B.aux_sym_4378} ∪ U) := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_singleton.2 B.ne, Finset.disjoint_of_subset_left (by simp) hd⟩
  refine ⟨E, ⟨hu, hp.trans h₀.2⟩, AuxNs1721.aux_lem_22720 (of_finset_lem_76 (finset_lem_55 _ _)
    (aux_sym_1069.aux_lem_1273 (finset_lem_55 _ _) (of_finset_lem_354 U)) h_step_37235)
    (aux_lem_27302 (AuxNs1721.aux_sym_10186 _ _) hF), fun v => AuxNs5947.aux_eq_lem_16666 ?_ hF⟩
  show aux_sym_352 (aux_decl_574 (B.g v) B.Y) (aux_decl_574 (B.g v) (aux_sym_9859 U)) = _
  rw [B.aux_sym_2423, Renaming.eq_of_finset_lem_117 (B.aux_sym_9758 v) hd (of_finset_lem_354 U)]

theorem aux_le_lem_2945 {A B C : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : aux_sym_297 A ≤ aux_sym_297 B + aux_sym_297 C :=
  (measureReal_mono fun ω hω => h ω hω).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem zmod_le_lem_21 {X : aux_sym_1797 → ZMod q} {Y : aux_sym_1797 → ZMod q'} {E : aux_sym_1797 → ZMod m} (hX : AuxNs2909 X)
    (hi : Indep X Y) (v : ℕ) :
    aux_sym_297 (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠
      ((aux_sym_76 X (fun ω => v * aux_sym_1850 Y ω) ω).val : ZMod m)) ≤
      aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 Y) ω) + v * q' / q := by
  refine (aux_le_lem_2945 fun ω h => ?_).trans (add_le_add le_rfl
    (aux_le_lem_4354 (V := fun ω => (v : ℤ) * aux_sym_1850 Y ω) hX (AuxNs1721.aux_lem_22720 hi fun ω ω' h => by
      simp [aux_sym_1850, h]) fun ω => ?_))
  · by_contra! hc
    have h2 := congrArg (fun z : ℤ => (z : ZMod m)) hc.2
    simp only [aux_sym_1850, aux_sym_4713] at h2 hc ⊢
    push_cast at h2
    exact h (by rw [hc.1]; exact_mod_cast h2.symm)
  · rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (AuxNs1721.le_of_zmod_lem_42 Y ω) (Nat.cast_nonneg v)

end aux_sym_7357

theorem zmod_eventually_lem (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (k : ℕ),
    k ≠ 0 → ∀ B : Box (s.aux_decl_53 n C₀ (k + 1)) (s.aux_decl_53 n C₀ k), ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n),
      aux_sym_7357 s E (aux_sym_1850 B.Y) ∧ Indep B.X (aux_sym_352 B.Y E) ∧ (∀ v, aux_decl_574 (B.g v) E = E) ∧ ∀ v ≤ s.aux_sym_3125 C₀ + 1,
      aux_sym_297 (fun ω => aux_sym_81 p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠
        aux_sym_81 p.1 n (aux_sym_76 B.X (fun ω => v * aux_sym_1850 B.Y ω) ω)) ≤ s.J⁻¹ ^ 3 := by
  filter_upwards [zmod_eventually_le_lem_11 n (C₀ := C₀) (by omega), AuxNs2627.hat, eventually_le_lem_34 n h₀, eventually_le_lem_14 2]
    with s h_step_34073 h_step_24901 hw aux_sym_5952 p k hk B
  have : ∀ k, NeZero (s.aux_decl_53 n C₀ k) := fun k => ⟨by have := s.aux_le_lem_3922 n C₀ k; omega⟩
  obtain ⟨hX, hY, hXY⟩ := aux_sym_3104.1 (B.aux_sym_4795 (s.aux_le_lem_3922 ..) (s.aux_le_lem_3922 ..))
  obtain ⟨E₀, h_step_35869⟩ := h_step_24901 (h_step_34073 _ B.Y (Nat.le_add_right_of_le (Nat.le_self_pow hk _)) hY) p
  obtain ⟨E, hE, hi, hg⟩ := zmod_eq_lem_112 B h_step_35869
  refine ⟨E, hE, hi, hg, fun v aux_sym_6589 => (zmod_le_lem_21 hX hXY v).trans ?_⟩
  have hx : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact aux_sym_5952)
  have := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_6589)
    (Nat.cast_nonneg (s.aux_decl_53 n C₀ k))) (Nat.cast_nonneg _)).trans (hw k)
  nlinarith [hE.2, mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ s.J⁻¹ ^ 3)]

theorem eventually_dist_le_lem_14 (n C₀ : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (T : AuxStruct14 W n s.lam s.aux_sym_36), ∀ j < n, ∀ L L', AuxNs2909 L → AuxNs2909 L' →
    aux_sym_297 (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 → dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [eventually_le_lem_22 1, eventually_log_le_lem_2 n C₀, eventually_le_lem_11, eventually_le_lem_14 2, eventually_le_lem_19 8]
    with s hf aux_sym_5417 hw aux_sym_5952 hl p W _ T j hj L L' hL hL' hτ
  have hJ' : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact aux_sym_5952)
  have hd := dist_log_le_of_nnreal_lem_4 (T.fld_474 j hj).eqv (ϱ := aux_sym_11024 s.aux_sym_36 s.lam)
    (fun E E' hE => by rw [T.aux_sym_2672 j hj E E' hE, dist_self]) hL hL' hτ
    ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans hJ')
  have h1 := hf _ _ (by positivity) le_rfl (aux_sym_5417 p)
  have hR := mul_le_mul_of_nonneg_right hw.2 (Real.sqrt_nonneg
    (Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * Real.log (((p.1 : ℕ) ^ n : ℕ))))
  have hi : s.lam⁻¹ ≤ 1 / 8 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact hl)
  push_cast [ZMod.card, Sc.aux_sym_1530, pow_one] at hd hR h1 ⊢
  nlinarith

theorem eventually_dist_le_lem_17 (n C₀ : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (T : AuxStruct14 W n s.lam s.aux_sym_36), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 →
    ∀ E₁ E₂ c, AuxNs2909 (aux_sym_352 E₁ E₂) →
    dist (AuxNs3026 T j E₁ E₂ c) ((AuxNs3026 T j E₁ E₂ c).aux_decl_133 a) ≤ s.aux_sym_1530 17 := by
  filter_upwards [eventually_dist_le_lem_2 17, eventually_le_lem_11, aux_lem_1510 (1600 * ((n : ℝ) + 1)), eventually_le_lem_19 0, aux_lem_1510 0]
    with s hc hw aux_sym_1982 hl ht p W _ T j hj a ha ha' E₁ E₂ c h
  have hE := aux_sym_3104.1 (aux_lem_31063 h c)
  have h_step_49339 : aux_sym_2804 (T.G j E₂) ≤ √(n + 1) := (Real.le_sqrt (aux_sym_6881 _) (by positivity)).2 (by
    rw [(T.fld_2418 j hj.le E₂ hE.2.1).1]
    nlinarith [mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      (Nat.cast_le.2 hj.le : (j : ℝ) ≤ n)])
  have hn : aux_sym_2804 (AuxNs3026 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := (aux_le_lem_3726 _ _).trans (by
    rw [aux_eq_lem_14871]
    nlinarith [T.fld_686 j hj _ hE.1, mul_le_mul hw.2 h_step_49339 (aux_sym_6881 _) (by linarith)])
  have hs : 40 * √(n + 1 : ℝ) ≤ √s.t :=
    (Real.le_sqrt (by positivity) ht).2 (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  have h3 : s.lam * (√s.t * √s.t) = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
  exact hc _ a (T.fld_1160 j hj _ _ (aux_lem_31063 h c)) ha' (by
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 10 * √s.t),
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by linarith : 0 ≤ s.lam) (Real.sqrt_nonneg s.t))])

theorem eventually_dist_le_lem_21 : ∀ᶠ s : Sc in aux_decl_282, ∀ {L : Type} [aux_sym_7861 L] (x : aux_sym_6440 L) (a : ℝ≥0), AuxNs3858 x →
    (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * aux_sym_2804 x ^ 2 ≤ a ^ 2 → aux_sym_11024 s.aux_sym_36 s.lam * dist x (x.aux_decl_133 a) ≤ s.aux_sym_1530 17 := by
  filter_upwards [eventually_dist_le_lem_2 19, eventually_le_lem_11, eventually_le_lem_50 2 1 17, aux_lem_1510 0, eventually_le_lem_19 1]
    with s hc hw hti ht hl L _ x a hx ha h
  have := aux_sym_6881 x
  have hd := hc x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (pow_le_pow_iff_left₀ (by positivity) a.2 two_ne_zero).1 (by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num; exact h)
  calc (aux_sym_11024 s.aux_sym_36 s.lam : ℝ) * dist x (x.aux_decl_133 a) ≤ 2 * s.lam * s.aux_sym_1530 19 :=
        mul_le_mul hw.2 hd dist_nonneg (by linarith)
    _ ≤ s.aux_sym_1530 17 := by simpa using hti

theorem aux_decl_49 {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n : ℕ} {lam η : ℝ}
    (S : AuxNs2966 aux_sym_1473 n lam η) (L : AuxNs2646 S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι]
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0} {r : ℕ} {π R : ℝ} (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π)
    (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (g : ι → auxDef_4947)
    {w : S.W.M.F} (hw : aux_sym_740 w R) {aux_sym_10669 : aux_sym_1473.M.F} (hz : auxDef_4865 aux_sym_10669 ϑ (r * ϑ)) {ξ : aux_sym_6440 L.S}
    (hξ : L.AuxNs83 ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) →
        dist (nnrealDef_183 aux_sym_1473.mass ν ϑ r (fun i => g i • aux_sym_10669) σ 0) (S.aux_decl_62 (L.aux_sym_7362 0 ξ)) ≤
        √(err σ) + dist aux_sym_10669 (S.aux_decl_62 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := aux_nonempty_lem_65 aux_sym_1473.M aux_sym_1473.mass
  have h_step_11649 : (0 : ℝ) < ϑ := aux_sym_4395
  have h_step_19514 : (r : ℝ) ≤ r ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) r
  have h_step_56139 : 2 * r * π ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h_step_19514 hπ₀]
  have h2 : 2 * (r * (ϑ : ℝ)) * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_left h_step_56139 h_step_11649.le]
  have h2' : 2 * R * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_right hr hπ₀]
  have h_step_9658 : ∀ i, auxDef_4865 (g i • aux_sym_10669) ϑ (r * ϑ) := fun i => (aux_lem_28232 (g i)).2 hz
  have hwr : ∀ i, aux_sym_740 (g i • w) R := fun i => (aux_lem_28232 (g i) (δ := 0)).1 hw
  obtain ⟨h_step_26568, ha, -⟩ := L'.aux_lem_249 hν h_step_11649 (by positivity) h2 _ fun i => (h_step_9658 i).2
  obtain ⟨h_step_26947, hb, -⟩ := L'.aux_lem_249 hν h_step_11649 hR h2' (fun i => aux_sym_3844.aux_decl_926 S.φ S.aux_sym_6360 (g i • w))
    fun i => (aux_lem_23010 _ S.aux_sym_6360 (S.φ.app Unit).map_top' (δ := 0)).1 (hwr i)
  obtain ⟨err, e0, aux_sym_801, aux_sym_1682⟩ := dist_le_lem_58 aux_sym_1473.mass L' aux_sym_4395 hν hπ h_step_9658 ha
  refine ⟨err, e0, aux_sym_801, fun σ hσ => (dist_triangle4 _ (L'.aux_sym_7362 0 h_step_26568) (L'.aux_sym_7362 0 h_step_26947) _).trans ?_⟩
  have d2 : dist (L'.aux_sym_7362 0 h_step_26568) (L'.aux_sym_7362 0 h_step_26947) ≤ dist aux_sym_10669 (S.aux_decl_62 w) :=
    (L'.dist_le_lem_216 0 h_step_26568 h_step_26947).trans <| (ha.aux_sym_10973 hb).trans_eq <| by
      simp only [S.aux_sym_5140, _root_.dist_smul]; exact Finset.expect_const Finset.univ_nonempty _
  have d3 : dist (L'.aux_sym_7362 0 h_step_26947) (S.aux_decl_62 (L.aux_sym_7362 0 ξ)) ≤ 9 * √r * ϑ := (dist_comm _ _).trans_le
    (dist_le_lem_97 S.W.mass aux_sym_1473.mass S.φ S.aux_sym_6360 L L' aux_sym_4395 hν hπ hR hr hwr hξ hb 0)
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt (aux_sym_1682 σ hσ 0))]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
