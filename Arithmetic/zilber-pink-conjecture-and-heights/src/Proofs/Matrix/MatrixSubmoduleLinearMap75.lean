import Proofs.Matrix.MatrixSubmoduleLinearMap79
import Proofs.Matrix.MatrixDetSubmodule10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N.aux_sym_10325
open Matrix Complex Filter Topology aux_sym_6671.L
open NormedSpace (exp)
variable {D : AuxStruct54} {m : ℕ} (N : Fin m → aux_sym_3583 D.n ℤ)

theorem aux_sym_5690 (z : Fin m → ℂ) : (∑ j, z j • fun i => (N j i : ℂ)) =
    aux_sym_135 (∑ j, (z j).re • aux_sym_8218 (aux_sym_7755 (N j))) + I • aux_sym_135 (∑ j, (z j).im • aux_sym_8218 (aux_sym_7755 (N j))) :=
  funext fun i => Complex.ext (by simp [aux_sym_135, aux_sym_8218, aux_sym_7755]) (by simp [aux_sym_135, aux_sym_8218, aux_sym_7755])
theorem aux_sym_2279 (t : Fin m → ℝ) : (∑ j, (I * t j) • fun i => (N j i : ℂ)) = I • aux_sym_135 (∑ j, t j • aux_sym_8218 (aux_sym_7755 (N j))) :=
  funext fun i => Complex.ext (by simp [aux_sym_135, aux_sym_8218, aux_sym_7755]) (by simp [aux_sym_135, aux_sym_8218, aux_sym_7755])
theorem aux_lem_24962 (x : aux_sym_3583 D.n ℤ) : ad D.L ℝ (aux_sym_8218 (aux_sym_7755 x)) = (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ x) :=
  Matrix.ext fun p q => by
    simp only [ad, aux_sym_8218, aux_sym_7755, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id, Rat.cast_intCast]

variable {N} {x₀ E w : aux_sym_3583 D.n ℝ} (M : aux_sym_3334 D) (m0 : x₀ ∈ D.X) (T : A.AuxNs2322 (aux_decl_176 D x₀) x₀ E w)
include M m0 T
theorem aux_sym_9222 {a b c : aux_sym_3583 D.n ℝ} (ha : a ∈ A.ev w 2) (hb : b ∈ A.ev w 2) (hc : c ∈ A.ev w 2) :
    ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 ∧ ad D.L ℂ (aux_sym_135 a) * ad D.L ℂ (aux_sym_135 b) * ad D.L ℂ (aux_sym_135 c) = 0 := by
  have : ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 := mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact T.aux_sym_8728 (M.aux_sym_7325 x₀ m0) ha hb hc v)
  have k := congrArg ofRealHom.mapMatrix this
  rw [map_mul, map_mul, map_zero] at k
  rw [complex_eq_lem_106, complex_eq_lem_106, complex_eq_lem_106]
  exact ⟨this, k⟩

variable (hN : ∀ j, aux_sym_8218 (aux_sym_7755 (N j)) ∈ A.AuxNs195 (aux_sym_4428 D) (aux_decl_176 D x₀) x₀ w 0)
include hN
theorem aux_sym_1126 (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.aux_sym_1303 (hN i).1 (hN j).1
  have b := (aux_sym_9222 M m0 T (hN i).1 (hN j).1 (hN k).1).1
  rw [aux_lem_24962, aux_lem_24962, aux_lem_24962, ← map_mul, ← map_mul] at b
  rw [aux_lem_24962, show aux_sym_8218 (aux_sym_7755 (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (aux_sym_1573 : ∀ x ∈ D.X, ∀ Y ∈ A.AuxNs195 (aux_sym_4428 D) (aux_decl_176 D x₀) x₀ w 0, ∃ y, D.aux_sym_1065 (I • aux_sym_135 Y) x y ∧
  A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D x) (y + (2 : ℝ)⁻¹ • Y) (y + (2 : ℝ)⁻¹ • Y) ≤ B)
include aux_sym_1573
theorem aux_sym_233 (ev : submoduleContinuousExpDef) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.aux_sym_1065 (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • aux_sym_8218 (aux_sym_7755 (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j).1
  have b := A.sum_mem_lem_37 hN h
  rw [aux_sym_5690]
  generalize ∑ j, (z j).re • aux_sym_8218 (aux_sym_7755 (N j)) = S at a
  generalize ∑ j, (z j).im • aux_sym_8218 (aux_sym_7755 (N j)) = Y at b
  obtain ⟨y, k, -⟩ := aux_sym_1573 x hx Y b
  have c : ad D.L ℂ (aux_sym_135 S) *ᵥ aux_sym_135 Y = 0 := (aux_eq_lem_7300 S Y).trans ((congrArg aux_sym_135 (T.aux_sym_1303 a b.1)).trans (map_zero (linearMapComplexDef_12 _)))
  have e : D.e2 (aux_sym_135 S + I • aux_sym_135 Y) = D.e2 (aux_sym_135 S) * D.e2 (I • aux_sym_135 Y) := (congrArg aux_sym_7377 (aux_sym_5935 _ _)).trans (aux_eq_lem_7702
    (sub_eq_zero.1 (by rw [← aux_eq_lem_5927, mulVec_smul, c, smul_zero, aux_eq_zero_lem_1359]))
    (by simp only [aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, (aux_sym_9222 M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [aux_sym_8511, Matrix.mul_smul, (aux_sym_9222 M m0 T a a b.1).2, smul_zero]))
  have := aux_lem_20500 (g := D.e2 (I • aux_sym_135 Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (aux_sym_9222 M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem aux_sym_2926 (aux_sym_1524 : auxDef_11238) (aux_sym_4182 : auxDef_8225) {K : Set (aux_sym_3583 D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.aux_sym_1065 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := aux_sym_4182 D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b := A.sum_mem_lem_37 hN h
  obtain ⟨y', k', q⟩ := aux_sym_1573 x (cp.2 hx) _ b
  rw [aux_sym_2279] at k
  obtain rfl := (((aux_sym_1524 D).2.2 x (cp.2 hx)).2.2.2 _ y ((aux_sym_1524 D).1 _ (by
    rw [aux_sym_8511, smul_pow, pow_three' (ad D.L ℂ _), (aux_sym_9222 M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rw [aux_sym_1750] at q
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • aux_sym_8218 (aux_sym_7755 (N j)) from
    funext fun i => by simp [aux_sym_8218, aux_sym_7755, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

omit M m0 T hN aux_sym_1573
theorem aux_decl_232 (s2 : aux_sym_9078.aux_sym_7370) (aux_sym_1524 : auxDef_11238) (sp : auxDef_10148) (sl : sumDef_87) (tr : auxDef_768) (ev : submoduleContinuousExpDef) (lt : LT) (aux_sym_4182 : auxDef_8225) (cn : auxDef_10560) :
    aux_sym_10665.eventuallyNhdsFilterDef := fun D P c U y₁ 𝒰 c0 aux_sym_10648 h => by
  have M : aux_sym_3334 D := aux_sym_3558 sp sl tr ev lt
  obtain ⟨φ, R⟩ := aux_sym_638 (D := D)
  obtain ⟨bs, χ, C, aux_sym_8663, h0, aux_sym_3555⟩ := aux_sym_27 s2 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, z0, T, aux_sym_3991, aux_sym_1403, v0, vr, aux_sym_1009, hs, aux_sym_1573, fin⟩ := M.aux_decl_21 bs 𝒰 c0 h0 (S := aux_sym_4713 U) (aux_lem_13239 aux_sym_10648.2.1)
    (aux_sym_10238 aux_sym_10648.2.2) (h.mono fun y k => ⟨k.1.1, k.1.2, aux_sym_3555 y k.2⟩) R aux_sym_8663
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := T.aux_sym_187 (M.aux_sym_7325 x₀ m0) rfl aux_sym_3991
  have cp : IsCompact (D.aux_sym_179 U y₁ ∩ Metric.closedBall x₀ 1) ∧ D.aux_sym_179 U y₁ ∩ Metric.closedBall x₀ 1 ⊆ D.X :=
    ⟨(isCompact_closedBall x₀ 1).inter_left (M.cl.inter ((aux_sym_4713 U).closed_of_finiteDimensional.preimage
      (continuous_sub_right y₁))), fun _ k => k.1.1⟩
  have k : ∀ U', U ≤ U' → ∃ a : D.AuxNs3719, a.K = D.aux_sym_179 U y₁ ∩ Metric.closedBall x₀ 1 ∧ ∃ (k : Fin a.m → ℕ)
      (c : Fin a.m → aux_sym_3583 D.n ℝ →ₗ[ℝ] ℝ), (∀ j, aux_sym_7755 (a.N j) ∈ U' ∧ aux_sym_8218 (aux_sym_7755 (a.N j)) ∈ A.ev w 2) ∧
      (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ V (k j) ⊓ aux_sym_4713 U', c j v = 0) ∧
      ∀ v ∈ V r ⊓ aux_sym_4713 U', v = ∑ j, c j v • aux_sym_8218 (aux_sym_7755 (a.N j)) := fun U' le => by
    have e : ∀ k, aux_sym_4713 (aux_sym_6682 (V k) ⊓ U') = V k ⊓ aux_sym_4713 U' := fun k => by rw [aux_eq_lem_7561, eq_of_submodule_lem_9 (aux_sym_1009 k)]
    obtain ⟨m, N, k, c, a1, a2, a3⟩ := cn _ r (fun k => aux_sym_6682 (V k) ⊓ U') s O (fun _ _ u _ v => ⟨aux_sym_1403 u v.1, v.2⟩)
      (le_bot_iff.1 (aux_sym_2070.1 ((e 0).le.trans (inf_le_left.trans (v0.le.trans bot_le))))) fun i u =>
        ⟨(e _).ge ⟨(hs i u).1.1, aux_sym_2070.2 le (hs i u).1.2⟩, fun n => (hs i u).2.1 ((e _).le n).1, (hs i u).2.2.1⟩
    have hN : ∀ j, aux_sym_8218 (aux_sym_7755 (N j)) ∈ A.AuxNs195 (aux_sym_4428 D) (aux_decl_176 D x₀) x₀ w 0 := fun j =>
      let ⟨t, t0, u⟩ := (a2 j).2.2.1
      (hs _ (a2 j).1).2.2.2 _ (a2 j).2.1.1 t t0 u
    exact ⟨⟨m, N, _, cp, a1, aux_sym_1126 M m0 T hN, aux_sym_233 M m0 T hN aux_sym_1573 ev, aux_sym_2926 M m0 T hN aux_sym_1573 aux_sym_1524 aux_sym_4182 cp⟩, rfl, k, c,
      fun j => ⟨(a2 j).2.1.2, (hN j).1⟩, fun j => ⟨(a2 j).1, (a2 j).2.2.2.1, fun v u => (a2 j).2.2.2.2 v ((e _).ge u)⟩,
      fun v u => a3 v ((e _).ge u)⟩
  obtain ⟨a, h_step_42480, aux_sym_5702, aux_sym_741, a1, a2, a3⟩ := k U le_rfl
  obtain ⟨b, -, -, aux_sym_3044, aux_sym_8407, -, aux_sym_5404⟩ := k ⊤ le_top
  have nb := Metric.closedBall_mem_nhds x₀ one_pos
  refine ⟨a, b, x₀, (2 : ℝ)⁻¹ • w, ⟨⟨m0, (aux_iff_lem_1958 (aux_sym_10142 m0)).2 p1⟩, ?_, mulVec_injective (funext fun v => ?_), fun v =>
    (aux_sym_838 v).trans ⟨fun u => ?_, fun u => Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (aux_sym_8407 j).2) u⟩⟩,
    fun j => (a1 j).imp_right (aux_sym_838 _).2, h_step_42480.le.trans Set.inter_subset_left, h_step_42480.ge ⟨⟨m0, z0⟩, mem_of_mem_nhds nb⟩,
    h_step_42480 ▸ inter_mem_nhdsWithin _ nb, fun R O' o => (fin _ aux_sym_5702 aux_sym_741 a2 R _ (inter_mem o nb)).mono
      fun y ⟨x, u1, aux_sym_8753, aux_sym_10939, Y, u4, h_step_45198, h_step_16111⟩ => ⟨x, ⟨u1.1, h_step_42480.ge ⟨⟨aux_sym_8753, aux_sym_10939⟩, u1.2⟩⟩, _, h_step_45198, ?_⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact aux_sym_2364 v
  · rw [aux_sym_5404 v ⟨vr.ge u, aux_lem_29828⟩]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [AuxStruct54.AuxNs3719.aux_sym_4347, aux_sym_2279, ← a3 Y u4]
    exact h_step_16111

end aux_sym_6671.N.aux_sym_10325
