import Proofs.Matrix.MatrixDetComplex66
import Proofs.MvPolynomial.MvpolyMatrixComplex62

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.aux_sym_5800
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric aux_sym_4729.H aux_sym_4729.H.G
open aux_sym_4729.K (Sc aux_sym_2733 aux_sym_5)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 AuxNs457 aux_sym_6607 aux_iff_lem_1861 aux_iff_lem_542)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_6671.N (AuxNs120)
open aux_sym_6671.L (aux_sym_7426)
variable {s : Sc} {D : AuxStruct54}
theorem aux_lem_21659 {c : ℕ} (h : auxDef_2270 D c) : ∀ (g : AuxStruct92) (R : aux_sym_7730 D g) (a : aux_sym_10005 g), a.aux_decl_7 → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact aux_sym_3812 (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.aux_sym_5420 j).comp ha.2.1 ha.2.2) t b)
theorem aux_lem_17198 {c : ℕ} (u : auxDef_2270 D c) : auxDef_963 D c := fun g R k a ha => by
  have h := aux_lem_21659 u
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, h_step_32148, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => aux_sym_6607.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := aux_iff_lem_1861.1 hb
      have r := h1.1
      have aux_sym_10106 : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ aux_sym_10106 j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) aux_sym_10106, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact aux_lem_5444 (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : AuxNs1675 AuxStruct17 (L.length * (k + 1) + 1) a (a.aux_sym_192 L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact aux_iff_lem_542.2 (of_dist_lem ha rfl rfl fun t _ => (aux_eq_lem_7910 _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (h_step_32148 δ List.mem_cons_self)).trans (aux_lem_31926 (ih fun x hx => h_step_32148 x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (aux_iff_lem_542.2 (of_dist_lem (b := a.aux_sym_192 (δ.1 * L.prod.1)) (aux_lem_30845 (aux_lem_30845 ha _) _) rfl rfl fun t ht =>
          (aux_eq_lem_4135 _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.aux_sym_287 (by gcongr) (of_dist_lem (aux_lem_30845 ha _) rfl rfl fun _ _ => rfl)
end aux_sym_6671.aux_sym_4730.aux_sym_5800

namespace aux_sym_6671.aux_sym_4730.Ab
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2902.aux_sym_463 Filter aux_sym_4729.H.G
open aux_sym_4729.K (Sc aux_sym_2733 aux_sym_5)
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509)
open aux_sym_9078 (matrixDef_73)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_9406 aux_lem_4824 aux_lem_14407 of_matrix_lem_127 iff_of_matrix_lem_4 aux_le_lem_373 trace_card_le_of_matrix_lem_8 eq_of_matrix_lem_736 aux_lem_13115 trace_eq_of_matrix_lem_20 aux_sym_3452 trace_card_le_of_matrix_lem_4 of_matrix_lem_354
  of_matrix_lem_129)
variable {s : Sc} {D : AuxStruct54}
theorem aux_lem_17404 (aux_sym_5578 : Z s D) : aux_sym_2678 s 15 (auxDef_12065 D) := by
  have := aux_sym_5578.aux_sym_6
  let W := (aux_sym_9261 D.L ℤ).det • (aux_sym_9261 D.L ℤ).adjugate
  have he := ((((AuxNs4484.aux_sym_353 (s := s) (w := fun (p : aux_sym_5046 D.n ℝ × aux_sym_5046 D.n ℝ) B => aux_sym_5701 B p.1 ∧ aux_sym_5701 B p.2) fun _ _ => And.left).aux_sym_73
    (.const (C := aux_sym_7674 W) aux_sym_5578.w)).aux_sym_73 (AuxNs4484.aux_sym_353 fun _ _ => And.right).aux_sym_79).aux_sym_73 (.const aux_sym_5578.aux_sym_6806.1)).up 3
  unfold AuxNs4484 aux_sym_4729.H.aux_sym_7279 at he
  have := aux_sym_2733.aux_sym_326 (s := s) (j := 3)
  generalize s.aux_sym_326 3 = e at *
  obtain ⟨c, _, hc⟩ := aux_sym_2030 s ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n)))
    (D.n * D.n * ((D.n * D.n).factorial * (D.n + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((aux_sym_9261 D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (det_ne_zero_lem_7 (R := ℝ) D.mem))
  have h_step_35953 : aux_sym_7674 W * aux_sym_9261 D.L ℝ = ((aux_sym_9261 D.L ℤ).det : ℝ) ^ 2 • 1 := (aux_eq_lem_1406 W (aux_sym_9261 D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← aux_eq_lem_15978]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have aux_sym_10091 : ∀ a b, ((a * W * bᵀ * aux_sym_9261 D.L ℤ).trace : ℤ) = aux_sym_3452 (aux_sym_7674 W) (aux_sym_9261 D.L ℝ) (aux_sym_7674 a) (aux_sym_7674 b) := fun a b => by
    rw [← trace_eq_lem_80]
    change (aux_sym_7674 _).trace = _
    rw [aux_eq_lem_1406, aux_eq_lem_1406, aux_eq_lem_1406]
    rfl
  refine ⟨c, ⟨aux_sym_5 s _ _⟩, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := aux_sym_122.aux_lem_24295 o.1
  have aux_sym_1323 := aux_sym_198 h_step_35953 o.1
  have c0 : Commute (ad D.L ℝ y) (aux_sym_7674 v) := sub_eq_zero.1 ((aux_iff_lem_339 p o y).2 o.2.2)
  have c1 : aux_sym_2332 D.L y * aux_sym_7674 v = aux_sym_7674 v * aux_sym_2332 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (aux_sym_5046 D.n ℝ) := LinearMap.mulRight ℝ (aux_sym_7674 v) - LinearMap.mulLeft ℝ (aux_sym_7674 v)
  have hφ : ∀ z, φ (aux_sym_7674 z) = aux_sym_7674 (z * v - v * z) := fun z => by rw [aux_eq_lem_15106, aux_eq_lem_1406, aux_eq_lem_1406]; rfl
  let aux_sym_10880 : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * aux_sym_9261 D.L ℤ).trace
  let h_step_10951 : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * aux_sym_9261 D.L ℤ).trace
  have := aux_sym_9078.aux_sym_6091.aux_sym_6874 _ (aux_sym_3452 (aux_sym_7674 W) (aux_sym_9261 D.L ℝ)) (LinearMap.mulRight ℝ (aux_sym_2332 D.L y) ∘ₗ LinearMap.mulLeft ℝ (aux_sym_2332 D.L y)) φ n
    (fun i => aux_sym_7674 (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix aux_sym_10880) ((Int.castRingHom ℝ).mapMatrix h_step_10951)
    (fun u w => (aux_sym_1323 u w).trans ((congrArg _ (trace_eq_of_matrix_lem_20 (eq_of_matrix_lem_736 hH.inv.posSemidef) (aux_sym_4960 o.1) _ _)).trans (aux_sym_1323 w u).symm))
    (fun u hu => (mul_pos δ0 (aux_lem_13115 hH.inv hH hu)).trans_eq (aux_sym_1323 u u).symm)
    (LinearMap.ext fun z => by
      change aux_sym_2332 D.L y * (z * aux_sym_7674 v - aux_sym_7674 v * z) * aux_sym_2332 D.L y =
        aux_sym_2332 D.L y * z * aux_sym_2332 D.L y * aux_sym_7674 v - aux_sym_7674 v * (aux_sym_2332 D.L y * z * aux_sym_2332 D.L y)
      linear_combination (norm := noncomm_ring) -(aux_sym_2332 D.L y * z * c1) - c1 * z * aux_sym_2332 D.L y)
    (fun u => (aux_sym_1323 _ _).trans_le ((mul_le_mul_of_nonneg_left ((trace_card_le_of_matrix_lem_4 hH (aux_decl_421 p) (aux_sym_2364 p o) (aux_sym_9366 p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (aux_sym_1323 u u).symm)))) li
    (fun i => submodule_eq_lem_2 x ▸ aux_mem_lem_1355 o.1 st (aux_mem_lem_1948 ⟨i, rfl⟩)) (fun i j => ⟨aux_sym_10091 _ _, by rw [hφ, hφ]; exact aux_sym_10091 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (mem_of_submodule_linear_map_lem_4 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix aux_sym_10880).adjugate * (Int.castRingHom ℝ).mapMatrix h_step_10951).trace =
      ((aux_sym_10880.adjugate * h_step_10951).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(aux_sym_10880.adjugate * h_step_10951).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have aux_sym_8407 : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix aux_sym_10880 i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := trace_card_le_of_matrix_lem_8 (he (aux_sym_7674 (x i), aux_sym_7674 (x j)) B hB ⟨iff_of_matrix_lem_4.2 (hx i), iff_of_matrix_lem_4.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (aux_sym_10091 (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) aux_sym_8407
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : aux_sym_5046 m ℤ}, aux_sym_4569 l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (of_matrix_lem_354 _ fun i j =>
      t (of_matrix_lem_129 (of_matrix_lem_129 (of_matrix_lem_129 (aux_lem_2473 (hl i)) W) (x j * v - v * x j)ᵀ) (aux_sym_9261 D.L ℤ))))
end aux_sym_6671.aux_sym_4730.Ab
