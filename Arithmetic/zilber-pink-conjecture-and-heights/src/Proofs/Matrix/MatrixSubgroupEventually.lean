import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixSubgroupTendstoLe
import Proofs.Matrix.MatrixDetTrace40
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs5729
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.L Matrix Filter Topology
open aux_sym_9078 (matrixDef_73 aux_sym_7418)
variable {D : AuxStruct54} {P γ : aux_sym_5527 D.n} {c c' : ℝ} {y : aux_sym_3583 D.n ℝ} {n a b k : ℕ} {F : ℕ → ℕ}

theorem aux_sym_510 (a : auxDef_4889 D.L D.y₀ γ) (h : D.aux_sym_22 P c y) : D.aux_sym_22 (γ * P) c (aux_sym_47 γ y) := ⟨aux_sym_122.aux_sym_7798 a h.1, h.2.imp fun χ w => by
  have i := (aux_eq_lem_10532 (R := ℝ) γ).1
  have k := (R.aux_lem_29620 a.1).aux_sym_9261 i
  have t := (R.aux_lem_29620 a.1).aux_sym_2332 (y := y) i
  convert w using 1
  change (aux_sym_7426 ℝ (γ * P))ᵀ * -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L (matrixDef_73 _ *ᵥ y)) * aux_sym_7426 ℝ (γ * P) = (aux_sym_7426 ℝ _)ᵀ * -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) * aux_sym_7426 ℝ _
  rw [t, aux_eq_lem_4990]
  nth_rewrite 2 [← k]
  simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, matrixDef_73]
  rw [← mul_assoc (aux_sym_7426 ℝ _⁻¹), (aux_eq_lem_10532 _).2, one_mul]⟩
theorem aux_lem_17724 (h : D.aux_sym_22 P c y) (l : c' ≤ c) : D.aux_sym_22 P c' y := ⟨h.1, h.2.imp fun _ w => ⟨w.1, w.2.1, fun i j =>
  (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (w.2.2.1 i j), fun m => (mul_le_mul_of_nonneg_right l
    (Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))).trans (w.2.2.2 m)⟩⟩
theorem aux_lem_31677 (h : D.aux_sym_22 P c y) (c0 : 0 < c') (l : 2 * c' ≤ c) : ∀ᶠ y' in 𝓝[D.X] y, D.aux_sym_22 P c' y' := by
  obtain ⟨χ, -, p, a, b⟩ := h.2
  have aux_sym_741 : Continuous (ad D.L ℝ) := (aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional
  have t : Continuous fun y => (aux_sym_7426 ℝ P)ᵀ * D.aux_sym_6532 y * aux_sym_7426 ℝ P := (continuous_const.matrix_mul (continuous_const.matrix_mul
    (continuous_const.add ((aux_sym_741.pow 2).const_smul (2 : ℝ)))).neg).matrix_mul continuous_const
  filter_upwards [self_mem_nhdsWithin,
    aux_sym_3679 (fun i j => ((t.matrix_elem i j).tendsto y).mono_left nhdsWithin_le_nhds) c0 l p a b] with x m u
  have s : (D.aux_sym_6532 x).IsSymm := (aux_sym_122.aux_lem_24295 m).1
  exact ⟨m, χ, by rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, s.eq, Matrix.mul_assoc], p, u⟩
theorem aux_lem_33152 {P : aux_sym_5527 n} (h : aux_sym_4990 a P) : aux_sym_4990 a P⁻¹ := fun i j => (h i j).symm
theorem aux_lem_3792 {P Q : aux_sym_5527 n} (h : aux_sym_4990 a P) (h' : aux_sym_4990 b Q) (l : n * (a * b) ≤ k) : aux_sym_4990 k (P * Q) := fun i j =>
  ⟨aux_sym_6188 (by rwa [Fintype.card_fin]) (fun i j => (h i j).1) (fun i j => (h' i j).1) i j,
    aux_sym_6188 (by rwa [Fintype.card_fin, mul_comm b]) (fun i j => (h' i j).2) (fun i j => (h i j).2) i j⟩
theorem aux_sym_5762 (h : 1 ≤ a) : aux_sym_4990 a (1 : aux_sym_5527 n) := fun i j => by
  rw [inv_one, and_self, Units.val_one, one_apply]
  split_ifs <;> simp [h]

theorem aux_sym_27 (g : AuxStruct114 F) (aux_sym_5903 : auxDef_13782 F) (aux_sym_2767 : aux_sym_2153 F) : auxDef_12687 (aux_sym_8270 F) := fun D R s => by
  obtain ⟨e1, e2, -⟩ := AuxNs1431.at aux_sym_5903 g s 0 1
  obtain ⟨-, -, aux_sym_7858, aux_sym_755⟩ := AuxNs1431.at aux_sym_5903 g s 2 3
  have aux_sym_10729 := (aux_lem_3922 g s 1).1
  have l : 2 * F^[1] R ≤ F^[2] R := (AuxNs4961.aux_sym_255 aux_sym_10729 (j := 0) (AuxNs4961.aux_sym_2745 aux_sym_10729 (by decide)) le_rfl).trans (aux_le_lem_3118 g R)
  have aux_sym_7933 : R ≤ F^[2] R := J.aux_lem_28344 g (a := 0) (by decide) R
  have aux_sym_1247 : F^[2] R ≤ aux_sym_8270 F R := aux_le_lem_3286 g le_rfl
  have aux_sym_3490 : A 4 (F^[3] R) ≤ aux_sym_8270 F R := (aux_le_lem_3118 (k := 4) g R).trans (aux_le_lem_3286 g le_rfl)
  obtain ⟨B, ⟨nb, -⟩, -⟩ := aux_lem_3922 g s 3
  have aux_sym_2767 := aux_sym_2767 D R _ s (J.aux_le_lem_7285 g R)
  generalize F^[1] R = r at e1 e2 aux_sym_10729 l
  generalize F^[2] R = r' at aux_sym_7858 aux_sym_755 l aux_sym_7933 aux_sym_1247
  generalize F^[3] R = b at aux_sym_7858 aux_sym_755 aux_sym_3490 B nb
  generalize aux_sym_8270 F R = x at aux_sym_1247 aux_sym_3490 aux_sym_2767 ⊢
  have aux_sym_6612 : (0 : ℝ) < r := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) aux_sym_10729)
  have r1 : (2 : ℝ) * r ≤ r' := by exact_mod_cast l
  have r2 : (0 : ℝ) < r' := by linarith
  have aux_sym_3389 : 0 < b := lt_of_lt_of_le (by decide) B
  have aux_sym_1323 := AuxNs4961.aux_sym_255 B (j := 0) le_rfl le_rfl
  have aux_sym_1492 := AuxNs4961.aux_sym_9569 B aux_sym_1323 (AuxNs4961.aux_sym_151 le_rfl)
  have aux_sym_4257 : D.n * ((b * b) ^ (b + 1) * (b * b) ^ b) ≤ x :=
    (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 nb) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_9569 B aux_sym_1323 (AuxNs4961.ad B (j := 0) le_rfl aux_sym_3389)) aux_sym_1492)).trans aux_sym_3490
  have aux_sym_9620 : (b * b) ^ b ≤ x := (AuxNs4961.up aux_sym_1492).trans aux_sym_3490
  have aux_sym_1524 : ∀ {M γ}, γ ∈ D.aux_sym_5807 M → auxDef_4889 D.L D.y₀ γ := fun h => (((aux_lem_8125 D _).1 _).1 h).1
  have h_step_44587 := fun y m => (e1 y m).imp fun P u => aux_lem_31677 (c' := 1 / r') u (by positivity) (by
    rw [mul_one_div, div_le_div_iff₀ r2 aux_sym_6612]; linarith)
  have h_step_21217 := aux_lem_17724 e2 (one_div_le_one_div_of_le aux_sym_6612 (by linarith : (r : ℝ) ≤ r'))
  have key := fun M m0 m => (aux_sym_755 M m0 m).elim fun f u => aux_lem_553 (Γ := D.aux_sym_5807 M) isPreconnected_connectedComponentIn (fun _ _ h => h.1)
    h_step_44587 h_step_21217 (fun γ h y => ⟨_, fun _ => aux_sym_510 (aux_sym_1524 h)⟩) f u (Z := fun k => aux_sym_4990 ((b * b) ^ k))
    (fun _ => aux_sym_5762 (Nat.pow_pos (Nat.mul_pos aux_sym_3389 aux_sym_3389))) fun k Q P P' y w u v => aux_lem_3792 w (aux_sym_7858 P P' y u v)
      ((Nat.mul_le_mul_right _ nb).trans_eq (by ring))
  refine ⟨fun y m => ?_, aux_sym_2767, fun M m0 m => ⟨(key M m0 (m.trans aux_sym_7933)).2.trans (Subgroup.closure_mono
    fun γ ⟨h, Q, Q', u, v, w⟩ => ⟨h, w ▸ aux_lem_3792 u (aux_lem_33152 v) aux_sym_4257⟩), fun γ h => ?_⟩⟩
  · obtain ⟨P, u⟩ := h_step_44587 y m
    obtain ⟨γ, h, w⟩ := (key 3 three_pos ((le_trans (by decide) s.1).trans aux_sym_7933)).1 P y (u.self_of_nhdsWithin m)
    exact ⟨_, inv_mem h, _, aux_lem_14130 w aux_sym_9620, aux_lem_17724 (aux_sym_510 (aux_sym_1524 (inv_mem h)) (u.self_of_nhdsWithin m))
      (one_div_le_one_div_of_le r2 (Nat.cast_le.2 aux_sym_1247))⟩
  · obtain ⟨δ, d, w⟩ := (key M m0 (m.trans aux_sym_7933)).1 _ _ (aux_sym_510 (aux_sym_1524 (inv_mem h)) h_step_21217)
    exact ⟨_, aux_lem_14130 (aux_lem_33152 w) aux_sym_9620, inv_mem (mul_mem (inv_mem (Subgroup.subset_closure ⟨aux_sym_1524 d, fun _ _ => one_dvd _⟩))
      (mul_mem (inv_mem h) (one_mem _))), by simpa using d⟩

end aux_sym_4729.aux_sym_3388.AuxNs5729
