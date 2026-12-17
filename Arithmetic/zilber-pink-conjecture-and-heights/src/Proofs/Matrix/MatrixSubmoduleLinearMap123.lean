import Proofs.MvPolynomial.MvpolyMatrixSubmodule71

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388.aux_sym_9538
open aux_sym_6671 aux_sym_6671.L aux_sym_6671.N.aux_sym_10325 Matrix K
open aux_sym_9078 (matrixDef_73)
variable {D : AuxStruct54} {R : ℕ} (s : aux_sym_2788 D R) {w : aux_sym_3583 D.n ℝ} {G : aux_sym_5046 D.n ℤ}
include s
theorem small {P : aux_sym_5527 D.n} (p : aux_sym_4990 R P) {J : Set (Fin D.n)} {𝔮 : Submodule ℝ (aux_sym_3583 D.n ℝ)} (q : ∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (aux_sym_7426 ℝ P⁻¹ *ᵥ x) i = 0)
    (o : N.A.AuxNs149 𝔮 w) {V : aux_sym_5898 D.n} (e : aux_sym_4713 V = N.A.ev w 2) : ∃ G, aux_sym_5458 (A 47 R) G (N.A.ev w 2) := by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 s.1
  have : aux_sym_4596 (aux_sym_10768 s.1) D 0 := ⟨s⟩
  have : ∀ i j, aux_sym_2733 (aux_sym_10768 s.1) (P⁻¹.1 i j).natAbs 0 := fun i j => .aux_lem_90 (p i j).2
  obtain ⟨π, a, b, c⟩ := aux_sym_3763 V
  have b' : ∀ x, aux_sym_4062 π *ᵥ x ∈ N.A.ev w 2 := fun x => e ▸ aux_lem_33201.2 fun φ => eq_of_matrix_linear_map_lem_13 φ π x ▸ b _
  have c' : ∀ x ∈ N.A.ev w 2, aux_sym_4062 π *ᵥ x = x := fun x m => (aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 π).mulVecLin .id)).2
    (fun x m => (eq_of_matrix_lem_481 π x).trans (congrArg aux_sym_8218 (c x m))) (e.ge m)
  have d : aux_sym_6662 (A 40 R) (aux_sym_1158 (aux_sym_7426 ℝ P⁻¹) J) := by
    unfold aux_sym_1158 auxDef_7144
    exact aux_lem_13881 (aux_sym_10768 s.1) 40
  have h := ((aux_le_lem_6270 (AuxNs4961.aux_sym_7269 s.1) (aux_sym_5 (aux_sym_10768 s.1) _ 40) d (x := aux_sym_4062 π) ⟨w, ⟨(q w).1 o.1, fun z m v u => N.A.aux_lem_16614.1
    (o.2.1 z ((q z).2 m) v (N.A.aux_lem_16614.2 u)), by rintro v _ _ _ _ rfl rfl rfl rfl; exact o.2.2 v⟩, (transpose_map ..).symm.trans (congrArg aux_sym_4062 a),
    fun x => N.A.aux_lem_16614.1 (b' x), fun x m => c' x (N.A.aux_lem_16614.2 m)⟩).2 (aux_lem_23779 _ _)).1
  replace h := fun i j => (AuxNs366.aux_sym_1298 _ _ (K.P.aux_sym_2284 (Rat.castHom ℂ) (aux_sym_138 (h (i, j, ()))))).2.2.2.2.2.2 _ rfl
  have k : (A 45 R).factorial * A 45 R ≤ A 47 R := aux_sym_5 (aux_sym_10768 s.1) (((aux_sym_10768 s.1).aux_sym_326 45).factorial * (aux_sym_10768 s.1).aux_sym_326 45) 47
  rw [AuxNs4961.aux_eq_lem_6854] at h
  generalize A 45 R = r at h k
  choose f hf using fun i j => Nat.dvd_factorial (π i j).den_pos (h i j).1
  have z : matrixDef_73 (of fun i j => f i j * (π i j).num) = (r.factorial : ℝ) • aux_sym_4062 π := Matrix.ext fun i j => by
    simp only [matrixDef_73, aux_sym_4062, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hf i j, Rat.cast_def]
    push_cast
    field_simp
  have aux_sym_6612 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
  refine ⟨of fun i j => f i j * (π i j).num, fun i j => ?_, fun x => ⟨fun m => ⟨(r.factorial : ℝ)⁻¹ • x, by
    rw [z, smul_mulVec, mulVec_smul, c' x m, smul_inv_smul₀ aux_sym_6612]⟩, ?_⟩⟩
  · rw [of_apply, abs_mul, Nat.abs_cast]
    exact (mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd r.factorial_pos (Dvd.intro_left _ (hf i j).symm))) (h i j).2 (abs_nonneg _)
      (Nat.cast_nonneg _)).trans (by exact_mod_cast k)
  · rintro ⟨v, rfl⟩
    rw [z, smul_mulVec]
    exact Submodule.smul_mem _ _ (b' v)

open Complex Filter Topology
theorem aux_lem_3457 : aux_sym_6662 (A 99 R) fun p : ℝ × aux_sym_3583 D.n ℝ => AuxStruct77 D p.1 p.2 := by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 s.1
  have : aux_sym_4596 (aux_sym_10768 s.1) D 0 := ⟨s⟩
  unfold AuxStruct77
  exact aux_sym_10488 (aux_sym_10768 s.1) 99
theorem aux_lem_3638 : aux_sym_6662 (A 120 R) (AuxNs30 D R) := fun w a w' a' e ⟨m, G, i, h⟩ => ⟨m, G, i, by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 s.1
  have : aux_sym_4596 (aux_sym_10768 s.1) D 0 := ⟨s⟩
  have : aux_sym_2733 (aux_sym_10768 s.1) m 0 := ⟨i.1.trans s.2.1.1⟩
  have : ∀ j, K.aux_sym_8737 ℝ (aux_sym_10768 s.1) (matrixDef_73 (G j)) 1 := fun j =>
    have : ∀ x y, aux_sym_2733 (aux_sym_10768 s.1) (G j x y).natAbs 0 := fun x y => .aux_lem_90 ((i.2.choose_spec.2.2 j).choose_spec.2.1 x y)
    .aeval_eq_of_mvpoly_ring_hom_lem_10
  have : aux_sym_2733 (aux_sym_10768 s.1) (A 99 R) 99 := ⟨le_rfl⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 s.1) (aux_lem_3457 s)).comp₂ (S := fun _ => AuxStruct77 D)
  have : aux_sym_6662 (A 120 R) (aux_sym_3475 G) := by
    unfold aux_sym_3475
    exact aux_sym_10488 (aux_sym_10768 s.1) 120
  exact this w a w' a' e h⟩
theorem AuxNs334 {P : aux_sym_5527 D.n} (p : aux_sym_4990 R P) {c : ℝ} (c0 : 0 < c) : ∀ᶠ ρ in atTop, ∀ y, D.aux_sym_22 P c y → AuxNs30 D (A 47 R) (ρ, y) := by
  obtain ⟨𝒞, -, fin, h⟩ := aux_sym_10665.B.aux_sym_3670 {y | D.aux_sym_22 P c y} Set.univ (fun ρ : ℝ => {y | AuxNs30 D (A 47 R) (ρ, y)}) fun 𝒰 hS => by
    obtain ⟨J, 𝔮, m, w, S, C, B, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := submodule_eventually_iff_lem P c0 𝒰 hS
    choose G hG using fun o => small s p a1 (aux_sym_6438 o).1 (aux_sym_6438 o).2.2.choose_spec
    choose σ hσ using fun j => ((hG (some j)).2 _).1 (aux_sym_6135 j).1
    choose ε ε0 hε using fun j => Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := (matrixDef_73 (G (some j))).mulVec)
      (matrixDef_73 _).mulVecLin.continuous_of_finiteDimensional _ _ (hσ j)).eventually (aux_sym_6135 j).2)
    obtain ⟨ρ, r1, r2⟩ := ((eventually_ge_atTop B).and (eventually_all.2 fun j => (eventually_ge_atTop ‖σ j‖).and
      (eventually_gt_atTop (ε j)⁻¹))).exists
    refine ⟨ρ, trivial, a7.mono fun y ⟨x, m, l, t, t0, tr⟩ => ⟨_, fun j => G (some j), ⟨a2, _, a3, ⟨_, hG _⟩, fun j => ⟨_, (aux_sym_6438 _).2.1, hG _⟩⟩,
      x, σ, t, ⟨m, l.trans r1⟩, fun j => ⟨t0 j, fun i => (norm_le_pi_norm (σ j) i).trans (r2 j).1⟩, by simpa only [hσ] using tr,
      fun τ v k x m => (aux_sym_1912 _ (fun j => matrixDef_73 (G (some j.1)) *ᵥ v j) τ (fun j => hε _ ((dist_pi_lt_iff (ε0 _)).2 fun i => ?_) (((hG _).2 _).2 ⟨_, rfl⟩)) (fun j => (k j).1) x m).imp
        fun _ q => ⟨q.1, q.2.trans r1⟩⟩⟩
    have a := (k j).2 i
    have b := (inv_pos.2 (ε0 j.1)).trans (r2 _).2
    rw [abs_mul, abs_of_pos b, ← le_div_iff₀' b, one_div] at a
    exact a.trans_lt ((inv_lt_comm₀ (ε0 _) b).1 (r2 _).2)
  obtain ⟨B, hB⟩ := fin.bddAbove
  exact (eventually_ge_atTop B).mono fun ρ l y r =>
    let ⟨_, a, m, G, i, k⟩ := h y r; ⟨m, G, i, k.up ((hB a).trans l)⟩
end aux_sym_4729.aux_sym_3388.aux_sym_9538
