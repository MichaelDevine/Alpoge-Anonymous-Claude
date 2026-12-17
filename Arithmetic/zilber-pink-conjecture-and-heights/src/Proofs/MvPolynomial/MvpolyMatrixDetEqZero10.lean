import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.MvPolynomial.MvpolyMatrixLinearMap14
import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.MvPolynomial.MvpolyPolySubmodule15
import Proofs.General.AuxLemmas498
import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyMatrixDetMem5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs3252
open aux_sym_6671 Matrix MvPolynomial Filter Topology
open aux_sym_6671.N.AuxNs1064 (aux_decl_68 aux_lem_27236 aux_sym_5811)
variable {n q a a' c : ℕ}

theorem aux_sym_5923 {P : aux_sym_3528 n a} {Q : aux_sym_3528 n a'} (h : ∀ u, ∃ u', Q *ᵥ u' = P *ᵥ u) {Y : aux_sym_3528 c n} (e : Y * Q = 0) : Y * P = 0 :=
  Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨u, k⟩ := h (Pi.single i 1)
    rw [← mulVec_mulVec, ← k, mulVec_mulVec, e, zero_mulVec, zero_mulVec]
theorem aux_sym_105 {κ P P' Q v : aux_sym_9930 n} {Y : aux_sym_3528 n a} {Y' : aux_sym_3528 n a'} (u : κ.det ≠ 0) (e : κ * P = P'ᵀ * κ)
    (h1 : ∀ Z : aux_sym_9930 n, Z * Q = 0 ↔ Z * Y = 0) (h2 : ∀ Z : aux_sym_3528 a n, Z * P' = 0 ↔ Z * Y' = 0) : (κ * v * Y)ᵀ * Y' = 0 ↔ P * v * Q = 0 := by
  have k : ((κ * v * Y)ᵀ * P')ᵀ = κ * (P * v * Y) := by
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e]
    simp only [Matrix.mul_assoc]
  rw [h1, ← h2, ← transpose_eq_zero, k]
  exact ⟨fun h => by rw [← nonsing_inv_mul_cancel_left κ (P * v * Y) u.isUnit, h, Matrix.mul_zero], fun h => by rw [h, Matrix.mul_zero]⟩
theorem aux_sym_378 (κ : aux_sym_9930 n) (S : aux_sym_3528 q a) (i : Fin n) (j : Fin a) : ∃ P : MvPolynomial (Fin n × Fin q) ℂ, P.IsHomogeneous 1 ∧
    ∀ G : aux_sym_3528 n q, eval (fun p => G p.1 p.2) P = (κ * (G * S)) i j :=
  ⟨∑ p, C (κ i p.1 * S p.2 j) * X p, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun G => by
    simp only [map_sum, map_mul, eval_C, eval_X, mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩
theorem aux_sym_8406 (κ : aux_sym_9930 n) (S : aux_sym_3528 q a) (S' : aux_sym_3528 q a') : ∃ k : Fin a × Fin a' → Fin n × Fin n → MvPolynomial (Fin n × Fin q) ℂ,
    (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ (G : aux_sym_3528 n q) d, (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔
      (κ * aux_decl_68 d * (G * S))ᵀ * (G * S') = 0 := by
  choose P p1 p2 using aux_sym_378 (1 : aux_sym_9930 n) S
  choose Q aux_sym_1323 aux_sym_1492 using aux_sym_378 κᵀ S'
  refine ⟨fun l p => P p.2 l.1 * Q p.1 l.2, fun l p => ((p1 _ _).mul (aux_sym_1323 _ _)).totalDegree_le, fun G d => ?_⟩
  rw [← Matrix.ext_iff, Prod.forall, transpose_mul, transpose_mul κ, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [map_mul, p2, aux_sym_1492, Matrix.one_mul]
  generalize κᵀ * (G * S') = W
  generalize G * S = Y
  refine forall₂_congr fun i j => Eq.congr ?_ rfl
  simp only [mul_apply, transpose_apply, Finset.mul_sum, Fintype.sum_prod_type, aux_decl_68, of_apply]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
theorem aux_decl_445 (D : AuxStruct54) (S₀ : aux_sym_9930 q) (S₁ : aux_sym_3528 q D.n) : ∃ k : (Fin q × Fin D.n) ⊕ Fin D.n × Fin q → Fin D.n × Fin D.n →
    MvPolynomial (Fin D.n × Fin q) ℂ, (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ y ∈ D.X, ∀ G, aux_sym_6424 D S₀ S₁ y G → ∀ d,
      (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔ D.AuxNs5301 (aux_decl_68 d) y := by
  obtain ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, k', aux_sym_3657, aux_sym_9236⟩ := And.intro (aux_sym_8406 (aux_sym_9261 D.L ℂ) S₀ S₁) (aux_sym_8406 (aux_sym_9261 D.L ℂ) S₁ S₀)
  refine ⟨Sum.elim k k', Sum.rec aux_sym_5336 aux_sym_3657, fun y h G f d => Sum.forall.trans ?_⟩
  have mm : D.pm y * D.pm y = D.pm y := N.MatrixDetNs5.aux_eq_lem_10830 (N.MatrixDetNs5.aux_sym_8728 h)
  have aux_sym_5243 : D.aux_sym_68 y * D.aux_sym_68 y = D.aux_sym_68 y := N.MatrixDetNs5.aux_eq_lem_2499 (N.MatrixDetNs5.aux_eq_lem_2783 (N.MatrixDetNs5.aux_sym_8728 h))
  have t : (D.pm y)ᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * D.aux_sym_68 y := N.MatrixDetNs5.complex_eq_lem_401 _
  have t' := congrArg transpose t
  rw [transpose_mul, transpose_mul, transpose_transpose, L.aux_eq_lem_13520] at t'
  have aux_sym_6612 : ∀ {c} (Z : aux_sym_3528 c D.n), Z * (1 - D.pm y) = 0 ↔ Z * (G * S₀) = 0 := fun Z =>
    ⟨aux_sym_5923 fun u => ⟨(G * S₀) *ᵥ u, by rw [sub_mulVec, one_mulVec, (f.2.2 _).2 ⟨u, rfl⟩, sub_zero]⟩,
      aux_sym_5923 fun u => (f.2.2 _).1 (by rw [mulVec_mulVec, mul_sub, mul_one, mm, sub_self, zero_mulVec])⟩
  have r1 : ∀ {c} (Z : aux_sym_3528 c D.n), Z * D.aux_sym_68 y = 0 ↔ Z * (G * S₁) = 0 := fun Z =>
    ⟨aux_sym_5923 fun u => ⟨_, (f.2.1 _).2 ⟨u, rfl⟩⟩, aux_sym_5923 fun u => (f.2.1 _).1 (by rw [mulVec_mulVec, aux_sym_5243])⟩
  exact and_congr ((aux_sym_5555 G d).trans (aux_sym_105 (L.det_ne_zero_lem_7 D.mem) t' aux_sym_6612 r1)) ((aux_sym_9236 G d).trans (aux_sym_105 (L.det_ne_zero_lem_7 D.mem)
    (by rw [transpose_sub, transpose_one, mul_sub, sub_mul, t, mul_one, one_mul]) r1 aux_sym_6612))
theorem aux_eq_lem_5002 (k x : ℕ) : aux_sym_8248 k x = aux_sym_3620.aux_sym_8248 k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (2 ^ ·) ih
theorem aux_sym_373 {b : ℕ} (δ e : ℕ) (B : aux_sym_6058 b) (h : n ≤ b) : ∃ x, n * n + b ≤ x ∧ 2 * (δ * b) ≤ x ∧ 1 + 2 * b + (1 + 2 * b) ≤ x ∧ e ≤ x ∧
    AuxNs6402.aux_sym_8248 (n * n + 14 + 11) x ≤ aux_sym_8248 (n ^ 2 + 40) (δ + e + b) := by
  obtain ⟨x, hx⟩ : ∃ x, δ + e + b = x := ⟨_, rfl⟩
  have aux_sym_8407 : 65536 ≤ b := B
  have h1 := Nat.mul_le_mul (show n ≤ x by omega) (show n ≤ x by omega)
  have h2 := Nat.mul_le_mul (show δ ≤ x by omega) (show b ≤ x by omega)
  have h3 := Nat.mul_le_mul_right x (show 4 ≤ x by omega)
  have h4 : aux_sym_3620.Le 2 x (2 * (x * x)) := .mul .aux_sym_373 (.mul (.aux_decl_256 le_rfl) (.aux_decl_256 le_rfl))
  refine ⟨2 * (x * x), by omega, by omega, by omega, by omega, ?_⟩
  rw [hx, aux_eq_lem_5002, ← aux_sym_3620.aux_eq_lem_5002, sq]
  exact ((aux_sym_3620.aux_lem_19385 _ (h4 (show 65536 ≤ x by omega))).trans (aux_sym_3620.aux_eq_lem_8616 _ 2 x).le).trans (aux_sym_3620.aux_le_lem_2757 (by omega) x)

theorem aux_sym_2606 (h_step_3116 : aux_sym_3620.mvpolyComplexNormDef_13) (aux_sym_4323 : AuxNs3786.auxDef_8018) : eventuallyDef_6 := by
  classical
  rintro D κ _ θ M b a m q y T g ι G S₀ S₁ B hn aux_sym_5201 aux_sym_4870 aG hz ⟨J, _, _, L, K, ζ, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327⟩ δ e _ he ⟨𝒢, aux_sym_10825, rfl⟩ Y S v hT hS hc
  have al := AuxNs6402.A.aux_lem_12351
  obtain ⟨F, f1, f2⟩ := aux_sym_3620.C.mvpoly_complex_eq_zero_lem_10 𝒢
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_decl_445 D S₀ S₁
  obtain ⟨x, x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929⟩ := aux_sym_373 δ e B hn
  have cd : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have aux_sym_3409 : ∀ t, ζ t ∈ aux_sym_8115 a := fun t => aux_sym_4544.le ⟨t, rfl⟩
  have aux_sym_6682 : aux_sym_8115 a ⊆ aux_sym_2849 1 a := fun z h j => lt_trans (by norm_num) (h j).2
  have op : IsOpen (aux_sym_8115 a) := by
    rw [aux_sym_8115, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  choose r aux_sym_3657 aux_sym_9236 using fun P : F => (aux_sym_10825 P.1 (f1 P.2)).1
  have aux_sym_5495 : ∀ z ∈ aux_sym_8115 a, (∀ P : F, eval (fun i => g z (ι i)) P.1 = 0) ↔ ∀ P ∈ 𝒢, eval (θ (y z)) P = 0 := fun z h => by
    obtain ⟨s, s0, u⟩ := (hz z h).1
    have : ∀ P : F, eval (θ (y z)) P.1 = 0 ↔ eval (fun i => g z (ι i)) P.1 = 0 := fun P => by
      rw [show θ (y z) = _ from funext u, aux_sym_3620.C.aux_lem_5346 (aux_sym_9236 P), mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
    exact ⟨fun w => f2 _ fun P => (this P).2 (w P), fun w P => (this P).1 (w _ (f1 P.2))⟩
  have aux_sym_4428 := fun z h => aux_sym_5555 _ (aux_sym_5201.2.1 (aux_sym_6682 h)) _ (hz z h).2.1
  choose! tt ht using fun p hp => show ∃ t, y (ζ t) = p from let ⟨_, u, w⟩ := (hS p hp).2.1; let ⟨t, o⟩ := aux_sym_4544.ge u; ⟨t, (congrArg y o).trans w⟩
  obtain ⟨_, a1, _, a2, d, η, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := aux_sym_3620.C.aux_decl_297 (φ := fun (P : F) z => eval (fun i => g z (ι i)) P.1)
    (cf := fun l p z => eval (fun r : Fin D.n × Fin q => G z r.1 r.2) (k l p)) aux_sym_3620.C.aux_lem_31006 al aux_sym_4323 K aux_sym_10146 aux_sym_10046
    (fun P t => (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 (aux_sym_4870 _ (aux_sym_3409 t)) (ι i)))
    (fun l p t => (AnalyticOnNhd.eval_mvPolynomial (k l p) _ trivial).comp (analyticAt_pi_iff.2 fun r => aG r.1 r.2 _ (aux_sym_3409 t)))
    (u := ∑ P : F, fun t => ‖eval (fun i => g (ζ t) (ι i)) P.1‖ ^ 2) (sum_mem fun P _ => (al.1 J L 0 _).1 x aux_sym_9368
      ((h_step_3116 J L _ 0 _ 0).2.2.1 ((h_step_3116 J L b δ 0 0).2.2.2.1 _ (fun i t => g (ζ t) (ι i)) P.1 (fun i => aux_sym_6327 (.inl (ι i)))
        ((aux_sym_9236 P).totalDegree_le.trans (aux_sym_3657 P)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      exact forall_congr' fun P => by simp)
    (fun l p => (h_step_3116 J L b 2 0 0).2.2.2.1 _ (fun (r : Fin D.n × Fin q) t => G (ζ t) r.1 r.2) (k l p) (fun r => aux_sym_6327 (.inr r)) (aux_sym_5336 l p)) aux_sym_9616
    (c2 _ .inr x (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t p => v (y (ζ t)) p.1 p.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [aux_sym_5495 _ (aux_sym_3409 _), aux_sym_4428 _ (aux_sym_3409 _), ht p hp]
      exact ⟨(hS p hp).1.2, (hS p hp).2.2.1, fun _ => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp p' hp' h => (ht p hp).symm.trans ((congrArg (fun t => y (ζ t)) h).trans (ht p' hp')), cd]
      exact (mul_le_mul (Nat.cast_le.2 aux_sym_3929) (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 aux_sym_647))) (Real.rpow_nonneg (zero_le_one.trans hT) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 a1) (Finset.mem_image.1 a2)
  choose H H0 hH using h7
  rw [← h3] at h5
  have aux_sym_3389 : η 0 ∈ aux_sym_8115 a := h3 ▸ aux_sym_3409 _
  have aux_sym_8407 : AnalyticAt ℂ (fun s => D.co D.y₀ (y (η s))) 0 :=
    AnalyticAt.comp (g := fun z => D.co D.y₀ (y z)) (f := η) (aux_sym_5201.2.2.1 _ (aux_sym_6682 aux_sym_3389)) h2
  obtain ⟨ρ, r1, r2⟩ := aux_lem_27236 (aux_sym_8407.eventually_analyticAt.and (h1.eventually_analyticAt.and ((h2.continuousAt.eventually
    ((op.eventually_mem aux_sym_3389).and (eventually_nhdsWithin_iff.1 (hz _ aux_sym_3389).2.2))).and
      (aux_sym_10106.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have aux_sym_1718 := fun t ht => aux_sym_5201.2.1 (aux_sym_6682 (r1 t ht).2.2.1.1)
  refine ⟨p, hp, p', hp', fun t => y (η (ρ * t)), fun t => aux_decl_68 (d (ρ * t)), ⟨aux_sym_5811 fun t ht => (r1 t ht).1, aux_sym_1718,
    by_contra fun o => h5 (r2 (fun s => η s = η 0) fun t ht => by_contra fun w =>
      o ⟨t, ht, by simpa only [mul_zero] using (r1 t ht).2.2.1.2 w⟩)⟩, aux_sym_5811 (f := d) fun t ht => (r1 t ht).2.1, ?_, ?_,
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨⟨aux_sym_1718 t ht, (aux_sym_5495 _ (r1 t ht).2.2.1.1).1 (r1 t ht).2.2.2.1.1⟩,
      (aux_sym_4428 _ (r1 t ht).2.2.1.1 _).1 (r1 t ht).2.2.2.1.2⟩⟩
  · change y (η (ρ * 0)) = p
    rw [mul_zero, h3, ht p hp]
  · change aux_decl_68 (d (ρ * 0)) = _
    rw [mul_zero, h4, ht p' hp']
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl
end aux_sym_4729.AuxNs475.AuxNs3252
