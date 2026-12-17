import Proofs.Matrix.MatrixComplex27
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_7188.T
open Matrix aux_sym_6671.aux_sym_6966.Q aux_sym_6671.aux_sym_7188.K
open W (aux_sym_816 aux_sym_8415 auxDef_194 aux_sym_1830 AuxNs173 AuxNs21 AuxNs79 aux_sym_2678 auxDef_4220 detComplexLogDef AuxStruct121)
open aux_sym_10278 (AuxNs200)
open aux_sym_10278.J (aux_iff_lem_1079)
variable {D₀ : AuxStruct54} {y₀ : aux_sym_3583 D₀.n ℝ} {t₀ : Fin 2 → aux_sym_5046 D₀.n ℚ} {n w₀ C₀ : ℕ} {S : aux_sym_10109}

theorem aux_sym_1586 {N q a b ν L e : ℕ} (aux_sym_3759 : 0 < N) (q0 : 0 < q) (a0 : 0 < a) (h_step_5294 : 0 < ν) (h : ν ≤ ((q * N * a) ^ 2 * b) ^ e)
    (l : Real.log N ≤ L) : Real.log ((q * N * a : ℕ) * ν) ≤ (q + L + a + (2 * (q + L + a) + b) * e : ℕ) := by
  have k : ∀ m : ℕ, (m : ℝ) ≤ Real.exp 1 ^ m := fun m => by
    rw [Real.exp_one_pow]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have aux_sym_5336 : ((q * N * a : ℕ) : ℝ) ≤ Real.exp 1 ^ (q + L + a) := by
    rw [pow_add, pow_add, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul (mul_le_mul (k q) ((Real.le_exp_of_log_le l).trans_eq (Real.exp_one_pow L).symm) N.cast_nonneg
      (by positivity)) (k a) a.cast_nonneg (by positivity)
  rw [Real.log_le_iff_le_exp (by positivity), ← Real.exp_one_pow, pow_add, pow_mul, pow_add _ (2 * _), mul_comm 2, pow_mul]
  refine mul_le_mul aux_sym_5336 ((Nat.cast_le.2 h).trans ?_) ν.cast_nonneg (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) aux_sym_5336 2) (k b) b.cast_nonneg
    (by positivity)) e

theorem aux_sym_4428 (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_1028 : complexDef_243) (aux_sym_5026 : auxDef_4220 S) (hk : detComplexLogDef) (aux_sym_7835 : aux_sym_6529.auxDef_11504) (aux_sym_1254 : aux_sym_6529.auxDef_8147) (cut : AuxNs200 D₀ y₀ t₀) (aux_sym_4713 : aux_sym_1501 t₀ n w₀)
    (aux_sym_1573 : AuxNs4987 t₀ n w₀ S C₀) : ∃ C, C₀ ≤ C ∧ ∀ s, AuxNs4330 C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : AuxStruct54) p q, aux_sym_7833 t₀ n D ι (s 0) t M → AuxStruct77 w₀ S C₀ D t M (s 0) w z → aux_sym_7833 t₀ n D' ι' (s 0) t' M' →
      AuxStruct77 w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → auxDef_194 E → E.n = D.n → aux_sym_8415 D' E p 1 (s 1) →
      (∀ aux_sym_8294 y, aux_sym_2678 E p t' aux_sym_8294 → aux_sym_7508 D' t' (s 11) y → aux_sym_7508 E aux_sym_8294 (s 12) (aux_sym_816 p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', AuxNs4330 C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ aux_sym_1830 (s' 5) d ∧ ∀ η, E.AuxNs199 D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.aux_sym_8435 j ∧
            AuxNs21 D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (aux_sym_816 (η * p) y)) z' := by
  obtain ⟨c₁, hk⟩ := hk n
  obtain ⟨c₂, _, -, aux_sym_7835⟩ := aux_sym_7835 D₀ y₀ t₀ cut n
  obtain ⟨c₃, aux_sym_1254⟩ := aux_sym_1254 n
  obtain ⟨C₁, aux_sym_4713⟩ := aux_sym_4713
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by omega, ?_⟩
  intro s Q D ι t M w r z D' ι' t' M' w' r' z' E p q a g a' g' e0 aux_sym_4639 en bp up q0 lq
  obtain ⟨-, aux_sym_9054, h_step_15062, -, -, -, aux_sym_2908, ln⟩ := a
  obtain ⟨h_step_34312, h_step_32349, h_step_426, ex', h_step_27406, -, h_step_49172, -⟩ := a'
  have := Q.aux_sym_73 0 1
  have := Q.aux_sym_73 1 2
  have := Q.aux_sym_73 2 3
  have := Q.aux_sym_73 3 4
  have := Q.aux_sym_73 4 5
  have := Q.aux_sym_73 5 6
  have := Q.aux_sym_73 6 7
  have := Q.aux_sym_73 7 12
  have := Q.aux_sym_73 12 18
  have := Q.aux_sym_73 18 21
  have := Q.aux_sym_73 21 23
  have := Q.aux_sym_73 23 24
  have : 3 ≤ s 1 := le_trans (by norm_num) (Q.p 0 1 (a := 2) (c := 2) (by omega))
  have le := Nat.div_le_self D.n D'.n
  obtain ⟨aux_sym_8294, h_step_15380⟩ := aux_sym_6529.aux_sym_7990.aux_lem_10058 D' E p 1 (s 1) t' h_step_34312 aux_sym_4639 bp fun i => (ex' i).2
  have aux_sym_8030 : aux_sym_7833 t₀ n E (p * ι') (s 1) aux_sym_8294 3 := ⟨aux_sym_4639, en.trans_le aux_sym_9054, aux_lem_22153 (of_matrix_lem_130 h_step_34312 h_step_426 bp) (by omega) le_rfl, fun i => ⟨by
    rw [← Matrix.mul_assoc, (h_step_15380 i).1, Matrix.mul_assoc, (ex' i).1, Matrix.mul_assoc], (h_step_15380 i).2⟩, three_pos, dvd_rfl, this, by omega⟩
  obtain ⟨h_step_15634, aux_sym_3392, h_step_6189, -, h_step_37380, aux_sym_3303⟩ := aux_sym_1573 E _ _ _ _ aux_sym_8030
  obtain ⟨aux_sym_801, ⟨h_step_26136, lE, LE⟩, pE⟩ := aux_sym_3303 _ (Q.aux_sym_76 1).aux_sym_9054 le_rfl
  obtain ⟨aux_sym_1682, ⟨β, lam, aux_sym_6270⟩, -⟩ := g.2.2 _ (Q.aux_sym_76 1).aux_sym_9054 (show s 0 ≤ s 1 by omega)
  obtain ⟨h_step_31967, -, h_step_33876⟩ := g'.2.2 s Q.aux_sym_9054 le_rfl
  obtain ⟨k, aux_sym_3262, v, aux_sym_6865, aux_sym_8261, aux_sym_6589⟩ : aux_sym_1601 E aux_sym_8294 3 (s 13) (s 3) fun y => AuxNs173 (s 23) (h_step_6189 y) := pE 12
  change AuxNs79 E 3 h_step_15634 h_step_6189 (s 2) at aux_sym_801
  change AuxNs79 D M w z (s 2) at aux_sym_1682
  obtain ⟨A, iA, aux_sym_4⟩ := aux_sym_7835 E _ _ aux_sym_8294 aux_sym_4639 aux_sym_8030.2.1 aux_sym_8030.2.2.1 aux_sym_8030.2.2.2.1 (E.aux_sym_5807 3) 1 k v ⟨le_rfl, by simp, by simp⟩ ⟨aux_iff_lem_1079.2 aux_sym_6865, aux_sym_8261⟩
  replace iA : aux_sym_10278.AuxNs2478 E (s 4) A := ⟨iA.1, iA.2.1, aux_sym_6529.aux_sym_7990.aux_lem_9774 iA.2.2 (Q.p 3 4 (by omega))⟩
  have aux_sym_549 := bp.2.2.2.2.1
  have aux_sym_825 := h_step_15062.2.2.2.2.1
  have bp' : aux_sym_8415 D' E (A * p) (s 4) (s 4) := aux_lem_22153 (of_matrix_lem_130 aux_sym_4639 bp (of_det_lem_12 iA.1 iA.2.2 aux_sym_549)) (by omega) (by omega)
  obtain ⟨q', j₁, aux_sym_1323, aux_sym_10714, hj, aux_sym_3336, aux_sym_4243, it⟩ := aux_sym_1254 E D' (A * p) (s 4) aux_sym_8030.2.1 aux_sym_4639 h_step_34312 bp'
    (h_step_426.2.2.2.2.1.trans (Int.ofNat_le.2 (by omega)))
  replace aux_sym_10714 := aux_sym_10714.trans (Q.p 4 5 (by omega))
  have aux_sym_2758 : E.n / D'.n = D.n / D'.n := congrArg (· / D'.n) en
  simp only [aux_sym_2758] at aux_sym_4243 it
  generalize D.n / D'.n = e at e0 le aux_sym_4243 it ⊢
  obtain ⟨-, -, -, h_step_1215, h_step_39152⟩ := aux_sym_801.pos
  obtain ⟨-, -, -, aux_sym_6643, h_step_53499⟩ := aux_sym_1682.pos
  obtain ⟨-, -, -, h_step_31896, h_step_45753⟩ := h_step_31967.pos
  have m1 := Q.m 5 6 (a := M') (b := 3 * q') (by omega) (by omega)
  have aux_sym_1112 := Q.m 2 3 (a := e) (b := h_step_15634) (by omega) (by omega)
  have aux_sym_1090 : 0 < M' * (3 * q') := by positivity
  have y' := h_step_426.2.2.2.1 _ cut.aux_sym_10990.2.2.2
  have sz : aux_sym_1601 D' t' (3 * q') (s 11) (s 4) fun y => AuxNs173 (s 23) (j₁ y ^ h_step_15634 • h_step_6189 (aux_sym_816 (A * p) y)) := ⟨e * k,
    Q.m 3 4 (by omega) (by omega), _, aux_sym_4243 3 k v aux_sym_6865, ⟨_, y', mul_ne_zero (pow_ne_zero _ (aux_sym_3336 _ y')) (by
      rwa [aux_eq_lem_8987, ← aux_eq_lem_8987 p])⟩, fun y o nz => of_complex_lem_22 (aux_sym_6589 _ (by
        rw [aux_eq_lem_8987]
        exact (up aux_sym_8294 y h_step_15380 o).aux_sym_192 iA aux_sym_549 (Q.m 12 13 (by omega) (by omega)) (
          calc _ ≤ s 12 * (s 12 * s 12) ^ 2 * s 12 := by gcongr <;> omega
            _ = s 12 ^ 6 := by ring
            _ ≤ _ := Q.p 12 13 (by omega))) (right_ne_zero_of_mul nz)) (pow_ne_zero _ (aux_sym_3336 y o.choose_spec.2.2.1.1))⟩
  obtain ⟨d₁, ρ, h_step_39544, aux_sym_7014, aux_sym_1183⟩ := aux_sym_4713 _ (Q.aux_sym_4646 Q (fun _ => le_rfl) 6 17).aux_sym_9054 D' ι' t' (M' * (3 * q')) ⟨h_step_34312, h_step_32349,
    aux_lem_22153 h_step_426 (show _ ≤ s 6 by omega) (show _ ≤ s 6 by omega), ex', aux_sym_1090, (dvd_mul_right 3 q').mul_left _, m1,
      show _ ≤ s 6 by omega⟩ (e * h_step_15634) w' aux_sym_3392 r' (fun y => j₁ y ^ h_step_15634 • h_step_6189 (aux_sym_816 (A * p) y)) z' M' _ (mul_pos e0 h_step_1215) g'.1
    (show _ ≤ s 6 by omega) (fun i => aux_lem_14267 (aux_sym_4243 3 h_step_15634 _ (aux_sym_801.aux_sym_4243 i)) (dvd_mul_left _ _)) h_step_31967 (dvd_mul_right _ _)
    (fun f => it 3 h_step_15634 aux_sym_3392 h_step_6189 _ _ w' f aux_sym_801 aux_sym_1090) (((sz.aux_lem_508 (dvd_mul_left _ M') le_rfl le_rfl fun _ _ => id).aux_decl_400 aux_sym_1028
      ((h_step_33876 11).aux_lem_508 (dvd_mul_right _ _) le_rfl le_rfl fun _ _ => id)).aux_lem_508 dvd_rfl le_rfl (show _ ≤ s 7 by omega)
        fun y _ h => ⟨h.1, of_complex_lem_275 h.2 (Nat.cast_le.2 (show s 21 ≤ s 23 by omega))⟩)
  change aux_sym_1830 (s 24) d₁ at aux_sym_7014
  simp only [smul_smul] at aux_sym_1183
  obtain ⟨aux_sym_4055, h_step_51157, h_step_41874, dA⟩ := aux_sym_6529.aux_sym_7990.of_det_lem_2 iA.1 aux_sym_549 iA.2.2
  replace h_step_41874 := h_step_41874.trans (Q.m 4 5 (by omega) (by omega))
  obtain ⟨ρ', h_step_54755⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w) h_step_1215
  obtain ⟨c', -⟩ := aux_sym_1771 D'
  obtain ⟨aux_sym_9789, -⟩ := aux_sym_1771 E
  refine ⟨h_step_15634, h_step_1215, by omega, fun N s' Q' aux_sym_3759 l1 aux_sym_1247 => ?_⟩
  have aux_sym_10678 : 0 < q * N * aux_sym_4055 := by positivity
  obtain ⟨ν, h_step_5294, h_step_29147, co⟩ := aux_sym_5026 D E r aux_sym_3392 M 3 w h_step_15634 z h_step_6189 _ _ aux_sym_10678 aux_sym_1682 aux_sym_801 g.2.1 h_step_37380
  obtain ⟨d₂, h_step_3826, aux_sym_619, T1⟩ := hk D E r aux_sym_3392 M 3 w h_step_15634 z h_step_6189 (s 2) β h_step_26136 lam lE (s 18) _ ν aux_sym_9054 (by omega) (by omega)
    (aux_sym_825.trans (Int.ofNat_le.2 (by omega))) (aux_sym_549.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) aux_sym_10678 h_step_5294 aux_sym_1682 aux_sym_801
    (aux_lem_3357 aux_sym_6270 (Q.p 2 5 (by omega)) le_rfl) (aux_lem_3357 LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.aux_sym_73 0 1
  have := Q'.aux_sym_73 1 2
  have := Q'.aux_sym_73 2 3
  have := Q'.aux_sym_73 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * aux_sym_4055 : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have aux_sym_5336 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le aux_sym_825)
    have aux_sym_5555 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le aux_sym_549)
    generalize (aux_sym_9261 D.L ℤ).det.natAbs = a at h_step_29147 aux_sym_5336
    generalize (aux_sym_9261 E.L ℤ).det.natAbs = b at h_step_29147 aux_sym_5555
    have aux_sym_8407 := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have aux_sym_6691 := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have aux_sym_5404 := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have aux_sym_6360 := aux_sym_1586 (b := a * b * (M * 3)) (e := D.n ^ 2) aux_sym_3759 q0 h_step_51157 h_step_5294 (h_step_29147.trans_eq (by simp only [mul_assoc])) aux_sym_1247
    generalize a * b * (M * 3) = c at aux_sym_6691 aux_sym_6360
    generalize D.n ^ 2 = f at aux_sym_5404 aux_sym_6360
    have aux_sym_9087 := Q'.m 1 2 (a := 2 * (q + s' 0 + aux_sym_4055) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + aux_sym_4055) + c) * f = u at aux_sym_9087 aux_sym_6360
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 aux_sym_10678) (Nat.one_le_cast.2 h_step_5294))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl aux_sym_6360) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 2 3 (a := s 2 + s 18 + (q + s' 0 + aux_sym_4055 + u) + 2) (by omega))
  have aux_sym_2187 : (s 24 : ℝ) ≤ s' 3 := Nat.cast_le.2 (by omega)
  replace aux_sym_7014 := W.aux_sym_3091.mono aux_sym_7014 aux_sym_2187
  replace aux_sym_619 := W.aux_sym_3091.mono aux_sym_619 lb
  have h_step_35810 : ((w' + e * h_step_15634 : ℕ) : ℝ) * s' 3 + (h_step_15634 + w : ℕ) * s' 3 ≤ s' 5 := by
    have aux_sym_8407 := Q'.m 3 4 (a := w' + e * h_step_15634) (b := s' 3) (by omega) (by omega)
    have aux_sym_6691 := Q'.m 3 4 (a := h_step_15634 + w) (b := s' 3) (by omega) (by omega)
    exact_mod_cast (add_le_add aux_sym_8407 aux_sym_6691).trans (by omega)
  refine ⟨_, mul_ne_zero (pow_ne_zero _ h_step_3826) (pow_ne_zero _ h_step_39544), W.aux_sym_3091.mono (W.aux_sym_3091.mul (W.aux_sym_3091.pow aux_sym_619 _) (W.aux_sym_3091.pow aux_sym_7014 _)) h_step_35810,
    fun η h_step_8695 h_step_53960 => ?_⟩
  have i' := aux_lem_27267 h_step_8695 (aux_sym_6529.aux_sym_7990.aux_lem_29732 iA.1)
  have d' := aux_lem_10948 (mul_pos q0 aux_sym_3759) h_step_51157 h_step_53960 dA
  obtain ⟨j, hj', T1⟩ := T1 _ i' d' (co _ i' d').1 (co _ i' d').2
  have aux_sym_6445 := of_complex_lem_393 (σ := fun y => ρ' * j₁ y ^ w) (τ := fun y => ρ * j₁ y ^ h_step_15634) (show AuxNs21 D'.X _ d₂ h_step_15634 w
    (fun y => j (aux_sym_816 (A * p) y) • z (aux_sym_816 (η * A⁻¹) (aux_sym_816 (A * p) y))) fun y => h_step_6189 (aux_sym_816 (A * p) y) from
      ⟨fun i => of_complex_lem_287 (T1.1 i) bp'.2.2.2.1, fun i => of_complex_lem_287 (T1.2 i) bp'.2.2.2.1⟩) fun y => by
    rw [mul_pow, mul_pow, h_step_54755, ← pow_mul, ← pow_mul, mul_comm w]
  have e1 : ∀ y, aux_sym_816 (η * A⁻¹) (aux_sym_816 (A * p) y) = aux_sym_816 (η * p) y := fun y => by
    rw [← aux_eq_lem_8987, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (Z.AuxNs34.det_lem_54 iA.1)]
  simp only [smul_smul, e1] at aux_sym_6445
  rw [show h_step_15634 * (e * w) = w * (e * h_step_15634) by ring]
  exact ⟨_, (aux_decl_241 D').mul_mem ((aux_decl_241 D').smul_mem ((aux_decl_241 D').pow_mem hj w) ρ') (of_matrix_complex_lem_10 L.aux_lem_25823 L.aux_lem_31058 c' aux_sym_9789
    (L.aux_eq_lem_6556 ⟨bp'.2.2.1, bp'.2.2.2.1⟩) bp'.2.2.2.1 hj'),
    aux_lem_26406 (aux_lem_2711 (aux_lem_26406 aux_sym_6445 lb) (aux_lem_26406 aux_sym_1183 aux_sym_2187) aux_sym_619 aux_sym_7014 h_step_1215 aux_sym_6643 h_step_31896 (mul_pos e0 h_step_1215)) h_step_35810⟩

theorem aux_sym_357 (cut : AuxNs200 D₀ y₀ t₀) (aux_sym_1573 : AuxNs4987 t₀ n w₀ S C₀) (D : AuxStruct54) (M : ℕ) : ∃ (r : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), ∀ ι X, auxDef_194 D →
    D.n ≤ n → aux_sym_8415 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι₀ t w, aux_sym_7833 t₀ n D ι₀ (X + n) t M ∧ AuxStruct77 w₀ S C₀ D t M (X + n) w z := by
  classical
  have ad : ∀ ι X, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι t, aux_sym_7833 t₀ n D ι (X + n) t M :=
    fun ι X a b c d e f => let ⟨t, x⟩ := aux_sym_6529.aux_sym_7990.aux_lem_10058 D₀ D ι X X t₀ cut.aux_sym_10990.1 a c fun i => (cut.inv i).2.2.1
      ⟨ι, t, a, b, aux_lem_22153 c le_self_add le_self_add, x, d, e, f.trans le_self_add, le_add_self⟩
  by_cases h : ∃ X ι t, aux_sym_7833 t₀ n D ι X t M
  · obtain ⟨ι₀, t, a⟩ := Nat.find_spec h
    obtain ⟨w, r, z, g⟩ := aux_sym_1573 D ι₀ _ t M a
    exact ⟨r, z, fun ι X a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 => have l := Nat.find_min' h (ad ι X a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912)
      ⟨ι₀, t, w, a.mono l, g.1, g.2.1, fun s q l' => g.2.2 s q (l.trans l')⟩⟩
  · exact ⟨0, 0, fun ι X a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 => (h ⟨_, ad ι X a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912⟩).elim⟩

theorem top (aux_sym_1771 : aux_sym_298.auxDef_11976) : auxDef_6280 := by
  rintro S aux_sym_1028 em aux_sym_3644 zp aux_sym_9445 aux_sym_5026 la ch hk re fa aux_sym_7835 aux_sym_1254 D₀ ⟨y₀, t₀, cr⟩ n
  classical
  have cut : AuxNs200 D₀ y₀ t₀ := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  obtain ⟨w₀, aux_sym_6643, zp⟩ := aux_lt_lem_1030 zp cr n
  have aux_sym_3644 := aux_lem_13751 (n := n) aux_sym_1028 aux_sym_3644 cut
  have em := aux_sym_10961 em cut aux_sym_6643 zp
  have aux_sym_4713 := aux_sym_9309 aux_sym_1028 re zp em (aux_lem_13571 aux_sym_1028 zp aux_sym_3644)
  obtain ⟨C₀, aux_sym_1573⟩ := aux_sym_10533 aux_sym_1028 aux_sym_9445 cut.aux_sym_10990.2.1 zp aux_sym_3644 em aux_sym_4713 (aux_lem_16925 aux_sym_1028 la (aux_lem_13571 aux_sym_1028 zp aux_sym_3644))
  obtain ⟨C₁, h_step_18443, aux_sym_4428⟩ := aux_sym_4428 aux_sym_1771 aux_sym_1028 aux_sym_5026 hk aux_sym_7835 aux_sym_1254 cut aux_sym_4713 aux_sym_1573
  obtain ⟨c₁, ch⟩ := ch n
  obtain ⟨c₂, fa⟩ := fa n
  choose r z hz using aux_sym_357 cut aux_sym_1573
  obtain ⟨c, hc⟩ := aux_lem_32218 (C₁ + c₁ + c₂ + n) n 31
  refine ⟨c, r, z, fun D ι X M h_step_31792 aux_sym_9054 h_step_15062 M0 aux_sym_7414 aux_sym_2908 => ?_⟩
  obtain ⟨s, Q, s0, aux_sym_7269⟩ : ∃ s, AuxNs4330 (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', AuxNs4330 (C₁ + c₁ + c₂ + n) s' ∧
      s 24 ≤ s' 0 ∧ L ≤ s' 0 ∧ (s' 7 : ℝ) ≤ (X + L + 2) ^ c := ⟨aux_decl_248 _ (X + n), aux_lem_4881, rfl, fun L l =>
    ⟨_, (aux_lem_4881 (Y := X + n + ⌈L⌉₊)).aux_sym_76 24, aux_lem_4881.aux_decl_218 le_self_add 24, (Nat.le_ceil L).trans (Nat.cast_le.2
      (le_trans (show _ ≤ 6 * (X + n + ⌈L⌉₊) + 2 by omega) (aux_lem_4881.aux_sym_73 0 24))), hc X L l⟩⟩
  have := Q.aux_sym_73 0 1
  have := Q.aux_sym_73 1 2
  have := Q.aux_sym_73 2 3
  have := Q.aux_sym_73 3 4
  have := Q.aux_sym_73 4 11
  have := Q.aux_sym_73 11 17
  have := Q.aux_sym_73 17 24
  have nat : s 24 ≤ (X + 2) ^ c := by
    obtain ⟨s', Q', l1, -, aux_sym_2187⟩ := aux_sym_7269 0 le_rfl
    have := Q'.aux_sym_73 0 7
    rw [add_zero] at aux_sym_2187
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast aux_sym_2187)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X h_step_31792 aux_sym_9054 h_step_15062 M0 aux_sym_7414 aux_sym_2908
  rw [s0] at a g
  obtain ⟨aux_sym_1682, ⟨β, lam, aux_sym_6270⟩, -⟩ := g.2.2 s Q.aux_sym_9054 le_rfl
  refine ⟨⟨w, aux_lem_16158 aux_sym_1682 (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' h_step_34312 h_step_426 h_step_27406 h_step_12404 h_step_49172 => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) aux_sym_9054 (by omega) aux_sym_1682 β lam (s 17) (Nat.cast_nonneg _)
      (aux_lem_3357 aux_sym_6270 (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have aux_sym_7933 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, aux_sym_1247, aux_sym_2187⟩ := aux_sym_7269 _ aux_sym_7933
    exact ⟨σ, 𝔇, β, h, of_complex_lem_932 h1 (((pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl aux_sym_1247) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 0 7 (a := s 1 + s 17 + s' 0 + 2) (by omega))).trans aux_sym_2187), h2⟩
  by_cases aux_sym_4684 : D'.n ≤ D.n
  swap
  · exact ⟨1, 1, one_pos, one_pos, by omega, fun N _ => ⟨1, one_ne_zero, W.aux_sym_3091.mono W.aux_sym_3091.aux_sym_62 (by
      have := Real.log_natCast_nonneg N; positivity), fun α b _ => (aux_sym_4684 (b.2.1.symm.trans_le α.rank_le_height)).elim⟩⟩
  obtain ⟨ι₁, t', w', a', g'⟩ := hz D' M' ι' X h_step_34312 (aux_sym_4684.trans aux_sym_9054) h_step_426 h_step_27406 h_step_12404 h_step_49172
  rw [s0] at a' g'
  obtain ⟨-, -, -, aux_sym_3055, lw⟩ := aux_sym_1682.pos
  obtain ⟨-, -, -, h_step_32168, lw'⟩ := (g'.2.2 s Q.aux_sym_9054 le_rfl).1.pos
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X aux_sym_9054 h_step_31792 h_step_34312 h_step_426.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos aux_sym_4684 (Nat.pos_of_ne_zero fun z => h_step_34312.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have aux_sym_6849 := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => aux_sym_4428 s Q.aux_sym_9054 D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
    (f2 p hp).2.1 (aux_lem_22153 (f2 p hp).2.2.1 le_rfl (Q.p 0 1 (by omega))) (fun aux_sym_8294 y x ⟨l', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ =>
      aux_sym_7508.mono ((f2 p hp).2.2.2.1 t' aux_sym_8294 _ l' y x aux_sym_8407 aux_sym_6691 aux_sym_5404) aux_sym_6849) q0 (lq.trans (Q.p 0 1 (by omega)))
  generalize D.n / D'.n = e at e0 le hm
  have p0 := Finset.prod_pos m0
  have lp := (Finset.prod_le_pow_card 𝓓 m _ lm).trans (Q.p 2 3 (by omega))
  have aux_sym_3308 := fun p => Finset.dvd_prod_of_mem m (s := 𝓓) (a := p)
  generalize ∏ p ∈ 𝓓, m p = μ at p0 lp aux_sym_3308
  have aux_sym_8407 := Q.m 1 2 (a := e) (b := w) (by omega) (by omega)
  have aux_sym_6691 := add_le_add (Q.m 3 4 (a := μ) (b := w') (by omega) (by omega)) (Q.m 3 4 (a := μ) (b := e * w) (by omega) (by omega))
  refine ⟨_, _, mul_pos p0 h_step_32168, mul_pos p0 (mul_pos e0 aux_sym_3055), aux_sym_6691.trans (by omega), fun N aux_sym_3759 => ?_⟩
  obtain ⟨s', Q', l1, aux_sym_1247, aux_sym_2187⟩ := aux_sym_7269 _ (Real.log_natCast_nonneg N)
  choose! d d0 aux_sym_9322 hd using fun p hp => hm p hp N s' Q'.aux_sym_9054 aux_sym_3759 l1 aux_sym_1247
  have := Q'.aux_sym_73 0 5
  have := Q'.aux_sym_73 5 6
  have hT : ∀ T ⊆ 𝓓, aux_sym_1830 (s' 6 - s' 5) (∏ p ∈ T, d p) := fun T i => W.aux_sym_3091.mono (W.aux_sym_3091.aux_decl_100 T d _ fun p m => aux_sym_9322 p (i m)) (by
    have := Finset.card_le_card i
    rw [Finset.sum_const, nsmul_eq_mul, le_sub_iff_add_le, ← add_one_mul]
    exact_mod_cast Q'.m 5 6 (a := T.card + 1) (by omega) (by omega))
  have zp := W.aux_sym_3091.mono (hT _ subset_rfl) (sub_le_self _ (Nat.cast_nonneg _))
  have aux_sym_3490 : (μ : ℝ) * s' 6 ≤ _ := le_trans (by exact_mod_cast Q'.m 6 7 (a := μ) (by omega) (by omega)) aux_sym_2187
  refine ⟨_, pow_ne_zero μ (Finset.prod_ne_zero_iff.2 d0), W.aux_sym_3091.mono (W.aux_sym_3091.pow zp μ) aux_sym_3490, fun α b dα => ?_⟩
  obtain ⟨p, hp, η, h_step_8695, rfl, h_step_53960⟩ := f1 α N b dα
  obtain ⟨k, rfl⟩ := aux_sym_3308 p hp
  refine (hd p hp η h_step_8695 h_step_53960).imp fun j T => ⟨T.1, ?_⟩
  have T1 := aux_lem_7428 T.2 (hT _ (𝓓.erase_subset p)) (add_sub_cancel _ _).le
  rw [Finset.prod_erase_mul _ _ hp] at T1
  have aux_sym_3262 := Nat.le_mul_of_pos_left k (m0 p hp)
  have aux_sym_1183 := aux_lem_7428 (aux_lem_16339 T1 (Nat.pos_of_mul_pos_left p0)) (W.aux_sym_3091.pow zp (m p * k - k))
    (le_of_eq_of_le (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le aux_sym_3262]) aux_sym_3490)
  rwa [← pow_add, Nat.sub_add_cancel aux_sym_3262, mul_right_comm (m p) w', mul_right_comm (m p) (e * w)] at aux_sym_1183

end aux_sym_6671.aux_sym_7188.T
