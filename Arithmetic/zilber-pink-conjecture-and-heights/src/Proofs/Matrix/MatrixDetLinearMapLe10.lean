import Proofs.MvPolynomial.MvpolyPolyMatrixLe30
import Proofs.Polynomial.PolyMatrixDet77

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs2140
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467 aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_6529.aux_sym_7990
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334)
theorem le_of_matrix_det_lem_37 (D D' : AuxStruct54) (p : Matrix (Fin D.n) (Fin D'.n) ℚ) (N : ℕ) (s : auxDef_194 D) (s' : auxDef_194 D') (b : aux_sym_8415 D' D p N N)
    (k' : |(aux_sym_9261 D'.L ℤ).det| ≤ N) :
    ∃ q, 0 < q ∧ q ≤ (N + 2) ^ 5 ∧ ∀ M, ∀ γ' ∈ D'.aux_sym_5807 (M * q), ∃ γ ∈ D.aux_sym_5807 (3 * M), aux_sym_3395 γ * p = p * aux_sym_3395 γ' := by
  obtain ⟨q, q0, aux_sym_1323, hq⟩ := aux_iff_lem_1642.1 b.1
  choose P aux_sym_2418 using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : AuxStruct54, (aux_sym_9261 D.L ℤ).det ≠ 0 := fun D z => det_ne_zero_lem_7 (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, aux_sym_7311⟩ : ∃ d, d = (aux_sym_9261 D.L ℤ).det * (aux_sym_9261 D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  refine ⟨3 * d.natAbs, mul_pos three_pos (Int.natAbs_pos.2 (aux_sym_7311 ▸ mul_ne_zero (mul_ne_zero (d0 D) (d0 D')) (by positivity))), ?_, fun M => ?_⟩
  · have a : ∀ x : ℤ, |x| ≤ N → x.natAbs ≤ N + 2 := fun x h => by rw [Int.abs_eq_natAbs] at h; omega
    rw [aux_sym_7311, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (N + 2) ^ 5 = (N + 2) * ((N + 2) * (N + 2) * (N + 2) ^ 2) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (a _ b.2.2.2.2.1) (a _ k')) (Nat.pow_le_pow_left (by omega) 2))
  have aux_sym_3042 : ∀ {n} (A B : aux_sym_5046 n ℤ), aux_sym_2902.aux_sym_3395 (A * B) = aux_sym_2902.aux_sym_3395 A * aux_sym_2902.aux_sym_3395 B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have aux_sym_1323 : ∀ {n}, aux_sym_2902.aux_sym_3395 (1 : aux_sym_5046 n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
  have az : ∀ {n} (t : ℤ) (A : aux_sym_5046 n ℤ), aux_sym_2902.aux_sym_3395 (1 + t • A) = 1 + t • aux_sym_2902.aux_sym_3395 A := fun t A =>
    (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_zsmul]; rfl)
  have A : ∀ γ' ∈ D'.aux_sym_5807 (M * (3 * d.natAbs)), ∃ G, aux_sym_2711 (3 * M) G 1 ∧ aux_sym_2902.aux_sym_3395 G * p = p * aux_sym_3395 γ' ∧ ∀ ω ∈ auxDef_2239 D, ω * aux_sym_2902.aux_sym_3395 G = aux_sym_2902.aux_sym_3395 G * ω := fun γ' h => by
    choose Z z using (((aux_lem_8125 D' _).1 γ').1 h).2
    have e : aux_sym_3395 γ' = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • aux_sym_2902.aux_sym_3395 (of Z) :=
      (congrArg aux_sym_2902.aux_sym_3395 (eq_add_of_sub_eq' (Matrix.ext z))).trans (az _ _)
    by_cases M0 : M * (3 * d.natAbs) = 0
    · exact ⟨1, aux_sym_2902.aux_sym_6933, by simp [e, M0], by simp⟩
    obtain ⟨_, c⟩ := ext s' (s := aux_sym_2902.aux_sym_3395 (of Z)) fun ω w => (aux_sym_2902.aux_decl_336 (Nat.pos_of_ne_zero M0)).1 (by
      have := aux_eq_lem_8355 ((dvd_mul_right 3 _).mul_left M) h ω w
      rwa [e, mul_add, add_mul, mul_one, one_mul, add_right_inj, mul_smul_comm, smul_mul_assoc, natCast_zsmul, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at this)
    obtain ⟨T, t1, t2, -⟩ := c D p N N b
    obtain ⟨B, eB⟩ := den s s' b (P := of P) (q := q) (Matrix.ext fun i j => by
      simpa [aux_sym_4062] using congrArg (Rat.cast : ℚ → ℝ) (aux_sym_2418 i j)) t1 t2
    have g : aux_sym_2902.aux_sym_3395 (1 + (3 * M * d.sign : ℤ) • B) = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • T := by
      rw [az, eB, ← aux_sym_7311, smul_smul, mul_assoc, Int.sign_mul_self_eq_natAbs, mul_comm 3, mul_assoc, Nat.cast_mul, Nat.cast_mul]
      rfl
    exact ⟨1 + (3 * M * d.sign : ℤ) • B, fun i j => ⟨d.sign * B i j, by simp [mul_assoc, -zsmul_eq_mul]⟩, by
      rw [g, e, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t1, Matrix.one_mul, Matrix.mul_one],
      fun ω w => by rw [g, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, t2 ω w]⟩
  intro γ' h
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := A γ' h
  obtain ⟨G', -, f2, aux_sym_2616⟩ := A _ (inv_mem h)
  have aux_sym_1524 := (((aux_lem_8125 D' _).1 γ').1 h).1
  have aux_sym_2279 := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  have i : G * G' = 1 := aux_sym_2279 ((aux_sym_3042 ..).trans ((aux_lem_361 b (fun ω w => by rw [← mul_assoc, aux_sym_8244 ω w, mul_assoc, aux_sym_2616 ω w, mul_assoc]) (by simp) (by
    rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show aux_sym_3395 γ' * aux_sym_3395 γ'⁻¹ = 1 from (aux_eq_lem_10532 γ').1, Matrix.mul_one,
      Matrix.one_mul])).trans aux_sym_1323.symm))
  let γ : aux_sym_5527 D.n := ⟨G, G', i, mul_eq_one_comm.1 i⟩
  have hm : L.aux_sym_10576 D.L (aux_sym_2902.aux_sym_3395 G) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (aux_sym_2902.aux_sym_3395 G) ∘ₗ aux_sym_5248 D.L ℚ)
      (LinearMap.mulRight ℚ (aux_sym_2902.aux_sym_3395 G) ∘ₗ aux_sym_5248 D.L ℚ ∘ₗ (aux_sym_2902.aux_sym_3395 G).mulVecLin)) fun ω w x => by
    change aux_sym_2902.aux_sym_3395 G * ad D.L ℚ _ = ad D.L ℚ (aux_sym_2902.aux_sym_3395 G *ᵥ _) * aux_sym_2902.aux_sym_3395 G
    rw [mulVec_mulVec _ _ ω, ← aux_sym_8244 ω w, ← mulVec_mulVec, (aux_sym_119 w).ad, (aux_sym_119 w).ad, ← mul_assoc, ← aux_sym_8244 ω w, mul_assoc, mul_assoc, mulVec_mulVec, g2, ← mulVec_mulVec]
    refine congrArg _ (aux_lem_361 b (fun ω w => by rw [← mul_assoc, aux_sym_8244 ω w, mul_assoc, w, mul_assoc])
      (fun ω w => by rw [← mul_assoc, w, mul_assoc, aux_sym_8244 ω w, mul_assoc]) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show aux_sym_3395 γ' * _ = _ from aux_eq_lem_13218 aux_sym_1524 x, Matrix.mul_assoc, g2,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
    rfl
  have hz : L.aux_sym_10576 D.L G := fun x => aux_sym_2279 ((aux_sym_3042 ..).trans (Eq.trans (by
    rw [show aux_sym_2902.aux_sym_3395 (ad D.L ℤ x) = ad D.L ℚ (aux_sym_7755 x) from aux_sym_2902.eq_of_ring_hom_lem_405 D.L (Int.castRingHom ℚ) x, hm, ← aux_sym_2902.aux_eq_lem_11509]
    exact congrArg (· * _) (aux_sym_2902.eq_of_ring_hom_lem_405 D.L (Int.castRingHom ℚ) _).symm) (aux_sym_3042 ..).symm))
  have aux_sym_3129 : D'.y₀ ∈ D'.X := mem_connectedComponentIn D'.mem
  have mv : ∀ (g : aux_sym_5527 D.n) (g' : aux_sym_5527 D'.n), L.aux_sym_10576 D.L g.1 → aux_sym_3395 g * p = p * aux_sym_3395 g' → g' ∈ D'.aux_sym_5807 (M * (3 * d.natAbs)) → aux_sym_47 g '' D.X ⊆ D.X := fun g g' a e m => by
    have r : ∀ {n} (g : aux_sym_5527 n), aux_sym_4062 (aux_sym_3395 g) = aux_sym_7426 ℝ g := fun g => Matrix.ext fun _ _ => Rat.cast_intCast _
    have u : aux_sym_47 g (aux_sym_816 p D'.y₀) = aux_sym_816 p (aux_sym_47 g' D'.y₀) := (mulVec_mulVec ..).trans (Eq.trans (congrArg (· *ᵥ _) (show aux_sym_7426 ℝ g * aux_sym_4062 p = aux_sym_4062 p * aux_sym_7426 ℝ g' by
      simpa only [aux_eq_lem_15563, r] using congrArg aux_sym_4062 e)) (mulVec_mulVec ..).symm)
    refine ((isPreconnected_connectedComponentIn.image (aux_sym_7426 ℝ g *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
      ⟨_, b.2.2.2.1 _ aux_sym_3129, u⟩ (Set.forall_mem_image.2 fun _ c => L.aux_sym_10576.aux_sym_8060 (fun x => ?_) (aux_eq_lem_10532 g).1 (aux_sym_10142 c))).trans_eq
        (connectedComponentIn_eq (b.2.2.2.1 _ ((((aux_lem_8125 D' _).1 g').1 m).1.2.le ⟨_, aux_sym_3129, rfl⟩))).symm
    rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg aux_sym_2902.AuxNs4837.aux_sym_3459 (a (Pi.single i 1))
    rw [map_mul, map_mul, aux_sym_2902.AuxNs4837.aux_eq_lem_3001, aux_sym_2902.AuxNs4837.aux_eq_lem_3001, aux_sym_2902.AuxNs4837.aux_eq_lem_7136, show aux_sym_8218 (aux_sym_7755 (Pi.single i 1)) = Pi.single i 1 from
      funext fun k => by simp [aux_sym_8218, aux_sym_7755, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]] at this
    exact this
  exact ⟨γ, Subgroup.subset_closure ⟨⟨hz, (mv γ γ' hz g2 h).antisymm (by
    conv_lhs => rw [← aux_sym_324 D.X, ← mul_inv_cancel γ, aux_sym_10662]
    exact Set.image_mono (mv γ⁻¹ _ (hz.aux_decl_130 i) f2 (inv_mem h)))⟩, g1⟩, g2⟩
end aux_sym_6671.aux_sym_6529.AuxNs2140
namespace aux_sym_6671.aux_sym_6529.aux_sym_6270
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A
open W (aux_sym_11009 auxDef_194 aux_sym_8415 aux_sym_816 AuxNs79 Int)
open aux_sym_10665 (auxDef_10560 aux_sym_364 AuxNs1402)
open aux_sym_10665.P (aux_sym_4150)
open N (AuxNs120 complexDef_122)
open Z.aux_sym_4567 (aux_lem_27576 aux_lem_24750 aux_lem_4067)
theorem complex_ne_zero_of_matrix_lem_13 (cn : auxDef_10560) (k : aux_sym_8323) (aux_sym_9570 : auxDef_4023) (red : auxDef_12687) (aux_sym_7538 : F.auxDef_3095) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (bp : aux_sym_10665.auxDef_6114) (sl : aux_sym_10665.complexEventuallyNhdsDef_4) (aux_sym_6249 : aux_sym_10665.aux_sym_4547)
    (fg : auxDef_7921) (aux_sym_6000 : detDef_14) (D H : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : auxDef_194 D) (s' : auxDef_194 H) (b : aux_sym_8415 H D φ N X) :
    ∃ j : aux_sym_3583 H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ (∀ M w f, 3 ∣ M → D.AuxStruct153 M w f → ∀ γ ∈ D.aux_sym_5807 M, ∀ M', ∀ γ' ∈ H.aux_sym_5807 M',
      aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' → ∀ y ∈ H.X, j (aux_sym_47 γ' y) ^ w * f (aux_sym_4062 φ *ᵥ aux_sym_47 γ' y) =
        H.aux_sym_9256 (aux_sym_364 H γ') y ^ (D.n / H.n * w) * (j y ^ w * f (aux_sym_4062 φ *ᵥ y))) ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.aux_sym_5807 M', ∃ γ ∈ D.aux_sym_5807 M, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ') →
      D.AuxStruct153 M w f → H.AuxStruct153 M' (D.n / H.n * w) fun y => j y ^ w * f (aux_sym_816 φ y)) ∧ ∀ M w r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) Δ M' k f,
        AuxNs79 D M w z Δ → 0 < M' → H.AuxStruct153 M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (aux_sym_816 φ y) := by
  obtain ⟨h, e0, -⟩ := aux_lem_30637 s' s b
  obtain ⟨u, u1, ⟨-, aux_sym_9538, aux_sym_1945, aux_sym_8753⟩, aux_sym_10939⟩ := aux_sym_216 s' s b cn k aux_sym_9570
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.aux_sym_5807 M' → γ ∈ D.aux_sym_5807 M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.AuxStruct153 M w f → ∀ γ ∈ D.aux_sym_5807 M, ∀ M', ∀ γ' ∈ H.aux_sym_5807 M', aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' → ∀ y ∈ H.X,
      u (aux_sym_47 γ' y) ^ w * f (aux_sym_4062 φ *ᵥ aux_sym_47 γ' y) = H.aux_sym_9256 (aux_sym_364 H γ') y ^ (e * w) * (u y ^ w * f (aux_sym_4062 φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (aux_sym_10939 y m).2.1 γ (lm d g) γ' (((aux_lem_8125 H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (aux_sym_4062 φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have aux_sym_4243 : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.aux_sym_5807 M', ∃ γ ∈ D.aux_sym_5807 M, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ') → D.AuxStruct153 M w f →
      H.AuxStruct153 M' (e * w) fun y => u y ^ w * f (aux_sym_816 φ y) := fun M M' w f d l a => ⟨aux_sym_10665.P.aux_sym_9876 ((aux_sym_10665.P.aux_sym_10006 H).mul_mem (pow_mem u1 w)
        (h.aux_sym_4913 k a.1)) fun y _ => by simp [aux_sym_816, aux_sym_4062], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (aux_sym_10939 y m).1, law, aux_sym_4243, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, aux_sym_1090, aux_sym_7414, aux_sym_6643, -⟩ := E.pos
  obtain ⟨c, aux_sym_6000⟩ := aux_sym_6000 D.n
  obtain ⟨q, q0, -, aux_sym_6000⟩ := aux_sym_6000 D H φ (N + X + (aux_sym_9261 H.L ℤ).det.natAbs) le_rfl s s' ⟨aux_sym_7990.aux_lem_9774 b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (aux_sym_7733.aux_sym_5190 (mul_pos aux_sym_1090 q0) (aux_sym_7414.mul_right q)) (mul_pos e0 aux_sym_6643) (fun i => AuxNs5161.aux_iff_lem_1079.2 (aux_sym_4243 M _ w _ aux_sym_7414
    (fun γ' g => (aux_sym_6000 M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.aux_sym_4243 i))) fun k f F => ?_).2 _ _ k f
      (aux_sym_7733.aux_sym_5190 (mul_pos three_pos M0) (dvd_mul_right _ _)) (AuxNs5161.aux_iff_lem_1079.2 (aux_sym_7188.K.aux_lem_14267 F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := aux_decl_284 s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := aux_eq_lem_15017 s' s b
  obtain ⟨𝒞, f1, f2, aux_sym_2616⟩ := aux_sym_10665.Y.aux_lt_lem_274 red aux_sym_7538 cn h_step_5116 bp D (M * K) _ _ (mul_pos aux_sym_1090 K0) n
  rw [ws] at f2 aux_sym_2616
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, aux_sym_4062 φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (aux_sym_4062 φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, aux_sym_5270, aux_sym_10825, ε, ε0, G2⟩ := aux_sym_2616 a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((aux_sym_4062 φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (aux_sym_4062 φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.aux_sym_1588.1
    have c2 : (aux_sym_4062 φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, aux_sym_5940, O, -, aux_sym_3143, -, aux_sym_1772⟩ := aux_sym_6249 H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := aux_sym_1772 _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((aux_lem_6194 H).1 _ aux_sym_4150).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) aux_sym_3143))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := aux_le_lem_1097 (E.int _ k₀ _ (mul_pos aux_sym_1090 K0) (aux_sym_7188.K.aux_sym_7250 aux_sym_10825 w))
    refine ⟨|T| * ((|aux_sym_9538| * (1 + |R|) ^ aux_sym_1945) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, aux_sym_9368, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have aux_sym_1141 := (aux_sym_1026 s' s b m).1 (p1 ▸ tr :)
    have aux_sym_8407 := G2 _ x1 _ _ i0 tr
    have aux_sym_6691 := congrArg norm ((div_eq_iff (aux_sym_10939 x aux_sym_9368).1).2 ((aux_sym_10939 x aux_sym_9368).2.2 a a' _ _ y p1 (p2 i0) aux_sym_1141))
    have aux_sym_5404 : ‖(u x)⁻¹‖ ≤ |aux_sym_9538| * (1 + |R|) ^ aux_sym_1945 := (aux_sym_8753 x aux_sym_9368).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have aux_sym_9087 := hC _ tr.1
    rw [← t2 x aux_sym_9368 (aux_sym_3143 ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 aux_sym_5940).trans_le (p2 i0 j)) aux_sym_1141, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← aux_sym_6691, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have aux_sym_9461 := norm_nonneg (D.aux_sym_9256 (D.e2 (a.aux_sym_4347 fun j => I * t j)) (aux_sym_4062 φ *ᵥ x))
    generalize ‖D.aux_sym_9256 _ _‖ = J at aux_sym_8407 aux_sym_9461 ⊢
    have aux_sym_7089 : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (aux_sym_4062 φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ aux_sym_5270.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) aux_sym_5270.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) aux_sym_8407 w).trans ((norm_pow _ _).ge.trans (aux_sym_9087.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [aux_sym_9078.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_7089 (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) aux_sym_5404 w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((aux_lem_8125 H 3).1 _).1 g').1
  have := (hC a ha _ (aux_sym_10665.Y.aux_mem_lem_833 i m) (((aux_sym_10939 y m).2.1 γ (lm (aux_sym_7414.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.aux_sym_9256 (aux_sym_364 H γ') y ^ (e * w) • u y ^ w • z (aux_sym_4062 φ *ᵥ y) from funext fun j =>
    law M w _ aux_sym_7414 (E.aux_sym_4243 j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (aux_sym_10665.P.aux_sym_8275 cn i m).1)) k)
end aux_sym_6671.aux_sym_6529.aux_sym_6270
