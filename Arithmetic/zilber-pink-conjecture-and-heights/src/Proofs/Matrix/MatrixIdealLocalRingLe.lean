import Proofs.Matrix.MatrixDetIdealEq9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.Y
open Matrix K A MvPowerSeries IsLocalRing
open aux_sym_6424 (of_ring_hom_lem_48 aux_lem_28887 det_lem_27 aux_lem_31527 aux_lem_28096 aux_decl_667 aux_sym_3805 aux_lem_100 aux_lem_25977 eq_of_ring_hom_lem_222)
open aux_sym_10933 hiding aux_lem_33302
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p N : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {P Q P' Q' : aux_sym_3628 e} {r : aux_sym_7723 e.toLoc} {Λ : aux_sym_5566.AuxStruct24 e.l}
theorem aux_sym_2926 {g : aux_sym_5046 e.s.N ℂ} {T : aux_sym_5046 e.s.N e.w.V} (q : aux_sym_3836 e T = (p : ℂ) ^ N • g) (i j) : e.v.ν (g i j) ≤ p ^ N := by
  have := aux_decl_395 (T i j)
  rwa [show (T i j : ℂ) = p ^ N * g i j from congrFun₂ q i j, map_mul, map_pow, e.v.hp.2, inv_pow,
    inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 (aux_decl_168 (p := p)).pos) _), mul_one] at this
theorem aux_sym_196 {n : ℕ} (n0 : 0 < n) : ∃ t : e.w.V, t ^ n = p ∧ t ≠ 0 ∧ e.v.ν t < 1 ∧ e.v.ν t = (p : ℝ) ^ (-1 / n : ℝ) ∧
    ∀ d < n, (p : ℝ)⁻¹ < e.v.ν t ^ d := by
  obtain ⟨t, q⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) n0
  have u : e.v.ν t ^ n = (p : ℝ)⁻¹ := by rw [← map_pow, q, e.v.hp.2]
  have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) n0.ne').1 (u ▸ aux_decl_233 (e := e.toLoc))
  have z : t ≠ 0 := fun z => (aux_decl_168 (p := p)).ne_zero (Nat.cast_eq_zero.1 (by rw [← q, z, zero_pow n0.ne']))
  refine ⟨⟨t, (e.aux_sym_3482 t).2 l.le⟩, Subtype.ext (by simpa using q), fun w => z (congrArg Subtype.val w), l, ?_,
    fun d c => u ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos z) l c⟩
  rw [div_eq_mul_inv, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_neg_one, ← u, Real.pow_rpow_inv_natCast (e.v.ν.nonneg t) n0.ne']
theorem aux_sym_216 (E : aux_sym_2532 e) (aux_sym_6886 : powerSeriesIdealRingHomDef) {aux_sym_445 : idealRingHomDef_10} (aux_sym_4233 : aux_sym_4553 aux_sym_445 e.toLoc) {aux_sym_3306 : idealRingHomCoprimeDef_3} (fd : aux_sym_10803 aux_sym_3306 e) {aux_sym_10689 : coprimeDef_8} (rc : aux_sym_10803 aux_sym_10689 e) {aux_sym_8492 : idealRingHomCoprimeDef_2}
    (aux_sym_4077 : aux_sym_10803 aux_sym_8492 e) {aux_sym_5146 : ringHomCoprimeDef_3} (aux_sym_8905 : aux_sym_10803 aux_sym_5146 e) {aux_sym_1652 : ringHomDef_120} (nb : aux_sym_4553 aux_sym_1652 e.toLoc) (aux_sym_6833 : aux_sym_6671.E.AuxStruct65 D) (ψ : aux_decl_714 e) (𝔟 : aux_sym_7833 r N)
    (st : 𝔟.AuxStruct23 P' Q') (aux_sym_1615 : P'.a ∈ aux_sym_8795 D p 3) (h_step_35739 : Q'.a ∈ aux_sym_8795 D p 3) (Δ : AuxNs444 Λ P) (Δ' : AuxNs444 Λ Q) (h_step_10668 : aux_sym_22 P P') (aux_sym_6863 : aux_sym_22 Q Q')
    (pr : Pair p e.H e.μ Λ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (aux_sym_7757 r.φ₁ 𝔟.G 𝔟.Γ N)) (h_step_7318 : aux_sym_3755 (2 * N) Λ (aux_sym_7757 r.φ₁ 𝔟.G 𝔟.Γ N))
    {ξ : aux_sym_4890 Δ.m e.W →+* aux_sym_4890 1 e.W} {aux_sym_444 : aux_sym_4890 Δ'.m e.W →+* aux_sym_4890 1 e.W} {κ κ'} (a : auxDef_3608 e.H Λ κ) (a' : auxDef_3608 e.H Λ κ') (f' : AuxNs6441 e.H e.μ κ')
    (h_step_30214 : aux_sym_3755 0 Λ κ) (h_step_44686 : aux_sym_3755 0 Λ κ') (m : AuxNs462 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ))
    (m' : AuxNs462 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp aux_sym_444)) (t : auxDef_12272 Δ.c r P' 𝔟.h 𝔟.G (ξ.comp Δ.F) (κ * Δ.k.map ξ))
    (t' : auxDef_12272 Δ'.c r Q' (e.aux_sym_6220 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (aux_sym_444.comp Δ'.F) (κ' * Δ'.k.map aux_sym_444)) {j n : ℕ}
    (aux_sym_6979 : r.AuxNs6116 Λ j (aux_sym_7757 r.φ₁ 𝔟.G 𝔟.Γ N)) (l : 2 * j < n) (mono : Monotone r.A) (mem : ∀ d s, r.ι s ∈ r.A d) {u π : r.A (2 * j)}
    (hu : u.1 = p * r.τ⁻¹.1 ^ (2 * j)) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : aux_sym_6279 p (Ideal.span {u}) π)
    (aux_sym_1878 : ∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ (2 * j) → ∃ ev, r.aux_sym_9184 (2 * j) t ev) :
    ∃ U U' ev aux_sym_6025 g, Δ.aux_sym_7508 (p ^ (-1 / n : ℝ)) U ev 1 ∧ Δ'.aux_sym_7508 (p ^ (-1 / n : ℝ)) U' aux_sym_6025 g ∧ aux_sym_8306 (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N) := by
  have h3 := E.aux_lem_226
  obtain ⟨s, s1, s0, s2, aux_sym_7098, aux_sym_9858⟩ := aux_sym_196 (e := e) (Nat.zero_lt_of_lt l)
  obtain ⟨ev, v⟩ := aux_sym_1878 s s2 (aux_sym_9858 _ l)
  rw [← aux_sym_7098]
  have sp : s ∣ p := s1 ▸ dvd_pow_self s (Nat.zero_lt_of_lt l).ne'
  have aux_sym_10448 : s ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 (e.toLoc.aux_sym_117.2 s2)
  obtain ⟨i, hi⟩ : ∃ i : aux_sym_4890 1 e.W →+* r.A (2 * j), (r.A (2 * j)).subtype.comp i = r.ι := ⟨r.ι.codRestrict _ (mem _), rfl⟩
  have aux_sym_1850 : ∀ x, i x = ⟨r.ι x, mem _ x⟩ := fun x => Subtype.ext (RingHom.congr_fun hi x)
  have iX : ∀ b, ev (i (X b)) = s := fun b => by
    rw [Subsingleton.elim b 0, aux_sym_1850, ← v.2.2.2 (r.aux_sym_9569.2.2 ▸ mem _ _)]; exact congrArg ev (Subtype.ext r.aux_sym_9569.2.2.symm)
  have iC : (ev.comp i).comp C = e.ι := RingHom.ext fun x => (congrArg ev (aux_sym_1850 _)).trans (v.2.2.1 x _)
  have n : AuxNs462 (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i) := aux_sym_3679 aux_sym_6886 aux_decl_168 E.aux_decl_88 (aux_sym_3329 E) iC.symm (fun b => by simp)
    fun b => (iX b).symm ▸ Ideal.mem_span_singleton_self s
  have h_step_23398 : ringHomComplexDef_26 (ev.comp i) := ⟨fun b => (iX b).symm ▸ aux_sym_10448, e.K.subtype, iC.symm ▸ rfl⟩
  have h_step_14369 : π.1 * r.τ.1 ^ j = p := by rw [hπ, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  have n' : ev π ∈ Ideal.span {s} := Ideal.mem_span_singleton.2 ((mul_dvd_mul_iff_right (pow_ne_zero j s0)).1 (by
    rw [← pow_succ', ← iX 0, ← map_pow ev _ j, ← map_mul, show π * i (X 0) ^ j = p from Subtype.ext (by
      rw [aux_sym_1850]; exact (congrArg (π.1 * · ^ j) r.aux_sym_9569.2.2.symm).trans h_step_14369),
      map_natCast, iX, ← s1]
    exact pow_dvd_pow s (by omega)))
  have aux_sym_9701 : ∀ {P : aux_sym_3628 e} (Δ : AuxNs444 Λ P), Δ.c ∈ e.𝒜 3 ∧ auxDef_3608 e.H ⊤ Δ.k := fun Δ =>
    ⟨Δ.aux_sym_3947.2.elim fun _ w => w.2.1, Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := id aux_sym_6979
  obtain ⟨h_step_31874, Y, aux_sym_5355, ty, fl⟩ := ideal_exists_of_ring_hom_lem (E.K Λ) Δ'.ok.1 pd (i.comp aux_sym_444) (Z := fun b => ⟨_, mono (by omega) (aux_sym_2634 b)⟩) (of_ring_hom_lem_48 a' i) (aux_decl_667 f' i)
    (fun b w => aux_sym_7014 b fun z => w (Subtype.ext (by simp [z]))) (Γ := (aux_sym_7757 r.φ₁ 𝔟.G 𝔟.Γ N).map i) fun b b' w => Subtype.ext ((by
      rw [Matrix.map_mul, ((E.K Λ).aux_sym_1573 _ _ pd.2.2.1 pd.2.2.2.1).aux_eq_lem_8174]
      convert aux_sym_619
      · exact funext fun b => (mul_assoc π.1 _ _).symm.trans (congrArg (· * Z b) h_step_14369)
      · rw [← hi]; rfl : AuxNs6441 e.H e.μ (Matrix.map (_ * _) (r.A (2 * j)).subtype)) b b' w)
  obtain ⟨aux_sym_2778, y2, -⟩ := ((E.K Λ).ty _ _ _ Δ'.ok.1 _ _ _ _ _ pd aux_sym_5355).2 Y ty
  have ty' := pull (E.K Λ) Δ'.ok.1 (E.K ⊤) (aux_decl_7 (aux_sym_9701 Δ').1) (aux_sym_9701 Δ').2 (aux_sym_7187 E nb Δ' _) pd aux_sym_5355 ty
  have lv := fun M q U U' F F' => aux_sym_217 (M := M) E aux_sym_6886 aux_sym_4233 fd rc aux_sym_4077 aux_sym_8905 ψ 𝔟 q st aux_sym_1615 h_step_35739 (aux_sym_9701 Δ).1 (aux_sym_9701 Δ').1 ⟨⟨aux_lem_2943 pr.wn.1, aux_lem_2943 pr.wn.2⟩, aux_sym_7817 pr.up, pr.aux_sym_1126⟩
    t t' ⟨Z, fun b w => ⟨(aux_sym_7014 b w).1, trivial⟩, aux_sym_619, aux_sym_2634⟩ le_rfl hi hu hπ pd (fun w => aux_sym_5355 (Δ'.F w)) (fun _ => aux_lem_27110 ty' _ _)
      (U := U) (U' := U') (F := F) (F' := F') (s := s) (ev := ev)
  obtain ⟨Γ', h_step_11009⟩ := pr.up.2.1
  generalize aux_sym_7757 r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  obtain ⟨g₀, aux_sym_6713, q0⟩ := (h_step_7318.mul h_step_30214) _ h_step_23398
  obtain ⟨g₂, g2, aux_sym_1492⟩ := h_step_44686 _ h_step_23398
  rw [pow_zero, one_smul] at aux_sym_1492
  have g1 := mul_mem (mul_mem (aux_mem_lem_657 E (of_ring_hom_lem_48 aux_sym_2778 ev) fun b b' => (Ideal.span_singleton_le_iff_mem _).2 aux_sym_10448 (by
    obtain ⟨w, z⟩ := Ideal.mem_span_singleton'.1 (y2 b b')
    rw [← aux_sym_341 ev, ← Matrix.map_sub _ (map_sub ev), map_apply, ← z, map_mul]
    exact Ideal.mul_mem_left _ _ n')) (aux_lem_2822 e.hH.1 g2).1) aux_sym_6713
  have aux_sym_1323 : aux_sym_3836 e ((Y * (κ'.map i)⁻¹ * (Γ * κ).map i).map ev) = (p : ℂ) ^ (2 * N) • (aux_sym_3836 e (Y.map ev) * g₂⁻¹ * g₀) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_mul, map_mul, ← Matrix.mul_smul, ← aux_sym_1492, aux_lem_25977 (det_lem_27 (of_ring_hom_lem_48 a' i))]
    exact congrArg₂ (_ * · * ·) (aux_lem_25977 (det_lem_27 (of_ring_hom_lem_48 (of_ring_hom_lem_48 a' i) ev)) _) q0
  generalize aux_sym_3836 e (Y.map ev) * g₂⁻¹ * g₀ = g at g1 aux_sym_1323
  have aux_sym_9835 := (isUnit_iff_isUnit_det _).1 (aux_lem_2822 e.hH.1 g1).2.1
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (aux_decl_168 (p := p)).ne_zero)
  have aux_sym_4257 : aux_sym_3836 e (((κ⁻¹ * Γ').map i * (κ'.map i * Y⁻¹)).map ev) = (p : ℂ) ^ (2 * N) • g⁻¹ := by
    rw [← nonsing_inv_mul_cancel_left _ (aux_sym_3836 e _) aux_sym_9835, ← Matrix.mul_one (_ • _), Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg _ (smul_right_injective _ n0 ?_)
    simp only
    rw [← Matrix.smul_mul, ← aux_sym_1323, ← map_mul, ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _), ← Matrix.map_mul,
      Matrix.mul_assoc Γ, mul_nonsing_inv_cancel_left _ _ (det_lem_27 a), h_step_11009, eq_of_ring_hom_lem_61, aux_sym_341, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 a' i)), aux_decl_340 aux_sym_2778, eq_of_ring_hom_lem_61, aux_sym_341, smul_smul, ← pow_add, ← two_mul]
    exact (eq_of_ring_hom_lem_61 _ _ _).trans (by rw [aux_sym_341]; simp)
  have e2 : (Δ'.k.map h_step_31874)⁻¹ * Y * Δ'.k.map (i.comp aux_sym_444) * ((κ' * Δ'.k.map aux_sym_444)⁻¹ * Γ * (κ * Δ.k.map ξ)).map i =
      (Δ'.k.map h_step_31874)⁻¹ * (Y * (κ'.map i)⁻¹ * Γ.map i * (κ * Δ.k.map ξ).map i) := by
    simp only [Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc, aux_lem_25977 (det_lem_27 a'), aux_lem_25977 (det_lem_27 (of_ring_hom_lem_48 (aux_sym_9701 Δ').2 aux_sym_444))]
    rw [show (Δ'.k.map aux_sym_444).map i = Δ'.k.map (i.comp aux_sym_444) from rfl, mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 (aux_sym_9701 Δ').2 _))]
  rw [e2] at lv
  have pm : e.ι p ∈ Ideal.span {s} := map_natCast e.ι p ▸ Ideal.mem_span_singleton.2 sp
  have n₂ : AuxNs462 (Ideal.span {s}) (e.ι.comp (constantCoeff.comp aux_sym_444)) (ev.comp h_step_31874) := aux_decl_537 (fun w => n (aux_sym_444 w)) (of_ring_hom_lem_107 ev aux_sym_5355 n')
  have c1 := le_of_ideal_lem_15 E s2 sp (ε := ev.comp (i.comp ξ)) (aux_decl_537 (of_ring_hom_lem_107 e.ι m pm) fun w => n (ξ w))
  have c2 := le_of_ideal_lem_15 E s2 sp (aux_decl_537 (of_ring_hom_lem_107 e.ι m' pm) n₂)
  obtain ⟨⟨_, -, -, f1, -⟩, E₀, h_step_41578, w₀⟩ := t
  obtain ⟨E₁, o₁, w₁⟩ := t'.2
  obtain ⟨U, r1, u1⟩ := aux_exists_lem_293 h3 (P := P') (aux_sym_4421 (aux_sym_9701 Δ).1 (by rw [← w₀]; exact aux_lem_10780) aux_sym_1615 h_step_41578) (x' := ev.comp (i.comp (ξ.comp Δ.F)))
    (iff_of_ring_hom_lem_3.1 (lt_of_ideal_lem_2 s2 fun w => n (ξ (Δ.F w)))) (1 * aux_sym_3836 e (Δ.k.map (ev.comp (i.comp ξ))))
  obtain ⟨U', r2, aux_sym_8753⟩ := aux_exists_lem_293 h3 (P := Q') (aux_sym_4421 (aux_sym_9701 Δ').1 (by rw [← w₁]; exact aux_lem_10780) h_step_35739 o₁) (x' := ev.comp (h_step_31874.comp Δ'.F))
    (iff_of_ring_hom_lem_3.1 (lt_of_ideal_lem_2 s2 fun w => n₂ (Δ'.F w))) (g⁻¹ * aux_sym_3836 e (Δ'.k.map (ev.comp h_step_31874)))
  obtain ⟨y, b, F, e1, aux_sym_5336, aux_sym_9003⟩ := aux_mem_lem_1410 u1
  obtain ⟨y', b', F', h_step_44587, aux_sym_5555, aux_sym_6212⟩ := aux_mem_lem_1410 aux_sym_8753
  replace lv := fun M q => lv M q _ _ _ _ (aux_sym_3805 (aux_lem_100 (aux_decl_667 Δ'.iso.2.1 _) (det_lem_27 (of_ring_hom_lem_48 (aux_sym_9701 Δ').2 _))) (aux_sym_3805 fl (aux_decl_667 f1 i))) v n n'
    (aux_sym_4429 r1 e1) (aux_sym_4429 r2 h_step_44587) aux_sym_5336 aux_sym_5555 aux_sym_9003 aux_sym_6212
  obtain ⟨α, hk, aux_sym_7712, -, w⟩ := lv 1 (Nat.coprime_one_left p)
  refine ⟨_, _, _, _, g⁻¹, ⟨aux_lem_15017 h3 h_step_10668 (aux_sym_4429 r1 e1), c1.1, c1.2, s2, one_mem _, aux_sym_4737 u1 e1⟩,
    ⟨aux_lem_15017 h3 aux_sym_6863 (aux_sym_4429 r2 h_step_44587), c2.1, c2.2, s2, (aux_lem_2822 e.hH.1 g1).1, aux_sym_4737 aux_sym_8753 h_step_44587⟩, ⟨α, hk, aux_sym_7712, eq_of_coprime_lem h3 fun M _ q => ?_,
      smul_right_injective _ n0 ?_⟩, fun b b' => ⟨aux_sym_2926 aux_sym_4257 b b', (nonsing_inv_nonsing_inv _ aux_sym_9835).symm ▸ aux_sym_2926 aux_sym_1323 b b'⟩⟩
  · obtain ⟨β, -, -, cg, w'⟩ := lv M q
    rw [aux_eq_lem_8264 aux_sym_6833 (Δ'.c.fr _ _ _ aux_sym_6212).2.1 (smul_right_injective _ n0 (w.trans w'.symm))]
    exact aux_lem_4726 (aux_lem_7756 (mul_dvd_mul_left 3 (dvd_pow_self M two_ne_zero)) cg)
  simp only
  rw [Matrix.mul_assoc, ← Matrix.mul_smul, w, Matrix.map_mul (L := κ), ← Matrix.mul_assoc _ (κ.map i), Matrix.mul_assoc _ (Γ.map i),
    ← Matrix.map_mul (L := Γ), ← Matrix.mul_assoc, Matrix.mul_assoc g⁻¹, ← map_mul,
    show Δ'.k.map (ev.comp h_step_31874) = (Δ'.k.map h_step_31874).map ev from rfl, ← Matrix.map_mul,
    mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 (aux_sym_9701 Δ').2 _)), Matrix.map_mul, map_mul, aux_sym_1323, Matrix.smul_mul, Matrix.mul_smul,
    nonsing_inv_mul_cancel_left _ _ aux_sym_9835, Matrix.smul_mul, Matrix.one_mul]
  rfl
theorem aux_sym_1219 (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (fb : aux_sym_10213) (aux_sym_1524 : aux_sym_5566.auxDef_11238) (aux_sym_7314 : auxDef_6781) (red : auxDef_12687) (aux_sym_6886 : powerSeriesIdealRingHomDef) (aux_sym_445 : idealRingHomDef_10) (aux_sym_1652 : ringHomDef_120)
    (aux_sym_4114 : ringHomDef_157) (aux_sym_8474 : auxDef_7544) (den : auxDef_10915) (aux_sym_6011 : idealDef_100) (aux_sym_8571 : auxDef_13442) (aux_sym_3306 : idealRingHomCoprimeDef_3) (aux_sym_5146 : ringHomCoprimeDef_3) (aux_sym_10689 : coprimeDef_8) (aux_sym_8492 : idealRingHomCoprimeDef_2) (aux_sym_8472 : auxDef_5913)
    (aux_sym_5076 : auxDef_3591) : auxDef_7501 := fun D 𝒞 g aux_sym_10991 => by
  obtain ⟨c0, -, aux_sym_8474⟩ := aux_sym_8474 g.toAuxStruct242
  obtain ⟨c1, -, den⟩ := den c0 g.toAuxStruct242
  obtain ⟨c2, -, E⟩ := aux_sym_6527 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D 𝒞 g aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_10648⟩ := aux_sym_847 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D 𝒞 g aux_sym_10991
  obtain ⟨aux_sym_10046, -, aux_sym_4233⟩ := aux_sym_445 _ _ g.H g.hH.1
  obtain ⟨aux_sym_4544, -, nb⟩ := aux_sym_1652 _ _ g.H g.hH.1
  obtain ⟨aux_sym_6327, -, aux_sym_4114⟩ := aux_sym_4114 _ _ g.H g.hH.1
  obtain ⟨aux_sym_6317, -, aux_sym_6011⟩ := aux_sym_6011 g.toAuxStruct242
  obtain ⟨aux_sym_4986, -, fd⟩ := aux_sym_3306 D 𝒞 g aux_sym_10991
  obtain ⟨aux_sym_9575, -, aux_sym_8905⟩ := aux_sym_5146 D 𝒞 g aux_sym_10991
  obtain ⟨aux_sym_741, -, rc⟩ := aux_sym_10689 D 𝒞 g aux_sym_10991
  obtain ⟨aux_sym_3044, -, aux_sym_4077⟩ := aux_sym_8492 D 𝒞 g aux_sym_10991
  obtain ⟨cd, -, aux_sym_8472⟩ := aux_sym_8472 D 𝒞 g aux_sym_10991
  obtain ⟨ce, -, aux_sym_5076⟩ := aux_sym_5076 D 𝒞 g aux_sym_10991
  obtain ⟨c, hc⟩ : ∃ c, c = c0 + c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + aux_sym_6317 + aux_sym_4986 + aux_sym_9575 + aux_sym_741 + aux_sym_3044 + cd + ce + 1 := ⟨_, rfl⟩
  refine ⟨c, by omega, ?_⟩
  rintro p _ e rfl l r ψ N P h b h' Q Λ Δ Δ' m ⟨𝔞, P₁, Q₁, n1, aux_sym_6544, ⟨h₂, mQ⟩, sl, st⟩ x x'
  replace E := E p e rfl (by omega)
  obtain ⟨aux_sym_4960, aux_sym_10648⟩ := aux_sym_10648 p e rfl (by omega)
  replace aux_sym_4960 := fun P Q n => (aux_sym_4960 P Q n).1
  replace aux_sym_4233 : aux_sym_4553 aux_sym_445 e.toLoc := fun Λ => aux_sym_4233 Λ p e.μ aux_decl_168 (by omega) (aux_sym_10933.aux_sym_6537 e.toAuxStruct242)
  replace nb : aux_sym_4553 aux_sym_1652 e.toLoc := fun Λ => nb Λ p e.μ aux_decl_168 (by omega) (aux_sym_10933.aux_sym_6537 e.toAuxStruct242)
  replace aux_sym_4114 := aux_sym_4114 Λ p e.μ aux_decl_168 (by omega) (aux_sym_10933.aux_sym_6537 e.toAuxStruct242)
  obtain ⟨⟨k₁, aux_sym_5336, -, m1⟩, ⟨k₂, aux_sym_5555, -, aux_sym_1112⟩, -⟩ := id st
  obtain ⟨rfl, s1⟩ := ((aux_sym_10648 _ _ _ m).2.2.2.2.1 _ _ _ m1).1 n1
  obtain ⟨-, s2⟩ := ((aux_sym_10648 _ _ _ aux_sym_1112).2.2.2.2.1 _ _ _ mQ).1 aux_sym_6544
  obtain ⟨a1, -, a3⟩ := aux_sym_8474 p e.toLoc rfl (by omega) r Λ 𝔞.b
  obtain ⟨k₃, aux_sym_3657, _, w'⟩ := a1 h' x'
  obtain ⟨-, aux_sym_7098, w⟩ := aux_sym_3947 E aux_sym_6886 aux_sym_4960 Δ m
  have aux_sym_9858 : e.AuxNs4741 𝔞.h' (h' * k₃) := aux_lem_2684 (aux_lem_1623 sl) ⟨k₃, aux_sym_5566.aux_lem_12449 le_top aux_sym_3657, rfl⟩
  obtain ⟨G, G', Γ, aux_sym_10762, d1, d2⟩ := a3 N _ _ _ _ x w w' (aux_decl_53 E 𝔞.ok (aux_lem_2684 (aux_lem_2684 (aux_lem_1623 aux_sym_7098) s1) (aux_lem_1623 ⟨k₁, aux_sym_5336, rfl⟩)) aux_sym_9858)
  obtain ⟨j, aux_sym_6979, aux_sym_8152⟩ := den p e.toLoc rfl (by omega) r Λ N _ _ _ _ _ _ aux_sym_10762
  obtain ⟨_, _, γ, w, w', q, aux_sym_1314, ar, -⟩ := id aux_sym_10762
  obtain ⟨pr, rfl, rfl, -⟩ := (aux_sym_4114 _ _ N _ _ _ E.aux_decl_88 aux_sym_1314).2.2 1 _ _ _ _ r.aux_sym_9569.1 ar
  have aux_sym_7211 := (aux_sym_4114 _ _ N _ _ _ (aux_sym_6886 p 1 _ _ aux_decl_168 E.aux_decl_88 (aux_sym_3329 E)).2.2.1 pr).1
  have w₃ := ring_hom_lem_19 (N := N) (aux_mem_lem_2341 x) w'
  rw [aux_decl_370 _ (ring_hom_eq_lem_72 (aux_sym_135 aux_sym_6886 aux_decl_168 r.aux_sym_9569.1) N)] at w₃
  obtain ⟨ξ, κ, P', aux_sym_8407, -, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, t⟩ := ideal_ring_hom_mem_lem_4 (r := r) E aux_sym_6886 nb aux_sym_4233 aux_sym_4960 Δ m aux_sym_7098 pr.wn.1 w
  obtain ⟨aux_sym_444, κ', Q', f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, t'⟩ := ideal_ring_hom_mem_lem_4 (r := r) E aux_sym_6886 nb aux_sym_4233 aux_sym_4960 Δ' mQ
    (aux_lem_2684 (aux_lem_2684 (aux_lem_1623 s2) (aux_lem_1623 ⟨k₂, aux_sym_5555, rfl⟩)) (aux_lem_27213 aux_sym_9858)) aux_sym_7211.wn.2 w₃
  obtain ⟨𝔟, e1, e2, aux_sym_7858, st'⟩ := aux_sym_8472 p e rfl (by omega) r ψ N 𝔞 _ _ P' Q' _ _ _ st (E.trans (aux_sym_4960 _ _ n1) aux_sym_7089) (E.trans aux_sym_6544 aux_sym_3991) aux_sym_3940
    (aux_lem_4972 w') aux_sym_9858 aux_sym_6272
  obtain ⟨mono, mem, -, ad⟩ := aux_sym_6011 p e.toLoc rfl (by omega) r
  obtain ⟨u, π, hu, hπ, pd, aux_sym_1878, -⟩ := ad (2 * j) j le_rfl
  obtain ⟨_, _, _, _, β, -, a2, -, -, -, -, a7⟩ := ar
  have h_step_7318 := (aux_sym_3408 E aux_sym_6886 (a2 β (by simp)).1 (by rw [(a2 β (by simp)).2, map_one]; exact one_mem _)).mul (ring_hom_lem_7 (N := N) (γ := γ)
    (mul_mem (aux_lem_2822 e.hH.1 w'.1).1 w.1) (by rw [← Matrix.mul_smul, ← q, nonsing_inv_mul_cancel_left _ _ (aux_sym_9835 w'.1)]; rfl))
  rw [← a7, zero_add] at h_step_7318
  have := aux_sym_216 (aux_sym_3306 := aux_sym_3306) (aux_sym_10689 := aux_sym_10689) (aux_sym_8492 := aux_sym_8492) (aux_sym_5146 := aux_sym_5146) (n := c * p ^ (N + 1)) E aux_sym_6886 aux_sym_4233 (fd p e rfl (by omega))
    (rc p e rfl (by omega)) (aux_sym_4077 p e rfl (by omega)) (aux_sym_8905 p e rfl (by omega)) nb (aux_sym_8571 D _ aux_sym_10991 e.aux_sym_7269).1 ψ ⟨_, _, _, _, _, _, aux_lem_23110 aux_sym_10762⟩
    (aux_sym_5076 p e rfl (by omega) r ψ N 𝔟 _ _ _ e1 e2 aux_sym_7858 st') aux_sym_4226 aux_sym_2362 Δ Δ' aux_sym_7089.1 aux_sym_3991.1 aux_sym_7211 ((aux_lem_14284 E aux_sym_6886 (aux_mem_lem_2341 x) pr.wn.1 w).aux_sym_7757 r.aux_sym_9569.1 h_step_7318)
    aux_sym_8407 f1 f2 aux_sym_5404 aux_sym_2616 aux_sym_9087 aux_sym_9157 t t' aux_sym_6979 (by
      have := aux_sym_8152 d1 d2
      have : c1 * p ^ N < c * p ^ N := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (aux_decl_168 (p := p)).pos N)
      have := Nat.mul_le_mul_left (c * p ^ N) (aux_decl_168 (p := p)).two_le
      rw [pow_succ, ← mul_assoc]; omega) mono mem hu hπ pd aux_sym_1878
  rwa [Nat.cast_mul, Nat.cast_pow] at this

end aux_sym_6671.aux_sym_4504.Y
