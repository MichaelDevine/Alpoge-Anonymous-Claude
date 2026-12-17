import Proofs.Matrix.MatrixComplexAnalytic13

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs4969
open AuxNs893 AuxNs893.C aux_sym_9078 aux_sym_3620 aux_sym_3620.P aux_sym_3620.AuxNs931 Matrix Complex Filter Topology Finset
open AuxNs893.C.AuxNs1939 hiding aux_sym_6436 aux_sym_10951
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
open AuxNs6402 (aux_sym_6047 aux_sym_10453 listDef_44)
variable {g : ℕ}

def Box (τ : aux_sym_3628 g) (z : aux_sym_2711 g) (w : ℂ) : Prop := ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
  (fun i => (z i).im) = τ.map im *ᵥ α ∧ (∀ i, |(z i).re| ≤ 2 * (g + 2) ^ 2) ∧ |w.re| ≤ 2 * (2 * (g + 2) ^ 2)

theorem aux_sym_6436 (aux_sym_7063 : AuxNs3713) {τ : aux_sym_3628 g} (h : matrixDef_209 τ) {z : aux_sym_2711 g} {w : ℂ} (aux_sym_3409 : Box τ z w) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(τ i j).im| + 1 - w.im / K ^ 2 ≤ l) : matrixDef_209 (sym (aux_sym_4565 (aux_sym_1184 τ) ((K : ℂ)⁻¹ • z) (w / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, aux_sym_6438⟩ := aux_sym_3409
  have aux_sym_4960 : sym (aux_sym_1184 τ) = τ := aux_eq_lem_13595 h.1
  have aux_sym_6713 : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (aux_sym_7063 g _ _ _ (K⁻¹ • α)).2 (aux_sym_4960.symm ▸ h) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 K0), inv_mul_le_iff₀ K0]
    nlinarith [a3 i]
  · rw [← ofReal_pow, add_re, div_ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_div, abs_of_pos (pow_pos K0 2),
      div_le_iff₀ (pow_pos K0 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by nlinarith) K0.le]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 K0), mul_left_comm, inv_mul_le_iff₀ K0]
    nlinarith [mul_le_mul_of_nonneg_left (a1 i) (show (0 : ℝ) ≤ g + 1 by positivity)]
  · rw [aux_sym_4960, mulVec_smul, ← a2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← ofReal_inv, im_ofReal_mul, smul_eq_mul]
  · rw [← ofReal_pow, add_im, div_ofReal_im, mul_I_im, ofReal_re]
    simp only [aux_sym_6666, aux_sym_4960]
    linarith

theorem aux_sym_10951 {M R b : ℕ} (aux_sym_1573 : aux_sym_3620.aux_sym_8606 (g + 1) M b) (hb : b ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ R * R + 1) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      o * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + o ≤ E 4 R := by
  have hR : aux_sym_6058 R := aux_sym_1573.aux_sym_7269.mono hb
  have h1 : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 + (g + 2) * 2) ≤ aux_sym_8248 2 (g + 1 + 8) := Nat.pow_le_pow_right two_pos (by
    show _ ≤ 2 ^ (g + 2 + 7); rw [pow_add 2 (g + 2)]; omega)
  have h3 := (aux_le_lem_2757 (show 2 ≤ 3 by norm_num) (g + 1 + 8)).trans aux_sym_1573.low
  have h4 := Nat.pow_lt_pow_left h1 two_ne_zero
  rw [pow_add, pow_mul] at h2
  have m : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (aux_sym_1573.le.2.trans hb)
  have a : ∀ j, Le j R R := fun _ => Le.aux_decl_256 le_rfl
  have g1 : Le 0 R (g + 1) := Le.aux_decl_256 (aux_sym_1573.aux_sym_1786.trans hb)
  have aux_sym_9003 : Le 2 R o := (Le.add ((a 0).mul (a 0)) Le.aux_sym_373 : Le 2 R (R * R + 1)).aux_sym_224 ho
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.aux_decl_256 (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.aux_sym_373) (Le.aux_decl_256 m)) Le.aux_sym_373 : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).aux_sym_224 hn
  exact ⟨by omega, up (aux_sym_10407 hR (Le.mul Le.aux_sym_373 ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (aux_sym_10407 hR (((aux_sym_9003.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (aux_sym_9003.mono (k := 6))).mono)⟩

theorem gen (aux_sym_7527 : convexComplexExpDef) (aux_sym_1193 : auxDef_3595) (aux_sym_4847 : auxDef_13114) (adj : auxDef_3765) (h_step_3116 : mvpolyComplexNormDef_13) (aux_sym_1485 : derivCardListDef) (aux_sym_7063 : AuxNs3713) (nz : aux_sym_1148) (aux_sym_1215 : AuxNs6113) (aux_sym_7138 : AuxNs3054)
    (lim : AuxNs5132) {M b R : ℕ} (aux_sym_1573 : aux_sym_3620.aux_sym_8606 (g + 1) M b) (hb : b ≤ R) {I N : Type} [Fintype I] [DecidableEq I] [Fintype N]
    (aux_sym_2016 : Fintype.card I ≤ 9 * (R * R)) (cN : Fintype.card N ≤ R * R + 1) (y2 : listDef_44 4 (finsetListDef I)) {τ : (I → ℝ) → aux_sym_3628 g}
    {Z : N × Bool → (I → ℝ) → aux_sym_2711 g} {U : N × Bool → aux_sym_10302 I} (aux_sym_9215 : ∀ i j, aux_sym_5576 (finsetListDef I) (3 * g + 9) fun x => τ x i j)
    (aux_sym_6603 : ∀ k i, aux_sym_5576 (finsetListDef I) (3 * g + 9) fun x => Z k x i) (aux_sym_9490 : ∀ k, aux_sym_5576 (finsetListDef I) (3 * g + 9) fun x => U k x) (h_step_20990 : ∀ x, matrixDef_209 (τ x))
    (aux_sym_3409 : ∀ k x, Box (τ x) (Z k x) (U k x)) (z0 : ∀ o x, Z (o, false) x = 0) (h_step_10051 : ∀ o x, U (o, true) x = 0) (p0 : N)
    (u0 : ∀ x, U (p0, false) x = 0) : ∃ L₂, (∀ u ∈ finsetListDef I, u ∈ L₂) ∧ listDef_44 (E 4 R) L₂ ∧ aux_sym_6304 L₂ 14 (E 4 R) ∧ (∀ x, aux_sym_1184 (τ x) ∈ aux_sym_6687 g) ∧
      (∀ o a, aux_sym_5576 L₂ 1 fun x => aux_sym_1403 M a (aux_sym_1184 (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x)) ∧
        ∀ o, aux_sym_5576 L₂ 1 fun x => ex (U (o, false) x / 2) := by
  classical
  have hM1 : aux_sym_5128 (g + 1) M := ⟨aux_sym_1573.low, dvd_trans ⟨16, rfl⟩ aux_sym_1573.dvd⟩
  have hM : aux_sym_5128 g M := ⟨(aux_lem_19385 3 (by omega)).trans aux_sym_1573.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, aux_sym_7625, aux_sym_1493⟩ := aux_sym_1485.2 _ M b aux_sym_1573
  obtain ⟨ν, _, den, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := aux_sym_1215 g M hM
  have cs : ∀ n, Fintype.card (aux_sym_6959 n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := aux_sym_10951 aux_sym_1573 hb aux_sym_7167 cN
  have aux_sym_7579 : 65536 ≤ R := aux_sym_1573.aux_sym_7269.mono hb
  have aux_sym_533 : g + 1 ≤ R := aux_sym_1573.aux_sym_1786.trans hb
  have aux_sym_2561 : M ≤ R := aux_sym_1573.le.1.trans hb
  have aux_sym_5734 : 65536 * R ≤ R * R := Nat.mul_le_mul_right R aux_sym_7579
  have aux_sym_7858 : E 3 b ≤ E 4 R := up (aux_le_lem_7464 3 hb)
  have aux_sym_755 : E 4 b ≤ E 4 R := aux_le_lem_7464 4 hb
  generalize E 4 R = B at aux_sym_6544 aux_sym_1186 aux_sym_7858 aux_sym_755 ⊢
  choose Φ cf hΦ using aux_sym_7138 g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have aux_sym_4960 : ∀ x, sym (aux_sym_1184 (τ x)) = τ x := fun x => aux_eq_lem_13595 (h_step_20990 x).1
  have aux_sym_3555 : ∀ x, aux_sym_1184 (τ x) ∈ aux_sym_6687 g := fun x => aux_sym_1485.1 _ _ ((aux_sym_4960 x).symm ▸ h_step_20990 x)
  have aux_sym_1282 : ∀ k x, (aux_sym_1184 (τ x), (2 * Real.pi * Complex.I) • Z k x) ∈ aux_sym_5860 g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := aux_sym_3409 k x; ⟨aux_sym_3555 x, nz g M hM _ (aux_sym_3555 x) _ α a1 ((aux_sym_4960 x).symm ▸ a2)⟩
  have aux_sym_3055 : ∀ p, aux_sym_5576 (finsetListDef I) (3 * g + 9) fun x => aux_sym_1184 (τ x) p := fun p => aux_sym_9215 _ _
  have aux_sym_2416 : ∀ (z : ℂ) k i, aux_sym_5576 (finsetListDef I) (3 * g + 9) fun x => (z • Z k x) i := fun z k i => of_complex_lem_898 z (aux_sym_6603 k i)
  have aux_sym_4648 : ∀ k, aux_sym_5576 (finsetListDef I) (3 * g + 9) fun x => U k x / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using of_complex_lem_898 ((K : ℂ) ^ 2)⁻¹ (aux_sym_9490 k)
  have pc := fun k a => complex_deriv_eq_of_analytic_lem_7 (fun p => (aux_lem_12079 h_step_3116 (aux_sym_3055 p) y2).1) (fun i => (aux_lem_12079 h_step_3116 (aux_sym_2416 _ k i) y2).1)
    fun x => (aux_sym_725 a).1 _ (aux_sym_1282 k x)
  have aux_sym_9551 := fun k => complex_eq_lem_152 (aux_lem_12079 h_step_3116 (aux_sym_9490 k) y2).1
  have hs := fun x k l h => aux_mem_lem_1557 aux_sym_7527 (aux_sym_1485.1 _ _ (aux_sym_6436 aux_sym_7063 (h_step_20990 x) (aux_sym_3409 k x) (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (h_step_3116 I (finsetListDef I) 0 0 0 0).2.2.2.2 _ fun (a : (N × Bool) × aux_sym_5412 g M) x =>
    ex (U a.1 x / 2) * aux_sym_1403 M a.2 (aux_sym_1184 (τ x), (2 * Real.pi * Complex.I) • Z a.1 x)
  have s1 : ∀ a : (N × Bool) × aux_sym_5412 g M, auxDef_11768 fun x =>
      ex (U a.1 x / 2) * aux_sym_1403 M a.2 (aux_sym_1184 (τ x), (2 * Real.pi * Complex.I) • Z a.1 x) :=
    fun a k => ((aux_sym_9551 a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have aux_sym_5336 := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => aux_sym_4565 (aux_sym_1184 (τ x)) ((K : ℂ)⁻¹ • Z k x) (U k x / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * aux_sym_1403 M d (v, 0)) _
    (fun a p => Φ a.2 (aux_sym_4565 (aux_sym_1184 (τ p.1)) ((K : ℂ)⁻¹ • Z a.1 p.1) (U a.1 p.1 / K ^ 2), p.2))
    (by omega) (aux_lem_15865 t2 aux_sym_7858) aux_sym_9222 (by omega) (by
      simp only [Fintype.card_prod, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul aux_sym_533 aux_sym_533); omega) t1 (fun p => aux_lem_31096 (aux_sym_7625 p) aux_sym_7858) (fun t => (aux_sym_8421 t).2)
    (fun q k p => aux_lem_31096 (of_complex_lem_419 aux_sym_7063 aux_sym_3055 (aux_sym_2416 _ k) (aux_lem_8843 (aux_sym_4648 k) (of_complex_lem_695 _ _)) p) (by omega))
    (fun q a => ⟨of_complex_lem_898 _ (sum_mem_of_finset_lem_13 _ fun d => of_complex_lem_898 _ (aux_lem_31096 (aux_sym_1493 d) aux_sym_755)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (deriv_lem_16 aux_sym_7527 aux_sym_4847 hM1 d (aux_sym_8421 t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, aux_sym_8753⟩ := (hΦ a.2 _ _ _).1 (aux_sym_3555 x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (aux_lem_12079 h_step_3116 (of_complex_lem_419 aux_sym_7063 aux_sym_3055 (aux_sym_2416 _ a.1) (aux_sym_4648 a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, aux_sym_8753.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(τ x i j).im| + 1 - (U k x).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((aux_lem_12079 h_step_3116 (aux_sym_9215 _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((aux_lem_12079 h_step_3116 (aux_sym_9490 k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨aux_sym_9739 _ (aux_sym_6436 aux_sym_7063 (h_step_20990 _) (aux_sym_3409 k _) hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, aux_sym_10146, aux_sym_10046⟩ := (h_step_3116 I (finsetListDef I) B 0 0 0).2.2.2.2 (N × ((aux_sym_5412 g M ⊕ aux_sym_5412 g M) ⊕ ν) ⊕ N)
    (Sum.elim (fun a x => Sum.elim (aux_sym_1112 M) (fun a p => (den a p)⁻¹) a.2
      (aux_sym_1184 (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x)) fun o x => ex (U (o, false) x / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, aux_sym_5576 L₁ 1 fun x => aux_sym_1112 M a (aux_sym_1184 (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x) := by
    rintro o (a | a)
    · simpa only [z0, u0, smul_zero, x0, one_mul, aux_sym_1112,
        Sum.elim_inl] using a3 ((p0, false), a)
    · simpa only [h_step_10051, x0, one_mul, aux_sym_1112, Sum.elim_inr] using a3 ((o, true), a)
  have aux_sym_5555 := of_card_lem_62 adj (by omega) aux_sym_5336 (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using aux_sym_1186)
    (by
      rintro (a | o)
      exacts [(pc _ _).1, (aux_sym_9551 _).1])
    (by
      rintro (⟨o, a | a⟩ | o)
      · exact ⟨_, _, aux_lem_31096 (m1 o a) (by omega), of_complex_lem_695 _ 1, fun x => ⟨one_ne_zero, one_mul _⟩⟩
      · obtain ⟨⟨P, p1, p2⟩, aux_sym_838⟩ := aux_sym_4350 a
        exact ⟨_, _, of_complex_lem_695 _ 1, aux_lem_31096 ((h_step_3116 I L₁ 1 _ 0 0).2.2.2.1 _ _ P (m1 o) p1) (by omega), fun x => by
          rw [← p2 _ (aux_sym_1282 _ x)]; exact ⟨aux_sym_838 _ (aux_sym_1282 _ x), mul_inv_cancel₀ (aux_sym_838 _ (aux_sym_1282 _ x))⟩⟩
      · obtain ⟨z, -, hz⟩ := aux_sym_1193 g M 0 0 hM.aux_sym_233 hM.aux_sym_105
        refine ⟨_, _, aux_lem_31096 (sum_mem_of_finset_lem_13 univ fun d => of_complex_lem_898 (z d) (a3 ((o, false), d, none, none))) (by omega), of_complex_lem_695 _ 1,
          fun x => ⟨one_ne_zero, ?_⟩⟩
        have e : (fun u : aux_sym_2711 g => aux_sym_6281 none u * aux_sym_6281 none u * aux_sym_3994 0 u) = 1 := funext fun u => by simp [aux_sym_6281, aux_sym_3994]
        simp only [z0, smul_zero, aux_sym_1403, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (complex_lem_246 aux_sym_7527) _ (aux_mem_lem_1557 aux_sym_7527 (aux_sym_3555 x)), Sum.elim_inr]
        rw [mul_comm, P.aux_sym_8380, div_self (aux_ne_zero_lem_332 aux_sym_4847 hM (aux_sym_3555 x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  exact ⟨L₂, c2, (aux_sym_10046 (aux_lem_3265 y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show aux_sym_5576 L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (aux_sym_1112 M) (fun a p => (den a p)⁻¹) a.2)
          (aux_sym_1184 (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x) ξ by
        obtain ⟨P, p1, p2⟩ := (aux_sym_725 a.2).2 ξ
        rw [funext fun x => p2 _ (aux_sym_1282 (a.1, true) x)]
        exact (h_step_3116 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => aux_sym_10146 (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact aux_lem_31096 (aux_lem_8843 (sum_mem_of_finset_lem_13 _ fun p => aux_lem_32003 (aux_lem_26670 c2 ((aux_lem_12079 h_step_3116 (aux_sym_3055 p) y2).2 j)) (d _))
        (sum_mem_of_finset_lem_13 _ fun i => aux_lem_32003 (aux_lem_26670 c2 ((aux_lem_12079 h_step_3116 (aux_sym_2416 _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(aux_sym_9551 _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (aux_sym_9551 (o, false)).2 j]
      exact aux_lem_31096 (of_complex_lem_898 _ (aux_lem_32003 (aux_sym_10146 (.inr o)) (aux_lem_26670 c2 ((aux_lem_12079 h_step_3116 (aux_sym_9490 _) y2).2 j)))) (by omega))), aux_sym_5555, aux_sym_3555,
    fun o a => aux_sym_10146 (.inl (o, .inl (.inr a))), fun o => aux_sym_10146 (.inr o)⟩

end AuxNs5875.AuxNs4969
