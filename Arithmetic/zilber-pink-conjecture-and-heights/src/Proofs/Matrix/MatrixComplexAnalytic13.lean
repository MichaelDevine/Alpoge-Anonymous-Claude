import Proofs.MvPolynomial.MvpolyMatrixComplex74
import Proofs.Matrix.MatrixComplexAnalyticLe
import Proofs.Matrix.MatrixDetComplex39
import Proofs.Derivation.DerivationMvpolyMatrix5

set_option autoImplicit false
noncomputable section
namespace AuxNs893.C.AuxNs1939
open aux_sym_9078 aux_sym_3620 aux_sym_3620.P aux_sym_3620.AuxNs931 Matrix Complex Filter Topology Finset
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
open aux_sym_2832 (aux_sym_10858 aux_sym_358 aux_sym_5578 aux_sym_3063)
open AuxNs6402 (aux_sym_6047 aux_sym_10453 listDef_44)
variable {g r : ℕ}

def aux_sym_1372 (o : Option (aux_sym_6959 r)) (j : Fin r) : ℝ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def aux_sym_10749 (k : Option (aux_sym_6959 r) × Bool) (T : aux_sym_3628 (g + r)) : aux_sym_2711 g := cond k.2 (aux_sym_5578 T *ᵥ aux_sym_192 k.1) 0
def aux_sym_8840 (k : Option (aux_sym_6959 r) × Bool) (T : aux_sym_3628 (g + r)) : ℂ := cond k.2 0 (aux_sym_192 k.1 ⬝ᵥ aux_sym_9191 T *ᵥ aux_sym_192 k.1)

theorem aux_eq_lem_7200 (o : Option (aux_sym_6959 r)) (j : Fin r) : aux_sym_192 o j = aux_sym_1372 o j := by
  cases o
  · rfl
  · simp only [aux_sym_192, aux_sym_1372, Option.elim]; split_ifs <;> rfl

theorem aux_sym_105 (o : Option (aux_sym_6959 r)) {a : Fin r → ℝ} {C : ℝ} (h0 : 0 ≤ C) (h : ∀ j, |a j| ≤ C) : |∑ j, a j * aux_sym_1372 o j| ≤ 2 * C := by
  rcases o with _ | p
  · simpa [aux_sym_1372] using h0
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun j => (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0)
    fun j _ => ?_).trans (by simp [sum_add_distrib, two_mul]))
  have := h j
  show |a j * (if j = p.1.1 ∨ j = p.1.2 then 1 else 0)| ≤ (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0
  split_ifs <;> first | (rw [mul_one]; linarith) | (rw [mul_zero, abs_zero]; linarith) | tauto

theorem box {T : aux_sym_3628 (g + r)} (h : aux_sym_8115 T) (k : Option (aux_sym_6959 r) × Bool) : ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
    (fun i => (aux_sym_10749 k T i).im) = (aux_sym_358 T).map im *ᵥ α ∧ (∀ i, |(aux_sym_10749 k T i).re| ≤ 2 * (g + 2) ^ 2) ∧
    |(aux_sym_8840 k T).re| ≤ 2 * (2 * (g + 2) ^ 2) := by
  obtain ⟨-, -, h1, α, h2, h3⟩ := h
  obtain ⟨o, _ | _⟩ := k
  · refine ⟨0, by simp, by simp [aux_sym_10749, funext_iff], fun i => by simp [aux_sym_10749, sq_nonneg], ?_⟩
    have := aux_sym_105 o (a := fun i => ∑ j, (aux_sym_9191 T i j).re * aux_sym_1372 o j) (by positivity) fun i => aux_sym_105 o (by positivity) fun j => h1 _ _
    simpa [aux_sym_8840, dotProduct, mulVec, aux_eq_lem_7200, mul_comm (aux_sym_1372 o _)] using this
  · refine ⟨α *ᵥ aux_sym_1372 o, fun j => (aux_sym_105 o (by norm_num) (h2 j)).trans (by norm_num), funext fun i => ?_, fun i => ?_,
      by simp [aux_sym_8840, sq_nonneg]⟩
    · rw [mulVec_mulVec, ← h3]
      simp [aux_sym_10749, dotProduct, mulVec, aux_eq_lem_7200]
    · simpa [aux_sym_10749, dotProduct, mulVec, aux_eq_lem_7200] using aux_sym_105 o (a := fun j => (aux_sym_5578 T i j).re) (by positivity) fun j => h1 _ _

theorem aux_sym_6436 (aux_sym_7063 : AuxNs3713) {T : aux_sym_3628 (g + r)} (h : aux_sym_8115 T) (k : Option (aux_sym_6959 r) × Bool) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(aux_sym_358 T i j).im| + 1 - (aux_sym_8840 k T).im / K ^ 2 ≤ l) :
    matrixDef_209 (sym (aux_sym_4565 (aux_sym_1184 (aux_sym_358 T)) ((K : ℂ)⁻¹ • aux_sym_10749 k T) (aux_sym_8840 k T / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, aux_sym_6438⟩ := box h k
  have aux_sym_4960 : sym (aux_sym_1184 (aux_sym_358 T)) = aux_sym_358 T := aux_eq_lem_13595 h.2.1.1
  have aux_sym_6713 : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (aux_sym_7063 g _ _ _ (K⁻¹ • α)).2 (aux_sym_4960.symm ▸ h.2.1) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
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

theorem of_complex_lem_419 (aux_sym_7063 : AuxNs3713) {X : Type} {P : (X → ℂ) → Prop} {τ : X → complexDef_360 g} {z : X → aux_sym_2711 g} {w : X → ℂ}
    (h1 : ∀ p, P fun x => τ x p) (h2 : ∀ i, P fun x => z x i) (h3 : P w) (p : aux_sym_6959 (g + 1)) :
    P fun x => aux_sym_4565 (τ x) (z x) (w x) p := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only [← aux_lem_19690 _ h]
  have k := fun x => (aux_sym_7063 g (τ x) (z x) (w x) 0).1
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [(k _).1]; exact h3
  · simp only [((k _).2 _).2.1]; exact h2 _
  · simp only [((k _).2 _).1]; exact h2 _
  · rename_i i j
    obtain ⟨p, hp⟩ := aux_eq_lem_2858 (g := g) i j
    simp only [((k _).2 _).2.2, hp]; exact h1 p

variable {I : Type} [Fintype I] [DecidableEq I] {L L' : List (aux_sym_6047 I)} {c b : ℕ}

theorem aux_lem_15865 {b' : ℕ} (h : aux_sym_6304 L c b) (hb : b ≤ b') : aux_sym_6304 L c b' := fun κ _ _ n e S H P h1 => h κ n e S H P (hb.trans h1)

theorem of_card_lem_62 (adj : auxDef_3765) (hb : 16 ≤ b) (h : aux_sym_6304 L c b) (hL : ∀ f ∈ L, aux_sym_10453 f) {ν : Type} [Fintype ν] (hν : Fintype.card ν ≤ b)
    {ψ : ν → aux_sym_10302 I} (hψ : ∀ a, auxDef_11768 (ψ a)) (hq : ∀ a, ∃ q q', aux_sym_5576 L b q ∧ aux_sym_5576 L b q' ∧ ∀ x, q' x ≠ 0 ∧ q' x * ψ a x = q x)
    (hE : Ext L ψ L') : aux_sym_6304 L' (c + 1) b := by
  choose q q' aux_sym_1323 aux_sym_1492 aux_sym_4257 using hq
  refine adj I L L' c b ν ψ (fun a k x => (if k = 1 then 1 else 0) * q' a x + (if k = 0 then -1 else 0) * q a x) hb h hL hν hψ
    (fun a k => aux_lem_8843 (of_complex_lem_898 _ (aux_sym_1492 a)) (of_complex_lem_898 _ (aux_sym_1323 a))) (fun a x => ?_) (fun a => dense_univ.mono fun x _ => ?_) hE
  · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range, if_pos (show 1 < b + 1 by omega),
      if_pos (show 0 < b + 1 by omega), pow_one, pow_zero, mul_one, (aux_sym_4257 a x).2, neg_mul, add_neg_cancel]
  · rw [Set.mem_setOf_eq, sum_eq_single 0 (fun k _ hk => by simp [hk]) fun hk => absurd (mem_range.2 (by omega)) hk]
    simpa using (aux_sym_4257 a x).1

theorem complex_deriv_eq_of_analytic_lem_7 {τ : (I → ℝ) → complexDef_360 g} {s : (I → ℝ) → aux_sym_2711 g} (h1 : ∀ p, auxDef_11768 fun x => τ x p) (h2 : ∀ k, auxDef_11768 fun x => s x k)
    {f : complexDef_360 g × aux_sym_2711 g → ℂ} (hf : ∀ x, AnalyticAt ℂ f (τ x, s x)) : (auxDef_11768 fun x => f (τ x, s x)) ∧ ∀ j,
      (derivDef_5 j fun x => f (τ x, s x)) = fun x => ∑ p, derivDef_5 j (fun x => τ x p) x * fderiv ℂ f (τ x, s x) (Pi.single p 1, 0) +
        ∑ k, derivDef_5 j (fun x => s x k) x * fderiv ℂ f (τ x, s x) (0, Pi.single k 1) := by
  have d1 := fun (k : ℕ) => contDiff_pi.2 fun p => h1 p k
  have d2 := fun (k : ℕ) => contDiff_pi.2 fun p => h2 p k
  refine ⟨fun k => contDiff_iff_contDiffAt.2 fun x => (((hf x).contDiffAt (n := k)).restrict_scalars ℝ).comp x
    ((d1 k).prodMk (d2 k)).contDiffAt, fun j => funext fun x => ?_⟩
  have e1 := (d1 1).differentiable (by simp) x
  have e2 := (d2 1).differentiable (by simp) x
  rw [derivDef_5, (complex_deriv_eq_lem_20 (T := fun x => (τ x, s x)) (hf x).differentiableAt (e1.prodMk e2) _).2, e1.fderiv_prodMk e2,
    fderiv_pi (differentiableAt_pi.1 e1), fderiv_pi (differentiableAt_pi.1 e2)]
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, ← map_add]
  refine congrArg _ (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) <;>
    simp [derivDef_5, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem complex_eq_lem_152 {w : aux_sym_10302 I} (h : auxDef_11768 w) : (auxDef_11768 fun x => ex (w x / 2)) ∧ ∀ j,
    (derivDef_5 j fun x => ex (w x / 2)) = fun x => Real.pi * Complex.I * (ex (w x / 2) * derivDef_5 j w x) := by
  refine ⟨fun k => (contDiff_const.mul ((h k).div_const 2)).cexp, fun j => funext fun x => ?_⟩
  have d := (((hasDerivAt_id' (w x)).div_const 2).const_mul (2 * Real.pi * Complex.I)).cexp
  rw [derivDef_5, (complex_deriv_eq_lem_20 (f := fun u => ex (u / 2)) d.differentiableAt ((h 1).differentiable (by simp) x) _).2,
    HasFDerivAt.fderiv (f := fun u => ex (u / 2)) d.hasFDerivAt]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, derivDef_5, ex]
  ring

theorem aux_sym_10951 {M R : ℕ} (aux_sym_1573 : aux_sym_3620.aux_sym_8606 (g + 1) M b) (hb : b ≤ R) (hr : g + r ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ r * r) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      (o + 1) * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + (o + 1) ≤ E 4 R := by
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
  have r1 : Le 0 R r := Le.aux_decl_256 (by omega)
  have aux_sym_9003 : Le 2 R (o + 1) := Le.add ((r1.mul r1).aux_sym_224 ho) Le.aux_sym_373
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.aux_decl_256 (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.aux_sym_373) (Le.aux_decl_256 m)) Le.aux_sym_373 : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).aux_sym_224 hn
  exact ⟨by omega, up (aux_sym_10407 hR (Le.mul Le.aux_sym_373 ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (aux_sym_10407 hR (((aux_sym_9003.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (aux_sym_9003.mono (k := 6))).mono)⟩

theorem deriv_lem_16 (aux_sym_7527 : convexComplexExpDef) (aux_sym_4847 : auxDef_13114) {M : ℕ} (hM : aux_sym_5128 g M) (d : aux_sym_5412 g M) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_6687 g) :
    DifferentiableAt ℝ (fun v => aux_sym_1403 M d (v, 0)) v := by
  have t : ∀ i : Option (Fin g), AuxNs790 (aux_sym_6281 i) := fun i => by cases i; exacts [complex_lem_246 aux_sym_7527, aux_lem_2488 aux_sym_7527 _]
  exact (((aux_lem_10128 aux_sym_7527 M d.1).aux_sym_5420 _ (aux_lem_23421 aux_sym_7527 (aux_lem_23421 aux_sym_7527 (t d.2.1) (t d.2.2)) (aux_lem_20040 aux_sym_7527 0)) _ (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589)).fun_div
    ((aux_lem_19156 aux_sym_7527 hM 0 0).aux_sym_5420 1 (complex_lem_246 aux_sym_7527) _ (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589)) (aux_ne_zero_lem_332 aux_sym_4847 hM aux_sym_6589 0)).differentiableAt.restrictScalars ℝ

theorem aux_lem_27503 (aux_sym_7527 : convexComplexExpDef) (aux_sym_1193 : auxDef_3595) (aux_sym_4847 : auxDef_13114) (adj : auxDef_3765) (cls : auxDef_6581) (h_step_3116 : mvpolyComplexNormDef_13) : auxDef_1422 := by
  intro aux_sym_1485 ch aux_sym_7063 nz coe aux_sym_1215 aux_sym_7138 lim g r M b R aux_sym_1573 hb hr
  classical
  have hM1 : aux_sym_5128 (g + 1) M := ⟨aux_sym_1573.low, dvd_trans ⟨16, rfl⟩ aux_sym_1573.dvd⟩
  have hM : aux_sym_5128 g M := ⟨(aux_lem_19385 3 (by omega)).trans aux_sym_1573.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, aux_sym_7625, aux_sym_1493⟩ := aux_sym_1485.2 _ M b aux_sym_1573
  obtain ⟨I, _, _, Y, aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990, h_step_31393⟩ := ch g r
  obtain ⟨ν, _, den, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := aux_sym_1215 g M hM
  have cs : ∀ n, Fintype.card (aux_sym_6959 n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := aux_sym_10951 aux_sym_1573 hb hr aux_sym_7167 (cs r)
  have aux_sym_7579 : 65536 ≤ R := aux_sym_1573.aux_sym_7269.mono hb
  have aux_sym_533 : g + 1 ≤ R := aux_sym_1573.aux_sym_1786.trans hb
  have aux_sym_2561 : M ≤ R := aux_sym_1573.le.1.trans hb
  have aux_sym_5734 : 65536 * R ≤ R * R := Nat.mul_le_mul_right R aux_sym_7579
  have aux_sym_7858 : E 3 b ≤ E 4 R := up (aux_le_lem_7464 3 hb)
  have aux_sym_755 : E 4 b ≤ E 4 R := aux_le_lem_7464 4 hb
  have aux_sym_8291 : E 4 R ≤ E 8 R := aux_le_lem_9176 (by norm_num) R
  have aux_sym_2016 : Fintype.card I ≤ 2 * (R * R) := aux_sym_2778.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left hr 2))
  generalize E 8 R = B' at aux_sym_8291 ⊢
  generalize E 4 R = B at aux_sym_6544 aux_sym_1186 aux_sym_7858 aux_sym_755 aux_sym_8291
  choose Φ cf hΦ using aux_sym_7138 g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have aux_sym_4960 : ∀ x, sym (aux_sym_1184 (aux_sym_358 (Y x))) = aux_sym_358 (Y x) := fun x => aux_eq_lem_13595 (h_step_20990 x).2.1.1
  have aux_sym_3555 : ∀ x, aux_sym_1184 (aux_sym_358 (Y x)) ∈ aux_sym_6687 g := fun x => aux_sym_1485.1 _ _ ((aux_sym_4960 x).symm ▸ (h_step_20990 x).2.1)
  have aux_sym_1282 : ∀ k x, (aux_sym_1184 (aux_sym_358 (Y x)), (2 * Real.pi * Complex.I) • aux_sym_10749 k (Y x)) ∈ aux_sym_5860 g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := box (h_step_20990 x) k; ⟨aux_sym_3555 x, nz g M hM _ (aux_sym_3555 x) _ α a1 ((aux_sym_4960 x).symm ▸ a2)⟩
  have aux_sym_3055 : ∀ p, aux_sym_5576 (finsetListDef I) (3 * g + 9) fun x => aux_sym_1184 (aux_sym_358 (Y x)) p := fun p => aux_sym_9215 _ _
  have aux_sym_2416 : ∀ (z : ℂ) k i, aux_sym_5576 (finsetListDef I) (3 * g + 9) fun x => (z • aux_sym_10749 k (Y x)) i := fun z k i => of_complex_lem_898 z (by
    obtain ⟨o, _ | _⟩ := k
    exacts [of_complex_lem_695 _ 0, sum_mem_of_finset_lem_13 univ fun j => aux_lem_32003 (aux_sym_9215 _ _) (of_complex_lem_695 0 (aux_sym_192 o j))])
  have aux_sym_9490 : ∀ k, aux_sym_5576 (finsetListDef I) (3 * g + 9) fun x => aux_sym_8840 k (Y x) := fun k => by
    obtain ⟨o, _ | _⟩ := k
    exacts [sum_mem_of_finset_lem_13 univ fun i => of_complex_lem_898 (aux_sym_192 o i) (sum_mem_of_finset_lem_13 univ fun j => aux_lem_32003 (aux_sym_9215 _ _) (of_complex_lem_695 0 (aux_sym_192 o j))), of_complex_lem_695 _ 0]
  have aux_sym_4648 : ∀ k, aux_sym_5576 (finsetListDef I) (3 * g + 9) fun x => aux_sym_8840 k (Y x) / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using of_complex_lem_898 ((K : ℂ) ^ 2)⁻¹ (aux_sym_9490 k)
  have pc := fun k a => complex_deriv_eq_of_analytic_lem_7 (fun p => (aux_lem_12079 h_step_3116 (aux_sym_3055 p) y2).1) (fun i => (aux_lem_12079 h_step_3116 (aux_sym_2416 _ k i) y2).1)
    fun x => (aux_sym_725 a).1 _ (aux_sym_1282 k x)
  have aux_sym_9551 := fun k => complex_eq_lem_152 (aux_lem_12079 h_step_3116 (aux_sym_9490 k) y2).1
  have hs := fun x k l h => aux_mem_lem_1557 aux_sym_7527 (aux_sym_1485.1 _ _ (aux_sym_6436 aux_sym_7063 (h_step_20990 x) k (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (h_step_3116 I (finsetListDef I) 0 0 0 0).2.2.2.2 _ fun (a : (Option (aux_sym_6959 r) × Bool) × aux_sym_5412 g M) x =>
    ex (aux_sym_8840 a.1 (Y x) / 2) * aux_sym_1403 M a.2 (aux_sym_1184 (aux_sym_358 (Y x)), (2 * Real.pi * Complex.I) • aux_sym_10749 a.1 (Y x))
  have s1 : ∀ a : (Option (aux_sym_6959 r) × Bool) × aux_sym_5412 g M, auxDef_11768 fun x =>
      ex (aux_sym_8840 a.1 (Y x) / 2) * aux_sym_1403 M a.2 (aux_sym_1184 (aux_sym_358 (Y x)), (2 * Real.pi * Complex.I) • aux_sym_10749 a.1 (Y x)) :=
    fun a k => ((aux_sym_9551 a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have aux_sym_5336 := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => aux_sym_4565 (aux_sym_1184 (aux_sym_358 (Y x))) ((K : ℂ)⁻¹ • aux_sym_10749 k (Y x)) (aux_sym_8840 k (Y x) / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * aux_sym_1403 M d (v, 0)) _
    (fun a p => Φ a.2 (aux_sym_4565 (aux_sym_1184 (aux_sym_358 (Y p.1))) ((K : ℂ)⁻¹ • aux_sym_10749 a.1 (Y p.1)) (aux_sym_8840 a.1 (Y p.1) / K ^ 2), p.2))
    (by omega) (aux_lem_15865 t2 aux_sym_7858) aux_sym_9222 (by omega) (by
      have := (cs r).trans (Nat.mul_le_mul (show r ≤ R by omega) (show r ≤ R by omega))
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; omega)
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
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(aux_sym_358 (Y x) i j).im| + 1 - (aux_sym_8840 k (Y x)).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((aux_lem_12079 h_step_3116 (aux_sym_9215 _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((aux_lem_12079 h_step_3116 (aux_sym_9490 k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨aux_sym_9739 _ (aux_sym_6436 aux_sym_7063 (h_step_20990 _) k hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, aux_sym_10146, aux_sym_10046⟩ := (h_step_3116 I (finsetListDef I) B 0 0 0).2.2.2.2 (Option (aux_sym_6959 r) × ((aux_sym_5412 g M ⊕ aux_sym_5412 g M) ⊕ ν) ⊕ Option (aux_sym_6959 r))
    (Sum.elim (fun a x => Sum.elim (aux_sym_1112 M) (fun a p => (den a p)⁻¹) a.2
      (aux_sym_1184 (aux_sym_358 (Y x)), (2 * Real.pi * Complex.I) • aux_sym_10749 (a.1, true) (Y x))) fun o x => ex (aux_sym_8840 (o, false) (Y x) / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, aux_sym_5576 L₁ 1 fun x => aux_sym_1112 M a (aux_sym_1184 (aux_sym_358 (Y x)), (2 * Real.pi * Complex.I) • aux_sym_10749 (o, true) (Y x)) := by
    rintro o (a | a)
    · simpa only [aux_sym_10749, aux_sym_8840, cond, smul_zero, show aux_sym_192 (r := r) none = 0 from rfl, zero_dotProduct, x0, one_mul, aux_sym_1112,
        Sum.elim_inl] using a3 ((none, false), a)
    · simpa only [aux_sym_8840, cond, x0, one_mul, aux_sym_1112, Sum.elim_inr] using a3 ((o, true), a)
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
        simp only [aux_sym_10749, cond, smul_zero, aux_sym_1403, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (complex_lem_246 aux_sym_7527) _ (aux_mem_lem_1557 aux_sym_7527 (aux_sym_3555 x)), Sum.elim_inr]
        rw [mul_comm, P.aux_sym_8380, div_self (aux_ne_zero_lem_332 aux_sym_4847 hM (aux_sym_3555 x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  obtain ⟨aux_sym_2312, hKc⟩ := cls I L₂ 14 B' (by omega) (by omega) (aux_lem_3265 (aux_sym_10046 (aux_lem_3265 y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show aux_sym_5576 L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (aux_sym_1112 M) (fun a p => (den a p)⁻¹) a.2)
          (aux_sym_1184 (aux_sym_358 (Y x)), (2 * Real.pi * Complex.I) • aux_sym_10749 (a.1, true) (Y x)) ξ by
        obtain ⟨P, p1, p2⟩ := (aux_sym_725 a.2).2 ξ
        rw [funext fun x => p2 _ (aux_sym_1282 (a.1, true) x)]
        exact (h_step_3116 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => aux_sym_10146 (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact aux_lem_31096 (aux_lem_8843 (sum_mem_of_finset_lem_13 _ fun p => aux_lem_32003 (aux_lem_26670 c2 ((aux_lem_12079 h_step_3116 (aux_sym_3055 p) y2).2 j)) (d _))
        (sum_mem_of_finset_lem_13 _ fun i => aux_lem_32003 (aux_lem_26670 c2 ((aux_lem_12079 h_step_3116 (aux_sym_2416 _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(aux_sym_9551 _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (aux_sym_9551 (o, false)).2 j]
      exact aux_lem_31096 (of_complex_lem_898 _ (aux_lem_32003 (aux_sym_10146 (.inr o)) (aux_lem_26670 c2 ((aux_lem_12079 h_step_3116 (aux_sym_9490 _) y2).2 j)))) (by omega))) aux_sym_8291) (aux_lem_15865 aux_sym_5555 aux_sym_8291)
  refine ⟨I, inferInstance, inferInstance, L₂, aux_sym_2312, Y, fun x => (P.aux_sym_8380 M (aux_sym_1184 (aux_sym_358 (Y x))))⁻¹, by omega, hKc,
    continuous_matrix fun i j => ((aux_lem_12079 h_step_3116 (aux_sym_9215 i j) y2).1 0).continuous, h_step_28263,
    fun x => ⟨⟨(h_step_20990 x).1, show aux_sym_358 (Y x) ∈ aux_sym_5808 g from aux_sym_4960 x ▸ aux_mem_lem_1557 aux_sym_7527 (aux_sym_3555 x)⟩, inv_ne_zero (aux_ne_zero_lem_332 aux_sym_4847 hM (aux_sym_3555 x) 0)⟩,
    h_step_31393 R (hM.1.trans aux_sym_2561), fun i j => aux_lem_31096 (aux_lem_26670 c2 (aux_sym_9215 i j)) (by omega), fun k => ?_⟩
  refine Eq.mp (congrArg _ (funext fun x => ?_))
    (aux_lem_31096 (aux_lem_32003 (aux_sym_10146 (.inr k.1)) (aux_sym_10146 (.inl (k.1, .inl (.inr (k.2, none, none)))))) (show 1 + 1 ≤ B' by omega))
  simp only [coe g r M _ k (h_step_20990 x).1, Sum.elim_inl, Sum.elim_inr, aux_sym_1112, aux_sym_1403, aux_sym_6281, Option.elim, one_mul, aux_sym_10749, aux_sym_8840, cond]
  ring

end AuxNs893.C.AuxNs1939
