import Proofs.Matrix.MatrixDetFinrank23
import Proofs.MvPolynomial.MvpolyMatrixDetLe48
import Proofs.MvPolynomial.MvpolyMatrixDet247

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex aux_sym_6671.Z.AuxNs34
open aux_sym_7836 (aux_sym_10647)
open W (aux_sym_816 aux_sym_8415 auxDef_194 AuxNs188 aux_sym_1830 AuxNs173 Le AuxNs21 AuxNs79 aux_sym_4529 AuxStruct121 aux_decl_190)
open aux_sym_10278 (AuxNs363)
open W.MvpolyPolyNs67 (aux_lem_9000)
open aux_sym_2639 (aux_sym_3340 logDef_29)
open aux_sym_6671.aux_sym_7188.T
variable {D₀ D : AuxStruct54} {S : aux_sym_10109} {n c : ℕ} {r : AuxStruct54 → ℕ → ℕ} {z : ∀ D M, aux_sym_3583 D.n ℝ → Fin (r D M) → ℂ}
theorem le_of_det_lem_8 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1771 : aux_sym_298.auxDef_11976) (s0 : auxDef_194 D₀) (_ : c ≤ aux_sym_6930) (kl : (aux_sym_9261 D₀.L ℤ).det.natAbs ≤ aux_sym_4729.A 6 aux_sym_6930)
    (aux_sym_9820 : aux_sym_4729.AuxNs301.complexDef_305 S D₀ ((aux_sym_4729.AuxNs301.aux_sym_5284 D₀ + 5) ^ c) aux_sym_6930 (z D₀ 3)) (h : aux_sym_4729.AuxNs301.auxDef_9451 S D₀ (n + D₀.n) c r z) : ∃ c ≤ aux_sym_4729.A 30 aux_sym_6930, aux_sym_4729.AuxNs301.auxDef_10854 S D₀ n c := by
  replace h := fun D ι X a b c d => h D ι X 3 a b c three_pos dvd_rfl d
  obtain ⟨c₀, -⟩ := aux_sym_1771 D₀
  have aux_sym_3389 := aux_lem_20818 (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) aux_sym_3389 (by omega)).1
  obtain ⟨ρ, d₀, k, _, aux_sym_9724, d0, -, aux_sym_5270, t0, -⟩ := aux_sym_9820 _ e0
  obtain ⟨b, _, hb⟩ : ∃ b ≤ aux_sym_6930, (aux_sym_6930 : ℝ) ≤ b := ⟨_, le_rfl, le_rfl⟩
  clear aux_sym_9820
  generalize (aux_sym_9261 D₀.L ℤ).det.natAbs = a at aux_sym_3389 e0 kl
  have : w₀ ≤ aux_sym_4729.A 9 aux_sym_6930 := (le_self_add.trans e0.pos.2.2.2.2).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  have aux_sym_9569 : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (aux_sym_6826 (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have aux_sym_2030 : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := aux_sym_9569 X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun D ι X s l aux_sym_10091 => ?_⟩
  obtain ⟨⟨w, e1, aux_sym_7014, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (aux_lem_22153 aux_sym_10091 (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (aux_lem_22153 aux_sym_3389 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, aux_lem_16158 e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (aux_sym_2030 X)), aux_sym_7014, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (aux_sym_2030 X)), fun N α h_step_26227 dα aux_sym_3759 => ?_⟩
  · have aux_sym_7933 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ a => ⟨of_complex_lem_932 a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (aux_sym_9569 X _ aux_sym_7933)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N aux_sym_3759
  obtain ⟨j, hj, t1, t2⟩ := h3 α (aux_lem_22153 h_step_26227 le_rfl (by omega)) dα
  have aux_sym_7933 := Real.log_natCast_nonneg N
  refine ⟨⟨h_step_26227.2.2.1, h_step_26227.2.2.2.1⟩, mul_pos p1 aux_sym_5270, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (aux_sym_10665.P.aux_sym_8271 c₀).2 (((((((aux_sym_10665.P.aux_sym_8271 c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ d0)
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ aux_sym_9724) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => aux_lem_11839 (of_complex_lem_32 (t1 i) t0 aux_sym_5270 z0.1) (le_trans ?_ (aux_sym_9569 X _ aux_sym_7933)) fun x _ => ?_⟩
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (aux_lem_28492 e0 q)
    have := (of_complex_lem_918 (t2 i) q).2 (.refl ℂ)
    rw [e, zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin (r D 3) → ℂ) = 0 from rfl, norm_zero, zero_pow p1.ne', mul_zero] at this
    exact mul_ne_zero d1 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
  · have : (w₂ : ℝ) ≤ ((X + (a + 3) : ℕ) + Real.log N + 2) ^ c := le_trans (by exact_mod_cast le_add_self.trans lw)
      (pow_le_pow_left₀ (a := ((X + (a + 3) : ℕ) : ℝ) + 2) (by positivity) (by linarith) c)
    generalize (((X + (a + 3) : ℕ) : ℝ) + Real.log N + 2) ^ c = T at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb w₂.cast_nonneg, mul_le_mul_of_nonneg_right this b.cast_nonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ w₀ + 1) (w₂.cast_nonneg.trans this)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
theorem le_of_det_lem_4 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1771 : aux_sym_298.auxDef_11976) (s0 : auxDef_194 D) (_ : c ≤ aux_sym_6930) (kl : (aux_sym_9261 D.L ℤ).det.natAbs ≤ aux_sym_4729.A 6 aux_sym_6930)
    (aux_sym_9820 : aux_sym_4729.AuxNs301.complexDef_305 S D ((aux_sym_4729.AuxNs301.aux_sym_5284 D + 5) ^ c) aux_sym_6930 (z D 3)) (h : aux_sym_4729.AuxNs301.auxDef_9451 S D (n + D.n) c r z) : ∃ c ≤ aux_sym_4729.A 30 aux_sym_6930, aux_sym_4729.AuxNs301.logDef_101 S D c := by
  obtain ⟨c₀, -⟩ := aux_sym_1771 D
  have aux_sym_3389 := aux_lem_20818 (D := D)
  obtain ⟨⟨w, e0, -⟩, h3⟩ := h D 1 _ 3 s0 (by omega) aux_sym_3389 three_pos dvd_rfl (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D 1 3 s0 aux_sym_3389 three_pos dvd_rfl (by omega)
  obtain ⟨ρ, d₀, k, _, aux_sym_9724, d0, aux_sym_9322, aux_sym_5270, t0⟩ := aux_sym_9820 w e0
  obtain ⟨-, -, -, aux_sym_6643, aux_sym_7933⟩ := e0.pos
  obtain ⟨ρ₁, e1⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w₂) p1
  have : w ≤ aux_sym_4729.A 9 aux_sym_6930 := (le_self_add.trans aux_sym_7933).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  have : w₁ ≤ aux_sym_4729.A 9 aux_sym_6930 := (le_self_add.trans lw).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  have : w₂ ≤ aux_sym_4729.A 9 aux_sym_6930 := (le_add_self.trans lw).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  have kw := mul_pos aux_sym_5270 aux_sym_6643
  refine ⟨(k + w + (w * w₁ + k * w * w₂)) * ((w₁ + w₂ + (w + k * w)) * (w * aux_sym_6930 + 1)) + (w + w * w₁ * k + k * w * w₂ * w) +
    ((aux_sym_9261 D.L ℤ).det.natAbs + 3 + 1) * c, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, w, w * w₁ * k, k * w * w₂ * w, aux_sym_6643, by positivity, by positivity,
    le_add_self.trans le_self_add, fun N aux_sym_3759 => ?_⟩
  obtain ⟨d, d1, aux_sym_2809, h3⟩ := h3 N aux_sym_3759
  have l1 := Real.log_natCast_nonneg N
  have f := aux_sym_6826 (t := Real.log N + 2) (by linarith) ((aux_sym_9261 D.L ℤ).det.natAbs + 3) ((k + w + (w * w₁ + k * w * w₂)) *
    ((w₁ + w₂ + (w + k * w)) * (w * aux_sym_6930 + 1)) + (w + w * w₁ * k + k * w * w₂ * w)) c
  rw [add_assoc _ (Real.log N), add_comm _ (Real.log N + 2)] at aux_sym_2809 h3
  have u : 1 ≤ (Real.log N + 2 + ((aux_sym_9261 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c := one_le_pow₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _))
  generalize (Real.log N + 2 + ((aux_sym_9261 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c = T at f aux_sym_2809 h3 u
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (w * aux_sym_6930 + 1) * T := ⟨_, rfl⟩
  have aux_sym_3055 : (1 : ℝ) ≤ w := Nat.one_le_cast.2 aux_sym_6643
  have aux_sym_7579 : (aux_sym_6930 : ℝ) ≤ w * aux_sym_6930 := le_mul_of_one_le_left aux_sym_6930.cast_nonneg aux_sym_3055
  have aux_sym_10729 : (w * aux_sym_6930 : ℝ) ≤ B := hB ▸ (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) u)
  have aux_sym_7296 : T ≤ B := hB ▸ le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_left (by positivity))
  have aux_sym_9577 : 0 ≤ B := by linarith
  have aux_sym_1455 : (aux_sym_6930 : ℝ) ≤ (w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B := (aux_sym_7579.trans aux_sym_10729).trans (le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_left aux_sym_9577 (Nat.one_le_cast.2 (by omega))))
  have aux_sym_7014 := W.aux_sym_3091.mono (W.aux_sym_3091.pow aux_sym_9322 w) aux_sym_10729
  have aux_sym_619 := W.aux_sym_3091.mono aux_sym_2809 aux_sym_7296
  have aux_sym_2634 := W.aux_sym_3091.mul (W.aux_sym_3091.pow aux_sym_7014 (w₁ + w₂)) (W.aux_sym_3091.pow aux_sym_619 (w + k * w))
  have aux_sym_6603 := W.aux_sym_3091.mono aux_sym_9322 aux_sym_1455
  replace f := le_trans (a := (k + w : ℕ) * ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B) + (w * w₁ + k * w * w₂ : ℕ) *
    ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B)) (by
      rw [Nat.cast_add (_ * _) (w + _ + _), add_assoc, add_mul]
      exact le_add_of_le_of_nonneg (le_of_eq (by rw [hB]; push_cast; ring)) (by positivity)) f
  refine ⟨_, mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ d0)) (pow_ne_zero _ d1))) (pow_ne_zero _ d0),
    W.aux_sym_3091.mono (W.aux_sym_3091.mul (W.aux_sym_3091.pow aux_sym_2634 _) (W.aux_sym_3091.pow aux_sym_6603 _)) f, fun α b dα => ?_⟩
  obtain ⟨j, hj, t⟩ := h3 α b dα
  have t1 : AuxNs21 D.X B (d₀ ^ w) w (k * w) (fun y i => (S.C D).θ 3 (aux_sym_816 α y) i ^ w) fun y => ρ • z D 3 (aux_sym_816 α y) :=
    ⟨fun i => aux_lem_11839 (of_complex_lem_287 (aux_lem_9000 _ _ Unit _ _ 0 _ _ _ _ 0 aux_sym_6643 (t0.2 i)).2.2.1 b.2.2.2.1) aux_sym_10729 fun _ _ => (mul_pow _ _ _).symm,
      fun i => aux_lem_11839 (of_complex_lem_287 (aux_lem_9000 _ _ Unit _ _ 0 _ _ _ _ 0 aux_sym_6643 (t0.1 i)).2.1 b.2.2.2.1) aux_sym_10729 fun _ _ => by rw [mul_pow, pow_mul]⟩
  have t2 := of_complex_lem_393 t1 (σ := fun y => (ρ₁ / ρ * j y) ^ k) (τ := fun y => ρ₁ / ρ * j y) fun _ => (pow_mul _ _ _).symm
  rw [show (fun y => (ρ₁ / ρ * j y) • ρ • z D 3 (aux_sym_816 α y)) = fun y => ρ₁ • j y • z D 3 (aux_sym_816 α y) from funext fun y => by
    rw [smul_smul, smul_smul, mul_right_comm, div_mul_cancel₀ _ aux_sym_9724]] at t2
  exact ⟨_, (aux_sym_10665.P.aux_sym_8271 c₀).2 ((((aux_sym_10665.P.aux_sym_8271 c₀).1 hj).const_mul (ρ₁ / ρ)).pow k), aux_lem_26406 (aux_lem_2711 (aux_lem_2711 t2
    (of_complex_lem_393 (aux_lem_26406 t aux_sym_7296) (σ := fun _ => ρ₁) (τ := fun _ => ρ) fun _ => e1) aux_sym_7014 aux_sym_619 aux_sym_6643 kw p1 p2) (aux_lem_26406 t0 aux_sym_1455) aux_sym_2634 aux_sym_6603
      (mul_pos aux_sym_6643 p1) (mul_pos kw p2) aux_sym_5270 aux_sym_6643) f⟩
theorem aux_lem_22684 (h : aux_sym_4729.AuxNs301.logDef_101 S D c) : aux_sym_4729.AuxNs301.auxDef_12875 S D (c + (0 + 1) * c) := fun y q η α N aux_sym_5940 p hm aux_sym_9054 => by
  obtain ⟨e, w, w', e0, aux_sym_6643, -, l, h⟩ := h
  obtain ⟨d, d0, -, h⟩ := h N aux_sym_9054.1
  have dα := aux_lem_13046 aux_sym_9054.1 (aux_iff_lem_142.1 aux_sym_9054).2.2.1
  obtain ⟨j, -, t⟩ := h α (det_lem_10 (aux_lem_12688 hm aux_sym_9054.2.1) aux_sym_9054.1 dα) dα
  have aux_sym_7933 := Real.log_natCast_nonneg N
  obtain ⟨n0, s, s0, hs⟩ := aux_lem_25240 t d0 aux_sym_6643 (by positivity) q p
  obtain ⟨τ, a⟩ := IsAlgClosed.exists_pow_nat_eq (s * j y) e0
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 n0
  refine ⟨(aux_sym_5404 _).model.ne _ (hm.2 y q), τ, ne_zero_pow e0.ne' (a.trans_ne (mul_ne_zero s0 (left_ne_zero_of_mul n1))), fun i =>
    aux_lem_31490 e0 (by positivity) ?_⟩
  rw [mul_pow, a, mul_assoc]
  refine W.aux_sym_3091.mono (hs i) (le_trans ?_ (aux_sym_6826 (by linarith) 0 c c))
  rw [Nat.cast_zero, add_zero, add_one_mul, add_comm]
  exact add_le_add (mul_le_mul (Nat.cast_le.2 (by omega)) (le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))) aux_sym_5940
    c.cast_nonneg) (pow_le_pow_left₀ (by linarith) (by linarith) c)
theorem _root_.aux_sym_4729.AuxNs301.aux_sym_6602 (aux_sym_1771 : aux_sym_298.auxDef_11976) (S : aux_sym_10109) : aux_sym_4729.AuxNs301.aux_sym_3252 S := by
  rintro D n aux_sym_6930 ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ aux_sym_8675 sz ⟨c, l, r, z, h, aux_sym_9820⟩
  have k := le_of_det_lem_4 aux_sym_8675 aux_sym_1771 s0 l (aux_sym_4729.AuxNs4961.det_le_lem_20 aux_sym_8675 sz) aux_sym_9820 h
  exact ⟨le_of_det_lem_8 aux_sym_8675 aux_sym_1771 s0 l (aux_sym_4729.AuxNs4961.det_le_lem_20 aux_sym_8675 sz) aux_sym_9820 h, k, k.elim fun c ⟨_, a⟩ => ⟨_, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, aux_lem_22684 a⟩⟩
end aux_sym_6671.aux_sym_6966.Q
