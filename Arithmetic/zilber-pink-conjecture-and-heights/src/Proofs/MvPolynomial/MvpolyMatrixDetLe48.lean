import Proofs.Matrix.MatrixDetSubmodule59
import Proofs.Derivation.DerivationMvpolyMatrix81
import Proofs.Convex.ConvexDerivationMvpoly
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex aux_sym_6671.Z.AuxNs34
open aux_sym_7836 (aux_sym_10647)
open W (aux_sym_816 aux_sym_8415 auxDef_194 AuxNs188 aux_sym_1830 AuxNs173 Le AuxNs21 AuxNs79 aux_sym_4529 AuxStruct121 aux_decl_190)
open aux_sym_10278 (AuxNs363)
open W.MvpolyPolyNs67 (aux_lem_9000)
open aux_sym_2639 (aux_sym_3340 logDef_29)
variable {D₀ D : AuxStruct54} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

variable (S : aux_sym_10109) (R : ∀ D : AuxStruct54, ℕ → (aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ) → MvPolynomial (Fin (aux_decl_190 D + 1)) ℂ → Prop)
theorem complex_log_le_lem_5 (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_9820 : auxDef_7219) (cr : AuxNs363 D₀) (al : aux_sym_9507 (S.C D₀)) (h : ∀ n, ∃ (c : ℕ) (r : AuxStruct54 → ℕ → ℕ)
    (z : ∀ D M, aux_sym_3583 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → 3 ≤ X →
    (∃ w, AuxNs79 D 3 w (z D 3) ((X + 2) ^ c) ∧ aux_sym_4529 D 3 w ((S.C D).θ 3) (z D 3) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
      ∃ s 𝔇, AuxStruct121 D (z D 3) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
    ∀ D' ι' M', auxDef_194 D' → aux_sym_8415 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
      ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ aux_sym_1830 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, aux_sym_8415 D' D α N X → (∀ i k, (α i k).den ∣ N) →
        ∃ j, D'.aux_sym_8435 j ∧ AuxNs21 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D 3 (aux_sym_816 α y)) (z D' M')) (n : ℕ) :
    ∃ c : ℕ, ∀ D ι (X : ℕ), auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X →
      ∃ (r w : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), AuxNs79 D 3 w z ((X + 2) ^ c) ∧ aux_sym_4529 D 3 w ((S.C D).θ 3) z ∧
        (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AuxStruct121 D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
        ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, aux_sym_8415 D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
          aux_sym_5800 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c) := by
  obtain ⟨c, r, z, h⟩ := h (n + D₀.n)
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨c₀, -⟩ := aux_sym_1771 D₀
  have aux_sym_3389 := aux_lem_20818 (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) aux_sym_3389 (by omega)).1
  obtain ⟨ρ, d₀, k, B₀, aux_sym_9724, d0, aux_sym_5270, t0, -⟩ := aux_sym_9820 D₀ _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  generalize (aux_sym_9261 D₀.L ℤ).det.natAbs = a at aux_sym_3389 e0
  have aux_sym_9569 : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (aux_sym_6826 (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have aux_sym_2030 : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := aux_sym_9569 X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, fun D ι X s l aux_sym_10091 => ?_⟩
  obtain ⟨⟨w, e1, aux_sym_7014, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (aux_lem_22153 aux_sym_10091 (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (aux_lem_22153 aux_sym_3389 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, aux_lem_16158 e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (aux_sym_2030 X)), aux_sym_7014, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (aux_sym_2030 X)), fun N α h_step_26227 dα aux_sym_3759 => ?_⟩
  · have aux_sym_7933 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ a => ⟨of_complex_lem_932 a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (aux_sym_9569 X _ aux_sym_7933)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N aux_sym_3759
  obtain ⟨j, hj, t1, t2⟩ := h3 α (aux_lem_22153 h_step_26227 le_rfl (by omega)) dα
  have aux_sym_7933 := Real.log_natCast_nonneg N
  refine ⟨⟨h_step_26227.2.2.1, h_step_26227.2.2.2.1⟩, mul_pos p1 aux_sym_5270, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (aux_sym_10665.P.aux_sym_8271 c₀).2 (((((((aux_sym_10665.P.aux_sym_8271 c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d0.ne'))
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

theorem aux_lem_25179 (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_9820 : auxDef_7219) (h : aux_sym_7188.complexLogFinsetDef_2 S) : aux_sym_9728.aux_sym_3252 S := fun D₀ cr al n =>
  (complex_log_le_lem_5 S (fun D w s 𝔇 => ∃ β h, aux_sym_9728.aux_sym_9497 D 3 w s 𝔇 β h) aux_sym_1771 aux_sym_9820 cr al (fun n => (h D₀ cr n).imp fun _ => .imp fun _ => .imp
    fun _ h D ι X a b c d => (h D ι X 3 a b c three_pos dvd_rfl d).imp_left (.imp fun _ e => ⟨e.1, e.2.1, fun Ξ q =>
      let ⟨s, 𝔇, β, g, u, v⟩ := e.2.2 Ξ q; ⟨s, 𝔇, u, β, g, v⟩⟩)) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, aux_sym_7858, aux_sym_755⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => let ⟨s, 𝔇, u, β, g, v⟩ := aux_sym_7858 Ξ q; ⟨s, 𝔇, β, g, u, v⟩, aux_sym_755⟩

theorem aux_lem_27853 (aux_sym_1771 : aux_sym_298.auxDef_11976) : auxDef_1947 S := fun _ aux_sym_9820 pl h => by
  have aux_sym_6602 : aux_sym_3252 S := fun D₀ cr al n => (complex_log_le_lem_5 S (fun _ _ _ _ => True) aux_sym_1771 aux_sym_9820 cr al (fun n => (h D₀ cr n).imp fun _ => .imp
    fun _ => .imp fun _ h D ι X a b c d => let ⟨⟨w, e1, e2⟩, aux_sym_7858, aux_sym_755⟩ := h D ι X 3 a b c three_pos dvd_rfl d
      ⟨⟨w, e1, e2, fun Ξ q => (aux_sym_7858 Ξ q).imp fun _ => .imp fun _ u => ⟨u, trivial⟩⟩, aux_sym_755⟩) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, aux_sym_7858, aux_sym_755⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => (aux_sym_7858 Ξ q).imp fun _ => .imp fun _ u => u.1, aux_sym_755⟩
  refine ⟨aux_sym_6602, fun D cr => ?_⟩
  by_cases al : aux_sym_9507 (S.C D)
  swap
  · exact ⟨0, fun y q η _ _ _ p => (al ⟨y, q, η, p⟩).elim⟩
  obtain ⟨c, h⟩ := aux_sym_6602 D cr al D.n
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨r, w, z, e0, z0, -, w₁, w₂, -, h⟩ := h D 1 _ s0 le_rfl aux_lem_20818
  obtain ⟨ρ, d, k, B₀, aux_sym_9724, d0, aux_sym_5270, -, t0⟩ := aux_sym_9820 D _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  refine ⟨b + k + k * w₂ + ((aux_sym_9261 D.L ℤ).det.natAbs + 3 + 1) * (c + 1), fun y q η α N aux_sym_5940 p hm aux_sym_9054 => ?_⟩
  have dα := aux_lem_13046 aux_sym_9054.1 (aux_iff_lem_142.1 aux_sym_9054).2.2.1
  have m := hm.2 y q
  obtain ⟨-, s, s0, hs⟩ := (pl _ _ _ _ _ _ _ _ _ _ (h N α (det_lem_10 (aux_lem_12688 hm aux_sym_9054.2.1) aux_sym_9054.1 dα) dα aux_sym_9054.1)).1 y q η aux_sym_5940 (aux_lem_28492 e0 m) p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq ((s / ρ) ^ k * d) z0.1
  have aux_sym_7933 := Real.log_natCast_nonneg N
  refine ⟨(aux_sym_5404 _).model.ne _ m, t, ne_zero_pow z0.1.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ (div_ne_zero s0 aux_sym_9724))
    (Nat.cast_ne_zero.2 d0.ne'))), fun i => aux_lem_31490 z0.1 (by positivity) ?_⟩
  rw [mul_pow, e, mul_assoc]
  refine W.aux_sym_3091.mono (aux_lem_2106 (of_complex_lem_918 (t0 i) m) fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ aux_sym_9724]; exact hs i) (le_trans ?_ (aux_sym_6826 (by linarith) _ _ _))
  generalize (aux_sym_9261 D.L ℤ).det.natAbs + 3 = a
  have a0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have u1 : 1 ≤ η + Real.log N + 2 + a := by linarith
  have aux_sym_8753 := (pow_le_pow_left₀ (by positivity) (show a + Real.log N + 2 ≤ η + Real.log N + 2 + a by linarith) c).trans
    (pow_le_pow_right₀ u1 c.le_succ)
  have aux_sym_10939 := le_self_pow₀ u1 c.succ_ne_zero
  generalize (η + Real.log N + 2 + a) ^ (c + 1) = T at aux_sym_8753 aux_sym_10939 ⊢
  push_cast
  linarith [mul_le_mul_of_nonneg_left aux_sym_8753 k.cast_nonneg, le_mul_of_one_le_right b.cast_nonneg (u1.trans aux_sym_10939),
    mul_le_mul_of_nonneg_left (show η ≤ T by linarith) (by positivity : (0 : ℝ) ≤ k * w₂)]

end aux_sym_6671.aux_sym_6966.Q
