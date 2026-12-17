import Proofs.Padic.PadicPolyMatrix11
import Proofs.Polynomial.PolyMatrixRingHomNeZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_8015
open Matrix Polynomial
open L (aux_sym_10576)
open aux_sym_7836 (AuxNs34 aux_sym_3395 aux_sym_10647)
open AuxNs5964 (aux_sym_638 aux_lem_31479)
open aux_sym_4729.AuxNs6639 (aux_decl_370 auxDef_222)
theorem aux_lem_9267 (aux_sym_1539 : E.auxDef_6171) (aut : AuxNs5964.detNormAevalDef) : aux_sym_4729.AuxNs6639.auxDef_4012 := fun D C p hp e h3 aux_sym_10046 c2 aux_sym_10146 r₀ c₁ c' aux_sym_6833 aux_sym_4293 red aux_sym_9570 aux_sym_6612 hc
    P b γ u E f x W 𝔱 δ₀ δ bs mk aux_sym_6587 aux_sym_3262 => by
  replace aux_sym_9570 := aux_sym_9570.2
  have aux_sym_10448 := coprime_norm_le_lem D.n (aux_decl_370 D.n) (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  generalize auxDef_222 D.n (aux_decl_370 D.n) = aux_sym_4544 at aux_sym_10448 hc
  obtain ⟨aux_sym_1305, -, hδ, h_step_25467, ⟨N, -, h_step_21741⟩, ⟨-, -, A, -, dA, -⟩, h_step_28898, fr⟩ := aux_sym_3262.frob
  have aux_sym_2187 : ∀ M, 0 < M → M.Coprime p → AuxNs34 p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.aux_sym_10146 h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.aux_decl_25 hp.out (fun M => aux_sym_4055 p (aux_sym_3395 (W (3 * M)).1)) fun M M' a b c => aux_lem_1067 hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((aux_sym_3262.aux_sym_6375 _ (aux_sym_2187 M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (aux_sym_2187 M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.aux_mem_lem_1566 h3 fun M a b => ⟨_, (aux_sym_3262.aux_sym_6375 _ (aux_sym_2187 M a b)).1, lw M a b⟩
  replace lw : ∀ M, AuxNs34 p M → normDef_41 M (aux_sym_4055 p (aux_sym_3395 (W M).1)) w := fun M l => aux_sym_2605.2 fun q =>
    (aux_sym_2605.1 (aux_lem_1067 hp.out ((aux_sym_3262.aux_sym_6375 M l).2 _ (aux_sym_2187 M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (aux_sym_2605.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, aux_sym_7481⟩ := (aux_sym_9570 _ wK.1).1
  obtain ⟨γ, rfl⟩ := (aux_sym_9570 _ bs.2.2.2.1.1).1.1
  have aux_sym_1254 := aux_lem_16321 wK
  have aux_sym_10146 : AuxNs5964.aux_sym_2031 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := aux_sym_3262.one 0
    obtain ⟨-, -, aux_sym_3055, aux_sym_2416, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z aux_sym_5944 using fun i j => dvd_sub (aux_sym_3055 i j) (aux_sym_2416 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (aux_sym_5944 i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [aux_eq_lem_7136, ← mul_smul_comm]
    refine ((aux_sym_255 (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (aux_sym_3395 V⁻¹.1 * ·) (show aux_sym_3395 V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize aux_sym_3395 V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [aux_sym_3395, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x aux_sym_3262.tor.1.1 δ hδ.1 h_step_21741.2.1 (aux_lem_19745 aux_sym_3262.tor.1.2.2 h_step_25467)
  have fr : w.1 * aux_sym_4055 p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := eq_of_prime_lem_114 hp.out h3 fun M l => aux_sym_2605.2 fun q => by
    have i := aux_lem_16006 (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := aux_sym_2605.1 (of_prime_lem_86 hp.out (fr M l)) q
    rw [aux_eq_lem_7517, aux_eq_lem_7136, aux_eq_lem_7517, aux_eq_lem_5619, aux_eq_lem_15127, aux_eq_lem_15127] at k
    rw [Nat.cast_one, one_smul, aux_eq_lem_15127] at i
    have a := aux_sym_2605.1 (lw M l) q
    exact ((a.symm.aux_sym_828 (aux_lem_8454 (norm_nonneg _)) (norm_nonneg _) (aux_sym_5111.1 aux_sym_1254 q).1 i).trans k).trans (((aux_sym_2605.1 (aux_sym_6587 M l.1 l.2.2) q).aux_lem_67
      (norm_nonneg _) (aux_lem_23385 _) aux_sym_6587.int _).aux_sym_828 a (norm_nonneg _) ((aux_lem_23385 _).pow _) (aux_sym_5111.1 aux_sym_1254 q).1)
  have cm : ∀ y : (aux_sym_5046 D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ aux_sym_4529 e γ 1 η → Commute (w⁻¹ * η * w) (aux_sym_7971 p y) := fun y m η c =>
    Units.ext (aux_sym_7610 s aux_sym_10146 aux_sym_1305 (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have aux_sym_5344 : (1 : U D.n p).1 ∈ aux_sym_2902 D p ∧ aux_sym_22 P (P.aux_decl_212 (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.aux_mem_lem_1902 K.aux_lem_10156, (aux_eq_lem_9541 (P := P)).symm ▸ (red.1 P ok).1, .one_right _⟩
  have aux_sym_9569 : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, aux_sym_9569 (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ h_step_28898⟩, trivial⟩
  have iR : ∀ b ∈ aux_sym_9152 δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (aux_sym_6506.1 m), by
    have := AuxNs5964.aux_lem_24688 (P := (p : ℚ) ^ c₁ • X) (aux_sym_6506.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := AuxNs5964.den s
  replace aux_sym_10448 := fun Q aux_sym_6486 => aux_sym_10448 p _ ((1 * p) ^ aux_sym_10046) Q δ s aux_sym_10146 (pow_pos hp.out.pos c₁) (by positivity) aux_sym_6486 iR fun t y F a l => by
    obtain ⟨i, aux_sym_3, j, aux_sym_4182, ne, k⟩ := ne_of_submonoid_finset_lem aux_sym_1539 aux_sym_6833 h3 aux_sym_4293 wK.1 aux_sym_1254 (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, aux_sym_5344, aux_sym_7481, ((aux_lem_11155 (α := 1) (aux_lem_25016 (K.aux_lem_3587 n0))).mul aux_sym_1254).aux_decl_157
      (by rw [map_one, one_mul]), fun q => (aux_sym_5111.1 ((aux_sym_1254.aux_decl_130.mul (aux_lem_16321 bs.2.2.2.1)).mul aux_sym_1254) q).1, (aux_sym_1254.aux_decl_130.mul aux_sym_1254).aux_decl_157 (by rw [mul_one])⟩ wK.1 (submonoidComplexComapDef δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, aux_sym_6506.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨aux_sym_1305, P, a', b⟩, c⟩ := a i m; ⟨⟨b ▸ (mp P a').1.2.2, (aut D x aux_sym_3262.tor.1.1 _ (b ▸ (mp P a').1.2.2.1)
          ((isUnit_iff_isUnit_det _).1 (y i).isUnit).ne_zero (aux_lem_19745 aux_sym_3262.tor.1.2.2 fun z k => b ▸ (mp P a').2 z (h_step_25467 z k))).2.1, aux_sym_1305, fun j m' =>
          let ⟨⟨_, P', _, b'⟩, _⟩ := a j m'
          (show Commute (y j) (y i) from Units.ext (show (y j).1 * (y i).1 = (y i).1 * (y j).1 by
            rw [b, b', ← map_mul, mul_comm, map_mul])).map (aux_sym_7971 p)⟩, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, aux_sym_3, j, aux_sym_4182, ne, fun q a => (by group : w⁻¹ * (w * aux_sym_7971 p ((y i ^ aux_decl_370 D.n)⁻¹ * y j ^ aux_decl_370 D.n) * w⁻¹) * w = aux_sym_7971 p ((y i ^ aux_decl_370 D.n)⁻¹ * y j ^ aux_decl_370 D.n)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_10448 p (by omega)
  obtain ⟨F', Δ', -, aux_sym_8407, -, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := aux_sym_10448 (p * F) (by nlinarith)
  have k : ∀ o ∈ submonoidComplexComapDef δ, ∃ j, ∀ i, ∃ A, aux_sym_3395 A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := aux_lem_19064 (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [aux_eq_lem_4272 0, map_zero, aux_eq_lem_9471, Nat.cast_mul]
      refine aux_iff_lem_186.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((aux_sym_8780 a3).2 (aux_sym_7089 q (fun c' => q.1.2.not_dvd_one (aux_sym_8407.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (aux_sym_10707 q _))
      · rw [mul_comm, mul_smul]
        exact ((aux_sym_8780 aux_sym_5404).2 (aux_sym_6135 q c o m)).mono ((mul_one _).trans_le (aux_sym_10707 q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (aux_sym_7850 (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', aux_sym_2778, y2, h_step_28263⟩ := aux_sym_303 s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, aux_sym_5336⟩ := k _ (aux_sym_5163 (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', aux_sym_5555⟩ := k _ (aux_sym_5163 (P := P') fun b => by
    rw [h_step_28263, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (aux_sym_6506.2 (AuxNs5964.aux_decl_216 starRingAut (aux_sym_6506.1 b.2)))).2)
  obtain ⟨A, aux_sym_5336⟩ := aux_sym_5336 j'
  obtain ⟨B, aux_sym_5555⟩ := aux_sym_5555 j
  rw [← y2, coe_units_inv, aux_sym_2778, add_comm] at aux_sym_5555
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at aux_sym_5336 aux_sym_5555
  refine ⟨Δ * Δ', ?_, _, by positivity, h_step_21741.2.1, A, B, aux_sym_5336, aux_sym_5555⟩
  rw [show p * F * (1 * p) ^ aux_sym_10046 * p ^ c₁ = F * p ^ (1 + aux_sym_10046 + c₁) by ring] at aux_sym_9087
  rw [show p * (1 * p) ^ aux_sym_10046 * p ^ c₁ = p ^ (1 + aux_sym_10046 + c₁) by ring] at a2 aux_sym_6438
  refine (Nat.mul_le_mul aux_sym_6438 (aux_sym_9087.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (aux_sym_4544 + 1), ← pow_add, ← pow_mul]
  exact aux_sym_9569 (by omega)

end aux_sym_6671.aux_sym_4504.aux_sym_8015
