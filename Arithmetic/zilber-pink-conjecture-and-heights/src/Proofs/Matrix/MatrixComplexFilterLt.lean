import Proofs.Scheme.SchemeIntermediateFieldMatrix
import Proofs.MvPolynomial.MvpolyMatrixSubmodule49

set_option autoImplicit false
noncomputable section
open aux_sym_4729.F
namespace aux_sym_6671.aux_sym_8411.M
open Matrix Complex aux_sym_6671.AuxStruct54 Metric Filter
open aux_sym_9078 (mvpolyComplexDistDef_12 aux_sym_6188 aux_sym_5591)

theorem aux_sym_373 {s b C n T : ℕ} (aux_sym_3389 : 0 < b) (n0 : 0 < n) (h : (b * C * b) ^ n * T < s ^ n) :
    (b : ℝ) * (C * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ))) < s := by
  refine lt_of_pow_lt_pow_left₀ (2 * n) s.cast_nonneg ?_
  rw [← mul_assoc, mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have : (b * C) ^ (2 * n) * (b * T ^ 2) ≤ ((b * C * b) ^ n * T) ^ 2 := by
    rw [mul_pow _ T, ← pow_mul', mul_pow _ b, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) b))
  exact_mod_cast this.trans_lt ((Nat.pow_lt_pow_left h two_ne_zero).trans_eq (pow_mul' _ _ _).symm)
theorem aux_lem_26621 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_9088 : F.AuxNs5361) (al : auxDef_9491) (t0 : auxDef_6795) (t2 : complexDistDef_9) : auxDef_8176 := by
  rintro D M κ _ θ 𝒯 M0 aux_sym_7414 B b C δ n ⟨aux_sym_3389, PP, c, pb, re, h⟩ n0 V cut r T S T1 hS hp hj
  classical
  have hV : aux_sym_9078.F.aux_sym_223 D.X (aux_sym_9078.F.aux_sym_4243 θ) V := cut.aux_decl_184 subset_rfl
  replace t0 := t0 D M κ θ 𝒯 M0 aux_sym_7414 B
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, aux_sym_5591 (θ p) (θ q) → auxDef_12380 D M q ⊆ auxDef_12380 D M p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, aux_lem_14402 (d ▸ (al D M κ θ 𝒯 M0 aux_sym_7414 B U x (aux_lem_13982 c)).1.1) w b e⟩
  by_contra! hc
  have aux_sym_1183 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  have aux_sym_8407 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 aux_sym_3389
  choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun p (u : p ∈ S) => show ∃ q, aux_sym_5591 (θ p) (θ q) ∧ auxDef_12380 D M q = auxDef_12380 D M p ∧
      ∃ P ∈ PP, D.aux_sym_22 P c q by
    have a := aux_subset_lem_201 hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (aux_lem_7253 f)), P, d, e⟩
  choose! v aux_sym_6589 using fun x (u : x ∈ S.image q) => show ∃ v : aux_sym_5046 D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ P ∈ PP, D.aux_sym_22 P c x) ∧
      (∀ i j, |(v i j : ℝ)| ≤ b * T ^ 2) ∧ ∃ U N, D.aux_sym_7570 U x ∧ D.aux_sym_5355 U x = D.sd x ∧ D.AuxNs244 U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, aux_sym_6438⟩ := hS p u
    obtain ⟨P, aux_sym_8407, aux_sym_6691⟩ := aux_sym_4257 p u
    rw [← aux_sym_1492 p u] at a2 aux_sym_6438
    obtain ⟨U, c1, c2, aux_sym_10146⟩ := ((t0.2 _ aux_sym_6691.1).2.2 N).1 aux_sym_6438
    obtain ⟨v, d1, d2⟩ := (h P aux_sym_8407).1 U _ N aux_sym_6691 (aux_lem_13982 c1) aux_sym_10146
    exact ⟨v, ⟨aux_lem_14402 hV a1 aux_sym_6691.1 (aux_sym_1323 p u), (t0.2 _ aux_sym_6691.1).2.1.symm.trans a2, P, aux_sym_8407, aux_sym_6691⟩,
      fun i j => (d1 i j).trans (by gcongr), U, N, c1, c2, aux_sym_10146.1, d2⟩
  obtain ⟨P, hP, ha⟩ := Finset.exists_lt_of_sum_lt (s := PP) (f := fun _ => C δ (2 * n) * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ)))
    (g := fun P => (((S.image q).filter (D.aux_sym_22 P c)).card : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 pb) (by positivity)).trans_lt (aux_sym_373 aux_sym_3389 n0 hc)).trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := aux_sym_1323 p u
        obtain ⟨s', a', b'⟩ := aux_lem_7253 (aux_sym_1323 p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((aux_sym_6589 x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', aux_sym_9368, y, w, aux_sym_2778, y2, rfl, h_step_28263, aux_sym_9215, h_step_20990⟩ := (h P hP).2 δ (2 * n) V (by omega) cut _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, aux_sym_6438⟩ := aux_sym_6589 x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((aux_sym_10256 D U x (aux_lem_13982 a3)).2.2.2.2.2.2.2.2 N _ aux_sym_6438 x a3.1).2 (aux_lem_13982 a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_6589 x' (Finset.mem_filter.1 aux_sym_9368).1
  have aux_sym_3389 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have aux_sym_8407 := aux_lem_26489 aux_sym_10256 aux_sym_5791 a3 (((aux_sym_10256 D U _ (aux_lem_13982 a3)).2.2.2.2.2.2.2.2 N _ aux_sym_6135 _ (aux_sym_2778.2.1 0 aux_sym_3389)).1 (h_step_28263 ▸ (h_step_20990 0 aux_sym_3389).2))
  obtain ⟨W, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := t2 D M κ θ 𝒯 M0 aux_sym_7414 B V U N _ y w hV aux_sym_2778 y2 aux_sym_9215 h_step_28263 aux_sym_6135 (((aux_sym_9088 D U _).1 a3).1 _ aux_sym_8407)
    (((aux_sym_5791 D U _ (aux_lem_13982 a3)).1 _ aux_sym_8407).2.trans (aux_sym_6438.trans (a1.2.1.trans (aux_sym_6589 _ x1).1.2.1.symm))) h_step_20990
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at aux_sym_4350 aux_sym_725
  exact hj p u ⟨W, aux_sym_7167, aux_lem_14402 aux_sym_7167.1 aux_sym_4350 (aux_subset_lem_201 hV (hS p u).1) (aux_lem_7253 (aux_sym_1323 p u)), aux_sym_1492 p u ▸ aux_sym_725⟩

end aux_sym_6671.aux_sym_8411.M
