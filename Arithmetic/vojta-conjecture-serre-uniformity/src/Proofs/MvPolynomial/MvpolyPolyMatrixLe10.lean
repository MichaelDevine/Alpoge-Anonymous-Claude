import Proofs.WittVector.WittMvpolyPoly53
import Proofs.Polynomial.PolyFinsetCoeff3
import Proofs.Derivation.DerivationMvpolySubmoduleEqZero
import Proofs.WittVector.WittMvpolyMatrixMem4

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open D (aux_sym_1455 mvpolyAlgHomDef_11 derivationMvpolyDef_4 aux_decl_560 aux_decl_983 aux_sym_1184 mvpolyAlgHomDef_21 wittCoeffDef_4 of_mvpoly_lem_138 aux_sym_3449)

namespace AuxNs5752

theorem aux_lem_1077 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * (aux_sym_2217 a N + 1 + 2 * N * (aux_decl_457 a N + 1)) + 2 * N * (aux_sym_2217 a N + 1 + aux_decl_457 a N) ≤ aux_sym_1615 a N ∧ 30 * a * N ^ 2 ≤ aux_sym_1615 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [aux_sym_2217, aux_sym_4230, aux_decl_457, aux_sym_1615, show M + 2 - 1 = M + 1 from rfl]
  constructor <;> ring_nf <;> omega

theorem aux_sym_4968 (p : ℕ) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    p * (2 * N * (aux_decl_457 a N + 1)) ≤ aux_sym_4230 a N * (2 * N * aux_sym_6867 p a N + 2 * N * aux_sym_5336 p N) := by
  have hk : p ≤ 8 * N * aux_sym_5336 p N := by
    have h1 := Nat.div_add_mod (p + 8 * N - 1) (8 * N)
    have h2 := Nat.mod_lt (p + 8 * N - 1) (show 0 < 8 * N by omega)
    unfold aux_sym_5336
    omega
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize aux_sym_5336 p (M + 1) = k at hk ⊢
  have h2 : p * (2 * a * M + 1) ≤ aux_sym_4230 a (M + 1) * k :=
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (8 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = _ := by unfold aux_sym_4230; ring
  have h3 := Nat.mul_le_mul_left (2 * (M + 1)) h2
  simp only [aux_decl_457, aux_sym_6867, Nat.add_sub_cancel]
  nlinarith [h3]

end AuxNs5752

open AuxNs5752 in
theorem aux_lem_16298 : AuxNs5752 := by
  intro h5 aux_sym_10106 h7 h_step_21241 hL h_step_256 h_step_38058 hP hF hW a N l p _ hp G m0 ζ hG
  have ha : 1 ≤ a := hG.data.a1
  have hN : 2 ≤ N := hG.data.N2
  have h_step_38790 : 30 * a * N ^ 2 < p := (aux_lem_1077 ha hN).2.trans_lt hp
  obtain ⟨h_step_13798, h_step_3600, aux_sym_398, aux_sym_6647, aux_sym_8921, h_step_36098⟩ := hW p (aux_sym_7932 p) a N G m0 ζ
  replace aux_sym_8921 := aux_sym_8921 ha (by omega)
  obtain ⟨C0, aux_sym_9176, hc0, hc1⟩ := h7 p (aux_sym_7932 p) a N G hG.shape
  obtain ⟨b, h_step_43811⟩ := h_step_21241 p (aux_sym_7932 p) a N l _ C0 hG.data hG.aux_sym_4779 aux_sym_9176
  have hdl := hG.data.R 1 (one_dvd _) (one_dvd _)
  have hdisc : (aux_sym_2804 (G.map (mapRingHom aux_decl_983)) (derivative (G.map (mapRingHom aux_decl_983)))).eval
    (wittCoeffDef_4 ζ (0, 0) / wittCoeffDef_4 ζ (2, 0) ^ (2 * N)) ≠ 0 := hG.aux_sym_8326
  generalize aux_sym_2804 (G.map (mapRingHom aux_decl_983)) (derivative (G.map (mapRingHom aux_decl_983))) = Δ at h_step_43811 hdl hdisc
  generalize G.map (mapRingHom aux_decl_983) = aux_sym_10304 at h_step_43811 aux_sym_9176 hc0 hc1
  have h_step_30850 := hc0 ▸ aux_sym_6647 (hG.rel 0) 0 (by norm_num)
  have aux_sym_6200 := hc1 ▸ aux_sym_6647 (hG.rel 0) 1 (by norm_num)
  have hx : wittCoeffDef_4 ζ (0, 0) ≠ 0 := hG.x0
  have hw : wittCoeffDef_4 ζ (2, 0) ≠ 0 := hG.aux_sym_6643
  obtain ⟨h_step_45783, h_step_41195, h_step_26697, h_step_37415, aux_sym_2202⟩ := hL p (aux_sym_7932 p) a N aux_sym_10304 b Δ C0 h_step_43811 aux_sym_9176
  obtain ⟨hat, hg⟩ := aux_sym_2202 _ h_step_30850 hw hdisc
  obtain ⟨q, qs, aux_sym_626, R, R', h_step_10557, h_step_50624, aux_sym_8036⟩ := h5 (aux_sym_7932 p) p a N _ b _ _ h_step_43811 h_step_38790 _ _
    (MvPolynomial.eval (wittCoeffDef_4 ζ) (lead p (2 * N) 0) / wittCoeffDef_4 ζ (2, 0) ^ (p * (2 * N + 1))) hat hdisc
  have h_step_31674 : aux_sym_10453 p a N Δ 0 R R' :=
    ⟨(D.aux_lem_28977 (aux_sym_7932 p) a).2.2.1 _ _ _ (by omega) h_step_50624.1, (D.aux_lem_28977 (aux_sym_7932 p) a).2.2.1 _ _ _ (by omega) h_step_50624.2⟩
  obtain ⟨q', h_step_52909, h_step_31508, ρ, -, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, d1, d2, d3⟩ := aux_sym_10106 (aux_sym_7932 p) p a N _ b _ _ h_step_43811 h_step_38790 q qs aux_sym_626 R R' h_step_10557 h_step_31674
  obtain ⟨h_step_14648, h_step_56023, h_step_29721⟩ := h_step_256 p (aux_sym_7932 p) a N aux_sym_10304 b Δ C0 h_step_43811 aux_sym_9176 h_step_38790 q' h_step_52909 h_step_31508 ρ R R' h_step_50624 aux_sym_3055 aux_sym_2416 aux_sym_9490 aux_sym_4648 d1 d2 d3
  have h_step_42869 := h_step_29721 _ h_step_30850 aux_sym_6200 hw aux_sym_8036
  have hg0 : derivationMvpolyDef_4 p (aux_sym_7932 p) (mvpolyAlgHomDef_11 (aux_sym_7932 p) (mvpolyPolySumDef_9 a N aux_sym_10304)) ≠ 0 := fun h => hg (by rw [h, map_zero])
  obtain ⟨h_step_33472, α, β, aux_sym_2075, hα, hβ⟩ := h_step_38058 p (aux_sym_7932 p) a N (aux_sym_4230 a N) (a * N * (N - 1)) (aux_decl_457 a N + 1) Δ h_step_43811.ne h_step_43811.aux_sym_3682
  have e1 : 2 * N * (a * (N - 1)) + auxDef_11965 a N 1 = 2 * N * (a * N) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [auxDef_11965, Nat.add_sub_cancel, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  obtain ⟨V, A, aux_sym_5432, aux_sym_10280, hV, h_step_43438, h_step_46993, hA, h_step_4308, aux_sym_4735⟩ := hP p (aux_sym_7932 p) (auxDef_11965 a N) _ _ _ _ (aux_sym_4230 a N) _ _ _ _ _ rfl hg0 h_step_45783
    h_step_41195 (e1 ▸ h_step_26697) (e1 ▸ h_step_37415) h_step_14648 h_step_33472 h_step_56023 (aux_sym_4968 p ha hN)
  have e2 : aux_sym_4230 a N * (2 * N * aux_sym_6867 p a N) + 2 * p * (2 * N * (a * (N - 1))) = p * (2 * N * aux_decl_457 a N) := by
    unfold aux_decl_457 aux_sym_6867; ring
  rw [e2] at hV hA h_step_4308 aux_sym_4735
  obtain ⟨u, hu⟩ : ∃ u, aux_sym_4230 a N * Δ.natDegree = u + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (by unfold aux_sym_4230; positivity) (by omega))
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, aux_sym_4230 a N * (a * N * (N - 1)) = u + 1 + v :=
    Nat.exists_eq_add_of_le (hu ▸ Nat.mul_le_mul_left _ h_step_43811.aux_sym_3682)
  have h_step_14446 : aux_sym_2217 a N = u + 1 + v + aux_decl_457 a N := by unfold aux_sym_2217; rw [aux_sym_6589]
  have aux_sym_7858 : p * aux_sym_4230 a N * (2 * N * Δ.natDegree) = p * (2 * N * (u + 1)) := by rw [← hu]; ring
  rw [aux_sym_7858] at hA h_step_4308 aux_sym_4735
  rw [aux_sym_6589, hu, show u + 1 + v + (aux_decl_457 a N + 1) - (u + 1) = v + aux_decl_457 a N + 1 by omega] at hα
  rw [aux_sym_6589] at hβ aux_sym_2075
  rw [show p * (2 * N * (u + 1)) + p * (2 * N * aux_decl_457 a N) - p * (2 * N * (aux_decl_457 a N + 1)) = p * (2 * N * u) from
    Nat.sub_eq_of_eq_add (by ring)] at hA
  have h_step_3941 := of_mvpoly_lem_138 hα p
  have h_step_35345 : (α ^ p * A + β ^ p * V).IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) (p * (2 * N * aux_sym_2217 a N)) := by
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · convert h_step_3941.mul hA using 1
      rw [h_step_14446]; ring
    · convert (of_mvpoly_lem_138 hβ p).mul hV using 1
      rw [h_step_14446]; ring
  have h_step_44488 : MvPolynomial.X (2, 0) ^ (p * (2 * N * (aux_decl_457 a N + 1))) * (α ^ p * A + β ^ p * V) =
      V * (MvPolynomial.X (0, 0) ^ p) ^ (aux_sym_2217 a N + 1) + -(α ^ p * aux_sym_5432) * mvpolyAlgHomDef_11 (aux_sym_7932 p) (mvpolyPolySumDef_9 a N aux_sym_10304) ^ p +
        -(α ^ p * aux_sym_10280) * aux_sym_4170 p a N aux_sym_10304 C0 := by
    have h := congrArg (· ^ p) aux_sym_2075
    simp only [add_pow_char, mul_pow, ← pow_mul] at h
    rw [mul_comm (aux_sym_4230 a N) p, mul_comm (2 * N * (aux_decl_457 a N + 1)) p, mul_comm _ p] at h
    rw [← pow_mul, h_step_14446, add_assoc (u + 1 + v), h]
    linear_combination (-α ^ p) * h_step_46993
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_26664 : ∀ (e : ℕ) (E : aux_sym_1455 (aux_sym_7932 p)), E.IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) e →
      e ≤ p * (2 * N * (aux_sym_2217 a N + 1 + aux_decl_457 a N)) →
      mvpolyAlgHomDef_21 (aux_sym_7932 p) E ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) 1 ((2 * N * (aux_sym_2217 a N + 1 + aux_decl_457 a N) : ℕ) : ℝ) := by
    intro e E hE he
    refine aux_sym_3449 (aux_sym_8921 e E hE).2 ?_
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have hE : ∀ {E : aux_sym_1455 (aux_sym_7932 p)} {j : ℕ}, E.IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p)
      (p * (2 * N * (u + 1)) + p * (2 * N * aux_decl_457 a N) - j) →
      mvpolyAlgHomDef_21 (aux_sym_7932 p) (-(α ^ p * E)) ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) 1 ((2 * N * (aux_sym_2217 a N + 1 + aux_decl_457 a N) : ℕ) : ℝ) := by
    intro E j hE
    rw [map_neg]
    refine neg_mem (h_step_26664 _ _ (h_step_3941.mul hE) ((Nat.add_le_add_left (Nat.sub_le _ _) _).trans (le_of_eq ?_)))
    rw [h_step_14446]; ring
  have h_step_28935 := h_step_26664 _ _ h_step_35345 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have heq := congrArg (mvpolyAlgHomDef_21 (aux_sym_7932 p)) h_step_44488
  rw [← hc0, ← hc1] at heq
  simp only [map_add (mvpolyAlgHomDef_21 (aux_sym_7932 p)) (_ + _), map_add (mvpolyAlgHomDef_21 (aux_sym_7932 p)) (V * _), map_mul (mvpolyAlgHomDef_21 (aux_sym_7932 p)) (-_),
    map_mul (mvpolyAlgHomDef_21 (aux_sym_7932 p)) V, map_mul (mvpolyAlgHomDef_21 (aux_sym_7932 p)) (MvPolynomial.X _ ^ _), map_pow] at heq
  rw [h_step_13798 0 (by norm_num), h_step_13798 1 (by norm_num), ← h_step_36098,
    show mvpolyAlgHomDef_21 (aux_sym_7932 p) (MvPolynomial.X (2, 0)) = MvPolynomial.X (aux_sym_1184 2 0) by simp [mvpolyAlgHomDef_21, D.auxDef_9292]] at heq
  have hk := (aux_lem_1077 ha hN).1
  refine ⟨mvpolyAlgHomDef_21 _ (α ^ p * A + β ^ p * V), aux_sym_3449 h_step_28935 (Nat.cast_le.2 (by omega)), ?_,
    hF p (aux_sym_7932 p) (wittMvpolyPrimeDef_32 p (aux_sym_7932 p) a N G m0) (aux_decl_983 m0) _ _ _ _ _ _ _ _ hG.m0' h_step_3600 h_step_28935
      (h_step_26664 _ _ hV (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))) (hE h_step_4308) (hE aux_sym_4735) heq (by omega) hk, ?_⟩
  · refine aux_sym_3449 (aux_sym_8921 _ _ h_step_35345).1 (le_of_eq ?_)
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  · rw [aux_sym_398]
    intro h
    have h' := congrArg (MvPolynomial.eval (wittCoeffDef_4 ζ)) h_step_44488
    rw [map_mul, h, mul_zero] at h'
    simp only [map_add, map_mul, map_pow, h_step_30850, aux_sym_6200, MvPolynomial.eval_X, zero_pow (Fact.out : p.Prime).ne_zero,
      mul_zero, add_zero, h_step_43438 _ h_step_30850] at h'
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_step_42869)) (pow_ne_zero _ (pow_ne_zero _ hx)) h'.symm

end aux_sym_5167.AuxNs4750
