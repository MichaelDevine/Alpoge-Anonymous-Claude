module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero2
import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEqZero
import Proofs.NumberField.NumberFieldMatrixFinrankLe18
import Proofs.NumberField.NumberFieldMatrixFinrankEq25

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem aux_lem_19115 : auxDef_11460 := by
  intro hFE hIM hLP h_step_35481 h_step_30293 B hB F _ _ W p d hW hp hd h_step_31637 h_step_42343 h_step_44554
  have : Fact p.Prime := ⟨hp⟩
  have h_step_54108 : 1000 ≤ p := le_trans (by norm_num) h_step_31637
  obtain ⟨L, _, _, ⟨f⟩⟩ := hFE F W p h_step_54108 hW
  have : Finite (F →+* L) := ring_hom_lem_13 F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  have hex := fun (a b : F →+* L) (hab : a ≠ b) =>
    matrix_det_ne_zero_of_weierstrass_lem hLP h_step_35481 hB f hW hd h_step_54108 h_step_42343 h_step_44554 hab
  choose h_step_15726 M₀ h_step_7816 h_step_49646 h_step_19190 using hex
  set Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    fun a b => if h : a ≠ b then h_step_15726 a b h else ∅ with h_step_53690
  set M : (F →+* L) → (F →+* L) → ℕ := fun a b => if h : a ≠ b then M₀ a b h else 1 with h_step_20107
  have hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ matrixZmodDef_4 ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), aux_sym_7900 w (6 * p * M a b : L) = 0 →
        0 ≤ aux_sym_7900 w (a (aux_sym_4971 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0 := by
    intro a b hab
    simp only [h_step_53690, h_step_20107]
    split_ifs
    exact h_step_19190 a b hab
  have h_step_52482 : ∀ a b, 0 < M a b := by
    intro a b
    simp only [h_step_20107]
    split_ifs with h
    · exact h_step_7816 a b h
    · exact one_pos
  have h_step_35219 : ∀ a b, a ≠ b → M a b ≤ p ^ 2 := by
    intro a b hab
    simp only [h_step_20107]
    split_ifs
    exact h_step_49646 a b hab
  set aux_sym_1882 : Finset ((F →+* L) × (F →+* L)) := Finset.univ.filter (fun x => x.1 ≠ x.2)
  set h_step_18493 : ℕ := ∏ x ∈ aux_sym_1882, M x.1 x.2 with h_step_39
  have h_step_9227 : h_step_18493 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (h_step_52482 x.1 x.2).ne'
  set P := (discr F).natAbs.primeFactors with h_step_45036
  have h_step_12561 : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F := by
    intro l hl
    rw [h_step_45036, Nat.mem_primeFactors] at hl
    exact ⟨hl.1, Int.natCast_dvd.mpr hl.2.1⟩
  set pole : ℕ → Prop := fun l =>
    ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal ∧ 1 < v.valuation F (aux_sym_4971 W)
  set Q := P.filter (fun l => ¬ l ∣ 6 * p) with hQ
  set R := Q.filter (fun l => ¬ pole l) with hR
  have hsplit : ∑ l ∈ P, log (l : ℝ) = ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) +
      (∑ l ∈ Q.filter pole, log (l : ℝ) + (∑ l ∈ R.filter (fun l => l ∣ h_step_18493), log (l : ℝ) +
        ∑ l ∈ R.filter (fun l => ¬ l ∣ h_step_18493), log (l : ℝ))) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter_add_sum_filter_not]
  have h₁ : ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) ≤ log (6 * p) := by
    have := log_sum_le_of_prime_lem_7 (m := 6 * p) (by positivity) (P.filter (fun l => l ∣ 6 * p))
      (fun l hl => ⟨(h_step_12561 l (Finset.mem_filter.mp hl).1).1, (Finset.mem_filter.mp hl).2⟩)
    simpa using this
  have h₂ : ∑ l ∈ Q.filter pole, log (l : ℝ) ≤ d * finrankIdealLogDef_4 (aux_sym_4971 W) := by
    have := finrank_log_le_of_prime_lem (aux_sym_4971 W) (Q.filter pole) (fun l hl => by
      rw [Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(h_step_12561 l hl.1.1).1, hl.2⟩)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (aux_le_lem_7202 _))
    exact_mod_cast hd
  have h_step_45122 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hcard : (aux_sym_1882.card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : aux_sym_1882.card ≤ Fintype.card (F →+* L) ^ 2 := by
      calc aux_sym_1882.card ≤ (Finset.univ : Finset ((F →+* L) × (F →+* L))).card :=
            Finset.card_filter_le _ _
        _ = Fintype.card (F →+* L) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
    have h2 : Fintype.card (F →+* L) ≤ d := by
      rw [← Nat.card_eq_fintype_card]; exact (finrank_ring_hom_le_of_number_field_lem F).trans hd
    exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 2)
  have h₃ : ∑ l ∈ R.filter (fun l => l ∣ h_step_18493), log (l : ℝ) ≤ 2 * d ^ 2 * log p := by
    have := log_sum_le_of_prime_lem_7 h_step_9227 (R.filter (fun l => l ∣ h_step_18493)) (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(h_step_12561 l hl.1.1.1).1, hl.2⟩)
    refine this.trans ?_
    rw [h_step_39, Nat.cast_prod, Real.log_prod (fun x _ => by
      exact_mod_cast (h_step_52482 x.1 x.2).ne')]
    calc ∑ x ∈ aux_sym_1882, log (M x.1 x.2 : ℝ) ≤ ∑ _x ∈ aux_sym_1882, 2 * log (p : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx' : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
          rw [show (2 : ℝ) * log (p : ℝ) = log ((p : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
          refine Real.log_le_log (by exact_mod_cast h_step_52482 x.1 x.2) ?_
          exact_mod_cast h_step_35219 x.1 x.2 hx'
      _ = aux_sym_1882.card * (2 * log (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (2 * log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * d ^ 2 * log p := by ring
  have h₄ := finrank_log_le_of_weierstrass_lem hIM h_step_30293 f hW hd h_step_31637 Ψ M hΨ (R.filter (fun l => ¬ l ∣ h_step_18493))
    (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      refine ⟨(h_step_12561 l hl.1.1.1).1, (h_step_12561 l hl.1.1.1).2, hl.1.1.2, fun a b hab hdvd => hl.2 ?_, ?_⟩
      · exact hdvd.trans (Finset.dvd_prod_of_mem (fun x : (F →+* L) × (F →+* L) => M x.1 x.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩))
      · intro v aux_sym_6589
        by_contra hlt
        exact hl.1.2 ⟨v, aux_sym_6589, lt_of_not_ge hlt⟩)
  have aux_sym_2568 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_2568.trans hd
  have h_step_55963 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 ≤ ht (aux_sym_4971 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hq : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hT : 0 ≤ ht (aux_sym_4971 W) + log p ^ 3 := by positivity
  have h_step_31931 : (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (aux_sym_4971 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) ≤
      10 ^ 33 * d ^ 6 * (ht (aux_sym_4971 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq]
    have aux_sym_4641 : (finrank ℚ F : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_55963 2
    have h_step_34886 : (6 * (d : ℝ) ^ 2 + 2) ≤ 8 * d ^ 2 := by nlinarith
    have h_step_44630 : 2 * ht (aux_sym_4971 W) + log p ^ 3 ≤ 2 * (ht (aux_sym_4971 W) + log p ^ 3) := by
      have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
      linarith
    have hA : 0 ≤ 2 * ht (aux_sym_4971 W) + log (p : ℝ) ^ 3 := by positivity
    calc (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * ht (aux_sym_4971 W) + log p ^ 3))
        ≤ (d : ℝ) ^ 2 * (8 * d ^ 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * (ht (aux_sym_4971 W) + log p ^ 3))) := by
          gcongr
      _ = 256 * 10 ^ 30 * d ^ 6 * (ht (aux_sym_4971 W) + log p ^ 3) := by ring
      _ ≤ 10 ^ 33 * d ^ 6 * (ht (aux_sym_4971 W) + log p ^ 3) := by
          gcongr
          norm_num
  rw [log_sum_eq_lem_39, ← h_step_45036, hsplit]
  linarith

end AuxNs3019.AuxNs273
