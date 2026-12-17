module

public import Proofs.Measure.MeasurePrimeEventuallyLe
public import Proofs.Measure.MeasureFilterDistLe6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

section AuxStruct209
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_5951 {z : M.F} {R : ℕ} (h : aux_sym_10033.AuxNs2652 z R) : aux_sym_740 z R := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have : ((R : ℤ) : ℝ) + 1 ≤ (⌈a⌉ : ℤ) := by exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a by simpa using ha)
  rw [h.1 a, ← h.2.2]
  exact z.anti (by simpa using this)

theorem dist_le_lem_110 (hM : M.aux_sym_127 = 1) (R : ℕ) (z : M.F) : dist z (aux_sym_10033.aux_decl_664 R z) ≤ dist z (z.aux_decl_133 R) + 1 := by
  have hm : aux_sym_127 (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.aux_decl_133 R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, aux_sym_10033.aux_decl_664] using aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos (z.aux_decl_133 R)

def auxDef_6539 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : aux_sym_10033.AuxStruct29 M k where
  g v := aux_sym_10033.aux_sym_439 (c v : OnePoint K)
  det v := det_lem_46 (c v)
  aux_sym_6434 := aux_lem_11125 h
  z v := aux_sym_10033.aux_decl_664 R (z v)
  R _ := R
  int v := aux_sym_10033.aux_lem_6400 R (z v)

variable [Infinite K] {hM : M.aux_sym_127 = 1}

theorem aux_le_lem_446 (hM : M.aux_sym_127 = 1) {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) : D.aux_sym_228.aux_sym_92 ≤ (D.aux_sym_5734 : ℝ) ^ 2 / 4 := by
  have pt : ((0, 1) : K × K) ≠ 0 := by simp
  set N := aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1))
  have fib : ∀ p ≠ 0, aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) = N := fun p hp => by
    rw [← sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _), ← D.aux_sym_228.aux_eq_lem_7502 hp, ← D.aux_sym_228.aux_eq_lem_7502 pt]
  have con : ∀ v, D.aux_sym_228.matrixDef_241 (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have ne : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun e => D.det v <| by
      rw [Prod.mk_eq_zero, neg_eq_zero] at e
      rw [Matrix.det_fin_two, e.1, e.2, zero_mul, zero_mul, sub_zero]
    refine (aux_sym_10033.aux_le_lem_914 (D.det v) D.aux_sym_228 _ _ (D.int v)).2.trans ((le_abs_self _).trans ((aux_le_lem_2748 _ _).trans ?_))
    rw [fib _ ne]
    exact mul_le_mul_of_nonneg_right ((aux_lem_5951 (D.int v)).aux_sym_9458 hM).1 (aux_sym_6881 _)
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => con v
  have deg := D.aux_eq_lem_4728
  rw [aux_sym_10033.AuxStruct29.AuxNs6552, D.aux_sym_228.aux_eq_lem_7502 pt] at deg
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← aux_sym_10033.AuxStruct29.aux_sym_5734] at sum
  nlinarith [sq_nonneg (D.aux_sym_5734 - 2 * N)]

theorem aux_le_lem_3761 (L : AuxNs2646 M hM) {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) : ∃ h : aux_sym_6440 L.S,
    (∀ s, L.aux_sym_7362 s h = D.aux_sym_228.aux_sym_347 (s, 1)) ∧ aux_sym_740 h D.aux_sym_5734 ∧ L.integralEnnrealNnrealDef h ≠ ∞ ∧ (L.integralEnnrealNnrealDef h).toReal ≤ (D.aux_sym_5734 : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.aux_sym_7362 s h = D.aux_sym_228.aux_sym_347 (s, 1) := fun s => aux_sym_6440.ext (funext (ev s))
  refine ⟨h, fib, (L.aux_iff_lem_856 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact aux_lem_5951 (D.aux_lem_3719 (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (aux_le_lem_446 hM D)))
end AuxStruct209

theorem aux_lem_12647 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {hM : M.aux_sym_127 = 1} (L : AuxNs2646 M hM) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (hk : 0 < k)
    (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K)) (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ}
    (clip : ∀ s, dist (Φ s) ((Φ s).aux_decl_133 R) ≤ τ)
    (hβ : ∀ s, dist (aux_sym_5944 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : aux_sym_6440 L.S, aux_sym_740 χ R ∧ L.integralEnnrealNnrealDef χ ≠ ∞ ∧ (L.integralEnnrealNnrealDef χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.aux_sym_7362 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  set D := auxDef_6539 _ hc R fun v : Fin k => Φ (v : ℕ)
  have aux_sym_5734 : (D.aux_sym_5734 : ℝ) = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, D, auxDef_6539]
  obtain ⟨h, fib, range, fin, dg⟩ := aux_le_lem_3761 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [aux_sym_5734, pos.ne'] using range.smul (k : ℝ≥0)⁻¹
  · rw [L.eq_of_nnreal_lem_61]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin
  · rw [L.eq_of_nnreal_lem_61, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    exact dg.trans_eq (by rw [aux_sym_5734]; ring)
  · have aux_sym_10973 : dist (aux_sym_5944 p (fun v : Fin k => (v : ℕ)) D.z s) (aux_sym_5944 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ≤
        k * (τ + 1) := by
      refine (dist_sum_le_lem_22 p hc _ _ s).trans ((Finset.sum_le_card_nsmul _ _ (τ + 1) fun v _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [dist_comm]
      exact (dist_le_lem_110 hM R _).trans (add_le_add_left (clip _) 1)
    have aux_sym_10131 : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [L.eq_of_nnreal_lem_328, fib, ← aux_eq_lem_16577 p hc hM D (fun _ => rfl) s, aux_sym_10131, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv,
      NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    linarith [dist_triangle (aux_sym_5944 p (fun v : Fin k => (v : ℕ)) D.z s)
      (aux_sym_5944 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end aux_sym_4249.aux_sym_1256.AuxNs4126
