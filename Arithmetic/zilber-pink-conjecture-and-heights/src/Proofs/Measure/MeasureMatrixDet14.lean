module

public import Proofs.Measure.MeasurePrimeEventuallyLe5
public import Proofs.Measure.MeasureFilterDistLe23

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

section AuxStruct209
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_5951 {z : M.F} {R : ℕ} (h : aux_sym_10033.AuxNs2652 z R) : aux_sym_740 z R := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨hlo, fun a ha => ?_⟩
  have hR : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by
    have : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this
  rw [hc a, ← le_bot_iff, ← hhi]
  exact z.anti hR

theorem dist_le_lem_110 (hM : M.aux_sym_127 = 1) (R : ℕ) (z : M.F) :
    dist z (aux_sym_10033.aux_decl_664 R z) ≤ dist z (z.aux_decl_133 R) + 1 := by
  have h_step_43166 : dist (z.aux_decl_133 R) (aux_sym_10033.aux_decl_664 R z) ≤ 1 := by
    have := aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos (z.aux_decl_133 R)
    rwa [show aux_sym_127 (M.Sub Unit) = 1 from hM, Real.sqrt_one, mul_one] at this
  linarith [dist_triangle z (z.aux_decl_133 R) (aux_sym_10033.aux_decl_664 R z)]

def auxDef_6539 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) :
    aux_sym_10033.AuxStruct29 M k where
  g v := aux_sym_10033.aux_sym_439 (c v : OnePoint K)
  det v := det_lem_46 (c v)
  aux_sym_6434 := aux_lem_11125 h
  z v := aux_sym_10033.aux_decl_664 R (z v)
  R _ := R
  int v := aux_sym_10033.aux_lem_6400 R (z v)

variable [Infinite K] {hM : M.aux_sym_127 = 1}

theorem aux_le_lem_446 (hM : M.aux_sym_127 = 1) {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) :
    D.aux_sym_228.aux_sym_92 ≤ (D.aux_sym_5734 : ℝ) ^ 2 / 4 := by
  have p₀ : ((1, 0) : K × K) ≠ 0 := by simp
  set N := aux_sym_2804 (D.aux_sym_228.aux_sym_347 (1, 0))
  have h_step_23817 : ∀ p : K × K, p ≠ 0 → aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) = N := fun p hp =>
    (sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by rw [← D.aux_sym_228.aux_eq_lem_7502 hp, D.aux_sym_228.aux_eq_lem_7502 p₀])
  have hcon : ∀ v, D.aux_sym_228.matrixDef_241 (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have hp : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun h0 => D.det v (by
      simp_all [Matrix.det_fin_two])
    refine (aux_sym_10033.aux_le_lem_914 (D.det v) D.aux_sym_228 _ _ (D.int v)).2.trans
      ((le_abs_self _).trans ((aux_le_lem_2748 _ _).trans ?_))
    rw [h_step_23817 _ hp]
    exact mul_le_mul_of_nonneg_right ((aux_lem_5951 (D.int v)).aux_sym_9458 hM).1 (aux_sym_6881 _)
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hcon v
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← aux_sym_10033.AuxStruct29.aux_sym_5734] at hsum
  have aux_sym_8921 := D.aux_eq_lem_4728
  rw [aux_sym_10033.AuxStruct29.AuxNs6552, D.aux_sym_228.aux_eq_lem_7502 p₀] at aux_sym_8921
  nlinarith [sq_nonneg ((D.aux_sym_5734 : ℝ) - 2 * N)]

theorem aux_le_lem_3761 (L : AuxNs2646 M hM) {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) : ∃ h : aux_sym_6440 L.S,
    (∀ s, L.aux_sym_7362 s h = D.aux_sym_228.aux_sym_347 (s, 1)) ∧ aux_sym_740 h D.aux_sym_5734 ∧ L.integralEnnrealNnrealDef h ≠ ∞ ∧
      (L.integralEnnrealNnrealDef h).toReal ≤ (D.aux_sym_5734 : ℝ) ^ 2 / 4 := by
  obtain ⟨h, aux_sym_398, aux_sym_4448, -⟩ := L.hn D
  have h_step_23817 : ∀ s, L.aux_sym_7362 s h = D.aux_sym_228.aux_sym_347 (s, 1) := fun s => aux_sym_6440.ext (funext (aux_sym_398 s))
  have hle : L.integralEnnrealNnrealDef h ≤ ENNReal.ofReal ((D.aux_sym_5734 : ℝ) ^ 2 / 4) :=
    aux_sym_4448.trans (ENNReal.ofReal_le_ofReal (aux_le_lem_446 hM D))
  refine ⟨h, h_step_23817, ?_, (hle.trans_lt ENNReal.ofReal_lt_top).ne,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hle⟩
  rw [← L.aux_iff_lem_856 0, h_step_23817]
  exact aux_lem_5951 (D.aux_lem_3719 (by simp))
end AuxStruct209

theorem aux_lem_12647 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {hM : M.aux_sym_127 = 1}
    (L : AuxNs2646 M hM) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ}
    (hk : 0 < k) (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K))
    (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ} (clip : ∀ s, dist (Φ s) ((Φ s).aux_decl_133 R) ≤ τ)
    (hβ : ∀ s, dist (aux_sym_5944 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s)
      ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : aux_sym_6440 L.S, aux_sym_740 χ R ∧ L.integralEnnrealNnrealDef χ ≠ ∞ ∧ (L.integralEnnrealNnrealDef χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.aux_sym_7362 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set D := auxDef_6539 _ hc R fun v : Fin k => Φ (v : ℕ)
  have h_step_10213 : (D.aux_sym_5734 : ℝ) = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, D, auxDef_6539]
  obtain ⟨h, h_step_23817, h_step_4819, hfin, aux_sym_4448⟩ := aux_le_lem_3761 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [h_step_10213, hk'.ne'] using h_step_4819.smul (k : ℝ≥0)⁻¹
  · rw [L.eq_of_nnreal_lem_61]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  · rw [L.eq_of_nnreal_lem_61, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ hk']
    exact aux_sym_4448.trans_eq (by rw [h_step_10213]; ring)
  · have aux_sym_9320 := (dist_sum_le_lem_22 p hc D.z (fun v => Φ (v : ℕ)) s).trans (Finset.sum_le_sum
      fun v (_ : v ∈ Finset.univ) => (dist_comm _ _).trans_le
        ((dist_le_lem_110 hM R _).trans (add_le_add_left (clip (v : ℕ)) 1)))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at aux_sym_9320
    have hΦ : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), one_smul]
    rw [L.eq_of_nnreal_lem_328, h_step_23817, ← aux_eq_lem_16577 p hc hM D (fun _ => rfl) s, hΦ, aux_sym_10020.dist_eq_of_nnreal_lem,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    linarith [dist_triangle (aux_sym_5944 p (fun v : Fin k => (v : ℕ)) D.z s)
      (aux_sym_5944 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end aux_sym_4249.aux_sym_1256.AuxNs4126
