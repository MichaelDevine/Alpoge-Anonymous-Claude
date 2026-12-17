import Proofs.Topology.ZmodPrimeFilter5
import Proofs.Measure.MeasureZmodPrimeLe52
import Proofs.Measure.MeasureZmodPrime57
import Proofs.Measure.MeasureMatrixDetLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_1256.AuxNs284 (aux_sym_118)

section AuxNs5259
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def finsetDef_359 (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def auxDef_1360 (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem eq_of_prime_lem_150 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (z : Fin k → M.F)
    (s : ℤ) : aux_sym_5944 p c z s = aux_sym_10283 p (finsetDef_359 K c) (auxDef_1360 c z) ((s : K) : OnePoint K) := rfl

private theorem aux_eq_zero_lem_1133 {z : Fin k → M.F} (hz : ∀ i, (z i).aux_sym_181 = 0) (v : OnePoint K) :
    (auxDef_1360 c z v).aux_sym_181 = 0 := by
  unfold auxDef_1360
  split_ifs
  · exact hz _
  · exact aux_sym_6440.aux_sym_8397

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem aux_eq_lem_9578 (z : Fin k → M.F) (i : Fin k) : auxDef_1360 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [auxDef_1360, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem sum_eq_lem_347 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ finsetDef_359 K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem card_eq_lem_177 : (finsetDef_359 K c).card = k := by
  classical
  rw [finsetDef_359, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e), Finset.card_univ,
    Fintype.card_fin]
end AuxNs5259

private theorem aux_ne_lem_128 {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b) (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem aux_ne_lem_261 (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((aux_sym_118 (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠ ((aux_sym_118 (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, AuxNs284.aux_injective_lem_112 K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (aux_ne_lem_128 (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (aux_ne_lem_128 (by omega) (by omega))
  · refine aux_ne_lem_128 (p := p) ?_ ?_ e.symm
    · simp only [aux_sym_118]; omega
    · simp only [aux_sym_118]; omega

theorem aux_lem_4180 : dist_sum_aux := by
  intro p _ _ V n t η l ν q aux_sym_7415 hν aux_sym_425
  unfold distNnrealDef_5 at aux_sym_425
  have t0 : 0 < t := by linarith [aux_sym_7415.aux_sym_7269]
  have t1 : 1 ≤ t := by linarith [aux_sym_7415.aux_sym_7269]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have aux_sym_8910 : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [aux_sym_7415.par.aux_sym_1247])
  have aux_sym_1493 : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [aux_sym_7415.pow, pow_add t 7 13, aux_sym_7415.aux_sym_7269]
  have hh : (aux_sym_1709 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at aux_sym_425 hl aux_sym_8910
  generalize hH : aux_sym_1709 t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [aux_sym_7415.par.lp]
    exact_mod_cast this
  have aux_sym_3657 : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := aux_ne_lem_261 (AlgebraicClosure (ZMod p)) hp
  have aux_sym_5270 : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := aux_sym_5944 p c' z
  have hz : ∑ i, aux_sym_2804 (z i) = k * ν := by simp [z, fun σ => (aux_sym_425 σ).1]
  have h_step_44174 : ∀ σ, aux_sym_2804 (g σ) = aux_sym_2804 (g 0) := fun σ => by
    simp only [g, eq_of_prime_lem_150]
    exact aux_eq_lem_14450 p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * aux_sym_2804 (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := aux_sym_425 σ
  obtain ⟨low, aux_sym_3679⟩ := hg (g σ) rfl
  have h_step_14260 : aux_sym_2804 ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * aux_sym_2804 (g σ) := by rw [aux_eq_lem_14871]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, aux_sym_10020.dist_eq_of_nnreal_lem]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one aux_sym_5270).2 hl)
  refine ⟨by rw [h_step_14260, h_step_44174], hdist, fun a ha => ?_⟩
  set G := aux_sym_2804 (g σ) with hG
  have aux_sym_4746 : 0 ≤ G := aux_sym_6881 _
  rw [← h_step_44174 σ, ← hG]
  have key : k * ν - G ≤ auxDef_6913 η l / (ν - 1) := by
    have aux_sym_2679 : 0 ≤ k * ν - G := by linarith [(sum_le_lem_52 p hc' z σ).trans_eq hz]
    have aux_sym_827 : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := AuxNs284.dist_le_lem_127 (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, h_step_14260, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have aux_sym_9222 : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [aux_sym_7415.aux_sym_7269]
    have h_step_36882 : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) aux_sym_5270.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ aux_sym_5270.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * auxDef_6913 η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) aux_sym_2679]
    exact le_of_mul_le_mul_left this (by positivity)
  have aux_sym_9193 : Disjoint (finsetDef_359 (AlgebraicClosure (ZMod p)) (aux_sym_118 (h + 2))) (finsetDef_359 _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [finsetDef_359, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := AuxNs1028.dist_sum_le_of_nnreal_lem_2 p V.mass _ _ aux_sym_9193 (by rw [card_eq_lem_177 hc']; exact aux_sym_3657) (auxDef_1360 (aux_sym_118 (h + 2)) a)
    (fun _ => 0) (auxDef_1360 c' z)
    (fun v => ⟨aux_eq_zero_lem_1133 ha v, aux_sym_6440.aux_sym_8397, aux_eq_zero_lem_1133 (fun i => (aux_sym_425 _).2.1) v⟩) (k : ℝ≥0)
    (by rw [card_eq_lem_177 hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ finsetDef_359 _ c', aux_sym_2804 (auxDef_1360 c' z v) = k * ν := by
    rw [sum_eq_lem_347 hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg aux_sym_2804 (aux_eq_lem_9578 hc' z i)
  simp only [aux_sym_4274, aux_eq_zero_lem_235, Finset.sum_const_zero, add_zero, sum_eq_lem_347 hc, aux_eq_lem_9578 hc, hz',
    ← eq_of_prime_lem_150] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (aux_sym_118 (h + 2) v)) * G) - G * (k * ν - G) ≤
    aux_sym_6129 (aux_sym_5944 p (aux_sym_118 (h + 2)) a σ) (g σ) at test
  change _ ≤ aux_sym_6129 (aux_sym_5944 p (aux_sym_118 (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [eq_of_nnreal_lem_359]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (aux_sym_118 (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (aux_sym_118 (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (aux_sym_118 (h + 2) v))) - auxDef_6913 η l / (ν - 1))
      ≤ aux_sym_6129 (aux_sym_5944 p (aux_sym_118 (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key aux_sym_4746]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end aux_sym_5167.E.AuxNs6720
