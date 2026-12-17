import Proofs.Topology.ZmodPrimeFilter15
import Proofs.Measure.MeasureZmodPrimeLe11
import Proofs.Measure.MeasureZmodPrime
import Proofs.Measure.MeasureMatrixDetLe

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_10020

namespace AuxNs5356

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem dist_nnreal_eq_lem_2 (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * aux_sym_2804 x ^ 2 - aux_sym_2804 y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_lem, aux_eq_lem_14871, aux_sym_1725, hc, aux_sym_6129]
  ring

theorem dist_nnreal_le_lem_22 (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ aux_sym_2804 x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ aux_sym_2804 x - aux_sym_2804 y / 2 + e ^ 2 / c := by
  have h4 := dist_nnreal_eq_lem_2 x y
  have hr : aux_sym_2804 y ≤ aux_sym_2804 x + dist y x := by
    have := dist_triangle y x 0
    unfold aux_sym_2804
    linarith
  have aux_sym_6653 : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have aux_sym_2439 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * aux_sym_2804 x - aux_sym_2804 y := by linarith
  have h_step_12493 : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ aux_sym_6653 hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (aux_sym_2804 x - aux_sym_2804 y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * aux_sym_2804 x - aux_sym_2804 y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA aux_sym_2439]
    nlinarith [sq_nonneg (aux_sym_2804 x - aux_sym_2804 y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end AuxNs5356

theorem aux_lem_26177 : AuxNs5356 := fun x y e c hd hc hx => by
  have := AuxNs5356.dist_nnreal_le_lem_22 x y e c hd hc hx
  linarith

end aux_sym_5167.E.AuxNs6720

end

end

section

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

private theorem eq_of_prime_lem_150 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (z : Fin k → M.F)
    (s : ℤ) : aux_sym_5944 p c z s = aux_sym_10283 p (finsetDef_359 K c) (auxDef_1360 c z) ((s : K) : OnePoint K) := rfl

private theorem aux_eq_zero_lem_1133 {z : Fin k → M.F} (hz : ∀ i, (z i).aux_sym_181 = 0) (v : OnePoint K) :
    (auxDef_1360 c z v).aux_sym_181 = 0 := by
  unfold auxDef_1360
  split_ifs
  · exact hz _
  · exact aux_sym_6440.aux_sym_8397

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem aux_eq_lem_9578 (z : Fin k → M.F) (i : Fin k) :
    auxDef_1360 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [auxDef_1360, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem sum_eq_lem_347 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ finsetDef_359 K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem card_eq_lem_177 : (finsetDef_359 K c).card = k := by
  classical
  rw [finsetDef_359, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e),
      Finset.card_univ,
    Fintype.card_fin]
end AuxNs5259

private theorem aux_ne_lem_128 {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b)
    (hp : b - a < p) :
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
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠
          ((aux_sym_118 (h + 2) v : ℤ) : K) := by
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
  have test := AuxNs1028.dist_sum_le_of_nnreal_lem_2 p V.mass _ _ aux_sym_9193 (by rw [card_eq_lem_177 hc']; exact aux_sym_3657)
      (auxDef_1360 (aux_sym_118 (h + 2)) a)
    (fun _ => 0) (auxDef_1360 c' z)
    (fun v => ⟨aux_eq_zero_lem_1133 ha v, aux_sym_6440.aux_sym_8397, aux_eq_zero_lem_1133 (fun i => (aux_sym_425 _).2.1) v⟩)
        (k : ℝ≥0)
    (by rw [card_eq_lem_177 hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ finsetDef_359 _ c', aux_sym_2804 (auxDef_1360 c' z v) = k * ν := by
    rw [sum_eq_lem_347 hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg aux_sym_2804 (aux_eq_lem_9578 hc' z i)
  simp only [aux_sym_4274, aux_eq_zero_lem_235, Finset.sum_const_zero, add_zero, sum_eq_lem_347 hc,
      aux_eq_lem_9578 hc, hz',
    ← eq_of_prime_lem_150] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (aux_sym_118 (h + 2) v)) * G) - G *
      (k * ν - G) ≤
    aux_sym_6129 (aux_sym_5944 p (aux_sym_118 (h + 2)) a σ) (g σ) at test
  change _ ≤ aux_sym_6129 (aux_sym_5944 p (aux_sym_118 (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [eq_of_nnreal_lem_359]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (aux_sym_118 (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (aux_sym_118 (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (aux_sym_118 (h + 2) v))) - auxDef_6913
      η l / (ν - 1))
      ≤ aux_sym_6129 (aux_sym_5944 p (aux_sym_118 (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key aux_sym_4746]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end aux_sym_5167.E.AuxNs6720

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_1256.AuxNs284 (aux_sym_118)

namespace AuxNs2159

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X]

theorem dist_le_lem_234 (x y : X) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := by
  unfold aux_sym_2804
  linarith [dist_triangle x y 0]

theorem aux_le_lem_4502 (x y : X) : aux_sym_6129 x y ≤ aux_sym_2804 x * aux_sym_2804 y := by
  have h₁ := dist_le_lem_234 x y
  have h₂ := dist_le_lem_234 y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (aux_sym_2804 x - aux_sym_2804 y)) * (dist x y + (aux_sym_2804 x - aux_sym_2804 y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold aux_sym_6129
  nlinarith

end AuxNs2159

open AuxNs2159 in
theorem aux_lem_5306 : AuxNs2159 := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he aux_sym_6589
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have h_step_12154 : (0 : ℝ) < t := by linarith [hR.aux_sym_7269]
  have h_step_27146 : 3 / t ≤ 1 := by rw [div_le_one h_step_12154]; linarith [hR.aux_sym_7269]
  have h_step_32091 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := dist_le_lem_234 (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have h_step_40290 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (aux_sym_118 _ v))) - auxDef_6913 η l / (ν - 1) ≤
      aux_sym_2804 (aux_sym_5944 p (aux_sym_118 _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (aux_sym_6589 v).2.2.1).trans (aux_le_lem_4502 _ _)
    rw [(hγ σ).1, mul_comm (aux_sym_2804 _)] at h
    exact le_of_mul_le_mul_left h h_step_40290
  have aux_sym_10268 : ∀ v, aux_sym_2804 (a v) - μ + dist (a v) (γ (aux_sym_118 _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, aux_sym_4921, -, ha⟩ := aux_sym_6589 v
    obtain ⟨h_step_5757, h_step_5799, -⟩ := hγ (aux_sym_118 _ v)
    have aux_sym_5980 := (hq (aux_sym_118 _ v)).1
    have h_step_10538 : dist (y v) (γ (aux_sym_118 _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (aux_sym_118 _ v)) (γ (aux_sym_118 _ v)),
          dist_comm (q (aux_sym_118 _ v)) (γ (aux_sym_118 _ v))]
    have hay := dist_le_lem_234 (a v) (aux_sym_182 v • y v)
    have h_step_35261 := dist_triangle (a v) (aux_sym_182 v • y v) (γ (aux_sym_118 _ v))
    unfold aux_sym_182 at hay h_step_35261 ha
    split_ifs at hay h_step_35261 ha ⊢ with aux_sym_3543
    · rw [one_smul] at hay h_step_35261 ha
      have hr := dist_le_lem_234 (y v) (q (aux_sym_118 _ v))
      rw [hy, aux_sym_5980] at hr
      rw [hy] at hay
      linarith
    · have h_step_6520 := hH (γ (aux_sym_118 _ v)) (y v) e ν (by linarith) (by linarith) (by rw [h_step_5757]; linarith)
      rw [aux_sym_10020.aux_eq_lem_14871, hy] at hay
      rw [hy] at h_step_6520
      push_cast at hay h_step_6520
      linarith
  have hsum : ∑ v : Fin (aux_sym_1709 t + 2), (aux_sym_2804 (a v) - μ + dist (a v) (γ (aux_sym_118 _ v))) ≤
      2 * (2 * e + 2 * r₀) + aux_sym_1709 t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => aux_sym_10268 v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, aux_sym_2804 (a v) - ∑ v, (μ - dist (a v) (γ (aux_sym_118 _ v))) =
      ∑ v, (aux_sym_2804 (a v) - μ + dist (a v) (γ (aux_sym_118 _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_step_19785 : auxDef_1071 t η l ν e (2 * r₀) =
      auxDef_6913 η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + aux_sym_1709 t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold auxDef_1071
    ring
  rw [h_step_19785]
  linarith

end aux_sym_5167.E.AuxNs6720

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_1256.AuxNs284 (aux_sym_118)

namespace AuxNs6237

section Field
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem aux_eq_lem_5627 {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    aux_sym_5944 p c z s = z 0 ⊞₂ z 1 := by
  classical
  have aux_sym_5829 : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) =
      ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold aux_sym_5944
  rw [eq_of_finset_lem_73 (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (aux_sym_5829 0) (aux_sym_5829 1))
    convert aux_eq_lem_6162 p _ _ ne
  · intro v aux_sym_6589
    rcases Finset.mem_insert.1 aux_sym_6589 with rfl | aux_sym_6589
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 aux_sym_6589]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v aux_sym_6589 hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
    rw [aux_sym_5829]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end AuxNs6237

open AuxNs6237 in
theorem aux_lem_5909 : AuxNs6237 := by
  intro p _ _ V k z r σ hk hz
  have hc := AuxNs284.aux_injective_lem_112 (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : aux_sym_5944 p (aux_sym_118 _) z' σ = z 0 ⊞₂ z 1 := by
    rw [aux_eq_lem_5627 p hc z' (fun v aux_sym_6589 => ite_eq_left_iff.2 fun h => absurd aux_sym_6589 h) σ]
    simp [z']
  rw [← two]
  refine (dist_sum_le_lem_22 p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have aux_sym_3399 : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => aux_sym_3399 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self,
                                                                    zero_add]
  exact sum

end aux_sym_5167.E.AuxNs6720

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs5684

theorem sum_eq_lem_825 (k : ℕ) : ∑ v : Fin (k + 2), (aux_sym_182 v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [aux_sym_182, Fin.val_succ]
  ring

end AuxNs5684

theorem aux_lem_25727 : AuxNs5684 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj h_step_41229 h_step_1551
  have ok := hs.ok
  obtain ⟨C', rfl, aux_sym_903⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_9 (C₀ := 10) hA le_rfl 1
      (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  have aux_sym_903 := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_903 s ok
  have hw := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_24 s ok
  have h_step_21241 := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_5167.aux_sym_2357.aux_lem_28924 8 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))
    (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))) s ok
  obtain ⟨ht, aux_sym_3877, h_step_17263⟩ := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_13 s ok
  rw [pow_one] at h_step_21241
  have hlo : 0 ≤ lo (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam := by linarith [hw.aux_sym_4805]
  have e : (aux_sym_2232 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam : ℝ) = lo (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam :=
      Real.coe_toNNReal _ hlo
  have aux_sym_5952 : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, h_step_23599⟩ := aux_sym_903 U.y₁ U.y₂ _ _ _ _ U.fld_677 U.fld_1268 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := aux_sym_2232 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s + 1 + (aux_sym_5167.aux_sym_2357.aux_decl_268 s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (aux_sym_1709 (aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 2), ∃ u, A.AuxNs1526 u ∧ auxDef_4865 u 1 R ∧
      d.D u ≤ aux_sym_182 v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (aux_sym_182 v • c • w) ≤
          2 ∧ |u.aux_sym_181| ≤ 2 := by
    intro v
    have aux_sym_6589 : (aux_sym_182 v : ℝ) ≤ 1 := by unfold aux_sym_182; split_ifs <;> norm_num
    obtain ⟨u, fin, aux_sym_5647, hD, aux_sym_3679, mean⟩ := (hz.smul hA (aux_sym_182 v)).aux_decl_82 hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s + 1 + (aux_sym_5167.aux_sym_2357.aux_decl_268 s + 1) + 1) := by positivity
        nlinarith [(aux_sym_182 v).2])
    exact ⟨u, fin, aux_sym_5647, hD, by simpa using aux_sym_3679, by simpa using mean⟩
  choose u fin aux_sym_5647 hD aux_sym_3679 mean using round
  have h_step_47938 : ∀ v, (aux_sym_182 v • U.g v • c • w).aux_sym_181 = 0 := fun v => by
    rw [aux_sym_6440.aux_sym_1080, (aux_eq_lem_2011 _ _).2, hz.mean, mul_zero]
  have h_step_42453 : ∀ v, dist (U.g v • u v) (aux_sym_182 v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (aux_sym_182 v), _root_.dist_smul]
    exact aux_sym_3679 v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, aux_sym_2804 (c • w), ?_, fun v => ⟨(fin v).aux_sym_192 _,
    aux_iff_lem_984.1 ((aux_lem_28232 (U.g v)).2 (aux_sym_5647 v)), by
      rw [(aux_eq_lem_2011 _ _).2]; exact mean v, by
        rw [aux_sym_2804, aux_sym_2804, ← _root_.dist_smul (U.g v) (c • w) 0, aux_sym_9332], h_step_42453 v,
    (dist_le_lem_184 (aux_eq_lem_4943 A) _ (h_step_47938 v)).1.trans (h_step_42453 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.aux_eq_lem_5493 _ (fin v)
      _ ≤ ∑ v, (aux_sym_182 v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) :=
          Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, AuxNs5684.sum_eq_lem_825, e, aux_sym_134]
        push_cast
        ring
  · have hti : lo (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam * s.aux_sym_1530 1 ≤ 1 := by
      rw [Sc.aux_sym_1530, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.aux_sym_1834.aux_decl_400 U.lift₂).aux_decl_400 h_step_23599).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [aux_eq_lem_8263]
    refine AuxNs284.dist_le_of_zmod_lem (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.aux_sym_575 U.aux_sym_5191 (fun E E' hE h_step_42058 => ?_) _
        (U.hat p v).1
      (U.hat p v).2
    rw [AuxNs284.aux_sym_5829, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.aux_eq_lem_1073, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, e]
    have h₄ := (dist_triangle _ _ _).trans
        (add_le_add h₃ (dist_lem_19 _ _ ((𝒮 p).aux_decl_62 ((𝒮 p).T.aux_sym_10526 j 1 E))
      ((𝒮 p).aux_decl_62 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' h_step_42058]

end aux_sym_5167.E.AuxNs6720

end

end
