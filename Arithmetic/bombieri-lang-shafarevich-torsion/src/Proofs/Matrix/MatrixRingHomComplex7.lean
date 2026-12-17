import Proofs.Measure.MeasurableMeasureIntegrable23

noncomputable section

open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_2249
section ring
variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} {T x y z : R}

def aux_sym_8406 (M : aux_sym_5046 n) (x y : Fin n → R) : R := ∑ j, ∑ k, M j k • (x j * y k)

theorem sum_eq_lem_286 (x y : Fin n → R) : aux_sym_8406 1 x y = ∑ j, x j * y j := by simp [aux_sym_8406, one_apply]

theorem sum_eq_lem_481 (M : aux_sym_5046 n) (x y : Fin n → R) : aux_sym_8406 M x y = ∑ j, x j * ∑ k, M j k • y k := by
  simp only [aux_sym_8406, Finset.mul_sum, mul_smul_comm]

theorem sum_eq_lem_625 (M : aux_sym_5046 n) (x y : Fin n → R) : aux_sym_8406 M x y = ∑ k, (∑ j, M j k • x j) * y k := by
  rw [aux_sym_8406, Finset.sum_comm]
  simp only [Finset.sum_mul, smul_mul_assoc]

theorem aux_sym_4646 (P Q : aux_sym_5046 n) (y : Fin n → R) (j : Fin n) : ∑ k, P j k • ∑ m, Q k m • y m = ∑ m, (P * Q) j m • y m := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem aux_sym_8248 (P M Q : aux_sym_5046 n) (x y : Fin n → R) :
    aux_sym_8406 M (fun j => ∑ l, P j l • x l) (fun k => ∑ m, Q k m • y m) = aux_sym_8406 (Pᵀ * M * Q) x y := by
  rw [sum_eq_lem_481]
  simp only [aux_sym_4646]
  refine ((sum_eq_lem_625 Pᵀ x fun j => ∑ m, (M * Q) j m • y m).symm.trans (sum_eq_lem_481 _ _ _)).trans ?_
  simp only [aux_sym_4646, sum_eq_lem_481, Matrix.mul_assoc]

theorem wt {x y : Fin n → R} {c d : ℂ} (h : ∀ j, aux_sym_7418 T (x j) c) (h' : ∀ j, aux_sym_7418 T (y j) d) (M : aux_sym_5046 n) (s : ℂ) :
    aux_sym_7418 T (s • aux_sym_8406 M x y) (c + d) := by
  have k : ∀ j k, T * (x j * y k) - x j * y k * T = (c + d) • (x j * y k) := fun j k => by
    rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← h j, ← h' k]
    noncomm_ring
  rw [aux_sym_7418, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (c + d)]
  simp only [aux_sym_8406, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, k]
  simp only [Finset.smul_sum, smul_comm (c + d)]

omit [Algebra ℂ R] in
theorem aux_decl_411 (h : x * z + z * x = 0) (h' : y * z + z * y = 0) : Commute (x * y) z := by
  show x * y * z = z * (x * y)
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h', mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]

theorem aux_decl_91 {x : Fin n → R} {c : Fin n → ℂ} (h : ∀ j, x j * z + z * x j = c j • 1) (d : Fin n → ℂ) :
    (∑ j, d j • x j) * z + z * ∑ j, d j • x j = (∑ j, d j * c j) • 1 := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, h, smul_smul, Finset.sum_smul]

theorem sum_eq_zero_of_complex_lem_2 {x : Fin n → R} (h : ∀ j, x j * z + z * x j = 0) (d : Fin n → ℂ) : (∑ j, d j • x j) * z + z * ∑ j, d j • x j = 0 := by
  simpa using aux_decl_91 (c := 0) (fun j => (h j).trans (zero_smul _ _).symm) d

theorem aux_lem_290 {a b a' b' : Fin n → R} (aux_sym_1895 : ∀ j k, a j * a' k + a' k * a j = (1 : aux_sym_5046 n) j k • 1) (aux_sym_1749 : ∀ j k, b j * b' k + b' k * b j = (1 : aux_sym_5046 n) j k • 1)
    (aux_sym_1303 : ∀ j k, b' k * a j + a j * b' k = 0) (aux_sym_10261 : ∀ j k, b j * a' k + a' k * b j = 0) {g g' : aux_sym_5046 n} (h : g * g' = 1) :
    aux_sym_8406 g a b * aux_sym_8406 g' b' a' - aux_sym_8406 g' b' a' * aux_sym_8406 g a b = ∑ j, (a j * a' j + b j * b' j - 1) := by
  have e : ∑ j, (∑ k, g' k j • b' k) * ∑ k, g j k • b k = ∑ j, b' j * b j := by
    have := aux_sym_8248 g'ᵀ 1 g b' b
    rwa [transpose_transpose, Matrix.mul_one, mul_eq_one_comm.1 h, sum_eq_lem_286, sum_eq_lem_286] at this
  have k : ∀ j l, (∑ k, g j k • b k) * (∑ k, g' k l • b' k) + (∑ k, g' k l • b' k) * ∑ k, g j k • b k = (1 : aux_sym_5046 n) j l • 1 := fun j l => by
    rw [← h, mul_apply]
    refine aux_decl_91 (fun k => (add_comm _ _).trans ((aux_decl_91 (fun m => (add_comm _ _).trans (aux_sym_1749 k m)) _).trans ?_)) _
    simp [one_apply]
  have aux_sym_5336 := fun j l => sum_eq_zero_of_complex_lem_2 (aux_sym_1303 j) fun k => g' k l
  have aux_sym_5555 := fun j l => sum_eq_zero_of_complex_lem_2 (fun k => aux_sym_10261 k l) (g j)
  rw [sum_eq_lem_481, sum_eq_lem_625]
  generalize hβ : (fun j => ∑ k, g j k • b k) = β at k
  generalize hβ' : (fun j => ∑ k, g' k j • b' k) = β' at k
  simp only [congrFun hβ, congrFun hβ'] at e k aux_sym_5336 aux_sym_5555 ⊢
  have t : ∀ j l, a j * β j * (β' l * a' l) - β' l * a' l * (a j * β j) = (1 : aux_sym_5046 n) j l • (a j * a' l - β' l * β j) := fun j l => by
    calc _ = a j * (β j * β' l + β' l * β j) * a' l - β' l * (a j * a' l + a' l * a j) * β j
        - (β' l * a j + a j * β' l) * (β j * a' l) + β' l * a j * (β j * a' l + a' l * β j) := by noncomm_ring
      _ = _ := by simp only [k, aux_sym_1895, aux_sym_5336, aux_sym_5555, mul_smul_comm, smul_mul_assoc, mul_one, zero_mul, mul_zero, sub_zero, add_zero, smul_sub]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun l j => β' l * a' l * (a j * β j))]
  simp only [← Finset.sum_sub_distrib, t, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_sub_distrib, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := aux_sym_1749 j j
  rw [one_apply_eq, one_smul] at this
  rw [← this]
  abel

theorem aux_sym_209 {a b : Fin n → R} (aux_sym_1895 : ∀ j k, a j * a k + a k * a j = 0) (aux_sym_1749 : ∀ j k, b j * b k + b k * b j = 0)
    (aux_sym_1303 : ∀ j k, a j * b k + b k * a j = 0) (M : aux_sym_5046 n) : IsNilpotent (aux_sym_8406 M a b) := by
  have aux_sym_741 : ∀ j k l, Commute (a j * b k) (a l) := fun j k l => aux_decl_411 (aux_sym_1895 j l) ((add_comm _ _).trans (aux_sym_1303 l k))
  rw [aux_sym_8406, ← Fintype.sum_prod_type']
  refine Commute.isNilpotent_sum (fun p _ => IsNilpotent.smul ⟨2, ?_⟩ _) fun p q _ _ =>
    (((aux_sym_741 _ _ _).mul_right (aux_decl_411 (aux_sym_1303 _ _) (aux_sym_1749 _ _))).smul_left _).smul_right _
  have : b p.2 * b p.2 = 0 := by
    rw [← one_smul ℂ (b p.2 * b p.2), ← add_halves (1 : ℂ), add_smul, ← smul_add, aux_sym_1749, smul_zero]
  rw [sq, ← mul_assoc, (aux_sym_741 _ _ _).eq, mul_assoc, mul_assoc, this, mul_zero, mul_zero]

theorem aux_sym_121 (sl : complexDef_524) {L Λ L' Λ' h P P' : R} (s : AuxStruct301 L Λ h) (s' : AuxStruct301 L' Λ' h) (p : P * P' = 1) (p' : P' * P = 1)
    (hL : P * L = L' * P) (hh : P * h = h * P) : P * Λ = Λ' * P := by
  have i : ∀ {X Y : R}, P * X = Y * P → P' * Y = X * P' := fun {X Y} e => by
    rw [← mul_one (P' * Y), ← p, mul_assoc, ← mul_assoc Y, ← e, ← mul_assoc, ← mul_assoc, p', one_mul]
  have c : ∀ {X Y : R}, P * X = Y * P → Y * (P * Λ * P') - P * Λ * P' * Y = P * (X * Λ - Λ * X) * P' := fun {X Y} e => by
    rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc (P * Λ), i e]
    noncomm_ring
  have := sl R L' Λ' h (P * Λ * P' - Λ') 1 s' (sub_eq_zero.1 (by
    rw [mul_sub, sub_mul, sub_sub_sub_comm, c hL, s.aux_sym_10223, s'.aux_sym_10223, hh, mul_assoc, p, mul_one, sub_self])) (by
    rw [aux_sym_7418, mul_sub, sub_mul, sub_sub_sub_comm, c hh, s.hΛ, s'.hΛ, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    norm_num)
  rw [← sub_eq_zero.1 this, mul_assoc (P * Λ), p', mul_one]
end ring

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V)

theorem aux_sym_4055 {x y : Fin n → V →L[ℂ] V} (h : ∀ j, G.complexDef_106 (x j) (y j)) {M : aux_sym_5046 n} (hM : M.IsHermitian) {s : ℂ} (hs : starRingEnd ℂ s = -s) :
    G.complexDef_106 (s • aux_sym_8406 M x y) (-(s • aux_sym_8406 M x y)) := fun u v => by
  have h' : ∀ j u v, G.q (y j u) v = G.q u (x j v) := fun j u v => by rw [← G.complex_fld_2 v, ← h j, G.complex_fld_2]
  have m : ∀ j k, starRingEnd ℂ (M j k) = M k j := fun j k => hM.apply k j
  simp only [aux_sym_8406, _root_.neg_apply, _root_.smul_apply, _root_.sum_apply, mul_apply_eq_comp,
    map_neg, map_sum, ContinuousLinearMap.map_smulₛₗ, RingHom.id_apply, h _ _ v, h', hs, m, neg_smul]
  rw [Finset.sum_comm]

theorem aux_lem_185 (c c' d d' : ℂ) (w w' x x' : E n) : (c • (G.i w + d • G.i x)) * (c' • (G.i w' + d' • G.i x')) +
    (c' • (G.i w' + d' • G.i x')) * (c • (G.i w + d • G.i x)) = 0 := by
  have : _ = (c * c') • (G.i w * G.i w' + G.i w' * G.i w + d' • (G.i w * G.i x' + G.i x' * G.i w) + d • (G.i x * G.i w' + G.i w' * G.i x) +
    (d * d') • (G.i x * G.i x' + G.i x' * G.i x)) := rfl
  conv_lhs at this => simp only [G.ii, smul_zero, add_zero]
  rw [this]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  module

theorem aux_eq_lem_5 (g : aux_sym_5046 n) : G.L g = I • aux_sym_8406 g G.a G.b := rfl
theorem aux_sym_8615 (g : aux_sym_5046 n) : G.Λ g = -I • aux_sym_8406 g⁻¹ G.b' G.a' := by rw [AuxNs3443.Λ, aux_sym_8406, Finset.sum_comm]
theorem aux_sym_10896 (j : Fin n) : G.a' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + -I • G.i (I • Pi.single j 1)) := by
  rw [neg_smul, ← sub_eq_add_neg, AuxNs3443.a', AuxNs3443.aux_sym_1850]
theorem aux_sym_8738 (j : Fin n) : G.b' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + I • G.i (I • Pi.single j 1)) := rfl
theorem aux_sym_1895 (j k : Fin n) : G.a' j * G.a' k + G.a' k * G.a' j = 0 := by rw [aux_sym_10896, aux_sym_10896, aux_lem_185]
theorem aux_sym_10261 (j k : Fin n) : G.b' j * G.a' k + G.a' k * G.b' j = 0 := by rw [aux_sym_10896, aux_sym_8738, aux_lem_185]
theorem aux_sym_1749 (j k : Fin n) : G.b' j * G.b' k + G.b' k * G.b' j = 0 := by rw [aux_sym_8738, aux_sym_8738, aux_lem_185]
theorem aux_sym_1303 (j k : Fin n) : G.a j * G.b k + G.b k * G.a j = 0 := G.aux_sym_2758 _ _

theorem aux_decl_178 (M : aux_sym_5046 n) {x y : Fin n → V →L[ℂ] V} (h : ∀ j k, x j * y k + y k * x j = 0) {u : V} (h' : ∀ j, x j u = 0) : aux_sym_8406 M x y u = 0 := by
  simp [aux_sym_8406, fun j k => eq_neg_of_add_eq_zero_left (h j k), h']

theorem aux_eq_lem_5198 {A : E n →L[ℝ] E n} (l : ∀ w, A w = aux_sym_211 A *ᵥ w) (g : aux_sym_5046 n) : G.Γ A * G.L g = G.L (pull A g) * G.Γ A := by
  have f1 : ∀ j, aux_sym_9322 j ∘L A = ∑ l, aux_sym_211 A j l • aux_sym_9322 l := fun j => ContinuousLinearMap.ext fun w => by simp [aux_sym_9322, l w, mulVec, dotProduct]
  have f2 : ∀ j, aux_sym_4629 (aux_sym_9322 j) ∘L A = ∑ l, (aux_sym_211 A).map (starRingEnd ℂ) j l • aux_sym_4629 (aux_sym_9322 l) := fun j => ContinuousLinearMap.ext fun w => by
    simp [aux_sym_9322, aux_sym_4629, l w, mulVec, dotProduct]
  have e1 : ∀ j, G.Γ A * G.a j = (∑ l, aux_sym_211 A j l • G.a l) * G.Γ A := fun j => by simp only [AuxNs3443.a, G.fld_249, f1, map_sum, map_smul]
  have e2 : ∀ j, G.Γ A * G.b j = (∑ l, (aux_sym_211 A).map (starRingEnd ℂ) j l • G.b l) * G.Γ A := fun j => by simp only [AuxNs3443.b, G.fld_249, f2, map_sum, map_smul]
  rw [aux_eq_lem_5, aux_eq_lem_5, pull, ← aux_sym_8248, mul_smul_comm, smul_mul_assoc, aux_sym_8406, aux_sym_8406, Finset.mul_sum, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, e1, mul_assoc, e2, mul_assoc]

variable [FiniteDimensional ℂ V] (aux_sym_1508 : complexSumDef_33)
include aux_sym_1508

theorem aux_sym_1814 (j k : Fin n) : G.a j * G.a' k + G.a' k * G.a j = (1 : aux_sym_5046 n) j k • 1 ∧ G.b j * G.b' k + G.b' k * G.b j = (1 : aux_sym_5046 n) j k • 1 ∧
    G.a j * G.b' k + G.b' k * G.a j = 0 ∧ G.b j * G.a' k + G.a' k * G.b j = 0 := by
  have d := (aux_sym_1508 n V G).1
  rw [AuxNs3443.a, AuxNs3443.b, AuxNs3443.a', AuxNs3443.b', (d _ _).1, (d _ _).1, (d _ _).2.1, (d _ _).2.1]
  rcases eq_or_ne j k with rfl | e
  · simp [aux_sym_9322, aux_sym_4629]
    norm_num
  · simp [aux_sym_9322, aux_sym_4629, e]

theorem aux_lem_2326 {g : aux_sym_5046 n} (hg : g.PosDef) : AuxStruct301 (G.L g) (G.Λ g) G.h := by
  have aux_sym_1254 := (aux_sym_1508 n V G).2.2.2.2.2.2.1
  have aux_sym_3055 := wt (fun j => (aux_sym_1254 j).2.2.2.2.1) (fun j => (aux_sym_1254 j).2.2.2.2.2.1) g I
  have aux_sym_2416 := wt (fun j => (aux_sym_1254 j).2.2.2.2.2.2.2) (fun j => (aux_sym_1254 j).2.2.2.2.2.2.1) g⁻¹ (-I)
  rw [one_add_one_eq_two] at aux_sym_3055
  rw [← neg_add, one_add_one_eq_two] at aux_sym_2416
  rw [aux_eq_lem_5, aux_sym_8615]
  refine ⟨?_, aux_sym_3055, aux_sym_2416, (aux_sym_209 (aux_sym_1749 G) (aux_sym_1895 G) (aux_sym_10261 G) _).smul _⟩
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (-I), mul_neg, I_mul_I, neg_neg, one_smul, one_smul, AuxNs3443.h]
  exact aux_lem_290 (fun j k => (aux_sym_1814 G aux_sym_1508 j k).1) (fun j k => (aux_sym_1814 G aux_sym_1508 j k).2.1) (fun j k => (add_comm _ _).trans (aux_sym_1814 G aux_sym_1508 j k).2.2.1)
    (fun j k => (aux_sym_1814 G aux_sym_1508 j k).2.2.2) (mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 hg.isUnit))

end aux_sym_2249

open aux_sym_2249 in
theorem aux_lem_30151 : algHomComplexListDef → complexDef_524 → detComplexNormDef → detNormDef → complexSumDef_33 → detComplexDef_5 := by
  intro aux_sym_2780 sl lin aux_sym_9676 aux_sym_1508 n V _ _ _ G g hg
  obtain ⟨d1, -, -, aux_sym_5663, aux_sym_2809, aux_sym_1602, aux_sym_1254, -, dt, -, d0, -⟩ := aux_sym_1508 n V G
  have aux_sym_3055 := wt (fun j => (aux_sym_1254 j).1) (fun j => (aux_sym_1254 j).2.1) g I
  have aux_sym_2416 := wt (fun j => (aux_sym_1254 j).2.2.2.1) (fun j => (aux_sym_1254 j).2.2.1) g⁻¹ (-I)
  rw [aux_sym_7418, add_neg_cancel, zero_smul, sub_eq_zero] at aux_sym_3055 aux_sym_2416
  rw [← aux_eq_lem_5] at aux_sym_3055
  rw [← aux_sym_8615] at aux_sym_2416
  refine ⟨aux_lem_2326 G aux_sym_1508 hg, aux_sym_3055, aux_sym_2416, fun ξ => ?_, ?_, ?_, ?_, fun A hA a0 => ?_⟩
  · rw [AuxNs3443.L]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun j _ => Commute.sum_left _ _ _ fun k _ => Commute.smul_left ?_ _) _
    exact aux_decl_411 (G.aux_sym_2758 (aux_sym_9322 j) ξ) (G.aux_sym_2758 (aux_sym_4629 (aux_sym_9322 k)) ξ)
  · rw [aux_eq_lem_5]
    exact aux_sym_4055 G (fun j => G.aux_sym_8398 (aux_sym_9322 j)) hg.isHermitian conj_I
  · rw [aux_sym_8615]
    refine aux_sym_4055 G (fun j u v => ?_) hg.isHermitian.inv (by rw [map_neg, conj_I])
    rw [← G.complex_fld_2 v, AuxNs3443.b', ← (d1 0 _).2.2.1 v u, G.complex_fld_2, AuxNs3443.a']
  · rw [AuxNs3443.T, aux_eq_lem_5, aux_sym_8615]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, aux_decl_178 g (aux_sym_1303 G) fun j => (d0 j).1, aux_decl_178 g⁻¹ (aux_sym_10261 G) fun j => (d0 j).2, dt,
      smul_zero, sub_zero, add_zero]
  obtain ⟨-, aux_sym_1247, -, -, -, aux_sym_6523⟩ := (lin n).1 A hA
  obtain ⟨g1, g2, -⟩ := aux_sym_9676 n V G
  have pd := (aux_sym_6523 g).2.2.2 hg a0
  have hL := aux_eq_lem_5198 G aux_sym_1247 g
  obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ : ∃ B : E n →L[ℝ] E n, B ∘L A = .id ℝ _ ∧ A ∘L B = .id ℝ _ :=
    ⟨_, (A.toContinuousLinearEquivOfDetNeZero a0).coe_symm_comp_coe, (A.toContinuousLinearEquivOfDetNeZero a0).coe_comp_coe_symm⟩
  have hΛ : G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A := by
    refine aux_sym_121 sl (aux_lem_2326 G aux_sym_1508 hg) (aux_lem_2326 G aux_sym_1508 pd) (P' := G.Γ B) (by rw [← g2, aux_sym_8407, g1]) (by rw [← g2, aux_sym_6691, g1]) hL ?_
    rw [aux_sym_1602, mul_sub, sub_mul, (aux_sym_5663 A (.id ℝ _) (.id ℝ _) (by simp)).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine ⟨pd, (aux_sym_6523 g).2.2.1, hL, hΛ, ((aux_sym_2780 _ n (G.T g)).1 (G.T (pull A g)) (G.Γ A) ?_).2.symm⟩
  rw [AuxNs3443.T, AuxNs3443.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hL, hΛ, aux_sym_2809, mul_smul_comm, smul_mul_assoc,
    (aux_sym_5663 A (aux_sym_5531 n) (aux_sym_5531 n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1]

end aux_sym_7646.aux_sym_8701
