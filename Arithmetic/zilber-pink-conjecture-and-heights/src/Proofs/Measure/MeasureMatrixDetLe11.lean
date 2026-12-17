module

public import Proofs.Measure.MeasureZmodPrimeLe82

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs284
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020

theorem aux_le_lem_4130 {a b Z S β m : ℝ} (hS : 0 ≤ S) (h_step_18485 : S ≤ Z) (ha : |a - Z| ≤ β)
    (hb : |b - S| ≤ β) (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := And.intro (abs_le.1 ha) (abs_le.1 hb)
  nlinarith [sq_nonneg (Z - S), sq_nonneg (a - Z - 2 * (b - S))]

def aux_sym_118 (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem aux_injective_lem_112 (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (aux_sym_118 k v : K) := by
  intro v w h
  simp only [aux_sym_118, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (((CharP.natCast_eq_natCast K p).1 h).eq_of_lt_of_lt (v.2.trans_le hk)
    (w.2.trans_le hk))

theorem aux_eq_lem_4456 (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    aux_sym_9362 K !![1, ((v : ℕ) : ℤ); 0, 1] = aux_sym_10033.aux_sym_439 (((aux_sym_118 k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_9362, aux_sym_118, aux_sym_10033.aux_sym_439]

def auxDef_7061 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}
    (hk : Function.Injective fun v => (aux_sym_118 k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) R) : aux_sym_10033.AuxStruct29 M k where
  g v := aux_sym_9362 K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [aux_sym_9362, Matrix.det_fin_two]
  aux_sym_6434 v w h e := h (hk (by simpa [aux_sym_9362, aux_sym_118, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem aux_lem_4366 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k)
    (hg : ∀ v, D.g v = aux_sym_9362 K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.aux_sym_10349 ((Q : K), ((1 : ℤ) : K)) := by
  refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
  simpa [aux_sym_10033.AuxStruct29.aux_sym_378, hg, aux_sym_9362, add_comm] using hQ v

variable {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n j k : ℕ} {lam η α : ℝ}
  (S : AuxNs2966 aux_sym_1473 n lam η)

theorem dist_le_lem_139 (hk : k ≤ p) (D : aux_sym_10033.AuxStruct29 aux_sym_1473.M k)
    (hg : ∀ v, D.g v = aux_sym_9362 _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.aux_sym_10349 (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.aux_sym_347 (Q, (1 : ℤ))) (S.aux_decl_62 (aux_sym_5944 p (aux_sym_118 k) x Q)) ≤ ∑ v, dist (D.z v) (S.aux_decl_62 (x v)) := by
  have hc := aux_injective_lem_112 (aux_sym_7932 p) p hk
  have h := aux_eq_lem_16577 p hc aux_sym_1473.mass D (fun v => (hg v).trans (aux_eq_lem_4456 _ v)) Q
  rw [Int.cast_one] at hQ
  rw [aux_sym_10033.AuxStruct29.h, D.aux_eq_lem_13012 hQ] at h
  rw [Int.cast_one, ← h, AuxNs2966.aux_decl_62, ← aux_eq_lem_5917 p hc]
  exact dist_sum_le_lem_22 p hc _ _ Q

def aux_sym_5829 {W : zmodPrimeDef_17 p} (T : AuxStruct14 W n lam η) (j : ℕ) (α : ℝ) (E E' : aux_sym_1797 → ZMod (p ^ n)) : W.M.F :=
  aux_sym_2232 η lam • (T.aux_sym_10526 j α E ⊞₂ T.G j E')

theorem dist_le_of_zmod_lem {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : aux_sym_1797 → ℤ} (hX : Loc X)
    (hY : Loc Y) {z : aux_sym_1473.M.F} {δ : ℝ}
    (h : ∀ E E', aux_sym_7357 s E X → aux_sym_7357 s E' Y → dist z (S.aux_decl_62 (aux_sym_5829 S.T j α E E')) ≤ δ) (g : auxDef_4947)
    {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : aux_sym_7357 s E (aux_decl_574 g X)) (h_step_42058 : aux_sym_7357 s E' (aux_decl_574 g Y)) :
    dist (g • z) (S.aux_decl_62 (aux_sym_5829 S.T j α E E')) ≤ δ := by
  have back : ∀ F : aux_sym_1797 → ZMod (p ^ n), aux_decl_574 g (aux_decl_574 g⁻¹ F) = F := fun F => by
    simpa using aux_eq_lem_7773 g⁻¹ F
  have h₁ := (S.T.aux_sym_2680 j hj α hα).eqv g _ (hE.1.aux_decl_574 g⁻¹)
  have h₂ := (S.T.aux_sym_10068 j hj.le).eqv g _ (h_step_42058.1.aux_decl_574 g⁻¹)
  rw [back] at h₁ h₂
  have e : aux_sym_5829 S.T j α E E' = g • aux_sym_5829 S.T j α (aux_decl_574 g⁻¹ E) (aux_decl_574 g⁻¹ E') := by
    rw [aux_sym_5829, aux_sym_5829, smul_comm g, aux_sym_5795, AuxStruct14.aux_sym_10526, AuxStruct14.aux_sym_10526, h₁, h₂]
  rw [e, AuxNs2966.aux_eq_lem_13208, _root_.dist_smul]
  exact h _ _ (of_zmod_lem_20 hE hX) (of_zmod_lem_20 h_step_42058 hY)

theorem aux_le_lem_2379 {W : zmodPrimeDef_17 p} (T : AuxStruct14 W n lam η) (hj : j < n)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ aux_sym_197 η) (hl : 0 ≤ lo η lam) {E E'} (hE : AuxNs2909 E)
    (h_step_42058 : AuxNs2909 E') : aux_sym_2804 (aux_sym_5829 T j α E E') ≤ 2 * lo η lam * √(n * aux_sym_197 η) := by
  rw [aux_sym_5829, aux_eq_lem_14871, aux_sym_2232, Real.coe_toNNReal _ hl]
  nlinarith [aux_le_lem_3726 (T.aux_sym_10526 j α E) (T.G j E'), aux_le_lem_896 T hj hα hw hE, aux_le_lem_2839 T hj.le hw h_step_42058]

theorem aux_le_lem_6167 {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν)
    (hω : 0 ≤ ω) (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (h_step_50784 : 0 ≤ Z)
    (aux_sym_5944 : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have h_step_13602 : 0 < τ := by linarith
  have hA : 0 ≤ k * l ^ 2 * ω ^ 2 := by positivity
  have hβ' : β * ν * τ * 8 ≤ l * ω := by
    rw [le_div_iff₀ (by positivity)] at hβ; linarith
  have aux_sym_600 : η * τ ≤ 1 := by rwa [le_div_iff₀ h_step_13602] at hη
  rw [← mul_le_mul_iff_of_pos_left h_step_13602]
  have e : τ * ((1 + 3 / τ) * (k * l ^ 2 * ω ^ 2)) = (τ + 3) * (k * l ^ 2 * ω ^ 2) := by
    field_simp
  rw [e]
  have h_step_38984 : β * 8 ≤ l * ω := by nlinarith [mul_nonneg hβ₀ (by nlinarith : (0 : ℝ) ≤ ν * τ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_600 hA, mul_le_mul_of_nonneg_left aux_sym_5944 (mul_nonneg h_step_13602.le hβ₀),
    mul_le_mul_of_nonneg_left hβ' (by positivity : 0 ≤ k * l * ω),
    mul_le_mul_of_nonneg_left hβ' hβ₀, mul_le_mul_of_nonneg_left h_step_38984 (by positivity : 0 ≤ l * ω),
    mul_nonneg (by positivity : 0 ≤ β ^ 2 * τ) (by linarith : 0 ≤ ν - 1),
    mul_nonneg (by positivity : 0 ≤ l ^ 2 * ω ^ 2) (by linarith : 0 ≤ k - 1)]

variable (hw : AuxNs6111 η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α)
  (hα' : α ≤ 1) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem aux_lem_13024 {W : zmodPrimeDef_17 p} (T : AuxStruct14 W n lam η) :
    let x := fun v : Fin k => aux_sym_5829 T j α (aux_decl_292 E₁ E₂ (aux_sym_118 k v)) E₂
    (∀ v, (k * aux_sym_2804 (x v)) ^ 2 - aux_sym_2804 (aux_sym_5944 p (aux_sym_118 k) x Q) ^ 2 ≤
        2 * k * lo η lam * (aux_sym_231 η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * aux_sym_2232 η lam)⁻¹ • aux_sym_5944 p (aux_sym_118 k) x Q)
      (T.aux_sym_10526 j (α - 1 / k) (aux_decl_292 E₁ E₂ Q) ⊞₂ T.aux_sym_10526 j (1 / k) E₂) ≤ η * √(2 * aux_sym_197 η) / k := by
  have h₅ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hα₂ : 2 * Real.exp (aux_sym_197 η) / k ≤ α := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hw.aux_sym_4968, hw.small]
  exact T.aux_sym_10021 j hj k (aux_sym_118 k) Q α E₁ E₂ (by omega) (aux_injective_lem_112 _ p hkp) hα₂ hα' hE

include hl
theorem dist_nnreal_le_lem_23 {h : aux_sym_1473.M.F} {e : ℝ}
    (hh : dist h (S.aux_decl_62 (aux_sym_5944 p (aux_sym_118 k) (fun v => aux_sym_5829 S.T j α (aux_decl_292 E₁ E₂ (aux_sym_118 k v)) E₂) Q)) ≤
      k * lo η lam * e) :
    dist (((k : ℝ≥0) * aux_sym_2232 η lam)⁻¹ • h)
      (S.aux_decl_62 (S.T.aux_sym_10526 j (α - 1 / k) (aux_decl_292 E₁ E₂ Q) ⊞₂ S.T.aux_sym_10526 j (1 / k) E₂)) ≤
      e + 2 * η * √(aux_sym_197 η) / k := by
  have hlo : 0 < lo η lam := by linarith [hw.aux_sym_4805]
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have h_step_40688 : 0 ≤ aux_sym_197 η := by linarith [hw.fld_1878, hw.pos]
  refine (dist_triangle _ (S.aux_decl_62 (((k : ℝ≥0) * aux_sym_2232 η lam)⁻¹ • aux_sym_5944 p (aux_sym_118 k)
    (fun v => aux_sym_5829 S.T j α (aux_decl_292 E₁ E₂ (aux_sym_118 k v)) E₂) Q)) _).trans (add_le_add ?_ ?_)
  · rw [AuxNs2966.eq_of_nnreal_lem_250, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_mul, aux_sym_2232,
      Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact hh
  · rw [AuxNs2966.dist_eq_lem_118]
    refine ((aux_lem_13024 hw hj hk hkp hα hα' hE Q S.T).2).trans ?_
    have : √(2 * aux_sym_197 η) ≤ 2 * √(aux_sym_197 η) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt h_step_40688]⟩
    rw [show 2 * η * √(aux_sym_197 η) = η * (2 * √(aux_sym_197 η)) by ring]
    have := hw.pos.le
    gcongr

theorem sum_le_lem_316 {W : zmodPrimeDef_17 p} (T : AuxStruct14 W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t)
    (hη : η ≤ 1 / √t) (hβ : β ≤ lo η lam * √(aux_sym_197 η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - aux_sym_2804 (aux_sym_5829 T j α (aux_decl_292 E₁ E₂ (aux_sym_118 k v)) E₂)| ≤ β)
    (hb : |b - aux_sym_2804 (aux_sym_5944 p (aux_sym_118 k) (fun v => aux_sym_5829 T j α (aux_decl_292 E₁ E₂ (aux_sym_118 k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * aux_sym_197 η) := by
  obtain ⟨h₁, -⟩ := aux_lem_13024 hw hj hk hkp hα hα' hE Q T
  set x := fun v : Fin k => aux_sym_5829 T j α (aux_decl_292 E₁ E₂ (aux_sym_118 k v)) E₂
  have hk₀ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.aux_sym_4805]
  have h_step_40688 : 0 ≤ aux_sym_197 η := by linarith [hw.fld_1878, hw.pos]
  have hS := sum_le_lem_52 p (aux_injective_lem_112 (aux_sym_7932 p) p hkp) x Q
  have hsq := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₁ v
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v => aux_sym_2804 (x v))
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => ha v
  simp only [Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq hcs hsum
  have hab : |∑ v, a v - ∑ v, aux_sym_2804 (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left hsum (by linarith))
  have hx : ∀ v, aux_sym_2804 (x v) ≤ 2 * lo η lam * (√n * √(aux_sym_197 η)) := fun v => by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact aux_le_lem_2379 T hj ⟨by linarith, hα'⟩ h_step_40688 hlo (aux_lem_31063 hE _) (aux_sym_3104.1 hE).2.1
  have aux_sym_5944 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hx v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at aux_sym_5944
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (j.zero_le.trans_lt hj)
  have key := aux_le_lem_6167 (k := k) (l := lo η lam) (η := η) (by linarith) hlo
    (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn) (Real.sqrt_nonneg _) hη
    ((abs_nonneg _).trans hb) hβ (Finset.sum_nonneg fun v _ => aux_sym_6881 _) aux_sym_5944
  have hc := aux_le_lem_4130 (aux_sym_6881 _) hS hab hb (m := k * lo η lam * (aux_sym_231 η lam - lo η lam))
    (by nlinarith)
  rw [Real.sq_sqrt h_step_40688] at key
  nlinarith [mul_le_mul_of_nonneg_left hw.len (by positivity : (0 : ℝ) ≤ k * lo η lam)]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs284
