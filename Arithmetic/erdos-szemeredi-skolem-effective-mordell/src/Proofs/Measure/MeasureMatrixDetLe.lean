module

public import Proofs.Measure.MeasureZmodPrimeLe18

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
open aux_sym_10020

theorem aux_le_lem_4130 {a b Z S β m : ℝ} (hS : 0 ≤ S) (h_step_18485 : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
    (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = S + u := ⟨b - S, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = Z + v := ⟨a - Z, by ring⟩
  rw [add_sub_cancel_left, abs_le] at ha hb
  have hβ : 0 ≤ β := by linarith [ha.1, ha.2]
  have main : S * (Z - S) ≤ m := by nlinarith
  have h₁ : S * v ≤ S * β := mul_le_mul_of_nonneg_left ha.2 hS
  have h₂ : u * (Z - S) ≤ β * (Z - S) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 h_step_18485)
  have h₃ : -u * S ≤ β * S := mul_le_mul_of_nonneg_right (by linarith [hb.1]) hS
  have h₄ : β * S ≤ β * Z := mul_le_mul_of_nonneg_left h_step_18485 hβ
  have h₅ : u * v ≤ β ^ 2 := by nlinarith [sq_nonneg (u - v), sq_le_sq' ha.1 ha.2, sq_le_sq' hb.1 hb.2]
  nlinarith [sq_nonneg u, sq_nonneg β]

def aux_sym_118 (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem aux_injective_lem_112 (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (aux_sym_118 k v : K) := fun v w h => by
  simp only [aux_sym_118, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

theorem aux_eq_lem_4456 (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    aux_sym_9362 K !![1, ((v : ℕ) : ℤ); 0, 1] = aux_sym_10033.aux_sym_439 (((aux_sym_118 k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_10033.aux_sym_439, aux_sym_9362, aux_sym_118]

def auxDef_7061 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (hk : Function.Injective fun v => (aux_sym_118 k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) R) : aux_sym_10033.AuxStruct29 M k where
  g v := aux_sym_9362 K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [aux_sym_9362, Matrix.det_fin_two]
  aux_sym_6434 v w h e := h (hk (by simpa [aux_sym_9362, aux_sym_118, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem aux_lem_4366 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k)
    (hg : ∀ v, D.g v = aux_sym_9362 K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ} (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.aux_sym_10349 ((Q : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun v => by simpa [aux_sym_10033.AuxStruct29.aux_sym_378, hg, aux_sym_9362] using hQ v⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n j k : ℕ} {lam η α : ℝ} (S : AuxNs2966 aux_sym_1473 n lam η)

theorem dist_le_lem_139 (hk : k ≤ p) (D : aux_sym_10033.AuxStruct29 aux_sym_1473.M k) (hg : ∀ v, D.g v = aux_sym_9362 _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.aux_sym_10349 (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.aux_sym_347 (Q, (1 : ℤ))) (S.aux_decl_62 (aux_sym_5944 p (aux_sym_118 k) x Q)) ≤ ∑ v, dist (D.z v) (S.aux_decl_62 (x v)) := by
  have hc := aux_injective_lem_112 (AlgebraicClosure (ZMod p)) p hk
  have e : D.aux_sym_347 (Q, (1 : ℤ)) = aux_sym_5944 p (aux_sym_118 k) D.z Q := by
    rw [aux_eq_lem_16577 p hc aux_sym_1473.mass D (fun v => (hg v).trans (aux_eq_lem_4456 _ v)), ← D.aux_eq_lem_13012 hQ, Int.cast_one]
  rw [e, AuxNs2966.aux_decl_62, ← aux_eq_lem_5917 p hc]
  exact dist_sum_le_lem_22 p hc _ _ Q

def aux_sym_5829 {W : zmodPrimeDef_17 p} (T : AuxStruct14 W n lam η) (j : ℕ) (α : ℝ) (E E' : aux_sym_1797 → ZMod (p ^ n)) : W.M.F :=
  aux_sym_2232 η lam • (T.aux_sym_10526 j α E ⊞₂ T.G j E')

theorem dist_le_of_zmod_lem {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : aux_sym_1797 → ℤ} (hX : Loc X) (hY : Loc Y)
    {z : aux_sym_1473.M.F} {δ : ℝ} (h : ∀ E E', aux_sym_7357 s E X → aux_sym_7357 s E' Y → dist z (S.aux_decl_62 (aux_sym_5829 S.T j α E E')) ≤ δ) (g : auxDef_4947)
    {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : aux_sym_7357 s E (aux_decl_574 g X)) (h_step_42058 : aux_sym_7357 s E' (aux_decl_574 g Y)) :
    dist (g • z) (S.aux_decl_62 (aux_sym_5829 S.T j α E E')) ≤ δ := by
  refine le_of_eq_of_le ?_ (h _ _ (of_zmod_lem_20 hE hX) (of_zmod_lem_20 h_step_42058 hY))
  rw [← dist_smul g⁻¹, inv_smul_smul, ← S.aux_eq_lem_13208, aux_sym_5829, aux_sym_5829, smul_comm, aux_sym_5795, (aux_lem_23104 S.T hj hα).eqv _ _ hE.1,
    (S.T.aux_sym_10068 j hj.le).eqv _ _ h_step_42058.1]

theorem aux_le_lem_2379 {W : zmodPrimeDef_17 p} (T : AuxStruct14 W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ aux_sym_197 η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') :
    aux_sym_2804 (aux_sym_5829 T j α E E') ≤ 2 * lo η lam * √(n * aux_sym_197 η) := by
  rw [aux_sym_5829, aux_eq_lem_14871, aux_sym_2232, Real.coe_toNNReal _ hl]
  have := (aux_le_lem_3726 _ _).trans (add_le_add (aux_le_lem_896 T hj hα hw hE) (aux_le_lem_2839 T hj.le hw h_step_42058))
  nlinarith

theorem aux_le_lem_6167 {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
    (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (h_step_50784 : 0 ≤ Z) (aux_sym_5944 : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have h_step_31128 : 0 < τ := by linarith
  have h₁ : k * l * ((1 + η) * l * ω ^ 2) ≤ (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) :=
    calc _ = (1 + η) * (k * l ^ 2 * ω ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * β * Z ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β * Z ≤ 2 * (l * ω / (8 * ν * τ)) * (k * (2 * l * (ν * ω))) := by gcongr
      _ = 1 / 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) := by positivity
        linarith
  have h₃ : 2 * β ^ 2 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β ^ 2 ≤ 2 * (l * ω / (8 * ν * τ)) ^ 2 := by gcongr
      _ = 1 / τ * (1 / (32 * ν ^ 2 * τ) * l ^ 2 * ω ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hk
        rw [div_le_one (by positivity)]
        nlinarith [one_le_pow₀ (n := 2) hν]
  have : (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) = (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) + 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by
    ring
  linarith

variable (hw : AuxNs6111 η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem aux_lem_13024 {W : zmodPrimeDef_17 p} (T : AuxStruct14 W n lam η) :
    let x := fun v : Fin k => aux_sym_5829 T j α (aux_decl_292 E₁ E₂ (aux_sym_118 k v)) E₂
    (∀ v, (k * aux_sym_2804 (x v)) ^ 2 - aux_sym_2804 (aux_sym_5944 p (aux_sym_118 k) x Q) ^ 2 ≤ 2 * k * lo η lam * (aux_sym_231 η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * aux_sym_2232 η lam)⁻¹ • aux_sym_5944 p (aux_sym_118 k) x Q)
      (T.aux_sym_10526 j (α - 1 / k) (aux_decl_292 E₁ E₂ Q) ⊞₂ T.aux_sym_10526 j (1 / k) E₂) ≤ η * √(2 * aux_sym_197 η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.aux_sym_10021 j hj k (aux_sym_118 k) Q α E₁ E₂ (by omega) (aux_injective_lem_112 _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.aux_sym_4968, hw.small]

include hl
theorem dist_nnreal_le_lem_23 {h : aux_sym_1473.M.F} {e : ℝ}
    (hh : dist h (S.aux_decl_62 (aux_sym_5944 p (aux_sym_118 k) (fun v => aux_sym_5829 S.T j α (aux_decl_292 E₁ E₂ (aux_sym_118 k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * aux_sym_2232 η lam)⁻¹ • h) (S.aux_decl_62 (S.T.aux_sym_10526 j (α - 1 / k) (aux_decl_292 E₁ E₂ Q) ⊞₂ S.T.aux_sym_10526 j (1 / k) E₂)) ≤
      e + 2 * η * √(aux_sym_197 η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.aux_sym_4805]
  have h₁ := (aux_lem_13024 hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.dist_eq_lem_118, S.eq_of_nnreal_lem_250] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, aux_sym_2232, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * aux_sym_197 η) ≤ 2 * √(aux_sym_197 η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * aux_sym_197 η) / k ≤ η * (2 * √(aux_sym_197 η)) / k := by gcongr
      _ = _ := by ring

theorem sum_le_lem_316 {W : zmodPrimeDef_17 p} (T : AuxStruct14 W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
    (hβ : β ≤ lo η lam * √(aux_sym_197 η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - aux_sym_2804 (aux_sym_5829 T j α (aux_decl_292 E₁ E₂ (aux_sym_118 k v)) E₂)| ≤ β)
    (hb : |b - aux_sym_2804 (aux_sym_5944 p (aux_sym_118 k) (fun v => aux_sym_5829 T j α (aux_decl_292 E₁ E₂ (aux_sym_118 k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * aux_sym_197 η) := by
  set x := fun v : Fin k => aux_sym_5829 T j α (aux_decl_292 E₁ E₂ (aux_sym_118 k v)) E₂ with hx
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.aux_sym_4805]
  have hw0 : 0 ≤ aux_sym_197 η := by linarith [hw.fld_1878, hw.pos]
  have h_step_50784 : 0 ≤ ∑ v, aux_sym_2804 (x v) := Finset.sum_nonneg fun v _ => aux_sym_6881 _
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => aux_sym_2804 (x v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have aux_sym_5944 : ∑ v, aux_sym_2804 (x v) ≤ k * aux_sym_2804 (x v₀) := by simpa using Finset.sum_le_card_nsmul _ _ _ hv₀
  have hm := (aux_lem_13024 hw hj hk hkp hα hα' hE Q T).1 v₀
  have hsum : |∑ v, a v - ∑ v, aux_sym_2804 (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k by linarith))
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => ha v
  refine (aux_le_lem_4130 (m := k * lo η lam * ((1 + η) * lo η lam * √(aux_sym_197 η) ^ 2)) (aux_sym_6881 _)
    (sum_le_lem_52 p (aux_injective_lem_112 _ p hkp) x Q) hsum hb ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left hw.len (show 0 ≤ 2 * k * lo η lam by positivity)
    rw [Real.sq_sqrt hw0]
    linarith [pow_le_pow_left₀ h_step_50784 aux_sym_5944 2]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := aux_le_lem_6167 (k := k)     (by linarith) hlo (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn)
      (Real.sqrt_nonneg (aux_sym_197 η)) hη ((abs_nonneg _).trans hb) hβ h_step_50784 (aux_sym_5944.trans ?_)
    · rwa [Real.sq_sqrt hw0] at this ⊢
    · gcongr
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact aux_le_lem_2379 T hj ⟨by linarith, hα'⟩ hw0 hlo (aux_lem_31063 hE _) (aux_sym_3104.1 hE).2.1

end aux_sym_4249.aux_sym_1256.AuxNs284
