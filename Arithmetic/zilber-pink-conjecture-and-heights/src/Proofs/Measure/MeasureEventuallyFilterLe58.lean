module
public import Proofs.Measure.MeasureMatrixDetLe11

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_decl_646 IsRat eventually_le_lem_9 eventually_dist_le_lem_9 eventually_dist_le_lem_6 aux_lem_20003)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6603
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6603 (aux_lem_4033 aux_lem_5863)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6603
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
export _root_.aux_sym_4249.aux_sym_1256.Sc (aux_sym_1530)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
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

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}

theorem aux_le_lem_5816 {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l)
    (hR : (R : ℝ) ≤ l) : logDef_7 C k R k ≤ 4 * C * l ^ 6 := by
  have N₁ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have N₂ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have L₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by linarith)
  have L₂ : Real.log (2 * k * R) ≤ 2 * l ^ 2 :=
    (Real.log_le_self (by positivity)).trans
      (by nlinarith [mul_le_mul hk hR (by positivity) (by linarith)])
  have T₁ : C * k ^ 3 * R ^ 2 * Real.log (2 * k) ≤ C * l ^ 3 * l ^ 2 * (2 * l) := by gcongr
  have T₂ : C * (k * R) ^ 2 * Real.log (2 * k * R) ≤ C * (l * l) ^ 2 * (2 * l ^ 2) := by gcongr
  unfold logDef_7
  linarith

theorem aux_lem_29916 {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) : E.aux_sym_10349 (aux_sym_154 (Q, 1)) := by
  have h := aux_lem_4366 E.toAuxStruct29 (fun v => (E.cast v).trans (congrArg _ (hg v))) (Q := Q)
    fun v => by exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)
  simpa [aux_sym_154] using h

theorem log_sum_le_lem_29 (hA : aux_decl_646 d C) {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {R Q : ℕ} (hQ : 1 ≤ Q)
    (hR : ∀ v, E.R v = R) (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.aux_sym_347 (aux_sym_154 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728 *
        (∑ v, aux_sym_2804 (E.z v).aux_sym_2728 - aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728)) + (k + 1) * logDef_7 C k R E.H := by
  have h_step_43670 : ht ((Q : ℤ), 1) = Real.log Q := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, max_eq_left hQ]
  have hmax : ∀ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v ((Q : ℤ), 1) : ℝ)|) 0 = 0 := fun v => by
    refine max_eq_right ?_
    rw [h_step_43670, sub_nonpos]
    exact Real.log_le_log (Nat.cast_pos.2 hQ) (le_abs.2 (Or.inl (by simp [aux_sym_279.AuxNs3693.u, hg])))
  obtain ⟨h₁, h₂, -⟩ := hA.fld_2180 E R ((Q : ℤ), 1) (aux_sym_279.AuxNs3.triv A) hR isCoprime_one_right
    (aux_lem_29916 E hg hQ) (by simp [aux_sym_279.AuxNs3.triv])
  simp only [hmax, Finset.sum_const_zero, mul_zero, sub_zero, d.aux_eq_lem_2290] at h₁
  rw [h_step_43670] at h₁ h₂
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₂ v
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  simp at hs
  nlinarith [hs, h₁]

theorem eventually_log_le_lem_6 (hA : aux_decl_646 d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282,
    ∀ {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (R Q : ℕ), 1 ≤ Q → (∀ v, E.R v = R) →
    (∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.aux_sym_347 (aux_sym_154 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728 *
        (∑ v, aux_sym_2804 (E.z v).aux_sym_2728 - aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728)) + s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [eventually_le_lem_19 (max 1 (8 * C))] with s hs k E R Q hQ hR hg hH hk h_step_24145
  have hC := hA.nonneg
  have hlc : 1 ≤ s.lam ^ c := one_le_pow₀ ((le_max_left _ _).trans hs)
  have e := log_sum_le_lem_29 hA E hQ hR hg
  rw [hH] at e
  have b := mul_le_mul_of_nonneg_left (aux_le_lem_5816 hC hlc hk h_step_24145) (by positivity : (0 : ℝ) ≤ k + 1)
  have c₁ : ((k : ℝ) + 1) * (4 * C * (s.lam ^ c) ^ 6) ≤ 8 * C * (s.lam ^ c) ^ 7 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ 2 * s.lam ^ c)
      (by positivity : (0 : ℝ) ≤ 4 * (s.lam ^ c) ^ 6)
    nlinarith
  have c₂ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hs)
    (pow_nonneg (by linarith) 7 : 0 ≤ (s.lam ^ c) ^ 7)
  linarith [show s.lam ^ (7 * c + 1) = s.lam * (s.lam ^ c) ^ 7 by ring]

def aux_sym_2742 {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.AuxNs1526 (z v))
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) R) : aux_sym_279.AuxNs3693 A k where
  toAuxStruct29 := auxDef_7061 (fun v w h => by simpa [aux_sym_118, Fin.ext_iff] using h) z R hz
  aux_sym_9587 v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include h₀

theorem aux_lem_7048 (C₁ : ℝ) : ∀ᶠ s : Sc in aux_decl_282, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
    Real.log Q ≤ C₁ * s.J →
    AuxNs6603 (s.aux_sym_1530 1) fun p : aux_sym_4191 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [eventually_le_lem_9 h₀, eventually_lem_13, eventually_le_lem_14 (2 * (|C₁| + 1))]
    with s hn ⟨ht, aux_sym_3877, h_step_17263⟩ aux_sym_5952 k Q hQ hk aux_sym_5417
  have hl : 0 < s.lam := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : 2 * (|C₁| * s.J + s.lam) * s.lam ^ 2 ≤ aux_sym_8061 C₀ s.J := by
    have h_step_35628 : 0 ≤ s.J := by linarith
    have h3 : (2 * (|C₁| + 1)) * s.J ^ 3 ≤ s.J * s.J ^ 8 :=
      mul_le_mul aux_sym_5952 (pow_le_pow_right₀ (by linarith [abs_nonneg C₁]) (by norm_num))
        (by positivity) h_step_35628
    have a := mul_le_mul (by linarith : |C₁| * s.J + s.lam ≤ |C₁| * s.J + s.J)
      (pow_le_pow_left₀ hl.le h_step_17263 2) (by positivity) (by nlinarith [abs_nonneg C₁])
    linarith
  refine (AuxNs6603.aux_lem_4033 fun v : Fin k => AuxNs6603.aux_lem_5863 (ε := s.aux_sym_1530 2) (by omega) ?_).mono ?_
    fun _ => id
  · have aux_sym_6589 : ((v : ℕ) : ℝ) + 1 ≤ s.lam := le_trans (by exact_mod_cast v.2) hk
    have h1 : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log (Q * ((v : ℕ) + 1)) := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ _)])
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by positivity)
    rw [Sc.aux_sym_1530, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith : 0 ≤ s.J)]
  · rw [Sc.aux_sym_1530, Sc.aux_sym_1530, pow_one]
    calc (k : ℝ) * s.lam⁻¹ ^ 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by gcongr
      _ = s.lam⁻¹ := by field_simp

include hA
theorem aux_lem_30409 : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ),
    IsRat d y₁ (s.t + 1) D₁ → IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
      ∃ (z : A.M.F) (R : ℕ), A.AuxNs1526 z ∧ aux_sym_10033.AuxNs2652 z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.aux_sym_181| ≤ 2 ∧ d.D z ≤ lo s.aux_sym_36 s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      AuxNs6603 (s.aux_sym_1530 1) fun p : aux_sym_4191 C₀ s.J => ∀ a b, dist (A.auxDef_6224 p.1 z) (aux_sym_2232 s.aux_sym_36 s.lam • (a ⊞₂ b)) ≤
        lo s.aux_sym_36 s.lam * (dist (A.auxDef_6224 p.1 y₁) a + dist (A.auxDef_6224 p.1 y₂) b) + 3 := by
  obtain ⟨C', box⟩ := eventually_dist_le_lem_9 hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [box, eventually_lem_24, aux_lem_28924 8 1, aux_lem_1510 2] with s box hw hl ht y₁ y₂ D₁ D₂ h₁ h₂ h_step_41229 h_step_1551
  rw [pow_one] at hl
  have hlo : 0 ≤ lo s.aux_sym_36 s.lam := by linarith [hw.aux_sym_4805]
  have h_step_21306 : ((aux_sym_2232 s.aux_sym_36 s.lam : ℝ≥0) : ℝ) = lo s.aux_sym_36 s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, h_step_25227, -, aux_sym_1167⟩ := box y₁ y₂ _ _ D₁ D₂ h₁ h₂ (by rw [pow_one]; linarith)
    (by rw [pow_one]; linarith) h_step_41229 h_step_1551
  have hs := h_step_25227.smul hA (aux_sym_2232 s.aux_sym_36 s.lam)
  rw [h_step_21306] at hs
  set ρ := ⌈lo s.aux_sym_36 s.lam * (s.t + 1 + (s.t + 1) + 1)⌉₊ + 2 with hρ
  have h_step_8417 : 0 ≤ lo s.aux_sym_36 s.lam * (s.t + 1 + (s.t + 1) + 1) := by positivity
  obtain ⟨z, fin, aux_sym_5647, hD, aux_sym_3679, mean⟩ := hs.aux_decl_82 hA (R' := ρ) one_pos (by
    rw [hρ]; push_cast; linarith [Nat.le_ceil (lo s.aux_sym_36 s.lam * (s.t + 1 + (s.t + 1) + 1))])
  refine ⟨z, ρ, fin, aux_iff_lem_984.1 aux_sym_5647, ?_, by linarith, hD,
    aux_sym_1167.mono le_rfl fun p hp a b => ?_⟩
  · have hc := Nat.ceil_lt_add_one h_step_8417
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    rw [hρ]
    push_cast
    nlinarith
  · have e₂ : dist (A.auxDef_6224 p.1 (aux_sym_2232 s.aux_sym_36 s.lam • w)) (aux_sym_2232 s.aux_sym_36 s.lam • (a ⊞₂ b)) ≤
        lo s.aux_sym_36 s.lam * (s.aux_sym_1530 1 + (dist (A.auxDef_6224 p.1 y₁) a + dist (A.auxDef_6224 p.1 y₂) b)) := by
      rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_21306]
      exact mul_le_mul_of_nonneg_left
        ((dist_triangle _ _ _).trans (add_le_add hp (dist_lem_19 _ _ _ _))) hlo
    have e₃ : lo s.aux_sym_36 s.lam * s.aux_sym_1530 1 ≤ 1 := by
      rw [Sc.aux_sym_1530, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    linarith [aux_lem_20003 p.1 z (aux_sym_2232 s.aux_sym_36 s.lam • w),
      dist_triangle (A.auxDef_6224 p.1 z) (A.auxDef_6224 p.1 (aux_sym_2232 s.aux_sym_36 s.lam • w)) (aux_sym_2232 s.aux_sym_36 s.lam • (a ⊞₂ b))]

theorem eventually_dist_le_lem_8 (C₁ : ℝ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) {k : ℕ} (z : Fin k → A.M.F)
    (R Q : ℕ) hf hz, 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J →
    ∑ v, d.D (z v) ≤ s.J ^ 4 →
    AuxNs6603 (2 * s.aux_sym_1530 1) fun p => ∀ x, dist (A.auxDef_6224 p.1 ((aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1))))
      ((𝒮 p).aux_decl_62 (aux_sym_5944 p.1 (aux_sym_118 k) x Q)) ≤ ∑ v, dist (A.auxDef_6224 p.1 (z v)) ((𝒮 p).aux_decl_62 (x v)) + 1 := by
  filter_upwards [eventually_dist_le_lem_6 hA h₀ 5, aux_lem_7048 h₀ C₁, eventually_lem_13, eventually_lt_lem_7] with
    s fib nd ⟨ht, aux_sym_3877, h_step_17263⟩ ⟨_, _, h_step_47159, h_step_32727⟩ 𝒮 k z R Q hf hz hQ hk hR aux_sym_5417 hD
  set E := aux_sym_2742 z R hf hz
  have hl : 2 ≤ s.lam := by linarith
  have h_step_10213 : (E.aux_sym_5734 : ℝ) = k * R := by simp [E, aux_sym_10033.AuxStruct29.aux_sym_5734, aux_sym_2742, auxDef_7061]
  have hH : E.H = k := rfl
  have h_step_53081 : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := mul_le_mul hk hR (by positivity) (by positivity)
  have h_step_20083 : s.lam * s.lam ^ 2 * (2 * s.lam) ≤ s.lam ^ 5 := by
    nlinarith [pow_pos (by linarith : 0 < s.lam) 4]
  have h_step_22923 : Real.log (2 * E.H * E.aux_sym_5734) ≤ s.lam ^ 5 := by
    rw [h_step_10213, hH]
    refine (Real.log_le_self (by positivity)).trans ?_
    nlinarith
  have t1 : s.aux_sym_1530 1 ≤ 1 := by rw [Sc.aux_sym_1530, pow_one]; exact inv_le_one_of_one_le₀ (by linarith)
  have aux_sym_9739 := h_step_32727 (by norm_num : 1 ≤ 5)
  refine ((fib E (by rw [h_step_10213]; nlinarith) h_step_22923 hD).aux_decl_400 (nd k Q hQ hk aux_sym_5417)).mono (by linarith)
    fun p hp x => ?_
  obtain ⟨hp₁, hp₂⟩ := hp
  have hkp : k ≤ p.1.1 := by
    exact_mod_cast hk.trans (h_step_17263.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  let E' : aux_sym_10033.AuxStruct29 (A.res p.1).M k :=
    auxDef_7061 (aux_injective_lem_112 _ p.1.1 hkp) (fun v => A.auxDef_6224 p.1 (z v)) R
      fun v => aux_sym_279.aux_lem_9393 _ (hz v)
  have off : E'.aux_sym_10349 (((Q : ℤ) : _), ((1 : ℤ) : _)) :=
    aux_lem_4366 E' (fun _ => rfl) fun v h => hp₂ v ((CharP.intCast_eq_zero_iff _ p.1.1 _).1 h)
  have d₁ := hp₁ E' ⟨fun _ => rfl, fun _ => rfl, rfl⟩ ((Q : ℤ), 1) off
  dsimp only at d₁
  have d₂ : dist (E'.aux_sym_347 ((Q : ℤ), (1 : ℤ))) ((𝒮 p).aux_decl_62 (aux_sym_5944 p.1 (aux_sym_118 k) x Q)) ≤
      ∑ v, dist (A.auxDef_6224 p.1 (z v)) ((𝒮 p).aux_decl_62 (x v)) :=
    dist_le_lem_139 (𝒮 p) hkp E' (fun _ => rfl) off x
  linarith [dist_triangle (A.auxDef_6224 p.1 (E.aux_sym_347 (aux_sym_154 ((Q : ℤ), 1)))) (E'.aux_sym_347 ((Q : ℤ), (1 : ℤ)))
    ((𝒮 p).aux_decl_62 (aux_sym_5944 p.1 (aux_sym_118 k) x Q))]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs284
