import Proofs.Topology.ZmodPrimeFilter5
import Proofs.Metric.DistNnrealFinsetEq
import Proofs.Measure.MeasureEventuallyFilterLe27
import Proofs.Measure.MeasureZmodEventuallyLe19

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_1256.AuxNs284 (aux_sym_118 aux_sym_5829 aux_sym_2742)
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656 AuxNs336)

namespace AuxNs4355

theorem aux_eq_lem_15736 (t : ℝ) : (aux_sym_134 t : ℝ) = 2 + (aux_sym_1709 t : ℝ) / 2 := by
  simp [aux_sym_134]

theorem aux_lem_451 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) : ((aux_sym_1709 t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (aux_sym_1709 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  have a : t ≤ t ^ 13 := le_self_pow₀ h1 (by norm_num)
  have b : 1 ≤ t ^ 7 := one_le_pow₀ h1
  have e : t ^ 20 = t ^ 7 * t ^ 13 := by ring
  push_cast
  nlinarith

theorem sum_eq_lem_788 (H : ℕ) (c : ℝ) :
    ∑ v : Fin (H + 2), (2 + (aux_sym_182 v : ℝ) * c) = 2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, AuxNs5684.sum_eq_lem_825]
  simp
  ring

theorem aux_le_lem_10386 {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a) (hL : S - N ≤ L)
    (hB : a * L ≤ B) (hB0 : 0 ≤ B) : N * (S - N) ≤ T * B := by
  rcases le_total (S - N) 0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hN, mul_nonneg hT hB0]
  · calc N * (S - N) ≤ (T * a) * L := mul_le_mul (by linarith) hL h (by positivity)
      _ = T * (a * L) := by ring
      _ ≤ T * B := mul_le_mul_of_nonneg_left hB hT

theorem aux_le_lem_7143 {H r ν : ℝ} (hH : 0 ≤ H) (hr : r ≤ ν + 5) :
    2 * (H + 2) + (2 + H / 2) * r ≤ (2 + H / 2) * (ν + 14) := by
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 + H / 2 by positivity)]

theorem aux_le_lem_85 {H R l : ℝ} (hk : H + 2 ≤ l) (hR : R ≤ l ^ 2) (h_step_12408 : 0 ≤ R) (hl : 3 ≤ l) :
    (H + 2) * R + 2 * (H + 2) ≤ l ^ 4 := by
  have a1 : (H + 2) * R ≤ l * l ^ 2 := mul_le_mul hk hR h_step_12408 (by positivity)
  have a2 : l ≤ l ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ l ^ 3 by positivity)
  nlinarith

theorem aux_le_lem_4147 {T c l J D₁ D₂ : ℝ} (aux_sym_4786 : 0 ≤ T) (hT : T ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ l)
    (h_step_41229 : D₁ ≤ J ^ 2 / 2) (h_step_1551 : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (h_step_43145 : l ^ 7 ≤ J) : T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have h_step_22112 : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have aux_sym_5952 : 2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans h_step_43145
  calc T * (c * (D₁ + D₂ + l ^ 5)) ≤ T * (c * (J ^ 2 + l ^ 5)) := by gcongr; linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by gcongr; linarith
    _ ≤ J ^ 4 := by
        have e1 := mul_le_mul_of_nonneg_right aux_sym_5952 (show 0 ≤ J * J ^ 2 by positivity)
        have e2 : J ≤ J * J ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have aux_sym_7858 : J ^ 4 = J * (J * J ^ 2) := by ring
        linarith

theorem aux_le_lem_8826 {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (h_step_13241 : 1 ≤ T * c) (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := AuxNs284.aux_le_lem_10 hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) h_step_13241
  have aux_sym_10146 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end AuxNs4355

open AuxNs4355 in
theorem aux_lem_19544 : AuxNs4355 := by
  intro aux_sym_7415 aux_sym_4169 red lines aux_sym_3781 h_step_50621 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ aux_sym_5417 he₁ he₂ h_step_41229 h_step_1551
  obtain ⟨hT, aux_sym_8854, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_720 le_rfl).trans hT
  have hl : aux_decl_268 s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans aux_sym_8854
  have t1 : (1 : ℝ) ≤ aux_decl_268 s := by linarith
  have h_step_33788 : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_24 s hW.ok
  have h_step_38524 := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_5167.aux_sym_2357.eventually_lt_lem_8 (C₀ := 10) le_rfl) s hW.ok
  have h_step_43145 : s.lam ^ 7 ≤ s.J :=
    (pow_le_pow_right₀ (by linarith) (by have := K.fld_299; omega)).trans hbe
  have h_step_22112 : s.lam ≤ s.lam ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have aux_sym_5952 : 10 ^ 6 ≤ s.J := by linarith
  have hk : ((aux_sym_1709 (aux_decl_268 s) + 2 : ℕ) : ℝ) ≤ s.lam := aux_lem_451 ht hl
  have hk' : (aux_sym_1709 (aux_decl_268 s) : ℝ) + 2 ≤ s.lam := by exact_mod_cast hk
  have aux_sym_4786 : (aux_sym_134 (aux_decl_268 s) : ℝ) = 2 + (aux_sym_1709 (aux_decl_268 s) : ℝ) / 2 := aux_eq_lem_15736 _
  have h_step_8519 : (0 : ℝ) ≤ aux_sym_1709 (aux_decl_268 s) := Nat.cast_nonneg _
  have hlo : s.lam / 2 ≤ lo (aux_sym_36 s) s.lam := hw.aux_sym_4805
  have h_step_50089 : lo (aux_sym_36 s) s.lam ≤ s.lam := hw.lo_le
  have h_step_19834 : 1 ≤ (aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam := by rw [aux_sym_4786]; nlinarith
  obtain ⟨y, z, R, r, hR, aux_sym_6589, hDz, aux_sym_3679⟩ := aux_sym_4169 U hA hW hj h_step_41229 h_step_1551
  choose hf hz h_step_47938 hy hzy h_step_52055 using aux_sym_6589
  have h_step_37921 : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (aux_le_lem_4147 (by rw [aux_sym_4786]; positivity)
    (by rw [aux_sym_4786]; linarith) (by linarith) h_step_50089 h_step_41229 h_step_1551 (by linarith) h_step_43145)
  have h_step_23599 := red z R Q hf hz hA hW.ok hQ hk hR aux_sym_5417 h_step_37921
  obtain ⟨h_step_20972, aux_sym_8683⟩ := AuxNs284.aux_lem_32730 hA hf hz hQ h_step_47938
  obtain ⟨_, rfl, h_step_43670⟩ := aux_sym_5167.aux_sym_2357.eventually_log_le_lem_6 hA 2
  have aux_sym_969 : ((aux_sym_1709 (aux_decl_268 s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 := hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 h_step_43670 s hW.ok (aux_sym_2742 z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl aux_sym_969 hR
  generalize (aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1)) = h₀ at h_step_20972 aux_sym_8683 hhf h_step_23599
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q * (aux_sym_2804 h₀.aux_sym_2728 * (∑ v, aux_sym_2804 (z v).aux_sym_2728 - aux_sym_2804 h₀.aux_sym_2728)) + s.lam ^ 15
    at hhf
  push_cast at h_step_20972
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (AuxNs284.aux_le_lem_1687 U.aux_sym_1834 h_step_38524) (AuxNs284.aux_le_lem_1687 U.lift₂ h_step_38524)
  have aux_sym_3326 : aux_sym_5656 s 5 ≤ 10⁻¹ := by
    have h1 : (aux_decl_268 s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.aux_sym_1530 1 ≤ 10⁻¹ := by
    rw [Sc.aux_sym_1530, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, h_step_42453, h_step_36263⟩ := (aux_sym_3679.aux_decl_400 h_step_23599).aux_sym_3478 (by linarith) h_step_38524
  have h_step_4520 := aux_sym_7415 hW p
  have h_step_55810 : ε₁ + ε₂ ≤ 2 * (aux_decl_268 s)⁻¹ ^ 5 := by
    have aux_sym_6595 : aux_sym_5656 s 5 = (aux_decl_268 s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, h_step_45888, aux_sym_8200⟩ := h_step_50621 h_step_4520 hj hε0 h_step_55810
  have h_step_39849 := (lines (𝒮 p) h_step_4520 hj (U.aux_sym_4795 p)).2
  have h_step_45035 := aux_sym_3781 (r := r) (r₀ := 2) (fun v => A.auxDef_6224 p.1 (y v)) (fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728) (Q : ℤ)
    h_step_4520 hν h_step_39849 h_step_45888 fun v => ⟨(aux_eq_lem_3563 p.1 (y v)).2.trans (hy v), (h_step_42453 v).trans (by linarith),
      (aux_eq_lem_3563 p.1 _).1.trans (aux_sym_6440.aux_eq_zero_lem_991 (aux_eq_lem_4943 A) _),
      by rw [← aux_sym_279.eq_of_nnreal_lem_449]; exact (aux_lem_20003 p.1 _ _).trans (h_step_52055 v)⟩
  have hr : r ≤ aux_decl_890 (aux_sym_36 s) s.lam j + (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : aux_sym_2804 (A.auxDef_6224 p.1 (y 0)) ≤ dist (A.auxDef_6224 p.1 (y 0)) ((𝒮 p).aux_decl_62 (U.x p 0)) + aux_sym_2804 ((𝒮 p).aux_decl_62 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : aux_sym_2804 ((𝒮 p).aux_decl_62 (U.x p 0)) = aux_decl_890 (aux_sym_36 s) s.lam j := (h_step_39849 _).1
    rw [(aux_eq_lem_3563 p.1 (y 0)).2, hy 0] at h1
    linarith [h_step_42453 0]
  have hS : ∑ v, aux_sym_2804 (z v).aux_sym_2728 ≤ 2 * ((aux_sym_1709 (aux_decl_268 s) : ℝ) + 2) + (2 + (aux_sym_1709 (aux_decl_268 s) : ℝ) / 2) * r := by
    rw [← sum_eq_lem_788]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : aux_sym_2804 (z v).aux_sym_2728 ≤ dist (z v).aux_sym_2728 (aux_sym_182 v • y v) + aux_sym_2804 (aux_sym_182 v • y v) := dist_triangle _ _ _
    rw [aux_eq_lem_14871, hy v] at h1
    linarith [h_step_52055 v]
  have hza : ∑ v, dist (A.auxDef_6224 p.1 (z v)) (A.auxDef_6224 p.1 (z v).aux_sym_2728) ≤ 2 * ((aux_sym_1709 (aux_decl_268 s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (AuxNs284.dist_le_lem_118 p.1 _ _).trans (by rw [dist_self]; linarith [h_step_47938 v])
  have hD := (AuxNs284.dist_le_lem_118 p.1 h₀ _).trans (add_le_add h_step_20972 ((h_step_36263 fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728).trans
    (add_le_add hza le_rfl)))
  have h_step_13461 : aux_sym_2804 (aux_sym_5944 p.1 (aux_sym_118 _) (fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728) (Q : ℤ)) ≤
      aux_sym_2804 h₀.aux_sym_2728 + dist (A.auxDef_6224 p.1 h₀.aux_sym_2728) (aux_sym_5944 p.1 (aux_sym_118 _) (fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728) (Q : ℤ)) := by
    have h1 := dist_triangle (aux_sym_5944 p.1 (aux_sym_118 _) (fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728) (Q : ℤ)) (A.auxDef_6224 p.1 h₀.aux_sym_2728) 0
    have h2 : dist (A.auxDef_6224 p.1 h₀.aux_sym_2728) 0 = aux_sym_2804 h₀.aux_sym_2728 := (aux_eq_lem_3563 p.1 _).2
    have h3 := dist_comm (aux_sym_5944 p.1 (aux_sym_118 _) (fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728) (Q : ℤ)) (A.auxDef_6224 p.1 h₀.aux_sym_2728)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, aux_sym_2804 (A.auxDef_6224 p.1 (z v).aux_sym_2728) = ∑ v, aux_sym_2804 (z v).aux_sym_2728 :=
    Finset.sum_congr rfl fun v _ => (aux_eq_lem_3563 p.1 _).2
  rw [hsa] at h_step_45035
  have h_step_10567 : auxDef_1071 (aux_decl_268 s) (aux_sym_36 s) s.lam (aux_decl_890 (aux_sym_36 s) s.lam j) (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((aux_sym_1709 (aux_decl_268 s) : ℝ) + 2) =
      auxDef_1071 (aux_decl_268 s) (aux_sym_36 s) s.lam (aux_decl_890 (aux_sym_36 s) s.lam j) (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold auxDef_1071
    ring
  have hdiff : ∑ v, aux_sym_2804 (z v).aux_sym_2728 - aux_sym_2804 h₀.aux_sym_2728 ≤
      auxDef_1071 (aux_decl_268 s) (aux_sym_36 s) s.lam (aux_decl_890 (aux_sym_36 s) s.lam j) (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ aux_sym_134 (aux_decl_268 s) := by rw [aux_sym_4786]; positivity
  have h_step_54627 : 0 ≤ lo (aux_sym_36 s) s.lam := by linarith
  have hX : ∑ v, aux_sym_2804 (z v).aux_sym_2728 ≤ aux_sym_134 (aux_decl_268 s) * (aux_decl_890 (aux_sym_36 s) s.lam j + lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [aux_sym_4786]
    have := aux_le_lem_7143 h_step_8519 (show r ≤ aux_decl_890 (aux_sym_36 s) s.lam j + lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 5 by linarith)
    linarith
  have h_step_40688 : 0 ≤ aux_sym_197 (aux_sym_36 s) := by linarith [hw.fld_1878, hw.pos]
  have h_step_44231 : (aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam * AuxNs336 s =
      aux_sym_134 (aux_decl_268 s) * ((1 + 3 / √(aux_decl_268 s)) * lo (aux_sym_36 s) s.lam ^ 2 * aux_sym_197 (aux_sym_36 s)) := by
    rw [aux_sym_5167.aux_sym_2357.AuxNs336]
    ring
  have hfac : aux_sym_2804 h₀.aux_sym_2728 * (∑ v, aux_sym_2804 (z v).aux_sym_2728 - aux_sym_2804 h₀.aux_sym_2728) ≤ aux_sym_134 (aux_decl_268 s) * lo (aux_sym_36 s) s.lam * AuxNs336 s := by
    rw [h_step_44231]
    refine aux_le_lem_10386 dist_nonneg hT (by have := mul_nonneg h_step_54627 hε0; linarith) hX hdiff aux_sym_8200 (by positivity)
  have h_step_6634 := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.aux_sym_2728, aux_sym_8683.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact aux_le_lem_85 hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact aux_le_lem_8826 le_rfl hDz h_step_6634 h_step_19834 (by linarith)
  · refine (aux_sym_3679.aux_decl_400 h_step_23599).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : aux_sym_1709 (aux_decl_268 s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((h_step_22112.trans h_step_43145).trans (this.trans q.2.1))
    have hc := AuxNs284.aux_injective_lem_112 (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [AuxNs2966.eq_of_zmod_lem_85 _ hc]
    have h4 : ∑ v, dist (A.auxDef_6224 q.1 (z v)) ((𝒮 q).aux_decl_62 (aux_sym_182 v • U.x q v)) ≤
        2 * ((aux_sym_1709 (aux_decl_268 s) : ℝ) + 2) + (2 + (aux_sym_1709 (aux_decl_268 s) : ℝ) / 2) * (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← sum_eq_lem_788]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [AuxNs2966.eq_of_nnreal_lem_250]
      have d1 := dist_triangle (A.auxDef_6224 q.1 (z v)) (aux_sym_182 v • A.auxDef_6224 q.1 (y v)) (aux_sym_182 v • (𝒮 q).aux_decl_62 (U.x q v))
      rw [aux_sym_10020.dist_eq_of_nnreal_lem] at d1
      have d2 : dist (A.auxDef_6224 q.1 (z v)) (aux_sym_182 v • A.auxDef_6224 q.1 (y v)) ≤ 2 := by
        rw [← aux_sym_279.eq_of_nnreal_lem_449]
        exact (aux_lem_20003 q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (aux_sym_182 v))
      linarith
    have h5 := (AuxNs284.dist_le_lem_118 q.1 h₀ _).trans (add_le_add h_step_20972 ((h₂ fun v => (𝒮 q).aux_decl_62 (aux_sym_182 v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [aux_sym_4786]
    have := aux_le_lem_7143 h_step_8519 (le_refl (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end aux_sym_5167.E.AuxNs6720
