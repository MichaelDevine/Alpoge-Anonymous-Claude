import Proofs.Topology.ZmodPrimeFilter15
import Proofs.Metric.ZmodPrimeDistEq8
import Proofs.Measure.MeasureEventuallyFilterLe42
import Proofs.Measure.MeasureZmodEventuallyLe2
import Proofs.Measure.MeasureEventuallyFilter23

section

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

theorem aux_le_lem_10386 {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a)
    (hL : S - N ≤ L)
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
    (h_step_41229 : D₁ ≤ J ^ 2 / 2) (h_step_1551 : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (h_step_43145 : l ^ 7 ≤ J) :
        T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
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
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (h_step_13241 : 1 ≤ T * c)
    (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := AuxNs284.aux_le_lem_10 hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) h_step_13241
  have aux_sym_10146 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end AuxNs4355

open AuxNs4355 in
theorem aux_lem_19544 : AuxNs4355 := by
  intro aux_sym_7415 aux_sym_4169 red lines aux_sym_3781 h_step_50621 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ aux_sym_5417 he₁
      he₂ h_step_41229 h_step_1551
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
  have aux_sym_969 : ((aux_sym_1709 (aux_decl_268 s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 :=
      hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 h_step_43670 s hW.ok (aux_sym_2742 z R hf hz) R Q hQ (fun _ => rfl)
      (fun _ => rfl) rfl aux_sym_969 hR
  generalize (aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1)) = h₀ at h_step_20972 aux_sym_8683 hhf h_step_23599
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q *
      (aux_sym_2804 h₀.aux_sym_2728 * (∑ v, aux_sym_2804 (z v).aux_sym_2728 - aux_sym_2804 h₀.aux_sym_2728)) + s.lam ^ 15
    at hhf
  push_cast at h_step_20972
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (AuxNs284.aux_le_lem_1687 U.aux_sym_1834 h_step_38524)
      (AuxNs284.aux_le_lem_1687 U.lift₂ h_step_38524)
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
  have h_step_45035 := aux_sym_3781 (r := r) (r₀ := 2) (fun v => A.auxDef_6224 p.1 (y v))
      (fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728) (Q : ℤ)
    h_step_4520 hν h_step_39849 h_step_45888 fun v => ⟨(aux_eq_lem_3563 p.1 (y v)).2.trans (hy v),
        (h_step_42453 v).trans (by linarith),
      (aux_eq_lem_3563 p.1 _).1.trans (aux_sym_6440.aux_eq_zero_lem_991 (aux_eq_lem_4943 A) _),
      by rw [← aux_sym_279.eq_of_nnreal_lem_449]; exact (aux_lem_20003 p.1 _ _).trans (h_step_52055 v)⟩
  have hr : r ≤ aux_decl_890 (aux_sym_36 s) s.lam j + (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : aux_sym_2804 (A.auxDef_6224 p.1 (y 0)) ≤ dist (A.auxDef_6224 p.1 (y 0)) ((𝒮 p).aux_decl_62 (U.x p 0)) + aux_sym_2804
        ((𝒮 p).aux_decl_62 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : aux_sym_2804 ((𝒮 p).aux_decl_62 (U.x p 0)) = aux_decl_890 (aux_sym_36 s) s.lam j := (h_step_39849 _).1
    rw [(aux_eq_lem_3563 p.1 (y 0)).2, hy 0] at h1
    linarith [h_step_42453 0]
  have hS : ∑ v, aux_sym_2804 (z v).aux_sym_2728 ≤ 2 * ((aux_sym_1709 (aux_decl_268 s) : ℝ) + 2) +
      (2 + (aux_sym_1709 (aux_decl_268 s) : ℝ) / 2) * r := by
    rw [← sum_eq_lem_788]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : aux_sym_2804 (z v).aux_sym_2728 ≤ dist (z v).aux_sym_2728 (aux_sym_182 v • y v) + aux_sym_2804 (aux_sym_182 v • y v) :=
        dist_triangle _ _ _
    rw [aux_eq_lem_14871, hy v] at h1
    linarith [h_step_52055 v]
  have hza : ∑ v, dist (A.auxDef_6224 p.1 (z v)) (A.auxDef_6224 p.1 (z v).aux_sym_2728) ≤
      2 * ((aux_sym_1709 (aux_decl_268 s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (AuxNs284.dist_le_lem_118 p.1 _ _).trans (by rw [dist_self]; linarith [h_step_47938 v])
  have hD := (AuxNs284.dist_le_lem_118 p.1 h₀ _).trans
      (add_le_add h_step_20972 ((h_step_36263 fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728).trans
    (add_le_add hza le_rfl)))
  have h_step_13461 : aux_sym_2804 (aux_sym_5944 p.1 (aux_sym_118 _) (fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728) (Q : ℤ)) ≤
      aux_sym_2804 h₀.aux_sym_2728 + dist (A.auxDef_6224 p.1 h₀.aux_sym_2728)
              (aux_sym_5944 p.1 (aux_sym_118 _) (fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728) (Q : ℤ)) := by
    have h1 := dist_triangle (aux_sym_5944 p.1 (aux_sym_118 _) (fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728) (Q : ℤ))
        (A.auxDef_6224 p.1 h₀.aux_sym_2728) 0
    have h2 : dist (A.auxDef_6224 p.1 h₀.aux_sym_2728) 0 = aux_sym_2804 h₀.aux_sym_2728 := (aux_eq_lem_3563 p.1 _).2
    have h3 := dist_comm (aux_sym_5944 p.1 (aux_sym_118 _) (fun v => A.auxDef_6224 p.1 (z v).aux_sym_2728) (Q : ℤ))
        (A.auxDef_6224 p.1 h₀.aux_sym_2728)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, aux_sym_2804 (A.auxDef_6224 p.1 (z v).aux_sym_2728) = ∑ v, aux_sym_2804 (z v).aux_sym_2728 :=
    Finset.sum_congr rfl fun v _ => (aux_eq_lem_3563 p.1 _).2
  rw [hsa] at h_step_45035
  have h_step_10567 : auxDef_1071 (aux_decl_268 s) (aux_sym_36 s) s.lam (aux_decl_890 (aux_sym_36 s) s.lam j)
      (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((aux_sym_1709 (aux_decl_268 s) : ℝ) + 2) =
      auxDef_1071 (aux_decl_268 s) (aux_sym_36 s) s.lam (aux_decl_890 (aux_sym_36 s) s.lam j)
          (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold auxDef_1071
    ring
  have hdiff : ∑ v, aux_sym_2804 (z v).aux_sym_2728 - aux_sym_2804 h₀.aux_sym_2728 ≤
      auxDef_1071 (aux_decl_268 s) (aux_sym_36 s) s.lam (aux_decl_890 (aux_sym_36 s) s.lam j)
          (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ aux_sym_134 (aux_decl_268 s) := by rw [aux_sym_4786]; positivity
  have h_step_54627 : 0 ≤ lo (aux_sym_36 s) s.lam := by linarith
  have hX : ∑ v, aux_sym_2804 (z v).aux_sym_2728 ≤ aux_sym_134 (aux_decl_268 s) *
      (aux_decl_890 (aux_sym_36 s) s.lam j + lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [aux_sym_4786]
    have := aux_le_lem_7143 h_step_8519 (show r ≤ aux_decl_890 (aux_sym_36 s) s.lam j + lo (aux_sym_36 s) s.lam *
        (ε₁ + ε₂) + 5 by linarith)
    linarith
  have h_step_40688 : 0 ≤ aux_sym_197 (aux_sym_36 s) := by linarith [hw.fld_1878, hw.pos]
  have h_step_44231 : (aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam * AuxNs336 s =
      aux_sym_134 (aux_decl_268 s) * ((1 + 3 / √(aux_decl_268 s)) * lo (aux_sym_36 s) s.lam ^ 2 * aux_sym_197 (aux_sym_36 s)) := by
    rw [aux_sym_5167.aux_sym_2357.AuxNs336]
    ring
  have hfac : aux_sym_2804 h₀.aux_sym_2728 * (∑ v, aux_sym_2804 (z v).aux_sym_2728 - aux_sym_2804 h₀.aux_sym_2728) ≤
      aux_sym_134 (aux_decl_268 s) * lo (aux_sym_36 s) s.lam * AuxNs336 s := by
    rw [h_step_44231]
    refine aux_le_lem_10386 dist_nonneg hT (by have := mul_nonneg h_step_54627 hε0; linarith) hX hdiff aux_sym_8200
        (by positivity)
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
        2 * ((aux_sym_1709 (aux_decl_268 s) : ℝ) + 2) + (2 + (aux_sym_1709 (aux_decl_268 s) : ℝ) / 2) *
            (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← sum_eq_lem_788]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [AuxNs2966.eq_of_nnreal_lem_250]
      have d1 := dist_triangle (A.auxDef_6224 q.1 (z v)) (aux_sym_182 v • A.auxDef_6224 q.1 (y v))
          (aux_sym_182 v • (𝒮 q).aux_decl_62 (U.x q v))
      rw [aux_sym_10020.dist_eq_of_nnreal_lem] at d1
      have d2 : dist (A.auxDef_6224 q.1 (z v)) (aux_sym_182 v • A.auxDef_6224 q.1 (y v)) ≤ 2 := by
        rw [← aux_sym_279.eq_of_nnreal_lem_449]
        exact (aux_lem_20003 q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (aux_sym_182 v))
      linarith
    have h5 := (AuxNs284.dist_le_lem_118 q.1 h₀ _).trans
        (add_le_add h_step_20972 ((h₂ fun v => (𝒮 q).aux_decl_62 (aux_sym_182 v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [aux_sym_4786]
    have := aux_le_lem_7143 h_step_8519 (le_refl (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end aux_sym_5167.E.AuxNs6720

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_1256.AuxNs284 (aux_sym_118 aux_sym_5829)
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656 AuxNs336)

namespace AuxNs3746

theorem aux_le_lem_260 {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem aux_sym_2842 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ auxDef_5248 t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (aux_le_lem_260 t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ auxDef_5248 t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [auxDef_5248, pow_succ, div_eq_mul_inv]
    gcongr
  have aux_sym_7858 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have aux_sym_755 : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have aux_sym_6595 : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end AuxNs3746

open AuxNs3746 in
theorem aux_lem_30816 : AuxNs3746 := by
  intro aux_sym_7415 aux_sym_5632 aux_sym_3494 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW aux_sym_2575 hj hQ aux_sym_5417 he₁ he₂ h_step_41229 h_step_1551
  obtain ⟨h, aux_sym_8683, good⟩ := aux_sym_5632 U hA hW hj hQ aux_sym_5417 he₁ he₂ h_step_41229 h_step_1551
  obtain ⟨hT, aux_sym_8854, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_720 le_rfl).trans hT
  have hl : aux_decl_268 s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans aux_sym_8854
  have aux_sym_2961 : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (aux_sym_36 s) s.lam := aux_le_lem_260 (by linarith) (by linarith)
  have aux_sym_10464 : (2 : ℝ) ≤ aux_sym_134 (aux_decl_268 s) := by
    exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + aux_sym_1709 (aux_decl_268 s) / 2)
  have h_step_14704 : (0 : ℝ) < lo (aux_sym_36 s) s.lam := by linarith
  have h_step_43054 : 1 ≤ (aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam := by nlinarith
  have coe : (((aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam)⁻¹ : ℝ≥0) : ℝ) =
      ((aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, aux_sym_2232, Real.coe_toNNReal _ h_step_14704.le]
  have aux_sym_8036 : aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, aux_sym_2232, Real.coe_toNNReal _ h_step_14704.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam)⁻¹ • h,
    (aux_sym_8683.smul hA (aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h_step_43054)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := aux_sym_3494 (𝒮 p) (Q : ℤ) (aux_sym_7415 hW p) (aux_sym_2575 p) hj (U.aux_sym_4795 p)
    have aux_sym_4786 : aux_sym_134 (aux_decl_268 s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at aux_sym_10464
      linarith
    set Z := aux_sym_5944 p.1 (aux_sym_118 (aux_sym_1709 (aux_decl_268 s) + 2)) (fun v => aux_sym_182 v • U.x p v) Q
    set b := (𝒮 p).T.aux_sym_10526 j 1 (aux_decl_292 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : aux_sym_134 (aux_decl_268 s) • aux_sym_215 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q =
        (aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).aux_decl_62 b = (aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam)⁻¹ • (𝒮 p).aux_decl_62
        ((aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam) • b) := by
      rw [AuxNs2966.eq_of_nnreal_lem_250, smul_smul, inv_mul_cancel₀ aux_sym_8036, one_smul]
    have d2 : dist ((𝒮 p).aux_decl_62 Z) ((𝒮 p).aux_decl_62 ((aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam) • b)) ≤
        aux_sym_134 (aux_decl_268 s) * (3 * lo (aux_sym_36 s) s.lam * (auxDef_5248 (aux_decl_268 s) + (aux_decl_268 s)⁻¹ ^ 8)) := by
      rw [← e0, AuxNs2966.dist_eq_lem_118]
      calc dist Z _ = dist (aux_sym_134 (aux_decl_268 s) • (aux_sym_134 (aux_decl_268 s))⁻¹ • Z)
            (aux_sym_134 (aux_decl_268 s) • aux_sym_215 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ aux_sym_4786, one_smul]
        _ = aux_sym_134 (aux_decl_268 s) * dist ((aux_sym_134 (aux_decl_268 s))⁻¹ • Z) (aux_sym_215 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) :=
            aux_sym_10020.dist_eq_of_nnreal_lem _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := aux_sym_2842 ht hl
    have h_step_55422 : aux_sym_36 s = (aux_decl_268 s)⁻¹ ^ 2 := rfl
    rw [← h_step_55422] at key
    rw [aux_sym_279.eq_of_nnreal_lem_449, e1, aux_sym_10020.dist_eq_of_nnreal_lem, coe]
    have aux_sym_9805 := dist_triangle (A.auxDef_6224 p.1 h) ((𝒮 p).aux_decl_62 Z)
        ((𝒮 p).aux_decl_62 ((aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have h_step_24143 : 14 = lo (aux_sym_36 s) s.lam * (14 / lo (aux_sym_36 s) s.lam) := by field_simp
    have h_step_41466 : (0 : ℝ) < aux_sym_134 (aux_decl_268 s) := by linarith
    have hsum : dist (A.auxDef_6224 p.1 h) ((𝒮 p).aux_decl_62 Z) + aux_sym_134 (aux_decl_268 s) *
        (3 * lo (aux_sym_36 s) s.lam * (auxDef_5248 (aux_decl_268 s) + (aux_decl_268 s)⁻¹ ^ 8)) ≤
        (aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam * (ε₁ + ε₂ + 7 / 2 * auxDef_5248 (aux_decl_268 s)) := by
      have hp' : dist (A.auxDef_6224 p.1 h) ((𝒮 p).aux_decl_62 Z) ≤
          aux_sym_134 (aux_decl_268 s) * (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [h_step_24143] at hp'
      have : (aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam * (14 / lo (aux_sym_36 s) s.lam + 3 * (aux_decl_268 s)⁻¹ ^ 8) ≤
          (aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam * (auxDef_5248 (aux_decl_268 s) / 2) := by gcongr
      nlinarith
    linarith

end aux_sym_5167.E.AuxNs6720

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs284 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656 AuxNs336)

private theorem aux_le_lem_7875 {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ auxDef_5248 t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [auxDef_5248, pow_succ, div_eq_mul_inv]
  gcongr

private theorem aux_le_lem_8131 {t : ℝ} (ht : 1 ≤ t) : auxDef_5248 t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem aux_lem_1406 : auxDef_3806 := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide aux_sym_2575 hj hz hzJ hε₁ hε₂ h_step_41229 h_step_1551 h₁ h₂
  have ok := wide.ok
  have aux_sym_8854 := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, h_step_1963⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_24 (n := n) hA h₀ 4
      (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in aux_sym_5167.aux_sym_2357.aux_decl_282, P s) → P s :=
      fun h => aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 h s ok
  have h_step_1963 := ev h_step_1963
  have h_step_11800 := ev (aux_sym_5167.aux_sym_2357.eventually_log_le_lem n (C₀ := 10) (by omega))
  have hloc := ev (aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_9 n h₀ 1 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)))
  have aux_sym_1480 := ev (aux_sym_5167.aux_sym_2357.eventually_le_lem_62 n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := 10) (by omega))
  obtain ⟨-, h_step_44231⟩ := ev aux_sym_5167.aux_sym_2357.eventually_le_lem_43
  have hti := ev (aux_sym_5167.aux_sym_2357.eventually_le_lem_48 8 6 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev aux_sym_5167.aux_sym_2357.eventually_lt_lem_7
  have hκ := ev (aux_sym_5167.aux_sym_2357.aux_lem_28924 2 7 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (by omega))
  have h_step_3082 := ev (aux_sym_5167.aux_sym_2357.eventually_le_lem_51 2 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))
      (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)))
  obtain ⟨ht, aux_sym_3877, h_step_17263⟩ := ev aux_sym_5167.aux_sym_2357.eventually_lem_13
  have h_step_43133 := ev (aux_sym_5167.aux_sym_2357.aux_lem_1510 16 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.aux_sym_501 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  have aux_sym_5952 : 16 ≤ s.J := h_step_43133.trans (aux_sym_3877.trans h_step_17263)
  obtain ⟨hQ, -, aux_sym_5417⟩ := log_le_lem_347 (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.aux_sym_10526 j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => aux_eq_lem_15336 _ j
  have zero : ∀ p, (𝒮 p).T.aux_sym_10526 j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [AuxStruct14.aux_sym_10526, auxDef_3367]
  set k := aux_sym_1709 (aux_decl_268 s) + 2 with hk
  have aux_sym_7779 := aux_lem_12322 (J := s.J) (z := z / 2 + s.AuxNs4597 n 10) (by linarith) (by linarith) 0
  have sY := aux_lem_12322 (J := s.J) (z := z - Real.log (expDef_26 z)) (by linarith) (by linarith) 1
  obtain ⟨aux_sym_829, hg, h_step_42058⟩ := h_step_11800 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have aux_sym_8910 : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ aux_decl_268 s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ aux_decl_268 s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, aux_sym_1709, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (aux_sym_118 k v) (by
    simpa [aux_sym_118] using (Nat.cast_le.2 v.2.le).trans aux_sym_8910)
  choose E' h_step_42058 using h_step_42058
  choose E₁ E₂ aux_sym_4795 aux_sym_3679 hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.aux_sym_10526 j 1) ((𝒮 p).T.G j) _ _
    (expDef_26 z) (E' p) (aux_lem_23104 _ hj m₁) (zero p ▸ aux_lem_23104 _ hj m₀) (aux_lem_10294 _ hj m₁)
        (zero p ▸ aux_lem_10294 _ hj m₀) aux_sym_7779.aux_decl_367 sY.aux_decl_367
    (aux_sym_1480 z _ (by linarith) aux_sym_829) (h_step_42058 p).1 (h_step_42058 p).2.1 (h_step_42058 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ aux_sym_7779
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : aux_sym_5167.aux_sym_2357.AuxStruct10 d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ :=
      ⟨_, _, aux_sym_7779.aux_decl_367, sY.aux_decl_367, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    aux_sym_4795, fun p v => of_zmod_lem_96 (by linarith) (aux_sym_4795 p) (aux_sym_3679 p) (hg v)⟩
  obtain ⟨w, aux_sym_8683, h_step_23599⟩ := fibre (Q := expDef_26 z) U hA wide aux_sym_2575 hj hQ (by linarith) hε₁ hε₂ h_step_41229 h_step_1551
  have t1 : 1 ≤ aux_decl_268 s := by linarith
  have h_step_16111 := aux_le_lem_7875 t1
  have h_step_45198 := aux_le_lem_8131 t1
  have aux_sym_6595 : (aux_decl_268 s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (aux_decl_268 s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (aux_decl_268 s)⁻¹ ^ 5 ≤ (aux_decl_268 s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have h_step_46736 : 8 * s.aux_sym_1530 1 ≤ auxDef_5248 (aux_decl_268 s) := hti.trans h_step_16111
  have aux_sym_8119 : AuxNs336 s * Real.log (expDef_26 z) ≤ s.lam * s.J :=
    mul_le_mul h_step_44231 (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have h_step_35773 := pos 1
  have hfin := h_step_1963 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * auxDef_5248 (aux_decl_268 s)) _ _ w _ hj m₁
      (by linarith) aux_sym_829 aux_sym_8683 ?_ h_step_23599 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine aux_sym_5167.aux_sym_2357.aux_lem_20571 hfin le_rfl ?_
    have := aux_le_lem_10 (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using h_step_3082
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : aux_sym_5656 s 5 = (aux_decl_268 s)⁻¹ ^ 5 := rfl
    linarith

end aux_sym_5167.E.AuxNs6720

end

end
