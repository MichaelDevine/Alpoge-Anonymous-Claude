module

public import Proofs.Measure.MeasureEventuallyFilterLe23
public import Proofs.Measure.MeasureZmodEventually

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}

theorem aux_le_lem_10 {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have h₁ : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₂ : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₃ : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem sum_le_lem_71 {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f c fun v _ => h v

theorem dist_le_lem_118 (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.auxDef_6224 P y.aux_sym_2728) a ≤ |y.aux_sym_181| + dist (A.auxDef_6224 P y) a :=
  (dist_triangle _ _ _).trans (add_le_add_left ((aux_lem_20003 P _ _).trans_eq (dist_eq_lem_154 (L := A.M.Sub Unit) A.mass y)) _)

theorem dist_le_lem_182 {P : Nat.Primes} {lam η : ℝ} (S : AuxNs2966 (p := P) (A.res P) n lam η) (y : A.M.F)
    (x : S.W.M.F) : |aux_sym_2804 y - aux_sym_2804 x| ≤ dist (A.auxDef_6224 P y) (S.aux_decl_62 x) := by
  rw [← (aux_eq_lem_3563 P y).2, ← (S.aux_eq_lem_14053 x).2]
  exact dist_le_lem_127 _ _

theorem aux_lem_32730 (hA : aux_decl_646 d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q) (hm : ∀ v, |(z v).aux_sym_181| ≤ 2) :
    let h := (aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1))
    |h.aux_sym_181| ≤ 2 * k ∧ IsRat d h.aux_sym_2728 (k * R + 2 * k) (d.D h) := by
  intro h
  have off := aux_lem_29916 (aux_sym_2742 z R hf hz) (fun _ => rfl) hQ
  have e : (aux_sym_2742 z R hf hz).aux_sym_228.aux_sym_347 (aux_sym_154 (Q, 1)) = h := aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ off
  have mean : |h.aux_sym_181| ≤ 2 * k := by
    rw [← e, aux_sym_10033.AuxStruct29.sum_eq_lem_765 _ off.1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_lem_71 hm).trans_eq (mul_comm _ _))
  have aux_sym_5734 : (aux_sym_2742 z R hf hz).aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, aux_sym_2742, auxDef_7061]
  have range : aux_sym_740 h (k * R) := by
    have := (aux_iff_lem_984.2 ((aux_sym_2742 z R hf hz).aux_lem_3719 off.1)).2
    rwa [e, aux_sym_5734, Nat.cast_mul] at this
  exact ⟨mean, (IsRat.aux_sym_2728 hA (aux_sym_279.aux_lem_29929 _ hf _) range).mono (by linarith) le_rfl⟩

theorem eventually_le_lem_64 (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in aux_decl_282, √(aux_sym_197 s.aux_sym_36) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.aux_sym_36 s.lam * (√(aux_sym_197 s.aux_sym_36) / (16 * √n * √s.t)) ∧ s.aux_sym_36 ≤ 1 / √s.t := by
  filter_upwards [eventually_lem_24, eventually_le_lem_35, aux_lem_28924 (768 * √n) (κ + 2), eventually_lem_13] with s hw ⟨w₁, w₂⟩ hl ⟨ht, aux_sym_3877, _⟩
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √s.t := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < s.t := by linarith
  have hst : √s.t ≤ s.t := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * s.t ^ κ = 768 * √n * s.t ^ (κ + 2) / 2 * (s.t⁻¹ / 2 / (16 * √n * s.t)) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(aux_sym_197 s.aux_sym_36) / (16 * √n * √s.t)) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.aux_sym_4805
  · calc s.aux_sym_36 = s.t⁻¹ * s.t⁻¹ := sq _
      _ ≤ 1 * s.t⁻¹ := by gcongr
      _ ≤ 1 / √s.t := by rw [one_mul, one_div]; gcongr

structure AuxStruct10 (d : AuxNs273 A) {s : Sc} (𝒮 : AuxStruct302 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : aux_sym_1797 → ℤ
  Y : aux_sym_1797 → ℤ
  aux_sym_575 : Loc X
  aux_sym_5191 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  fld_677 : IsRat d y₁ (s.t + 1) D₁
  fld_1268 : IsRat d y₂ (s.t + 1) D₂
  aux_sym_1834 : AuxNs1031 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.aux_sym_10526 j α) X
  lift₂ : AuxNs1031 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → auxDef_4947
  E₁ : ∀ p : aux_sym_4191 C₀ s.J, aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : aux_sym_4191 C₀ s.J, aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)
  aux_sym_4795 : ∀ p, AuxNs2909 (aux_sym_352 (E₁ p) (E₂ p))
  hat : ∀ p v, aux_sym_7357 s (aux_decl_292 (E₁ p) (E₂ p) (aux_sym_118 k v)) (aux_decl_574 (g v) X) ∧ aux_sym_7357 s (E₂ p) (aux_decl_574 (g v) Y)

abbrev AuxStruct10.x {s : Sc} {𝒮 : AuxStruct302 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : AuxStruct10 d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : aux_sym_4191 C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := aux_sym_5829 (𝒮 p).T j α (aux_decl_292 (U.E₁ p) (U.E₂ p) (aux_sym_118 k v)) (U.E₂ p)

variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem aux_lem_25664 : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : AuxStruct10 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.AuxNs1526 (z v)) ∧ (∀ v, aux_sym_10033.AuxNs2652 (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).aux_sym_181| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.aux_sym_36 s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      AuxNs6603 (ε₁ + ε₂ + s.aux_sym_1530 1) fun p => ∀ v,
        dist (A.auxDef_6224 p.1 (z v)) ((𝒮 p).aux_decl_62 (U.x p v)) ≤ lo s.aux_sym_36 s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', aux_sym_9320⟩ := aux_lem_30409 hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [aux_sym_9320, eventually_lem_24, eventually_le_lem_19 0] with s aux_sym_9320 hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα h_step_41229 h_step_1551
  obtain ⟨z, R, fin, int, hR, mean, hD, aux_sym_3679⟩ := aux_sym_9320 _ _ _ _ U.fld_677 U.fld_1268 h_step_41229 h_step_1551
  refine ⟨fun v => U.g v • z, R, fun v => fin.aux_sym_192 _, fun v => aux_iff_lem_984.1
    ((aux_lem_28232 (U.g v)).2 (aux_iff_lem_984.2 int)), hR, fun v => by rwa [(aux_eq_lem_2011 _ _).2], ?_, ?_⟩
  · exact sum_le_lem_71 fun v => (d.aux_eq_lem_5493 (U.g v) fin).trans_le hD
  · refine ((U.aux_sym_1834.aux_decl_400 U.lift₂).aux_decl_400 aux_sym_3679).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [aux_eq_lem_8263]
    refine dist_le_of_zmod_lem (𝒮 p) hj hα U.aux_sym_575 U.aux_sym_5191 (fun E E' hE h_step_42058 => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [aux_sym_5829, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.aux_eq_lem_1073]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo s.aux_sym_36 s.lam := by linarith [hw.aux_sym_4805]
    gcongr
    exacts [h₁ E hE, h₂ E' h_step_42058]

theorem aux_lem_32638 (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : AuxStruct10 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.aux_sym_36 s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (aux_sym_2804 h * (∑ v, a v - aux_sym_2804 h))) ∧
      AuxNs6603 (ε₁ + ε₂ + 3 * s.aux_sym_1530 1) fun p => (∀ v, k * |a v - aux_sym_2804 (U.x p v)| ≤ k * (lo s.aux_sym_36 s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.auxDef_6224 p.1 h) ((𝒮 p).aux_decl_62 (aux_sym_5944 p.1 (aux_sym_118 k) (U.x p) Q)) ≤ k * (lo s.aux_sym_36 s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨c₁, aux_sym_9320⟩ := aux_lem_25664 (n := n) hA h₀
  obtain ⟨c₂, h_step_43670⟩ := eventually_log_le_lem_6 hA 2
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [aux_sym_9320, h_step_43670, eventually_dist_le_lem_8 (n := n) hA h₀ C₁, eventually_lem_24, eventually_le_lem_51 1 c₁, eventually_le_lem_51 2 2, eventually_lem_13, eventually_le_lem_19 4]
    with s aux_sym_9320 h_step_43670 h_step_23599 hw hc₁ h_step_18401 ⟨_, _, h_step_17263⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk aux_sym_8910 hQ aux_sym_5417 hα h_step_41229 h_step_1551
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_5952 : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.aux_sym_36 s.lam := by linarith [hw.aux_sym_4805]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ aux_sym_5952 two_ne_zero
  have h_step_3441 : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ aux_sym_5952 (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, aux_sym_3679⟩ := aux_sym_9320 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (h_step_41229.trans h_step_3441) (h_step_1551.trans h_step_3441)
  obtain ⟨h_step_47938, aux_sym_8683⟩ := aux_lem_32730 hA hf hz hQ mean
  have h_step_43670 := h_step_43670 (aux_sym_2742 z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (aux_sym_8910.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have h_step_23599 := h_step_23599 𝒮 z R Q hf hz hQ aux_sym_8910 hR aux_sym_5417 (hD.trans <|
    calc k * (lo s.aux_sym_36 s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.aux_sym_36 s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => aux_sym_2804 (z v).aux_sym_2728, aux_sym_8683.mono ?_ (h_step_43670.trans ?_),
    (aux_sym_3679.aux_decl_400 h_step_23599).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact aux_sym_8910.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo s.aux_sym_36 s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo s.aux_sym_36 s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (aux_le_lem_10 (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, aux_sym_2804 (z v).aux_sym_2728 - _)) + _ ≤ _
    linarith
  · have := (dist_le_lem_182 (𝒮 p) _ _).trans ((dist_le_lem_118 p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(dist_le_lem_118 p.1 _ _).trans (add_le_add h_step_47938 (h₂ (U.x p))), sum_le_lem_71 h₁]

theorem aux_lem_28257 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : AuxStruct10 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(aux_sym_197 s.aux_sym_36) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.AuxNs336 * Real.log Q + s.lam ^ C') ∧
      AuxNs6603 (ε₁ + ε₂ + 3 * s.aux_sym_1530 1) fun p => dist (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62
        ((𝒮 p).T.aux_sym_10526 j (α - 1 / k) (aux_decl_292 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.aux_sym_10526 j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.aux_sym_1530 1 + 2 * s.aux_sym_36 * √(aux_sym_197 s.aux_sym_36) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', h_step_30410⟩ := aux_lem_32638 (n := n) hA h₀ C₁
  refine ⟨C', ?_⟩
  filter_upwards [h_step_30410, eventually_le_lem_64 hn κ, eventually_lem_24, aux_lem_28924 2 κ, eventually_lem_13, eventually_le_lem_19 4, eventually_lt_lem_8 h₀]
    with s h_step_30410 ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, h_step_17263⟩ hl h_step_38524 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk aux_sym_7550 hQ aux_sym_5417 hα hα' hε h_step_41229 h_step_1551
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo s.aux_sym_36 s.lam := by linarith [hw.aux_sym_4805]
  have one : 1 ≤ k * lo s.aux_sym_36 s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : aux_sym_4191 C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (aux_sym_7550.trans hκ).trans (h_step_17263.trans (this.trans p.2.1))
  obtain ⟨h, a, aux_sym_8683, good⟩ := h_step_30410 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (aux_sym_7550.trans hκ) hQ aux_sym_5417
    ⟨by linarith, hα'⟩ h_step_41229 h_step_1551
  have hti : s.aux_sym_1530 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * aux_sym_2232 s.aux_sym_36 s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo s.aux_sym_36 s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, aux_sym_2232, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (aux_sym_8683.smul hA ((k : ℝ≥0) * aux_sym_2232 s.aux_sym_36 s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.aux_sym_1530 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (aux_le_lem_1687 U.aux_sym_1834 h_step_38524) (aux_le_lem_1687 U.lift₂ h_step_38524)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.aux_sym_3478 small h_step_38524
    have hβ : k * (lo s.aux_sym_36 s.lam * (ε₁ + ε₂) + 6) ≤ lo s.aux_sym_36 s.lam * √(aux_sym_197 s.aux_sym_36) / (8 * √n * √s.t) :=
      calc _ = lo s.aux_sym_36 s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo s.aux_sym_36 s.lam * (√(aux_sym_197 s.aux_sym_36) / (16 * √n * √s.t)) +
            lo s.aux_sym_36 s.lam * (√(aux_sym_197 s.aux_sym_36) / (16 * √n * √s.t)) :=
            add_le_add (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := sum_le_lem_316 hw (by linarith) hj hk (hkp p) hα hα' (U.aux_sym_4795 p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((dist_le_lem_182 (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Sc.AuxNs336]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [aux_sym_279.eq_of_nnreal_lem_449]
    refine dist_nnreal_le_lem_23 (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.aux_sym_4795 p) Q (hp.2.trans ?_)
    have : 6 ≤ lo s.aux_sym_36 s.lam * (12 * s.aux_sym_1530 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.aux_sym_4805
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr

end aux_sym_4249.aux_sym_1256.AuxNs284
