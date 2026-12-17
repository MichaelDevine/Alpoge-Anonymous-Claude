module

public import Proofs.Measure.MeasureEventuallyFilterLe54
public import Proofs.Measure.MeasureZmodEventually10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}

theorem aux_le_lem_10 {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have ha : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have hb : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h0 : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem sum_le_lem_71 {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c :=
  calc ∑ v, f v ≤ ∑ _v : Fin k, c := Finset.sum_le_sum fun v _ => h v
    _ = k * c := by simp

theorem dist_le_lem_118 (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.auxDef_6224 P y.aux_sym_2728) a ≤ |y.aux_sym_181| + dist (A.auxDef_6224 P y) a := by
  have hc : dist (A.auxDef_6224 P y.aux_sym_2728) (A.auxDef_6224 P y) ≤ |y.aux_sym_181| := by
    calc _ ≤ dist y.aux_sym_2728 y := aux_lem_20003 P _ _
      _ = |y.aux_sym_181| := dist_eq_lem_154 (aux_eq_lem_4943 A) y
  linarith [dist_triangle (A.auxDef_6224 P y.aux_sym_2728) (A.auxDef_6224 P y) a]

theorem dist_le_lem_182 {P : Nat.Primes} {lam η : ℝ} (S : AuxNs2966 (p := P) (A.res P) n lam η)
    (y : A.M.F) (x : S.W.M.F) : |aux_sym_2804 y - aux_sym_2804 x| ≤ dist (A.auxDef_6224 P y) (S.aux_decl_62 x) := by
  rw [← (aux_eq_lem_3563 P y).2, ← (S.aux_eq_lem_14053 x).2]
  exact dist_le_lem_127 _ _

theorem aux_lem_32730 (hA : aux_decl_646 d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q)
    (hm : ∀ v, |(z v).aux_sym_181| ≤ 2) :
    let h := (aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1))
    |h.aux_sym_181| ≤ 2 * k ∧ IsRat d h.aux_sym_2728 (k * R + 2 * k) (d.D h) := by
  intro h
  have off := aux_lem_29916 (aux_sym_2742 z R hf hz) (fun _ => rfl) hQ
  have hh : h = (aux_sym_2742 z R hf hz).aux_sym_228.aux_sym_347 (aux_sym_154 (Q, 1)) := (aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ off).symm
  have h_step_47938 : |h.aux_sym_181| ≤ 2 * k := by
    rw [hh, aux_sym_10033.AuxStruct29.sum_eq_lem_765 _ off.1]
    calc |∑ v, (z v).aux_sym_181| ≤ ∑ v, |(z v).aux_sym_181| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ k * 2 := sum_le_lem_71 hm
      _ = 2 * k := mul_comm _ _
  have hR : aux_sym_740 h (k * R) := by
    have := (aux_iff_lem_984.2 (aux_sym_10033.AuxStruct29.aux_lem_3719 (aux_sym_2742 z R hf hz).toAuxStruct29 off.1)).2
    rw [← hh] at this
    have e : (((aux_sym_2742 z R hf hz).toAuxStruct29.aux_sym_5734 : ℕ) : ℝ) = k * R := by
      simp [aux_sym_10033.AuxStruct29.aux_sym_5734, aux_sym_2742, auxDef_7061]
    rwa [e] at this
  refine ⟨h_step_47938, IsRat.mono (IsRat.aux_sym_2728 hA (aux_sym_279.aux_lem_29929 _ hf _) hR) ?_ le_rfl⟩
  linarith

theorem eventually_le_lem_64 (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in aux_decl_282, √(aux_sym_197 s.aux_sym_36) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.aux_sym_36 s.lam * (√(aux_sym_197 s.aux_sym_36) / (16 * √n * √s.t)) ∧ s.aux_sym_36 ≤ 1 / √s.t := by
  filter_upwards [eventually_le_lem_35, eventually_lem_13, eventually_lem_24, aux_lem_28924 (768 * (n : ℝ)) (κ + 2)] with s hw hp hW hl
  have aux_sym_9449 : 0 < s.t := by linarith [hp.1]
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsn' : √(n : ℝ) ≤ n := by nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hst : 1 ≤ √s.t := Real.one_le_sqrt.mpr (by linarith [hp.1])
  have hst' : √s.t ≤ s.t := by nlinarith [Real.mul_self_sqrt aux_sym_9449.le]
  have hti : s.t⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp.1
  refine ⟨by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hw.2], ?_, ?_⟩
  · have hD : 16 * √(n : ℝ) * √s.t ≤ 16 * n * s.t := by gcongr
    calc 12 * s.t ^ κ ≤ s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) := by
          rw [show s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) = s.lam / (64 * n * s.t ^ 2) by
            field_simp; ring, le_div_iff₀ (by positivity)]
          linarith [show 12 * s.t ^ κ * (64 * n * s.t ^ 2) = 768 * n * s.t ^ (κ + 2) by ring]
      _ ≤ lo s.aux_sym_36 s.lam * (√(aux_sym_197 s.aux_sym_36) / (16 * √(n : ℝ) * √s.t)) := by
          gcongr
          all_goals first | exact hW.aux_sym_4805 | exact hw.1 | linarith [hW.aux_sym_4805]
  · calc s.aux_sym_36 = s.t⁻¹ ^ 2 := rfl
      _ ≤ s.t⁻¹ := by nlinarith [inv_nonneg.2 aux_sym_9449.le]
      _ ≤ 1 / √s.t := by rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) hst'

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

abbrev AuxStruct10.x {s : Sc} {𝒮 : AuxStruct302 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : AuxStruct10 d 𝒮 j k α ε₁ ε₂ D₁ D₂)
    (p : aux_sym_4191 C₀ s.J) (v : Fin k) : (𝒮 p).W.M.F :=
  aux_sym_5829 (𝒮 p).T j α (aux_decl_292 (U.E₁ p) (U.E₂ p) (aux_sym_118 k v)) (U.E₂ p)

private theorem aux_lem_20531 (g : auxDef_4947) {z : A.M.F} {R : ℕ} (h : aux_sym_10033.AuxNs2652 z R) :
    aux_sym_10033.AuxNs2652 (g • z) R := by
  refine ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), ?_, ?_⟩
  · change (A.act.hom g).app Unit (z.step _) = ⊤
    rw [h.2.1]
    exact map_top _
  · change (A.act.hom g).app Unit (z.step _) = ⊥
    rw [h.2.2]
    exact map_bot _

private theorem eventually_le_lem_36 : ∀ᶠ s : Sc in aux_decl_282, 1 ≤ lo s.aux_sym_36 s.lam ∧ lo s.aux_sym_36 s.lam ≤ s.lam := by
  filter_upwards [eventually_lem_24, eventually_lem_13] with s hw hp
  exact ⟨by linarith [hw.aux_sym_4805, hp.1, hp.2.1], hw.lo_le⟩

variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem aux_lem_25664 : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j k : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : AuxStruct10 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 →
    D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.AuxNs1526 (z v)) ∧
      (∀ v, aux_sym_10033.AuxNs2652 (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).aux_sym_181| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.aux_sym_36 s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      AuxNs6603 (ε₁ + ε₂ + s.aux_sym_1530 1) fun p => ∀ v,
        dist (A.auxDef_6224 p.1 (z v)) ((𝒮 p).aux_decl_62 (U.x p v)) ≤ lo s.aux_sym_36 s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', hC'⟩ := aux_lem_30409 hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_le_lem_36] with s hs h_step_50089
  have hlo : 0 ≤ lo s.aux_sym_36 s.lam := by linarith [h_step_50089.1]
  intro 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα h_step_41229 h_step_1551
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ := hs U.y₁ U.y₂ D₁ D₂ U.fld_677 U.fld_1268 h_step_41229 h_step_1551
  refine ⟨fun v => U.g v • z, R, fun v => hf.aux_sym_192 _, fun v => aux_lem_20531 _ hz, hR,
    fun v => by rw [(aux_eq_lem_2011 _ _).2]; exact hm, sum_le_lem_71 fun v => (d.aux_eq_lem_5493 _ hf).trans_le hD, ?_⟩
  refine ((U.aux_sym_1834.aux_decl_400 U.lift₂).aux_decl_400 good).mono le_rfl ?_
  rintro p ⟨⟨h₁, h₂⟩, h₃⟩ v
  beta_reduce
  rw [aux_eq_lem_8263]
  refine dist_le_of_zmod_lem (𝒮 p) hj hα U.aux_sym_575 U.aux_sym_5191 (fun E E' hE h_step_42058 => ?_) (U.g v) (U.hat p v).1
    (U.hat p v).2
  rw [aux_sym_5829, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.aux_eq_lem_1073]
  refine (h₃ _ _).trans ?_
  gcongr
  exacts [h₁ E hE, h₂ E' h_step_42058]

theorem aux_lem_32638 (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : AuxStruct10 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.aux_sym_36 s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (aux_sym_2804 h * (∑ v, a v - aux_sym_2804 h))) ∧
      AuxNs6603 (ε₁ + ε₂ + 3 * s.aux_sym_1530 1) fun p =>
        (∀ v, k * |a v - aux_sym_2804 (U.x p v)| ≤ k * (lo s.aux_sym_36 s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.auxDef_6224 p.1 h) ((𝒮 p).aux_decl_62 (aux_sym_5944 p.1 (aux_sym_118 k) (U.x p) Q)) ≤
          k * (lo s.aux_sym_36 s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨C₂, hC₂⟩ := aux_lem_25664 hA h₀
  obtain ⟨C₃, h_step_28926⟩ := eventually_log_le_lem_6 hA 2
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [hC₂, h_step_28926, eventually_dist_le_lem_8 hA h₀ C₁, eventually_le_lem_36, eventually_lem_13, eventually_le_lem_51 1 2, eventually_le_lem_51 1 (C₂ + 2)]
    with s hL hH hF hlo hp hJ2 hJC
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk aux_sym_8910 hQ h_step_6634 hα h_step_41229 h_step_1551
  obtain ⟨aux_sym_4050, aux_sym_3877, h_step_17263⟩ := hp
  have aux_sym_7560 : 2 ≤ s.lam := by linarith
  have aux_sym_5952 : 2 ≤ s.J := by linarith
  have aux_sym_9446 : s.J ^ 2 / 2 ≤ s.J ^ 3 := by
    nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ s.J by linarith) (show 2 ≤ 3 by norm_num)]
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ :=
    hL 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (h_step_41229.trans aux_sym_9446) (h_step_1551.trans aux_sym_9446)
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_26592 : (k : ℝ) ≤ s.lam ^ 2 := aux_sym_8910.trans (by nlinarith)
  obtain ⟨h_step_47938, aux_sym_8683⟩ := aux_lem_32730 hA hf hz hQ hm
  have h_step_47210 : d.D ((aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1))) ≤ ∑ v, d.D (z v) + Real.log Q *
      (aux_sym_2804 ((aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728 * (∑ v, aux_sym_2804 (z v).aux_sym_2728 -
        aux_sym_2804 ((aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728)) + s.lam ^ C₃ :=
    hH _ R Q hQ (fun _ => rfl) (fun _ => rfl) rfl h_step_26592 hR
  have h_step_49687 : ∑ v, d.D (z v) ≤ s.J ^ 4 := by
    have hY : 0 ≤ s.J ^ 2 + s.lam ^ C₂ := by positivity
    have hX : lo s.aux_sym_36 s.lam * (D₁ + D₂ + s.lam ^ C₂) ≤ s.lam * (s.J ^ 2 + s.lam ^ C₂) := by
      calc _ ≤ lo s.aux_sym_36 s.lam * (s.J ^ 2 + s.lam ^ C₂) := by gcongr; linarith [hlo.1]; linarith
        _ ≤ _ := by gcongr; exact hlo.2
    have aux_sym_8407 : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have aux_sym_6691 : 2 * s.J ^ 3 ≤ s.J ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ s.J by linarith) 3]
    have aux_sym_5404 : s.lam ^ 2 * s.J ^ 2 ≤ s.J * s.J ^ 2 := by gcongr; linarith
    calc ∑ v, d.D (z v) ≤ k * (lo s.aux_sym_36 s.lam * (D₁ + D₂ + s.lam ^ C₂)) := hD
      _ ≤ k * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ ≤ s.lam * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ = s.lam ^ 2 * s.J ^ 2 + s.lam ^ (C₂ + 2) := by ring
      _ ≤ s.J ^ 4 := by nlinarith
  refine ⟨((aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728, fun v => aux_sym_2804 (z v).aux_sym_2728, aux_sym_8683.mono ?_ ?_, ?_⟩
  · have aux_sym_1323 : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := by gcongr
    have aux_sym_1492 : 2 * s.lam ≤ s.lam ^ 3 := by rw [pow_succ]; nlinarith
    have aux_sym_4257 : 2 * s.lam ^ 3 ≤ s.lam ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 :     ℝ) ≤ s.lam by linarith) 3]
    have aux_sym_9620 : s.lam * s.lam ^ 2 = s.lam ^ 3 := by ring
    linarith
  · have key : k * lo s.aux_sym_36 s.lam * s.lam ^ C₂ + s.lam ^ C₃ ≤
        k * lo s.aux_sym_36 s.lam * s.lam ^ (C₂ + C₃ + 1) := by
      have h1 := aux_le_lem_10 aux_sym_7560 C₂ C₃
      have h2 : 1 ≤ k * lo s.aux_sym_36 s.lam := by nlinarith [hlo.1]
      have h3 : 0 ≤ s.lam ^ C₃ := by positivity
      nlinarith
    nlinarith [h_step_47210, hD, key]
  · refine (good.aux_decl_400 (hF 𝒮 z R Q hf hz hQ aux_sym_8910 hR h_step_6634 h_step_49687)).mono (by linarith) ?_
    rintro p ⟨hg, hr⟩
    have aux_sym_6142 : (0 : ℝ) ≤ k := by linarith
    refine ⟨fun v => ?_, ?_⟩
    · have e1 := (dist_le_lem_182 (𝒮 p) (z v).aux_sym_2728 (U.x p v)).trans (dist_le_lem_118 p.1 _ _)
      exact mul_le_mul_of_nonneg_left (by linarith [hg v, hm v]) aux_sym_6142
    · have e1 := dist_le_lem_118 p.1 ((aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1)))
        ((𝒮 p).aux_decl_62 (aux_sym_5944 p.1 (aux_sym_118 k) (U.x p) Q))
      have e2 := hr (U.x p)
      have aux_sym_7858 := sum_le_lem_71 hg
      have aux_sym_755 : (k : ℝ) * (lo s.aux_sym_36 s.lam * (ε₁ + ε₂) + 6) =
        k * (lo s.aux_sym_36 s.lam * (ε₁ + ε₂) + 3) + 3 * k := by ring
      linarith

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
  obtain ⟨C₂, hC₂⟩ := aux_lem_32638 hA h₀ C₁
  refine ⟨C₂, ?_⟩
  filter_upwards [hC₂, eventually_lem_24, eventually_lem_13, aux_lem_28924 2 κ, eventually_le_lem_19 8, eventually_le_lem_64 hn κ, eventually_lt_lem_8 h₀]
    with s hC hw hp hκ h_step_42574 hb h_step_38524
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk aux_sym_969 hQ h_step_6634 hα hα' hε h_step_41229 h_step_1551
  obtain ⟨aux_sym_4050, aux_sym_3877, h_step_17263⟩ := hp
  obtain ⟨hb1, hb2, h_step_52102⟩ := hb
  have h_step_45680 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_8910 : (k : ℝ) ≤ s.lam := by linarith
  have hlo := hw.aux_sym_4805
  have h_step_54627 : 0 < lo s.aux_sym_36 s.lam := by linarith
  obtain ⟨h, a, aux_sym_8683, h_step_50292⟩ :=
    hC 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) aux_sym_8910 hQ h_step_6634 ⟨by linarith, hα'⟩ h_step_41229 h_step_1551
  set u := √(aux_sym_197 s.aux_sym_36) / (16 * √(n : ℝ) * √s.t) with hu
  have aux_sym_3785 : ε₁ + ε₂ ≤ 1 / 16 := by rcases le_or_gt (ε₁ + ε₂) 0 with h0 | h0 <;> nlinarith
  have hβ : (k : ℝ) * (lo s.aux_sym_36 s.lam * (ε₁ + ε₂) + 6) ≤
      lo s.aux_sym_36 s.lam * √(aux_sym_197 s.aux_sym_36) / (8 * √(n : ℝ) * √s.t) := by
    have e1 : (k : ℝ) * (lo s.aux_sym_36 s.lam * (ε₁ + ε₂)) ≤ lo s.aux_sym_36 s.lam * u := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hε h_step_54627.le
    have e2 : lo s.aux_sym_36 s.lam * √(aux_sym_197 s.aux_sym_36) / (8 * √(n : ℝ) * √s.t) = 2 * (lo s.aux_sym_36 s.lam * u) := by
      rw [hu]; field_simp; ring
    rw [e2]; nlinarith
  have hkp : ∀ p : aux_sym_4191 C₀ s.J, k ≤ ((p.1 : ℕ)) := fun p => by
    exact_mod_cast (show (k : ℝ) ≤ ((p.1 : ℕ) : ℝ) by
      linarith [le_self_pow₀ (show 1 ≤ s.J by linarith) (show C₀ ≠ 0 by omega), p.2.1])
  have hti : s.aux_sym_1530 1 = s.lam⁻¹ := by simp [Sc.aux_sym_1530]
  have h_step_29987 : ε₁ + ε₂ + 3 * s.aux_sym_1530 1 < 1 := by
    rw [hti]
    have : s.lam⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_step_42574
    linarith
  obtain ⟨p₀, ha₀, hd₀⟩ := h_step_50292.aux_sym_3478 h_step_29987 h_step_38524
  have hH : aux_sym_2804 h * (∑ v, a v - aux_sym_2804 h) ≤ (1 + 3 / √s.t) * (k * lo s.aux_sym_36 s.lam ^ 2 * aux_sym_197 s.aux_sym_36) :=
    sum_le_lem_316 (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p₀) (hα := hα)
      (hα' := hα') (hE := U.aux_sym_4795 p₀) (Q := (Q : ℤ)) (𝒮 p₀).T (by linarith) h_step_52102 hβ ha₀
      ((dist_le_lem_182 (𝒮 p₀) h _).trans hd₀)
  set c : ℝ≥0 := ((k : ℝ≥0) * aux_sym_2232 s.aux_sym_36 s.lam)⁻¹ with hc
  have h_step_36781 : (c : ℝ) = ((k : ℝ) * lo s.aux_sym_36 s.lam)⁻¹ := by
    simp [hc, aux_sym_2232, Real.coe_toNNReal _ h_step_54627.le]
  have h_step_37625 : 0 < (k : ℝ) * lo s.aux_sym_36 s.lam := by positivity
  refine ⟨c • h, (aux_sym_8683.smul hA c).mono ?_ ?_, h_step_50292.mono le_rfl fun p hp => ?_⟩
  · rw [h_step_36781]
    have : ((k : ℝ) * lo s.aux_sym_36 s.lam)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have : 0 ≤ s.lam ^ 4 := by positivity
    nlinarith
  · rw [h_step_36781, mul_add, ← mul_assoc, inv_mul_cancel₀ h_step_37625.ne', one_mul]
    have aux_sym_5417 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    have : ((k : ℝ) * lo s.aux_sym_36 s.lam)⁻¹ * (Real.log Q * (aux_sym_2804 h * (∑ v, a v - aux_sym_2804 h))) ≤
        s.AuxNs336 * Real.log Q := by
      rw [mul_left_comm, mul_comm s.AuxNs336]
      refine mul_le_mul_of_nonneg_left ?_ aux_sym_5417
      rw [inv_mul_le_iff₀ h_step_37625, Sc.AuxNs336]
      calc _ ≤ (1 + 3 / √s.t) * (k * lo s.aux_sym_36 s.lam ^ 2 * aux_sym_197 s.aux_sym_36) := hH
        _ = _ := by ring
    linarith
  · rw [aux_sym_279.eq_of_nnreal_lem_449]
    have hd : dist (A.auxDef_6224 p.1 h) ((𝒮 p).aux_decl_62 (aux_sym_5944 p.1 (aux_sym_118 k) (U.x p) Q)) ≤
        k * lo s.aux_sym_36 s.lam * (ε₁ + ε₂ + 6 / lo s.aux_sym_36 s.lam) := by
      refine hp.2.trans (le_of_eq ?_)
      field_simp
    have := dist_nnreal_le_lem_23 (𝒮 p) (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p)
      (hα := hα) (hα' := hα') (hE := U.aux_sym_4795 p) (Q := (Q : ℤ)) hd
    refine this.trans ?_
    have : 6 / lo s.aux_sym_36 s.lam ≤ 12 * s.aux_sym_1530 1 := by
      rw [hti, div_le_iff₀ h_step_54627]
      have : 0 < s.lam := by linarith
      field_simp
      linarith
    linarith

end aux_sym_4249.aux_sym_1256.AuxNs284
