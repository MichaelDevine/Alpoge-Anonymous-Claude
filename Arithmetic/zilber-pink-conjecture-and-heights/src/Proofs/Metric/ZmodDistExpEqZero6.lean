module
public import Proofs.Measure.MeasurableMeasureZmod67
import Proofs.Measure.MeasurableMeasureIntegrableMem9
import Proofs.Measure.MeasureZmodDistDefs4
import Proofs.Finset.LogFinsetCardNonempty2
import Proofs.Measure.MeasurableMeasureExp18
import Proofs.ZMod.ZmodExpLogLe5
import Proofs.Measure.MeasureZmodDistLe71
import Proofs.Measure.MeasurableMeasureIntegrable163
import Proofs.Measure.MeasureZmodLogLe14
import Proofs.Measure.MeasureZmodDistLe77
import Proofs.Measure.MeasureZmodDist65
import Proofs.Metric.DistNnrealLe12
import Proofs.Measure.MeasurableExpNnreal2
import Proofs.Finset.NnrealFinsetEq5
import Proofs.ZMod.ZmodLogCardLe2
import Proofs.Metric.DistNnrealLe4
public import Proofs.Finset.ExpLogNnrealEq6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem zmod_dist_eq_zero_lem_4 (hH : expNnrealDef_4) (hR : zmodDistExpDef) :
    ∃ c : ℕ, ∀ (w : AuxNs1686) (sc sc₁ : AuxStruct286) (g : aux_sym_6503),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → AuxNs1240 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (aux_sym_8806 : AuxStruct14 g L) (iA aux_sym_6470 : ℕ), g.K ≤ 2 * L → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      L ≤ iA → iA ≤ aux_sym_6470 → aux_sym_6470 ≤ g.K → (∀ i, iA ≤ i → i < aux_sym_6470 → aux_sym_8806.aux_sym_8806 i = 1) → (∀ i, aux_sym_6470 ≤ i → aux_sym_8806.aux_sym_8806 i = 0) →
      aux_sym_8806.n ≤ sc.n →
    ∀ (n' b k : ℕ) (z : ℝ), aux_sym_8806.n ≤ n' → n' + b ≤ k → sc.T ^ c ≤ (q₀ : ℝ) ^ b →
      sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' → k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (aux_sym_3147 aux_sym_9753 : ℕ) [NeZero aux_sym_3147] [NeZero aux_sym_9753], aux_sym_3147 = (q₀ : ℕ) ^ (n' + b) → aux_sym_9753 = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ aux_sym_9753 →
    ∀ (aux_sym_4873 : w.AuxNs3805 sc₁ aux_sym_3147 (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470)) (JB : w.AuxNs3805 sc aux_sym_9753 (aux_sym_8806.nnrealFinsetIndicatorDef iA)),
    ∃ S : (aux_sym_1797 → ZMod aux_sym_9753) → w.A.M.F, Eqv S ∧
      (∀ X, AuxNs2909 X → (S X).aux_sym_181 = 0) ∧
      (∀ X, AuxNs2909 X → aux_sym_2804 (S X) ≤ 2 * Real.sqrt (2 * sc.T)) ∧
      (∀ X, AuxNs2909 X → ∀ (Δ : Type) [Fintype Δ] (Z : aux_sym_1797 → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ sc.T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ sc.T) →
        dist (S (aux_sym_76 X (κ ∘ Z)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) (S X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ≤ (sc.T ^ 20)⁻¹) ∧
      (∀ X, AuxNs2909 X → ∀ (Δ : Type) (Z : aux_sym_1797 → Δ), Loc Z → H Z ≤ sc.T ^ 10 →
        -(sc.T ^ 20)⁻¹ ≤ aux_sym_6129 (S X) (aux_sym_9505 w.A.toAuxStruct53 Z)) ∧
      (∀ X, AuxNs2909 X → aux_sym_6129 (S X) (aux_sym_9505 w.A.toAuxStruct53 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤ (sc.T ^ 20)⁻¹) ∧
      ∀ X, AuxNs2909 X →
        dist ((aux_sym_4873.Y (fun ω => ((X ω).val : ZMod aux_sym_3147)) ⊞₂
              (⌈sc.T ^ 3⌉₊ : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ⊞₂
            (JB.Y X ⊞₂ (⌈sc.T ^ 3⌉₊ : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')))
          (S X ⊞₂ (2 * ⌈sc.T ^ 3⌉₊ : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤
          (sc.T ^ 3)⁻¹ := by
  obtain ⟨cH, h_step_39626⟩ := nnreal_le_lem_34 hH
  obtain ⟨cF, hcF⟩ := aux_sym_84 hH hR
  obtain ⟨m, h_step_20199⟩ : ∃ m : ℕ, m = 20 * cF + 60 := ⟨_, rfl⟩
  obtain ⟨c, h_step_47321⟩ : ∃ c : ℕ, c = 1000 * (m + 1) * (cH + 1) * (cF + 1) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g h_step_40022 h_step_31824 h_step_53592 h_step_17385 h_step_7975 h_step_33630 h_step_25026 h_step_42335 h_step_4520 q₀ hq₀ L aux_sym_8806 iA aux_sym_6470 hK h_step_12244 h_step_26368 h_step_2835 htA h_step_51384 h_step_39667
    h_step_27759 n' b k z hn' hk hb h_step_12984 h_step_49685 h_step_36618 aux_sym_3147 aux_sym_9753 _ _ h_step_290 h_step_40234 aux_sym_903 aux_sym_4873 JB
  obtain ⟨h_step_49552, aux_sym_9572, aux_sym_4786, h_step_45916, hce, hc1, h_step_26055, h_step_550, aux_sym_2239, h_step_53517, h_step_10953, hX1, h_step_1003, h_step_9079, h_step_17555, h_step_40050, h_step_43557, h_step_40926,
    h_step_16940, h_step_18580, he0, h_step_13020, hm1, h_step_8623, aux_sym_1617, h_step_34379, hTm, hee, h_step_8816, h_step_13256, h_step_10118, h_step_40752, h_step_29166, h_step_40616, h_step_30075, h_step_9512, h_step_56134,
    h_step_29739, h_step_29079, h_step_54881, aux_sym_9278, h_step_34892, h_step_20965, hTY, h_step_50894, h_step_7850, h_step_48297, h_step_20133, h_step_10839, h_step_35473, h_step_12968, h_step_13342, h_step_19930, h_step_51335,
    h_step_22043, h_step_37908, h_step_22652, h_step_44946, h_step_18682, h_step_24965, h_step_52661, h_step_590, h_step_38621, h_step_8683, h_step_44145, h_step_21615, h_step_1180, h_step_44386, h_step_27932,
    h_step_9197, h_step_28532, hτ', h_step_46660⟩ :=
    exp_log_le_lem_48 cH cF m c h_step_20199 h_step_47321 sc g h_step_4520 q₀ hq₀ L aux_sym_8806 iA aux_sym_6470 hK h_step_12244 h_step_26368 h_step_2835 htA h_step_51384 h_step_39667 h_step_27759 n' b k
      z hn' hk hb h_step_12984 h_step_49685 h_step_36618 aux_sym_3147 aux_sym_9753 h_step_290 h_step_40234 aux_sym_903
  set T := sc.T with h_step_53689
  set aux_sym_8600 : ℝ := (T ^ m)⁻¹ with h_step_47748
  set AuxNs1378 : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with h_step_52989
  have h_step_34429 := h_step_4520
  obtain ⟨⟨he, h_step_34208⟩, h_step_2236, h_step_27655, h_step_49283, h_step_11713, h_step_33834, h_step_50465, h_step_12496, h_step_33477⟩ := h_step_34429
  let aux_sym_5608 : AuxStruct286 :=
    { ω := sc.ω, n := 1, T := T, e := aux_sym_8600, τ := g.β⁻¹, G := AuxNs1378, lo := sc.lo, Y := sc.Y, aux_sym_7862 := sc.aux_sym_7862,
      aux_sym_1418 := le_rfl, log_fld_46 := by simpa using h_step_16940, aux_sym_5686 := sc.aux_sym_5686, aux_sym_10381 := h_step_8816, aux_sym_1729 := h_step_34379,
      aux_sym_2272 := by rw [one_div]; exact inv_anti₀ aux_sym_4786 hTm, aux_sym_3445 := inv_pos.mpr h_step_45916, fld_2523 := h_step_37908,
      fld_1990 := by rw [h_step_47748, div_inv_eq_mul]; exact h_step_22043 }
  have h_step_53256 : Nonempty (w.AuxNs3805 aux_sym_5608 aux_sym_9753 (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470)) :=
    h_step_39626 w aux_sym_5608 g (T ^ m) hTm le_rfl
      ⟨h_step_2236.trans hTm, h_step_27655.trans hTm, h_step_22652, h_step_35473.trans (h_step_44946.trans h_step_11713), h_step_35473.trans (h_step_44946.trans h_step_33834),
        h_step_50465, h_step_18682 (inv_anti₀ (by positivity)
          (by rw [← pow_mul]; exact h_step_17555 h_step_53517)), h_step_33477⟩
      (le_max_right _ _) (inv_anti₀ (by positivity) h_step_22652) le_rfl _ aux_sym_9753
      h_step_24965 h_step_52661 h_step_590
      (by
        show sc.Y ^ 1 * (g.β * T ^ m) ^ cH ≤ aux_sym_9753
        rw [pow_one]
        exact (mul_le_mul_of_nonneg_left (h_step_35473.trans (h_step_40050 le_rfl)) (by positivity)).trans
          (h_step_54881 h_step_53517))
      h_step_29739
  obtain ⟨h_step_17299⟩ := h_step_53256
  obtain ⟨h_step_22625, h_step_50879⟩ := AuxNs1686.AuxNs3805.aux_decl_337 w aux_sym_4873 (sc' := aux_sym_5608) h_step_31824.symm h_step_40022.symm h_step_25026.symm h_step_42335.symm h_step_53592.le
    (h_step_17385.le.trans hee) (h_step_33630.le.trans (le_max_left _ _)) (h_step_34208.trans h_step_7975.symm.le)
    (by
      show 10 * sc.Y ^ 1 ≤ g.β⁻¹ * aux_sym_3147
      rw [pow_one, ← div_eq_inv_mul, le_div_iff₀ h_step_45916]
      linarith only [h_step_1180])
  set V : (aux_sym_1797 → ZMod aux_sym_9753) → aux_sym_1797 → ℕ := fun X ω => (X ω).val / (q₀ : ℕ) ^ n' with hV
  set r : ℝ≥0 := (⌈T ^ 3⌉₊ : ℝ≥0) with hr
  have hr1 : 1 ≤ r := by
    have h : 0 < ⌈T ^ 3⌉₊ := Nat.ceil_pos.mpr (by positivity)
    simp only [hr]
    exact_mod_cast h
  have h_step_9400 : ∀ X : aux_sym_1797 → ZMod aux_sym_9753, AuxNs2909 X →
      dist (aux_sym_4873.Y (fun ω => ((X ω).val : ZMod aux_sym_3147)) ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (V X))
        (h_step_17299.Y X ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (V X)) ≤ 50 * aux_sym_8600 := by
    intro X hX
    have h := AuxNs1686.AuxNs3805.dist_le_of_zmod_nnreal_lem_3 w (sc := aux_sym_5608) (q := aux_sym_9753) (qc := aux_sym_3147) (Ω := (q₀ : ℕ) ^ n')
      (u := (q₀ : ℕ) ^ b) (v' := (q₀ : ℕ) ^ (k - (n' + b)))
      (by rw [h_step_40234, h_step_290, ← pow_add]; congr 1; omega) (by rw [h_step_290, pow_add]) rfl h_step_17299 h_step_22625 hX
      (c := fun ω => ((X ω).val : ZMod aux_sym_3147)) (fun ω => by rw [ZMod.val_natCast])
      (by
        show 10 * sc.Y ≤ g.β⁻¹ * (((q₀ : ℕ) ^ n' : ℕ) : ℝ)
        push_cast
        rw [← div_eq_inv_mul, le_div_iff₀ h_step_45916]
        linarith only [h_step_44145]) hr1
    rw [h_step_50879] at h
    exact h
  obtain ⟨h_step_30305, h_step_29991⟩ := AuxNs1686.AuxStruct96.aux_decl_132 w h_step_24965 h_step_17299.toAuxStruct96
    (n := sc.n) sc.aux_sym_1418
  obtain ⟨h_step_2058, h_step_22085⟩ := AuxNs1686.AuxStruct96.mono w JB.toAuxStruct96 (R' := AuxNs1378) (B' := AuxNs1378) (e' := aux_sym_8600) (τ' := g.β⁻¹)
    (ε' := aux_sym_8600) (le_max_left _ _) (le_max_left _ _) hee h_step_34208 hee
  set e' : ℝ := 120 * aux_sym_8600 with aux_sym_7719
  set G' : ℝ := 10 ^ 6 * T ^ 20 * AuxNs1378 with hG'
  let sc' : AuxStruct286 :=
    { ω := sc.ω, n := sc.n, T := T ^ 20, e := e', τ := g.β⁻¹, G := G', lo := sc.lo, Y := sc.Y,
      aux_sym_7862 := sc.aux_sym_7862, aux_sym_1418 := sc.aux_sym_1418, log_fld_46 := sc.log_fld_46.trans h_step_44386, aux_sym_5686 := h_step_49552.trans h_step_44386,
      aux_sym_10381 := h_step_27932, aux_sym_1729 := by positivity, aux_sym_2272 := h_step_28532, aux_sym_3445 := inv_pos.mpr h_step_45916, fld_2523 := hτ',
      fld_1990 := h_step_46660 }
  set a : Fin 2 → ℕ → ℝ → ℝ≥0 := ![g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470, aux_sym_8806.nnrealFinsetIndicatorDef iA] with ha
  let J : ∀ i : Fin 2, w.AuxStruct96 sc'.ω aux_sym_9753 sc'.n (a i) AuxNs1378 AuxNs1378 aux_sym_8600 sc'.τ aux_sym_8600 :=
    Fin.cases (motive := fun i => w.AuxStruct96 sc'.ω aux_sym_9753 sc'.n (a i) AuxNs1378 AuxNs1378 aux_sym_8600 sc'.τ aux_sym_8600)
      h_step_30305
      (Fin.cases (motive := fun i => w.AuxStruct96 sc'.ω aux_sym_9753 sc'.n (a i.succ) AuxNs1378 AuxNs1378 aux_sym_8600 sc'.τ aux_sym_8600)
        h_step_2058 finZeroElim)
  have h_step_53897 : (fun m μ => ∑ i : Fin 2, (fun _ => (1 : ℝ≥0)) i * a i m μ) = (aux_sym_8806.trunc aux_sym_8806.n).aux_sym_3831 := by
    rw [AuxStruct14.aux_eq_lem_4346, ← aux_eq_lem_10436 aux_sym_8806 hK h_step_26368 h_step_2835 htA h_step_51384 h_step_39667]
    funext m μ
    simp [a, Fin.sum_univ_two]
  obtain ⟨S', hS'⟩ := AuxNs1686.sum_eq_of_exp_log_lem w (sc := sc') Finset.univ (N := 2) (by simp) (by norm_num) a (fun _ => 1) J
    h_step_34379.le
    (by
      intro i _
      fin_cases i
      · exact ⟨h_step_24965.1, h_step_24965.2.1, h_step_24965.2.2.1, fun m hm => h_step_24965.2.2.2 m (sc.aux_sym_1418.trans hm)⟩
      · exact JB.aux_sym_3831)
    (by
      intro i _
      fin_cases i
      · exact h_step_17299.supp
      · exact JB.supp)
    (fun _ _ => le_rfl)
    (fun m μ => (congrFun (congrFun h_step_53897 m) μ).le.trans (AuxNs38.aux_le_lem_2961 _ m μ))
    h_step_34379
    (by
      show ((2 : ℕ) : ℝ) * aux_sym_8600 + e' / 2 ≤ e'
      rw [aux_sym_7719]; push_cast; linarith only [h_step_34379])
    (by
      show 60 * ((2 : ℕ) : ℝ) * aux_sym_8600 ≤ e'
      rw [aux_sym_7719]; push_cast; linarith only [h_step_34379])
    h_step_13256
    (by
      show Real.log (AuxNs1378 / aux_sym_8600) ≤ T ^ 20
      rw [h_step_47748, div_inv_eq_mul]
      have h1 : (AuxNs1378 * T ^ m) ^ 20 ≤ sc.Y ^ 2 := h_step_22043.trans sc.aux_le_lem_5138
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith only [h2, h_step_16940, h_step_44386, aux_sym_4786])
    (by
      show ((2 : ℕ) : ℝ) ≤ Real.exp (T ^ 20)
      have := Real.add_one_le_exp (T ^ 20)
      push_cast
      linarith only [this, h_step_49552, h_step_44386])
    (by
      show 10 ^ 5 * ((2 : ℕ) : ℝ) ^ 2 * T ^ 20 * AuxNs1378 ≤ G'
      rw [hG']
      push_cast
      calc 10 ^ 5 * (2 : ℝ) ^ 2 * T ^ 20 * AuxNs1378 = 4 * 10 ^ 5 * (T ^ 20 * AuxNs1378) := by ring
        _ ≤ 10 ^ 6 * (T ^ 20 * AuxNs1378) := mul_le_mul_of_nonneg_right (by norm_num) (by     positivity)
        _ = 10 ^ 6 * T ^ 20 * AuxNs1378 := by ring)
    (by
      show 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * aux_sym_9753
      rw [← div_eq_inv_mul, le_div_iff₀ h_step_45916]
      have h1 : (g.β * T) ^ c ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
        h_step_40050 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
        _ ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (h_step_38621.trans h1) (by positivity)
        _ ≤ aux_sym_9753 := aux_sym_903)
    (h_step_9512.trans h_step_44386)
  obtain ⟨S'', hS''⟩ := AuxNs1686.AuxNs3805.eq_of_nnreal_lem w h_step_53897 S'
  have h_step_13787 : ∀ X, S'.Y X = h_step_17299.Y X ⊞₂ JB.Y X := by
    intro X
    rw [hS', finset_eq_lem_139]
    simp only [one_smul]
    congr 1
    · show h_step_30305.Y X = h_step_17299.Y X
      rw [h_step_29991]
    · show h_step_2058.Y X = JB.Y X
      rw [h_step_22085]
  have h_step_25688 : ∀ X : aux_sym_1797 → ZMod aux_sym_9753, AuxNs2909 X → Loc (V X) :=
    fun X hX => Loc.comp' hX.1 (fun x : ZMod aux_sym_9753 => x.val / (q₀ : ℕ) ^ n')
  have aux_sym_8532 : ∀ X : aux_sym_1797 → ZMod aux_sym_9753, AuxNs2909 X → H (V X) ≤ T := fun X hX => (log_le_of_zmod_lem_4 hX _).trans h_step_9512
  have h_step_27086 : g.β * T ^ 20 ≤ (g.β * T) ^ 20 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by norm_num)) (by positivity)
  have h_step_32062 : 20 * cF ≤ c := h_step_550 (by omega)
  have h_step_55095 : (T ^ 20) ^ cF ≤ T ^ c := by rw [← pow_mul]; exact h_step_17555 h_step_32062
  have h_step_54557 : (g.β * T ^ 20) ^ cF ≤ (g.β * T) ^ c := by
    calc (g.β * T ^ 20) ^ cF ≤ ((g.β * T) ^ 20) ^ cF := pow_le_pow_left₀ (by positivity) h_step_27086 cF
      _ = (g.β * T) ^ (20 * cF) := (pow_mul _ _ _).symm
      _ ≤ (g.β * T) ^ c := h_step_40050 h_step_32062
  have h_step_51864 : AuxNs1240 cF sc' g := by
    refine ⟨⟨?_, le_rfl⟩, h_step_2236.trans h_step_44386, h_step_27655.trans h_step_44386, h_step_55095.trans h_step_49283, h_step_54557.trans h_step_11713, h_step_54557.trans h_step_33834,
      h_step_50465, h_step_18682 (inv_anti₀ (by positivity) h_step_55095), h_step_33477⟩
    show 120 * aux_sym_8600 ≤ ((T ^ 20) ^ cF)⁻¹
    have h1 : T ^ (20 * cF + 60) ≤ T ^ m := h_step_17555 aux_sym_1617
    have h2 : (120 : ℝ) ≤ T ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_49552 60)
    have h3 : 120 * T ^ (20 * cF) ≤ T ^ m := by
      calc 120 * T ^ (20 * cF) ≤ T ^ 60 * T ^ (20 * cF) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = T ^ (20 * cF + 60) := by ring
        _ ≤ T ^ m := h1
    rw [h_step_47748, ← pow_mul, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h3]
  have h_step_19489 : ∀ X : aux_sym_1797 → ZMod aux_sym_9753, AuxNs2909 X → aux_sym_6129 (S'.Y X) (aux_sym_9505 w.A.toAuxStruct53 (V X)) ≤ (T ^ 20)⁻¹ := by
    intro X hX
    have key : ∀ (q : ℕ) [NeZero q], q = (q₀ : ℕ) ^ k → ∀ (J : w.AuxNs3805 sc' q (aux_sym_8806.trunc aux_sym_8806.n).aux_sym_3831)
        (X : aux_sym_1797 → ZMod q), AuxNs2909 X →
        aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc'.T := by
      intro q _ hq J X hX
      subst hq
      refine hcF w sc' g h_step_51864 q₀ (hq₀.trans h_step_44386) L aux_sym_8806 h_step_27759 ?_ k n' hn' (by omega) ?_ ?_ J X hX
      · refine h_step_12244.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have : 1 / T ^ 20 ≤ 1 / T := one_div_le_one_div_of_le aux_sym_4786 h_step_44386
        show 1 - 1 / T ≤ 1 - 1 / T ^ 20
        linarith only [this]
      · show sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k
        have h1 : (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ (g.β * T) ^ (c * (sc.n + 1)) := by
          rw [pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity) h_step_54557 _
        calc sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ aux_sym_9753 := aux_sym_903
          _ = ((q₀ : ℕ) : ℝ) ^ k := by rw [h_step_40616]
      · show ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp (T ^ 20)
        rw [← h_step_40616]
        exact h_step_29739.trans (Real.exp_le_exp.mpr h_step_44386)
    have h := key aux_sym_9753 h_step_40234 S'' X hX
    rw [hS''] at h
    simpa [one_div] using h
  refine ⟨S'.Y, S'.eqv, fun X hX => S'.mean X hX, ?_, ?_, ?_, h_step_19489, ?_⟩
  ·
    intro X hX
    have h := AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w S' hX
    have h_step_8739 : integralNnrealFinsetDef sc'.n (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ)
        (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ) ≤ T := by
      rw [h_step_53897]
      exact (le_of_measurable_nnreal_lem_7 (AuxNs38.aux_lem_25197 _) (AuxNs38.aux_le_lem_2961 _) S''.aux_sym_3831.1).trans h_step_7850
    have h_step_1806 : 100 * sc'.e * sc'.T ≤ 1 := by
      show 100 * e' * T ^ 20 ≤ 1
      rw [aux_sym_7719, show 100 * (120 * aux_sym_8600) * T ^ 20 = 12000 * aux_sym_8600 * T ^ 20 by ring]
      exact h_step_20965 (by omega) (by norm_num) (by norm_num) h_step_34379.le le_rfl
    have h2 : aux_sym_2804 (S'.Y X) ^ 2 ≤ 8 * T := by
      have := (abs_le.mp h).2
      linarith only [this, h_step_8739, h_step_1806, aux_sym_9572]
    have h3 : Real.sqrt (8 * T) = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [← h3, ← Real.sqrt_sq (aux_sym_6881 (S'.Y X))]
    exact Real.sqrt_le_sqrt h2
  ·
    intro X hX Δ _ Z κ hXZ aux_sym_5944 h_step_29535 hκ
    have hq4 : 4 * T * g.β ≤ aux_sym_9753 := by
      have h1 : (g.β * T) ^ 2 ≤ (g.β * T) ^ c := h_step_40050 (by omega)
      have h2 : sc.Y * (g.β * T) ^ c ≤ aux_sym_9753 := h_step_54881 le_rfl
      have h3 : (g.β * T) ^ c ≤ sc.Y * (g.β * T) ^ c := le_mul_of_one_le_left (by positivity) h_step_40752
      have h4 : 4 * T * g.β ≤ (g.β * T) ^ 2 := by
        rw [sq]; nlinarith only [hX1, h_step_1003, h_step_49552, h_step_45916, h_step_9079]
      linarith only [h1, h2, h3, h4]
    have h := AuxNs1686.AuxNs3805.dist_le_lem_210 w S' hX aux_sym_5944 hXZ
      (h_step_29535.trans ((h_step_17555 (show 10 ≤ 20 by norm_num)).trans h_step_27932)) κ (fun d => by
        refine (hκ d).trans ?_
        show T ≤ g.β⁻¹ * aux_sym_9753 / 4
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ h_step_45916]
        linarith only [hq4])
    refine h.trans ?_
    show 50 * e' ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), aux_sym_7719,
      show 50 * (120 * aux_sym_8600) * T ^ 20 = 6000 * aux_sym_8600 * T ^ 20 by ring]
    exact h_step_20965 (by omega) (by norm_num) (by norm_num) h_step_34379.le le_rfl
  ·
    intro X hX Δ Z aux_sym_5944 h_step_29535
    have h := AuxNs1686.AuxNs3805.aux_le_lem_8864 w S' hX aux_sym_5944 (h_step_29535.trans (h_step_17555 (show 10 ≤ 20 by norm_num)))
    refine le_trans ?_ h
    apply neg_le_neg
    show 100 * e' * T ^ 20 ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), aux_sym_7719,
      show 100 * (120 * aux_sym_8600) * T ^ 20 * T ^ 20 = 12000 * aux_sym_8600 * T ^ 40 by ring]
    exact h_step_20965 (by omega) (by norm_num) (by norm_num) h_step_34379.le le_rfl
  ·
    intro X hX
    have hA2 : aux_sym_2804 (h_step_17299.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w h_step_17299 hX)).2
      have hg : integralNnrealFinsetDef aux_sym_5608.n (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470) (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470) ≤ T := by
        refine (le_of_measurable_nnreal_lem_7 h_step_52661 h_step_590 h_step_24965.1).trans ?_
        show ((1 : ℕ) : ℝ) * (g.K * g.η) ≤ T
        rw [Nat.cast_one, one_mul]; exact h_step_48297
      have h_step_1806 : 100 * aux_sym_5608.e * aux_sym_5608.T ≤ 1 := by
        show 100 * aux_sym_8600 * T ≤ 1
        have := h_step_20965 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) h_step_34379.le le_rfl
        simpa using this
      linarith only [h, hg, h_step_1806]
    have aux_sym_4104 : aux_sym_2804 (JB.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w JB hX)).2
      have h_step_28651 : g.AuxNs4445 (aux_sym_8806.nnrealFinsetIndicatorDef iA) := by
        rw [← aux_sym_8806.aux_eq_lem_8015 (h_step_2835.trans htA)]; exact AuxNs38.aux_lem_25197 _
      have h_step_50523 : ∀ m μ, aux_sym_8806.nnrealFinsetIndicatorDef iA m μ ≤ 1 := by
        rw [← aux_sym_8806.aux_eq_lem_8015 (h_step_2835.trans htA)]; exact AuxNs38.aux_le_lem_2961 _
      have hg : integralNnrealFinsetDef sc.n (aux_sym_8806.nnrealFinsetIndicatorDef iA) (aux_sym_8806.nnrealFinsetIndicatorDef iA) ≤ T :=
        (le_of_measurable_nnreal_lem_7 h_step_28651 h_step_50523 JB.aux_sym_3831.1).trans h_step_7850
      have h_step_1806 : 100 * sc.e * sc.T ≤ 1 := by
        have := h_step_20965 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) he0.le he
        simpa using this
      linarith only [h, hg, h_step_1806]
    have hΔ : aux_sym_6129 (h_step_17299.Y X ⊞₂ JB.Y X) (aux_sym_9505 w.A.toAuxStruct53 (V X)) - aux_sym_6129 (h_step_17299.Y X) (aux_sym_9505 w.A.toAuxStruct53 (V X)) -
        aux_sym_6129 (JB.Y X) (aux_sym_9505 w.A.toAuxStruct53 (V X)) ≤ 3 * (T ^ 20)⁻¹ := by
      have h1 : aux_sym_6129 (h_step_17299.Y X ⊞₂ JB.Y X) (aux_sym_9505 w.A.toAuxStruct53 (V X)) ≤ (T ^ 20)⁻¹ := by
        rw [← h_step_13787 X]; exact h_step_19489 X hX
      have h2 := AuxNs1686.AuxNs3805.aux_le_lem_8864 w h_step_17299 hX (h_step_25688 X hX) (aux_sym_8532 X hX)
      have h3 := AuxNs1686.AuxNs3805.aux_le_lem_8864 w JB hX (h_step_25688 X hX) (aux_sym_8532 X hX)
      have h2' : 100 * aux_sym_5608.e * aux_sym_5608.T ≤ (T ^ 20)⁻¹ := by
        show 100 * aux_sym_8600 * T ≤ (T ^ 20)⁻¹
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * aux_sym_8600 * T * T ^ 20 = 100 * aux_sym_8600 * T ^ 21 by ring]
        exact h_step_20965 (by omega) (by norm_num) (by norm_num) h_step_34379.le le_rfl
      have h_step_54981 : 100 * sc.e * sc.T ≤ (T ^ 20)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * sc.e * T * T ^ 20 = 100 * sc.e * T ^ 21 by ring]
        exact h_step_20965 (h_step_550 (by omega)) (by norm_num) (by norm_num) he0.le he
      linarith only [h1, h2, h3, h2', h_step_54981]
    have hM := dist_nnreal_le_lem_8 (h_step_17299.Y X) (JB.Y X) (aux_sym_9505 w.A.toAuxStruct53 (V X)) h_step_49552 hA2 aux_sym_4104 hΔ
    have hC := h_step_9400 X hX
    rw [h_step_13787 X]
    have hsplit : dist ((aux_sym_4873.Y (fun ω => ((X ω).val : ZMod aux_sym_3147)) ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (V X)) ⊞₂
          (JB.Y X ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (V X)))
        ((h_step_17299.Y X ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (V X)) ⊞₂ (JB.Y X ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (V X))) ≤ 50 * aux_sym_8600 := by
      refine (dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, add_zero]; exact hC
    have h_step_28278 : 50 * aux_sym_8600 ≤ (T ^ 3)⁻¹ / 2 := by
      rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity),
        show 50 * aux_sym_8600 * (T ^ 3 * 2) = 100 * aux_sym_8600 * T ^ 3 by ring]
      exact h_step_20965 (by omega) (by norm_num) (by norm_num) h_step_34379.le le_rfl
    calc _ ≤ _ := dist_triangle _ ((h_step_17299.Y X ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (V X)) ⊞₂
            (JB.Y X ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (V X))) _
      _ ≤ 50 * aux_sym_8600 + (T ^ 3)⁻¹ / 2 := add_le_add hsplit hM
      _ ≤ (T ^ 3)⁻¹ := by linarith only [h_step_28278]

end aux_sym_9833
