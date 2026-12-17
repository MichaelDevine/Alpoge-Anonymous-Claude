module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasureZmodPrime164
public import Proofs.Measure.MeasureMatrixDet35
public import Proofs.Measure.MeasureZmodDist67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs1649

theorem aux_le_lem_5040 {S p a b q₁ aux_sym_1177 : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (h_step_33464 : 0 < aux_sym_1177)
    (ha : a ≤ p / q₁) (hb : b ≤ p / aux_sym_1177) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (h_step_40341 : 4 * p * S ^ 20 ≤ aux_sym_1177)
    (h_step_55426 : aux_sym_1177 * S ^ 40 ≤ q₁) : a + b + 12 * aux_sym_1177 / q₁ ≤ aux_sym_358 S := by
  have hS1 : 1 ≤ S := by linarith
  set T : ℝ := S ^ 20 with hT
  have h_step_32234 : 48 ≤ T := by
    have : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
    linarith
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_31637 : S ^ 40 = T * T := by rw [hT]; ring
  have h_step_14821 : S ^ 60 = T * T * T := by rw [hT]; ring
  have h_step_43705 : 0 < q₁ := by
    have : 0 < aux_sym_1177 * S ^ 40 := by rw [h_step_31637]; positivity
    linarith
  have e1 : p / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_step_43705 (by positivity)]
    rw [h_step_14821] at hq₁
    nlinarith [mul_nonneg hp aux_sym_4786.le, mul_nonneg (mul_nonneg hp aux_sym_4786.le) aux_sym_4786.le]
  have e2 : p / aux_sym_1177 ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_step_33464 (by positivity)]
    linarith
  have aux_sym_7858 : 12 * aux_sym_1177 / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_step_43705 (by positivity)]
    rw [h_step_31637] at h_step_55426
    nlinarith [mul_nonneg h_step_33464.le aux_sym_4786.le]
  have h_step_13495 : aux_sym_358 S = 1 / T := by
    unfold aux_sym_358
    rw [inv_pow, hT, one_div]
  rw [h_step_13495]
  have aux_sym_755 : 1 / (4 * T) = 1 / 4 * (1 / T) := (one_div_mul_one_div 4 T).symm
  have aux_sym_6595 : 0 < 1 / T := by positivity
  linarith

theorem log_le_lem_319 {S L : ℝ} (hL : 2 ≤ L) (hS : 1 ≤ S) (h_step_39578 : Real.log S ≤ L) :
    0 ≤ 20 * √L * √(1 + Real.log (√L * S)) + 2 ∧ 20 * √L * √(1 + Real.log (√L * S)) + 2 ≤ 41 * L := by
  have h_step_14704 : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.mpr h_step_14704
  have h_step_16559 : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have h_step_17216 : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h_step_28299 : Real.log (√L * S) = Real.log √L + Real.log S := Real.log_mul hsL.ne' (by linarith)
  have h_step_17057 : Real.log √L ≤ L := (Real.log_le_sub_one_of_pos hsL).trans (by linarith)
  have h0 : 0 ≤ Real.log (√L * S) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_step_16559 hS)
  have aux_sym_7472 : 1 + Real.log (√L * S) ≤ 3 * L := by linarith
  have key : √L * √(1 + Real.log (√L * S)) ≤ 2 * L := by
    rw [← Real.sqrt_mul h_step_14704.le]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ⟨by positivity, ?_⟩
  have e : 20 * √L * √(1 + Real.log (√L * S)) = 20 * (√L * √(1 + Real.log (√L * S))) := by ring
  rw [e]
  linarith

theorem aux_le_lem_8826 {L l R : ℝ} {c₀ : ℕ} (hL : 2 ≤ L) (hl : 2 ≤ l) (h_step_44425 : Real.log l ≤ L)
    (h_step_12408 : 0 ≤ R) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * L ^ c₀) +
      4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * L ^ (c₀ + 40) := by
  have h_step_17229 : 0 < l := by linarith
  have h_step_14704 : 0 < L := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr h_step_17229.le), inv_mul_le_iff₀ h_step_17229]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  set T : ℝ := l * R + 3 with hT
  have aux_sym_9278 : 3 ≤ T := by have : 0 ≤ l * R := mul_nonneg h_step_17229.le h_step_12408; linarith
  have h_step_24761 : T ≤ 42 * (l * L) := by
    have h1 : l * R ≤ l * (41 * L) := mul_le_mul_of_nonneg_left hR h_step_17229.le
    have h2 : 4 ≤ l * L := by nlinarith
    linarith
  have aux_sym_7102 : (1512 : ℝ) ≤ L ^ 11 := by
    have : (2 : ℝ) ^ 11 ≤ L ^ 11 := pow_le_pow_left₀ (by norm_num) hL 11
    norm_num at this ⊢; linarith
  have h_step_19180 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos h_step_14704).trans (by linarith)
  have h_step_21392 : 2 * 6 * (3 * T) ≤ L ^ 11 * l * L := by
    have h1 : 2 * 6 * (3 * T) ≤ 1512 * (l * L) := by linarith
    have h2 : 1512 * (l * L) ≤ L ^ 11 * (l * L) := mul_le_mul_of_nonneg_right aux_sym_7102 (by positivity)
    linarith
  have aux_sym_5417 : Real.log (2 * 6 * (3 * T)) ≤ 13 * L := by
    have h1 := Real.log_le_log (by positivity) h_step_21392
    rw [Real.log_mul (by positivity) h_step_14704.ne', Real.log_mul (by positivity) h_step_17229.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_step_46413 : 0 ≤ Real.log (2 * 6 * (3 * T)) := Real.log_nonneg (by linarith)
  have hsq : (3 * T) ^ 2 ≤ (126 * (l * L)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hX : 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T)) ≤ 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by
    have := mul_le_mul hsq aux_sym_5417 h_step_46413 (by positivity)
    nlinarith
  set M : ℝ := L ^ c₀ with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by linarith)
  have hK : (2 : ℝ) ^ 37 ≤ L ^ 37 := pow_le_pow_left₀ (by norm_num) hL 37
  have hC : 8 ≤ L ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    norm_num at this; linarith
  have hsplit : L ^ (c₀ + 40) = M * L ^ 37 * L ^ 3 := by rw [hM, ← pow_add, ← pow_add]
  have aux_sym_7299 : L * L * L = L ^ 3 := by ring
  have key : 3 * M + 825552000 * L ^ 3 ≤ M * L ^ 37 * L ^ 3 := by
    have h1 : M * L ^ 3 * 2 ^ 37 ≤ M * L ^ 3 * L ^ 37 :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have h2 : M ≤ M * L ^ 3 := by nlinarith
    have h3 : L ^ 3 ≤ M * L ^ 3 := by nlinarith
    nlinarith
  have aux_sym_7560 : 0 ≤ l * l := by positivity
  calc (3 : ℝ) * (l * (l * M)) + 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T))
      ≤ 3 * (l * (l * M)) + 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by linarith
    _ = (l * l) * (3 * M + 825552000 * L ^ 3) := by rw [← aux_sym_7299]; ring
    _ ≤ (l * l) * (M * L ^ 37 * L ^ 3) := mul_le_mul_of_nonneg_left key aux_sym_7560
    _ = l * (l * L ^ (c₀ + 40)) := by rw [hsplit]; ring

theorem aux_le_lem_3255 {S L l R : ℝ} (hS : 100 ≤ S) (h_step_8232 : L ≤ S) (hl : 1 ≤ l) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3) + 2 * ((3 : ℕ) : ℝ)) ≤ S ^ 7 := by
  have h_step_17229 : 0 < l := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr h_step_17229.le), inv_mul_le_iff₀ h_step_17229]
  push_cast
  have h_step_12023 : 138 ≤ S ^ 6 := by
    have : (100 : ℝ) ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (by norm_num) hS 6
    norm_num at this; linarith
  have h_step_6398 : 138 * S ≤ S ^ 7 := by
    have : S ^ 7 = S ^ 6 * S := by ring
    rw [this]; nlinarith
  have h1 : l * R ≤ l * (41 * S) := mul_le_mul_of_nonneg_left (by linarith) h_step_17229.le
  have h2 : l * (138 * S) ≤ l * S ^ 7 := mul_le_mul_of_nonneg_left h_step_6398 h_step_17229.le
  nlinarith

open Classical in
theorem dist_sum_le_of_measurable_lem (w : AuxNs1686) {P : Nat.Primes} (h_step_7542 : 7 ≤ (P : ℕ)) {l : ℝ} (aux_sym_7560 : 2 ≤ l)
    {U : ℝ → ℝ≥0} (h_step_14736 : Measurable U) (aux_sym_8118 : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (h_step_39363 : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (h_step_25907 : ∀ e₁ e₂ : aux_sym_1797 → ZMod (P : ℕ), AuxNs2909 (aux_sym_352 e₁ e₂) →
      aux_sym_5944 (P : ℕ) (fun i => ((aux_sym_1186 i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.aux_sym_2265 P U fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : aux_sym_1797 → ZMod ((P : ℕ) ^ 1)} (hE : AuxNs2909 (aux_sym_352 E₆ E')) {y : Fin 3 → w.A.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.A.auxDef_6224 P (y v)) (w.aux_decl_413 P 1 (fun (_ : Unit) => aux_sym_8013 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - aux_sym_1186 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {aux_sym_5996 : w.A.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (aux_sym_7243 P), Function.Injective nd →
      (∀ v, aux_sym_4479 (AuxNs4253.matrixDef_176 (aux_sym_1186 v)) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ s : OnePoint (aux_sym_7243 P), s ∉ Set.range nd →
      (aux_sym_10033.aux_sym_283 s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : aux_sym_7243 P) = (aux_sym_10033.aux_sym_283 s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : aux_sym_7243 P) →
      ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F,
        dist (w.A.auxDef_6224 P aux_sym_5996) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.A.auxDef_6224 P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).aux_sym_181|) :
    dist (w.A.auxDef_6224 P (l⁻¹.toNNReal • aux_sym_5996))
        (w.aux_decl_413 P 1 (Sum.elim (fun (_ : Unit) => aux_sym_8013 f) (fun (_ : Unit) => aux_sym_8013 g))
          (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_step_17229 : 0 < l := by linarith
  set χ : ZMod ((P : ℕ) ^ 1) ≃+* ZMod (P : ℕ) := ZMod.ringEquivCongr (pow_one (P : ℕ)) with hχ
  have h_step_24235 : ∀ x : ZMod ((P : ℕ) ^ 1), aux_sym_1611 (P : ℕ) 0 x = χ x := by
    intro x
    rw [zmod_eq_lem_209 (p := (P : ℕ)) (n := 0) x]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod (P : ℕ)))
      (χ : ZMod ((P : ℕ) ^ 1) →+* ZMod (P : ℕ))) x
  set e₁ : aux_sym_1797 → ZMod (P : ℕ) := fun ω => χ (E₆ ω - 6 * E' ω) with he₁
  set e₂ : aux_sym_1797 → ZMod (P : ℕ) := fun ω => χ (E' ω) with he₂
  have h_step_16059 : AuxNs2909 (aux_sym_352 e₁ e₂) := by
    let g : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod (P : ℕ) × ZMod (P : ℕ) :=
      { toFun := fun x => (χ (x.1 - 6 * x.2), χ x.2)
        invFun := fun x => (χ.symm x.1 + 6 * χ.symm x.2, χ.symm x.2)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    exact hE.comp (aux_lem_18682 g)
  have h_step_39849 : ∀ k : ℕ, k ≤ 6 → ∀ ω,
      aux_sym_1611 (P : ℕ) 0 (E₆ ω - ((6 - k : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) = e₁ ω + (k : ZMod (P : ℕ)) * e₂ ω := by
    intro k hk ω
    rw [h_step_24235]
    simp only [he₁, he₂, Nat.cast_sub hk, map_sub, map_mul, map_natCast, map_ofNat]
    ring
  have h_step_39974 : ∀ ω, aux_sym_1611 (P : ℕ) 0 (E₆ ω) = e₁ ω + 6 * e₂ ω := by
    intro ω
    rw [h_step_24235]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have htwo : ∀ ω, aux_sym_1611 (P : ℕ) 0 (E₆ ω - 4 * E' ω) = e₁ ω + 2 * e₂ ω := by
    intro ω
    rw [h_step_24235]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have h_step_56205 : ∀ c : ZMod ((P : ℕ) ^ 1), AuxNs2909 fun ω => E₆ ω - c * E' ω := by
    intro c
    have h := AuxNs4253.aux_lem_21294 hE (-c)
    have e : (fun ω => E₆ ω - c * E' ω) = fun ω => E₆ ω + -c * E' ω := by
      funext ω; ring
    rw [e]; exact h
  have hn3 : ∀ v : Fin 3, aux_sym_1186 v ≤ 6 := by
    intro v; fin_cases v <;> simp [aux_sym_1186]
  have h_step_27897 : ∀ v : Fin 3, w.aux_decl_413 P 1 (fun (_ : Unit) => aux_sym_8013 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - aux_sym_1186 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.aux_sym_2265 P U (fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [AuxNs1686.eq_of_zmod_nnreal_lem_38, AuxNs1686.eq_of_measurable_zmod_lem_3 w h_step_7542 h_step_14736 ⟨1, aux_sym_8118⟩ (h_step_56205 _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact h_step_39849 _ (hn3 v) ω
  have h_step_12474 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast h_step_39363 μ
  have h_step_54804 : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.aux_decl_413 P 1 (Sum.elim (fun (_ : Unit) => aux_sym_8013 f) (fun (_ : Unit) => aux_sym_8013 g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [AuxNs1686.eq_of_zmod_nnreal_lem_78]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [AuxNs1686.eq_of_measurable_zmod_lem_3 w h_step_7542 hfm ⟨3, h_step_12474⟩ (AuxNs2909.aux_decl_90 hE),
      AuxNs1686.eq_of_measurable_zmod_lem_3 w h_step_7542 hgm ⟨3, h_step_54804⟩ (h_step_56205 4)]
    have h_step_46974 : (aux_sym_1611 (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext h_step_39974
    have aux_sym_514 : (aux_sym_1611 (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [h_step_46974, aux_sym_514]
  set nd : Fin 3 → OnePoint (aux_sym_7243 P) := fun v => ((((aux_sym_1186 v : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) with hnd
  set aux_sym_5829 : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.aux_sym_2265 P U fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω with aux_sym_9320
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (zmod_injective_lem h_step_7542)
  set z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun x => aux_sym_5829 (Function.invFun nd x) with h_step_4499
  have aux_sym_6080 : ∀ v, z (nd v) = aux_sym_5829 v := by
    intro v
    show aux_sym_5829 (Function.invFun nd (nd v)) = aux_sym_5829 v
    rw [Function.leftInverse_invFun hinj v]
  have aux_sym_10077 : ∀ v, aux_sym_4479 (AuxNs4253.matrixDef_176 (aux_sym_1186 v)) (aux_sym_10033.aux_sym_283 (nd v)) = 0 := by
    intro v
    simp [aux_sym_4479, AuxNs4253.matrixDef_176, aux_sym_10033.aux_sym_283, hnd]
  have h_step_30517 : (((6 : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) ∉ Set.range nd := by
    rintro ⟨v, aux_sym_6589⟩
    have h1 : (((aux_sym_1186 v : ℕ) : ℤ) : aux_sym_7243 P) = ((6 : ℤ) : aux_sym_7243 P) := OnePoint.coe_injective aux_sym_6589
    have h3 : (((6 - ((aux_sym_1186 v : ℕ) : ℤ)) : ℤ) : aux_sym_7243 P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (aux_sym_7243 P) (P : ℕ)] at h3
    have h_step_38136 : aux_sym_1186 v ≤ 3 := by fin_cases v <;> simp [aux_sym_1186]
    have hpos : (0 : ℤ) < 6 - ((aux_sym_1186 v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast h_step_7542
    omega
  have aux_sym_2202 : (aux_sym_10033.aux_sym_283 (((6 : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : aux_sym_7243 P) =
      (aux_sym_10033.aux_sym_283 (((6 : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : aux_sym_7243 P) := by
    simp [aux_sym_10033.aux_sym_283]
  have h_step_9688 := hF nd hinj aux_sym_10077 _ h_step_30517 aux_sym_2202 z
  have hinf : aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
      l.toNNReal • (w.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, AuxNs4253.finset_lem_57 P aux_sym_5829 z aux_sym_6080]
    exact h_step_25907 e₁ e₂ h_step_16059
  rw [hinf] at h_step_9688
  have hsum : ∑ v, dist (w.A.auxDef_6224 P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [aux_sym_6080]
    simp only [aux_sym_9320]
    rw [← h_step_27897 v, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, Real.coe_toNNReal _ h_step_17229.le]
    exact mul_le_mul_of_nonneg_left (hy v) h_step_17229.le
  have h_step_47938 : ∑ v, (z (nd v)).aux_sym_181 = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [aux_sym_6080]
    simp only [aux_sym_9320]
    rw [← h_step_27897 v, aux_sym_6440.aux_sym_1080,
      w.eq_zero_of_zmod_nnreal_lem_6 P h_step_7542 (fun _ => of_measurable_nnreal_lem_8 h_step_14736 ⟨1, aux_sym_8118⟩) (AuxNs4253.aux_lem_29076 (h_step_56205 _)), mul_zero]
  rw [h_step_47938, abs_zero, add_zero] at h_step_9688
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr h_step_17229.le), inv_mul_cancel₀ h_step_17229.ne', Real.toNNReal_one]
  have h_step_14939 : w.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, h_step_14939, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ h_step_17229.le]
  have key : dist (w.A.auxDef_6224 P aux_sym_5996) (l.toNNReal • (w.aux_sym_2265 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.aux_sym_2265 P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have aux_sym_10106 : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.A.auxDef_6224 P aux_sym_5996) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr h_step_17229.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end AuxNs1649

end aux_sym_9833
