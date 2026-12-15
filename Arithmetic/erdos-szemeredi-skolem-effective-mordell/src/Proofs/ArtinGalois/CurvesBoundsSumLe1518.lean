module
public import Proofs.ArtinGalois.CurvesDefsArtinGalois1298

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm

section Bounds
variable {F : Type} [Field F]

private lemma sum_le_lem_1518 (w : AbsoluteValue F ℝ) (n : ℕ) (c u : ℕ → F) {ν : ℝ} (hν : 0 ≤ ν)
    (hc : ∀ j, w (c j) ≤ ν) (hu : ∀ j, j ≤ n → w (u j) ≤ 1) :
    w (∑ j ∈ Finset.range (n + 1), c j * u j) ≤ (n + 1) * ν ∧
      (IsNonarchimedean w → w (∑ j ∈ Finset.range (n + 1), c j * u j) ≤ ν) := by
  have h_abs_hyp_36 : ∀ j ∈ Finset.range (n + 1), w (c j * u j) ≤ ν := fun j hj => by
    rw [map_mul]
    calc w (c j) * w (u j) ≤ ν * 1 :=
          mul_le_mul (hc j) (hu j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (w.nonneg _) hν
      _ = ν := mul_one ν
  refine ⟨?_, fun hw => ?_⟩
  · calc _ ≤ ∑ j ∈ Finset.range (n + 1), w (c j * u j) := w.sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (n + 1), ν := Finset.sum_le_sum h_abs_hyp_36
      _ = (n + 1) * ν := by simp
  · obtain ⟨b, hb, hle⟩ :=
      hw.finset_image_add_of_nonempty (fun j => c j * u j) (s := Finset.range (n + 1)) ⟨0, by simp⟩
    exact hle.trans (h_abs_hyp_36 b hb)

private lemma nat_deg_le_of_coeff_lem_12 (w : AbsoluteValue F ℝ) (p : F[X]) {ν : ℝ} (hν : 0 ≤ ν)
    (hp : ∀ j, w (p.coeff j) ≤ ν) {x : F} (hx : w x ≤ 1) :
    w (p.eval x) ≤ (p.natDegree + 1) * ν ∧ (IsNonarchimedean w → w (p.eval x) ≤ ν) := by
  rw [eval_eq_sum_range]
  exact sum_le_lem_1518 w _ _ _ hν hp fun j _ => by rw [map_pow]; exact pow_le_one₀ (w.nonneg x) hx

private lemma nat_deg_le_of_coeff_lem_14 (w : AbsoluteValue F ℝ) (p : F[X]) {ν : ℝ} (hν : 0 ≤ ν)
    (hp : ∀ j, w (p.coeff j) ≤ ν) {x s : F} (hxs : x * s = 1) (hs : w s ≤ 1) {D : ℕ}
    (hD : p.natDegree ≤ D) :
    w (p.eval x * s ^ D) ≤ (p.natDegree + 1) * ν ∧
      (IsNonarchimedean w → w (p.eval x * s ^ D) ≤ ν) := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  simp_rw [mul_assoc]
  refine sum_le_lem_1518 w _ _ (fun j => x ^ j * s ^ D) hν hp fun j hj => ?_
  have h_le_hyp_2832 : j ≤ D := hj.trans hD
  have e : x ^ j * s ^ D = s ^ (D - j) := by
    calc x ^ j * s ^ D = x ^ j * (s ^ j * s ^ (D - j)) := by rw [← pow_add, Nat.add_sub_cancel' h_le_hyp_2832]
      _ = (x * s) ^ j * s ^ (D - j) := by rw [mul_pow]; ring
      _ = s ^ (D - j) := by rw [hxs, one_pow, one_mul]
  simp only [e, map_pow]
  exact pow_le_one₀ (w.nonneg s) hs

private lemma card_le_of_sum_lem_10 {ι : Type} [Fintype ι] (w : AbsoluteValue F ℝ) (z : ι → F) (i₀ : ι)
    (hz : z i₀ ≠ 0) (E : ι → ι → ι → F) (hE : ∀ l l', z l * z l' = ∑ a, E l l' a * z a) {β : ℝ}
    (hβ : ∀ l l' a, w (E l l' a) ≤ β) (l : ι) :
    w (z l) ≤ Fintype.card ι * β ∧ (IsNonarchimedean w → w (z l) ≤ β) := by
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun a => w (z a)) ⟨i₀, Finset.mem_univ _⟩
  have hM : 0 < w (z b) := (w.pos hz).trans_le (hb i₀ (Finset.mem_univ _))
  have h_ne_zero_hyp_1696 : 0 ≤ β := (w.nonneg _).trans (hβ i₀ i₀ i₀)
  have h_abs_hyp_36 : ∀ a, w (E l b a * z a) ≤ β * w (z b) := fun a => by
    rw [map_mul]
    exact mul_le_mul (hβ l b a) (hb a (Finset.mem_univ _)) (w.nonneg _) h_ne_zero_hyp_1696
  have key : w (z l) * w (z b) = w (∑ a, E l b a * z a) := by rw [← map_mul, hE]
  refine ⟨?_, fun hw => ?_⟩
  · refine le_of_mul_le_mul_right ?_ hM
    rw [key]
    calc _ ≤ ∑ a, w (E l b a * z a) := w.sum_le _ _
      _ ≤ ∑ _a : ι, β * w (z b) := Finset.sum_le_sum fun a _ => h_abs_hyp_36 a
      _ = Fintype.card ι * β * w (z b) := by simp [mul_assoc]
  · obtain ⟨a, -, ha⟩ := hw.finset_image_add_of_nonempty (fun a => E l b a * z a)
      (s := Finset.univ) ⟨i₀, Finset.mem_univ _⟩
    refine le_of_mul_le_mul_right ?_ hM
    rw [key]
    exact ha.trans (h_abs_hyp_36 a)

private lemma artin_galois_prop_of_sum_lem_42 (w : AbsoluteValue F ℝ) {m g N : ℕ} {ν : ℝ} (hν : 1 ≤ ν)
    (hm : m + 1 ≤ g) (hN : g * (2 * g + 1) ≤ N) (z : Fin (m + 1) → F) (hz : z 0 = 1)
    (E : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F)
    (hE : ∀ l l', z l * z l' = ∑ a, E l l' a * z a)
    (hB : ∀ l l' a, w (E l l' a) ≤ (2 * g + 1) * ν)
    (hB' : IsNonarchimedean w → ∀ l l' a, w (E l l' a) ≤ ν) (l : Fin (m + 1)) :
    IsInfPlaceFinPlaceLePred w N (z l) (ν ^ N) := by
  have h_step_hyp_21172 : z 0 ≠ 0 := by rw [hz]; exact one_ne_zero
  have hN1 : N ≠ 0 := by nlinarith
  have h_norm_lt_hyp_24 : ν ≤ ν ^ N := le_self_pow₀ hν hN1
  refine ⟨?_, fun hw => ((card_le_of_sum_lem_10 w z 0 h_step_hyp_21172 E hE (hB' hw) l).2 hw).trans h_norm_lt_hyp_24⟩
  have h1 := (card_le_of_sum_lem_10 w z 0 h_step_hyp_21172 E hE hB l).1
  have hm' : ((m + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hm
  have hN' : ((g * (2 * g + 1) : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at hm' hN'
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h1
  have h_lt_hyp_468 : 0 ≤ ν := zero_le_one.trans hν
  calc w (z l) ≤ (m + 1) * ((2 * g + 1) * ν) := h1
    _ ≤ g * ((2 * g + 1) * ν) := by gcongr
    _ = (g * (2 * g + 1)) * ν := by ring
    _ ≤ N * ν := by gcongr
    _ ≤ N * ν ^ N := by gcongr

end Bounds

section Values
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : points_2 F K}
  {φ : O.1 →+* F}

private lemma artin_galois_eq_lem_9526 (hφ : ∀ f : O.1, φ f = value_2 O f) {f g : K} (hf : f ∈ O.1)
    (hg : g ∈ O.1) : value_2 O (f * g) = value_2 O f * value_2 O g := by
  have h := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at h
  exact h

private lemma artin_galois_eq_lem_1838 (hφ : ∀ f : O.1, φ f = value_2 O f) {f g : K} (hf : f ∈ O.1)
    (hg : g ∈ O.1) : value_2 O (f + g) = value_2 O f + value_2 O g := by
  have h := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at h
  exact h

private lemma sum_mem_lem_502 (hφ : ∀ f : O.1, φ f = value_2 O f)
    (hc : ∀ c : F, value_2 O (algebraMap F K c) = c)
    {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ value_2 O (∑ i ∈ s, f i) = ∑ i ∈ s, value_2 O (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨zero_mem _, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [artin_galois_eq_lem_1838 hφ (hf a) ih.1, ih.2]⟩

private lemma artin_galois_mem_lem_118 (hφ : ∀ f : O.1, φ f = value_2 O f)
    (hc : ∀ c : F, value_2 O (algebraMap F K c) = c) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ value_2 O (aeval t p) = p.eval (value_2 O t) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using ⟨O.2.1 a, hc a⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [artin_galois_eq_lem_1838 hφ hp.1 hq.1, hp.2, hq.2, eval_add]⟩
  | monomial n a h =>
    have e : aeval t (C a * X ^ (n + 1)) = aeval t (C a * X ^ n) * t := by
      simp [pow_succ, mul_assoc]
    rw [e]
    refine ⟨mul_mem h.1 ht, ?_⟩
    rw [artin_galois_eq_lem_9526 hφ h.1 ht, h.2]
    simp [pow_succ, mul_assoc]

end Values

theorem artin_galois_eq_lem_2194 : IsArtinGaloisEqPred1600 := by
  intro _ hV G hG F K _ _ _ _ 𝓑 P y g H hS O w ν hν hw ht hω
  obtain ⟨φ, hφ, hc, hinv⟩ := (hV F K).1 O
  have h_lt_hyp_468 : 0 ≤ ν := zero_le_one.trans hν
  have hcard : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1 ▸ hS.degree.1
  have hN : g * (2 * g + 1) ≤ G^[3] g := by
    have h_eq_hyp_696 : ∀ b, b ≤ G b := fun b =>
      ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)
    have h2 : g ≤ G^[2] g := (h_eq_hyp_696 g).trans (h_eq_hyp_696 (G g))
    have h3 : G g ≤ G^[3] g := by
      rw [Function.iterate_succ_apply']
      exact hG.1 h2
    have h4 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : g * (2 * g + 1) ≤ (g + 2) ^ 3 := by
      have e : (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g + 8 := by ring
      rw [e]
      nlinarith [Nat.zero_le (g ^ 3)]
    exact h5.trans (h4.trans ((hG.2 g).trans h3))
  have IsPolyCoeffNatDegLePred6 : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := fun l l' a => by
    by_cases h0 : 𝓑.table l l' a = 0
    · simp [h0]
    · have := 𝓑.nat_deg_ne_zero_fld l l' a h0
      have := hS.card_le_lem_162 l
      have := hS.card_le_lem_162 l'
      omega
  have matrix_linear_le_lem_796 : value_2 O 1 = 1 := by simpa using hc 1
  set τ := value_2 O 𝓑.t with hτ
  have hrel : ∀ l l', value_2 O (𝓑.ω l) * value_2 O (𝓑.ω l') =
      ∑ a, (𝓑.table l l' a).eval τ * value_2 O (𝓑.ω a) := fun l l' => by
    have hmem : ∀ a, aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a ∈ O.1 := fun a =>
      mul_mem (artin_galois_mem_lem_118 hφ hc ht _).1 (hω a)
    rw [← artin_galois_eq_lem_9526 hφ (hω l) (hω l'), 𝓑.mul_eq, (sum_mem_lem_502 hφ hc _ _ hmem).2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [artin_galois_eq_lem_9526 hφ (artin_galois_mem_lem_118 hφ hc ht _).1 (hω a), (artin_galois_mem_lem_118 hφ hc ht _).2]
  have hx0 : value_2 O (𝓑.ω 0) = 1 := by rw [𝓑.prop_fld_1652, matrix_linear_le_lem_796]
  refine ⟨fun hτ1 l => ?_, fun hτ1 l => ?_⟩
  · refine artin_galois_prop_of_sum_lem_42 w hν hcard hN (fun l => value_2 O (𝓑.ω l)) hx0
      (fun l l' a => (𝓑.table l l' a).eval τ) hrel (fun l l' a => ?_) (fun hw' l l' a => ?_) l
    · have h := (nat_deg_le_of_coeff_lem_12 w (𝓑.table l l' a) h_lt_hyp_468 (hw l l' a) hτ1).1
      refine h.trans ?_
      have : ((𝓑.table l l' a).natDegree : ℝ) ≤ 2 * g := by exact_mod_cast IsPolyCoeffNatDegLePred6 l l' a
      gcongr
    · exact (nat_deg_le_of_coeff_lem_12 w (𝓑.table l l' a) h_lt_hyp_468 (hw l l' a) hτ1).2 hw'
  ·
    have h_le_hyp_8702 : τ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hτ1
      exact absurd hτ1 (by norm_num)
    have matrix_linear_exists_lem_1318 : 𝓑.t ≠ 0 := by
      intro h0
      apply h_le_hyp_8702
      rw [hτ, h0]
      simpa using hc 0
    have hti : 𝓑.t⁻¹ ∈ O.1 := hinv 𝓑.t h_le_hyp_8702
    set σ := value_2 O 𝓑.t⁻¹ with hσ
    have h_step_hyp_54162 : τ * σ = 1 := by
      rw [hτ, hσ, ← artin_galois_eq_lem_9526 hφ ht hti, mul_inv_cancel₀ matrix_linear_exists_lem_1318, matrix_linear_le_lem_796]
    have hσ1 : w σ ≤ 1 := by
      have h := congrArg w h_step_hyp_54162
      rw [map_mul, map_one] at h
      nlinarith [w.nonneg σ]
    have deriv_coeff_nat_deg_le_lem_6 : ∀ n, 𝓑.t⁻¹ ^ n ∈ O.1 ∧ value_2 O (𝓑.t⁻¹ ^ n) = σ ^ n := fun n => by
      simpa using artin_galois_mem_lem_118 hφ hc hti (X ^ n)
    have hy : ∀ l, value_2 O (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = value_2 O (𝓑.ω l) * σ ^ 𝓑.d l := fun l => by
      rw [div_eq_mul_inv, ← inv_pow, artin_galois_eq_lem_9526 hφ (hω l) (deriv_coeff_nat_deg_le_lem_6 _).1, (deriv_coeff_nat_deg_le_lem_6 _).2]
    have hy0 : value_2 O (𝓑.ω 0 / 𝓑.t ^ 𝓑.d 0) = 1 := by
      rw [hy, hx0, 𝓑.d_zero, pow_zero, one_mul]
    have hbound : ∀ l l' a e, e = (𝓑.table l l' a).eval τ * σ ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) →
        w e ≤ (2 * g + 1) * ν ∧ (IsNonarchimedean w → w e ≤ ν) := by
      rintro l l' a e rfl
      by_cases h0 : 𝓑.table l l' a = 0
      · rw [h0, eval_zero, zero_mul, map_zero]
        exact ⟨mul_nonneg (by positivity) h_lt_hyp_468, fun _ => h_lt_hyp_468⟩
      have hD : (𝓑.table l l' a).natDegree ≤ 𝓑.d l + 𝓑.d l' - 𝓑.d a := by
        have := 𝓑.nat_deg_ne_zero_fld l l' a h0
        omega
      obtain ⟨h1, h2⟩ := nat_deg_le_of_coeff_lem_14 w (𝓑.table l l' a) h_lt_hyp_468 (hw l l' a) h_step_hyp_54162 hσ1 hD
      refine ⟨h1.trans ?_, h2⟩
      have : ((𝓑.table l l' a).natDegree : ℝ) ≤ 2 * g := by exact_mod_cast IsPolyCoeffNatDegLePred6 l l' a
      gcongr
    refine artin_galois_prop_of_sum_lem_42 w hν hcard hN (fun l => value_2 O (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) hy0
      (fun l l' a => (𝓑.table l l' a).eval τ * σ ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a))
      (fun l l' => ?_) (fun l l' a => (hbound l l' a _ rfl).1)
      (fun hw' l l' a => (hbound l l' a _ rfl).2 hw') l
    simp only [hy]
    calc value_2 O (𝓑.ω l) * σ ^ 𝓑.d l * (value_2 O (𝓑.ω l') * σ ^ 𝓑.d l')
        = (value_2 O (𝓑.ω l) * value_2 O (𝓑.ω l')) * σ ^ (𝓑.d l + 𝓑.d l') := by ring
      _ = _ := by
        rw [hrel, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h0 : 𝓑.table l l' a = 0
        · rw [h0, eval_zero, zero_mul, zero_mul, zero_mul, zero_mul]
        · have hle := 𝓑.nat_deg_ne_zero_fld l l' a h0
          conv_lhs => rw [← Nat.sub_add_cancel (show 𝓑.d a ≤ 𝓑.d l + 𝓑.d l' by omega), pow_add]
          ring

end Corollaries.Curves
