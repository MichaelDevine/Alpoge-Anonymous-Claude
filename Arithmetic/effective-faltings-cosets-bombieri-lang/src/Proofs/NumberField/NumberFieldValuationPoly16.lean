module
public import Proofs.Polynomial.PolyPrimeComplex
public import Proofs.NumberField.NumberFieldValuationPolyLe11
import Proofs.NumberField.NumberFieldPlacePoly36
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace93

@[expose] public section

namespace AuxNs482

open aux_sym_4157 AuxNs3019 Polynomial
open NumberField IsDedekindDomain Module

def auxDef_4879 (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  let step : (ℕ → ℕ) → ℕ → ℕ := fun b n => (b n + b (2 * n)) * (3 + 16 * n * (n + 1))
  37 * step (step (step c)) d + 1

private def auxDef_13502 (b : ℕ → ℕ) (n : ℕ) : ℕ := (b n + b (2 * n)) * (3 + 16 * n * (n + 1))

private lemma aux_eq_lem_5572 (c : ℕ → ℕ) (d : ℕ) :
    auxDef_4879 c d = 37 * auxDef_13502 (auxDef_13502 (auxDef_13502 c)) d + 1 := rfl

private lemma aux_le_lem_7935 {b b' : ℕ → ℕ} (h : ∀ n, b n ≤ b' n) (n : ℕ) :
    auxDef_13502 b n ≤ auxDef_13502 b' n :=
  Nat.mul_le_mul_right _ (Nat.add_le_add (h n) (h (2 * n)))

theorem aux_le_lem_6109 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    auxDef_4879 c d ≤ auxDef_4879 c' d := by
  rw [aux_eq_lem_5572, aux_eq_lem_5572]
  have h3 := aux_le_lem_7935 (aux_le_lem_7935 (aux_le_lem_7935 h)) d
  omega

private lemma computable_lem_747 {b : ℕ → ℕ} (hb : Computable b) :
    Computable (auxDef_13502 b) := by
  have aux_sym_1264 : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have h2 : Computable fun n : ℕ => 2 * n := hmul.comp (Computable.const 2) Computable.id
  exact hmul.comp (aux_sym_1264.comp hb (hb.comp h2))
    (aux_sym_1264.comp (Computable.const 3)
      (hmul.comp (hmul.comp (Computable.const 16) Computable.id)
        (aux_sym_1264.comp Computable.id (Computable.const 1))))

theorem computable_lem_240 {c : ℕ → ℕ} (hc : Computable c) :
    Computable (auxDef_4879 c) := by
  have h := computable_lem_747 (computable_lem_747 (computable_lem_747 hc))
  have e : auxDef_4879 c = fun d => 37 * auxDef_13502 (auxDef_13502 (auxDef_13502 c)) d + 1 :=
    funext (aux_eq_lem_5572 c)
  rw [e]
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 37) h) (Computable.const 1)

section Helpers

variable {F : Type} [Field F] [NumberField F]

private lemma aux_le_lem_4310 (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private lemma of_finset_lem_135 {S : Finset (HeightOneSpectrum (𝓞 F))} {x e : F}
    (hx : AuxNs6231 S x) (he : IsIntegral ℤ e) : AuxNs6231 S (x - e) := fun v aux_sym_6589 =>
  ((v.valuation F).map_sub x e).trans (max_le (hx v aux_sym_6589) (aux_le_lem_4310 v he))

private lemma log_le_lem_384 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private lemma aux_le_lem_936 {v : HeightOneSpectrum (𝓞 F)} {x e e' : F}
    (h : v.valuation F (e - e') = 1) (h1 : v.valuation F (x - e) < 1) :
    1 ≤ v.valuation F (x - e') := by
  by_contra h2
  have hle := (v.valuation F).map_sub (x - e') (x - e)
  rw [show x - e' - (x - e) = e - e' by ring, h] at hle
  exact absurd hle (not_le.mpr (max_lt (not_le.mp h2) h1))

private lemma of_finset_lem_346 {T : Finset (HeightOneSpectrum (𝓞 F))}
    {a y z₁ z₂ z₃ : F} (hy : y ≠ 0) (heq : y ^ 2 = a * (z₁ * z₂ * z₃))
    (h : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F z₁ ≤ 1 ∧ v.valuation F z₂ ≤ 1 ∧
      v.valuation F z₃ ≤ 1 ∧
        (v.valuation F z₁ < 1 → 1 ≤ v.valuation F z₂ ∧ 1 ≤ v.valuation F z₃)) :
    AuxNs6262 T 2 z₁ := by
  intro v aux_sym_6589
  obtain ⟨ha, h1, h2, h3, hc⟩ := h v aux_sym_6589
  by_cases hz : v.valuation F z₁ < 1
  · obtain ⟨h2', h_step_54981⟩ := hc hz
    refine ⟨y, hy, ?_⟩
    have hyv : v.valuation F (y ^ 2) = v.valuation F z₁ := by
      rw [heq, map_mul, map_mul, map_mul, ha, le_antisymm h2 h2', le_antisymm h3 h_step_54981]
      simp
    have hy0 : v.valuation F (y ^ 2) ≠ 0 := by simp [hy]
    rw [map_div₀, ← hyv, div_self hy0]
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_pow, div_one]
    exact le_antisymm h1 (not_lt.mp hz)

end Helpers

private def numberFieldFinrankLogDef_4 (j n : ℕ) (c : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = n →
    ∀ (T : Finset (HeightOneSpectrum (𝓞 K))) (x : K) (e k β : Fin 3 → K),
      (∀ i, IsIntegral ℤ (e i)) → Function.Injective e → AuxNs6231 T x →
      (∀ i, x - e i = k i * β i ^ 2) → {i | k i ≠ 1}.ncard ≤ j →
      ht x ≤ c * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + aux_decl_841 T + ∑ i, ht (k i))

private lemma aux_lem_32390 {c : ℕ → ℕ} (hS : auxDef_7412 c) (n : ℕ) :
    numberFieldFinrankLogDef_4 0 n (c n) := by
  intro K _ _ hn T x e k β he hinj hx hk hj
  have aux_sym_6640 : ∀ i, k i = 1 := by
    intro i
    by_contra h
    have h0 : {i | k i ≠ 1}.ncard = 0 := by omega
    rw [Set.ncard_eq_zero] at h0
    exact (Set.eq_empty_iff_forall_notMem.mp h0 i) h
  have hβ : ∀ i, β i ^ 2 = x - e i := fun i => by rw [hk i, aux_sym_6640 i, one_mul]
  have h_step_45884 : ∀ i, AuxNs6231 T (β i) := fun i =>
    AuxNs6231.aux_lem_363 two_pos (by rw [hβ i]; exact of_finset_lem_135 hx (he i))
  have h := hS n K hn T (e 0) (e 1) (e 2) x (β 0) (β 1) (β 2) (he 0) (he 1) (he 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (h_step_45884 0) (h_step_45884 1) (h_step_45884 2)
    (hβ 0) (hβ 1) (hβ 2)
  have hD := log_le_lem_384 K
  have hT := le_of_finset_lem_129 T
  have aux_sym_7719 : ∀ i, 0 ≤ ht (e i) := fun i => aux_sym_6339 _
  have hk' : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => aux_sym_6339 _
  simp only [Fin.sum_univ_three] at hk' ⊢
  calc ht x ≤ c n * (1 + ht (e 0) + ht (e 1) + ht (e 2) + Real.log |(discr K : ℝ)| +
        aux_decl_841 T) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private lemma aux_lem_20655 {j : ℕ} {b : ℕ → ℕ} (hj : ∀ n, numberFieldFinrankLogDef_4 j n (b n)) (n : ℕ) :
    numberFieldFinrankLogDef_4 (j + 1) n (auxDef_13502 b n) := by
  have hD := aux_lem_29745
  have hcast : (auxDef_13502 b n : ℝ) = ((b n : ℝ) + b (2 * n)) * (3 + 16 * n * (n + 1)) := by
    simp only [auxDef_13502]
    push_cast
    ring
  rw [hcast]
  have h₁ := hj n
  have h₂ := hj (2 * n)
  have hc₁ : (0 : ℝ) ≤ b n := Nat.cast_nonneg _
  have hc₂ : (0 : ℝ) ≤ b (2 * n) := Nat.cast_nonneg _
  set c₁ : ℝ := (b n : ℝ)
  set c₂ : ℝ := (b (2 * n) : ℝ)
  have aux_sym_1930 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hM : (1 : ℝ) ≤ 3 + 16 * n * (n + 1) := by nlinarith
  intro K _ _ hn T x e k β he hinj hx hk hcard
  have h_step_41128 := log_le_lem_384 K
  have hT := le_of_finset_lem_129 T
  have hE : 0 ≤ ∑ i, ht (e i) := Finset.sum_nonneg fun i _ => aux_sym_6339 _
  have hKs : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => aux_sym_6339 _
  by_cases aux_sym_3246 : ∀ i, k i = 1
  · have hc0 : {i | k i ≠ 1}.ncard ≤ j := by
      have h0 : {i | k i ≠ 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi => hi (aux_sym_3246 i)
      simp [h0]
    calc ht x ≤ c₁ * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + aux_decl_841 T +
          ∑ i, ht (k i)) := h₁ K hn T x e k β he hinj hx hk hc0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith
  push Not at aux_sym_3246
  obtain ⟨i₀, hi₀⟩ := aux_sym_3246
  obtain ⟨L, _, _, _, ρ, hρ, hadj, aux_sym_8921⟩ :=
    intermediate_field_number_field_eq_zero_lem (f := X ^ 2 - C (k i₀)) (by rw [natDegree_X_pow_sub_C]; norm_num)
  rw [natDegree_X_pow_sub_C] at aux_sym_8921
  have h_step_18911 : ρ ^ 2 = algebraMap K L (k i₀) := by
    simpa [sub_eq_zero] using hρ
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hm1 : 1 ≤ finrank K L := Module.finrank_pos
  have aux_sym_6924 : finrank ℚ L = n * finrank K L := by rw [← Module.finrank_mul_finrank ℚ K L, hn]
  let k' : Fin 3 → L := Function.update (fun i => algebraMap K L (k i)) i₀ 1
  let β' : Fin 3 → L :=
    Function.update (fun i => algebraMap K L (β i)) i₀ (ρ * algebraMap K L (β i₀))
  have hk' : ∀ i, algebraMap K L x - algebraMap K L (e i) = k' i * β' i ^ 2 := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', β', Function.update_self]
      rw [← map_sub, hk i₀, map_mul, map_pow, mul_pow, h_step_18911]
      ring
    · simp only [k', β', Function.update_of_ne hi]
      rw [← map_sub, hk i, map_mul, map_pow]
  have h_step_24792 : {i | k' i ≠ 1}.ncard ≤ j := by
    have hsub : {i | k' i ≠ 1} ⊆ {i | k i ≠ 1} \ {i₀} := by
      intro i hi
      by_cases h : i = i₀
      · rw [h] at hi
        simp [k'] at hi
      · simp only [k', Function.update_of_ne h, ne_eq, Set.mem_ofPred_eq] at hi
        refine ⟨fun h' => hi (by rw [h', map_one]), h⟩
    calc _ ≤ ({i | k i ≠ 1} \ {i₀}).ncard := Set.ncard_le_ncard hsub
      _ = _ := Set.ncard_sdiff_singleton_of_mem hi₀
      _ ≤ j := by omega
  have hfe : ∀ i, IsIntegral ℤ (algebraMap K L (e i)) := fun i =>
    (he i).map (algebraMap K L).toIntAlgHom
  have h_step_21209 : Function.Injective (fun i => algebraMap K L (e i)) :=
    (algebraMap K L).injective.comp hinj
  have hx' : AuxNs6231 (numberFieldAlgHomFinsetDef_2 L T) (algebraMap K L x) := hx.alg_hom_of_finset_lem
  have h_step_43054 := le_of_finset_lem_129 (numberFieldAlgHomFinsetDef_2 L T)
  have hDL := log_le_lem_384 L
  have h_step_42058 : ∑ i, ht (algebraMap K L (e i)) = ∑ i, ht (e i) := by simp only [alg_hom_eq_of_number_field_lem_2]
  have h_step_23990 : ∑ i, ht (k' i) ≤ ∑ i, ht (k i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', Function.update_self, aux_sym_7452]
      exact aux_sym_6339 _
    · simp only [k', Function.update_of_ne hi, alg_hom_eq_of_number_field_lem_2, le_refl]
  have h_step_25262 : 0 ≤ ∑ i, ht (k' i) := Finset.sum_nonneg fun i _ => aux_sym_6339 _
  have hL : ht (algebraMap K L x) ≤ (c₁ + c₂) * (1 + ∑ i, ht (algebraMap K L (e i)) +
      Real.log |(discr L : ℝ)| + aux_decl_841 (numberFieldAlgHomFinsetDef_2 L T) + ∑ i, ht (k' i)) := by
    have h_step_27164 : 0 ≤ 1 + ∑ i, ht (algebraMap K L (e i)) + Real.log |(discr L : ℝ)| +
        aux_decl_841 (numberFieldAlgHomFinsetDef_2 L T) + ∑ i, ht (k' i) := by linarith
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · refine (h₁ L (by rw [aux_sym_6924, hm, mul_one]) (numberFieldAlgHomFinsetDef_2 L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe h_step_21209 hx' hk' h_step_24792).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) h_step_27164
    · refine (h₂ L (by rw [aux_sym_6924, hm, mul_comm]) (numberFieldAlgHomFinsetDef_2 L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe h_step_21209 hx' hk' h_step_24792).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) h_step_27164
  have h_step_9996 : ht ρ ≤ ∑ i, ht (k i) := by
    have h2 := aux_eq_lem_12976 ρ 2
    rw [h_step_18911, alg_hom_eq_of_number_field_lem_2] at h2
    have := aux_sym_6339 ρ
    have := Finset.single_le_sum (f := fun i => ht (k i)) (fun i _ => aux_sym_6339 _)
      (Finset.mem_univ i₀)
    push_cast at h2
    linarith
  have h_step_22640 := aux_sym_6339 ρ
  have hdisc : Real.log |(discr L : ℝ)| ≤
      2 * Real.log |(discr K : ℝ)| + 8 * n * ((2 * n + 1) * ht ρ + 1) := by
    have h := hD K L ρ hadj
    rw [hn] at h
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · rw [hm] at h
      push_cast at h
      nlinarith [mul_nonneg aux_sym_1930 h_step_22640, mul_nonneg (mul_nonneg aux_sym_1930 aux_sym_1930) h_step_22640]
    · rw [hm] at h
      push_cast at h
      nlinarith
  rw [alg_hom_eq_of_number_field_lem_2, h_step_42058] at hL
  have h_step_28188 := le_of_finset_lem_65 (L := L) T
  set B := 1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + aux_decl_841 T + ∑ i, ht (k i) with hB
  have hB1 : 1 ≤ B := by linarith
  have h_step_21241 : 8 * n * ((2 * n + 1) * ht ρ) ≤ 8 * n * ((2 * n + 1) * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have h_step_46257 : 8 * (n : ℝ) ≤ 8 * n * B := by nlinarith
  have h_step_27164 : 1 + ∑ i, ht (e i) + Real.log |(discr L : ℝ)| + aux_decl_841 (numberFieldAlgHomFinsetDef_2 L T) +
      ∑ i, ht (k' i) ≤ (3 + 16 * n * (n + 1)) * B := by nlinarith
  calc ht x ≤ _ := hL
    _ ≤ (c₁ + c₂) * ((3 + 16 * n * (n + 1)) * B) :=
      mul_le_mul_of_nonneg_left h_step_27164 (by linarith)
    _ = _ := by ring


theorem aux_lem_25579 {c : ℕ → ℕ} (hc : auxDef_7412 c) :
    auxDef_7967 (auxDef_4879 c) := by
  intro d
  have hR := aux_lem_12215
  have h_step_48140 : numberFieldFinrankLogDef_4 3 d (auxDef_13502 (auxDef_13502 (auxDef_13502 c)) d) :=
    aux_lem_20655 (aux_lem_20655 (aux_lem_20655 (aux_lem_32390 hc))) d
  obtain ⟨c, hc, hQ, hcs⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ numberFieldFinrankLogDef_4 3 d c' ∧
      ((auxDef_4879 c d : ℕ) : ℝ) = 37 * c' + 1 :=
    ⟨_, Nat.cast_nonneg _, h_step_48140, by rw [aux_eq_lem_5572]; push_cast; ring⟩
  rw [hcs]
  intro F _ _ hd S a e₁ e₂ e₃ x y ha he₁ he₂ h_step_32022 h12 h13 h23 hx hy heq
  have hD0 := log_le_lem_384 F
  have hS0 := le_of_finset_lem_129 S
  have ha0 := aux_sym_6339 a
  have h_step_25182 := aux_sym_6339 e₁
  have h_step_20872 := aux_sym_6339 e₂
  have h_step_47197 := aux_sym_6339 e₃
  set B := 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + aux_decl_841 S with hB
  have hB1 : 1 ≤ B := by linarith
  have h_step_30259 : 0 ≤ c * B := mul_nonneg hc (by linarith)
  by_cases hx1 : x = e₁
  · rw [hx1]; nlinarith
  by_cases hx2 : x = e₂
  · rw [hx2]; nlinarith
  by_cases hx3 : x = e₃
  · rw [hx3]; nlinarith
  classical
  set T := S ∪ finsetDef_122 a ∪ finsetDef_122 (e₁ - e₂) ∪ finsetDef_122 (e₁ - e₃) ∪
    finsetDef_122 (e₂ - e₃) with h_step_53689
  have hy0 : y ≠ 0 := by
    have aux_sym_8036 : a * ((x - e₁) * (x - e₂) * (x - e₃)) ≠ 0 := by
      simp [ha, sub_ne_zero, hx1, hx2, hx3]
    rintro rfl
    exact aux_sym_8036 (by rw [← heq]; ring)
  have hloc : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F (x - e₁) ≤ 1 ∧
      v.valuation F (x - e₂) ≤ 1 ∧ v.valuation F (x - e₃) ≤ 1 ∧
      v.valuation F (e₁ - e₂) = 1 ∧ v.valuation F (e₁ - e₃) = 1 ∧
      v.valuation F (e₂ - e₃) = 1 := by
    intro v aux_sym_6589
    simp only [h_step_53689, Finset.mem_union, not_or] at aux_sym_6589
    obtain ⟨⟨⟨⟨h_step_36671, hva⟩, h_step_30348⟩, h_step_46759⟩, h_step_21273⟩ := aux_sym_6589
    exact ⟨not_not.mp ((aux_iff_lem_416 ha).not.mp hva), of_finset_lem_135 hx he₁ v h_step_36671,
      of_finset_lem_135 hx he₂ v h_step_36671, of_finset_lem_135 hx h_step_32022 v h_step_36671,
      not_not.mp ((aux_iff_lem_416 (sub_ne_zero.mpr h12)).not.mp h_step_30348),
      not_not.mp ((aux_iff_lem_416 (sub_ne_zero.mpr h13)).not.mp h_step_46759),
      not_not.mp ((aux_iff_lem_416 (sub_ne_zero.mpr h23)).not.mp h_step_21273)⟩
  have h_step_43382 : AuxNs6262 T 2 (x - e₁) := of_finset_lem_346 hy0 heq fun v aux_sym_6589 => by
    obtain ⟨hva, h1, h2, h3, aux_sym_8050, h_step_5417, -⟩ := hloc v aux_sym_6589
    exact ⟨hva, h1, h2, h3, fun hl => ⟨aux_le_lem_936 aux_sym_8050 hl, aux_le_lem_936 h_step_5417 hl⟩⟩
  have h_step_41988 : AuxNs6262 T 2 (x - e₂) :=
    of_finset_lem_346 (z₂ := x - e₁) (z₃ := x - e₃) hy0 (by rw [heq]; ring)
      fun v aux_sym_6589 => by
        obtain ⟨hva, h1, h2, h3, aux_sym_8050, -, h_step_24309⟩ := hloc v aux_sym_6589
        rw [Valuation.map_sub_swap] at aux_sym_8050
        exact ⟨hva, h2, h1, h3, fun hl =>
          ⟨aux_le_lem_936 aux_sym_8050 hl, aux_le_lem_936 h_step_24309 hl⟩⟩
  have h_step_9214 : AuxNs6262 T 2 (x - e₃) :=
    of_finset_lem_346 (z₂ := x - e₁) (z₃ := x - e₂) hy0 (by rw [heq]; ring)
      fun v aux_sym_6589 => by
        obtain ⟨hva, h1, h2, h3, -, h_step_5417, h_step_24309⟩ := hloc v aux_sym_6589
        rw [Valuation.map_sub_swap] at h_step_5417 h_step_24309
        exact ⟨hva, h3, h1, h2, fun hl =>
          ⟨aux_le_lem_936 h_step_5417 hl, aux_le_lem_936 h_step_24309 hl⟩⟩
  obtain ⟨k₁, β₁, -, hk₁, -, h_step_38977⟩ := hR F T 2 (x - e₁) (by norm_num) (sub_ne_zero.mpr hx1) h_step_43382
  obtain ⟨k₂, β₂, -, hk₂, -, h_step_29945⟩ := hR F T 2 (x - e₂) (by norm_num) (sub_ne_zero.mpr hx2) h_step_41988
  obtain ⟨k₃, β₃, -, hk₃, -, h_step_28235⟩ := hR F T 2 (x - e₃) (by norm_num) (sub_ne_zero.mpr hx3) h_step_9214
  norm_num at h_step_38977 h_step_29945 h_step_28235
  have h_step_14262 : AuxNs6231 T x := fun v aux_sym_6589 => hx v fun h => aux_sym_6589 (by simp [h_step_53689, h])
  have hinj : Function.Injective ![e₁, e₂, e₃] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | exact h12 hij | exact h13 hij | exact h23 hij
      | exact h12 hij.symm | exact h13 hij.symm | exact h23 hij.symm
  have hcard : {i | ![k₁, k₂, k₃] i ≠ 1}.ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  have h := hQ F hd T x ![e₁, e₂, e₃] ![k₁, k₂, k₃] ![β₁, β₂, β₃]
    (by intro i; fin_cases i <;> assumption) hinj h_step_14262
    (by intro i; fin_cases i <;> simpa) hcard
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  have hT : aux_decl_841 T ≤ aux_decl_841 S + 2 * ht a + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have u1 := le_of_finset_lem_10 (S ∪ finsetDef_122 a ∪ finsetDef_122 (e₁ - e₂) ∪
      finsetDef_122 (e₁ - e₃)) (finsetDef_122 (e₂ - e₃))
    have aux_sym_8753 := le_of_finset_lem_10 (S ∪ finsetDef_122 a ∪ finsetDef_122 (e₁ - e₂))
      (finsetDef_122 (e₁ - e₃))
    have aux_sym_10939 := le_of_finset_lem_10 (S ∪ finsetDef_122 a) (finsetDef_122 (e₁ - e₂))
    have u4 := le_of_finset_lem_10 S (finsetDef_122 a)
    have p1 := aux_sym_8866 a
    have p2 := aux_sym_8866 (e₁ - e₂)
    have aux_sym_838 := aux_sym_8866 (e₁ - e₃)
    have aux_sym_2364 := aux_sym_8866 (e₂ - e₃)
    linarith
  have h_step_22049 := log_le_lem_657 e₁ e₂
  have h_step_45385 := log_le_lem_657 e₁ e₃
  have h_step_42418 := log_le_lem_657 e₂ e₃
  have h_step_11388 := Real.log_two_lt_d9
  have h_step_29630 : Real.log |(discr F : ℝ)| = Real.log (discr F : ℝ) := Real.log_abs _
  have aux_sym_4786 := le_of_finset_lem_129 T
  have h_step_50631 : 1 + (ht e₁ + ht e₂ + ht e₃) + Real.log |(discr F : ℝ)| + aux_decl_841 T +
      (ht k₁ + ht k₂ + ht k₃) ≤ 37 * B := by linarith
  calc ht x ≤ _ := h
    _ ≤ c * (37 * B) := mul_le_mul_of_nonneg_left h_step_50631 hc
    _ ≤ (37 * c + 1) * B := by nlinarith

end AuxNs482
