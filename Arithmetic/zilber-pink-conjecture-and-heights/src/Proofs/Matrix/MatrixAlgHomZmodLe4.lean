module

public import Proofs.Measure.MeasureDetPrimeNe2
public import Proofs.General.AuxModule39

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs2799

theorem dist_nnreal_le_lem_3 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : aux_sym_10020.aux_sym_2804 h ≤ k * r) (hz : aux_sym_10020.aux_sym_2804 z = r) (aux_sym_6129 : k * r ^ 2 - e ≤ aux_sym_10020.aux_sym_6129 h z) (aux_sym_3679 : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ aux_sym_10020.aux_sym_6129 u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have hr : 0 ≤ r := hz ▸ aux_sym_10020.aux_sym_6881 z
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have cc : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 / k := by simp
  have aux_sym_10973 := aux_sym_10020.aux_le_lem_3977 z h u
  rw [hz, aux_sym_10020.aux_sym_876 z h, aux_sym_10020.aux_sym_876 z u] at aux_sym_10973
  have hd : dist h u ≤ δ := by rwa [dist_comm]
  refine ⟨by nlinarith [(abs_le.1 aux_sym_10973).2, mul_le_mul_of_nonneg_left hd hr], ?_⟩
  have d1 : dist ((k : ℝ≥0)⁻¹ • u) ((k : ℝ≥0)⁻¹ • h) ≤ δ / k := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, cc]
    calc 1 / (k : ℝ) * dist u h = dist u h / k := by ring
      _ ≤ δ / k := by gcongr
  have d2 : dist ((k : ℝ≥0)⁻¹ • h) z ^ 2 ≤ 2 * e / k := by
    have aux_sym_7151 := aux_sym_10020.aux_sym_3973 (k : ℝ≥0)⁻¹ 1 h z
    rw [one_smul, NNReal.coe_one, mul_one] at aux_sym_7151
    rw [aux_sym_10020.dist_lem, aux_sym_10020.aux_eq_lem_14871, aux_sym_7151, hz, cc]
    have a0 : 0 ≤ 1 / (k : ℝ) * aux_sym_10020.aux_sym_2804 h := mul_nonneg (by positivity) (aux_sym_10020.aux_sym_6881 h)
    have a1 : 1 / (k : ℝ) * aux_sym_10020.aux_sym_2804 h ≤ r := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk']
      linarith [mul_comm (k : ℝ) r]
    have a2 := pow_le_pow_left₀ a0 a1 2
    have a3 := mul_le_mul_of_nonneg_left aux_sym_6129 (show (0 : ℝ) ≤ 1 / k by positivity)
    have aux_sym_6438 : 1 / (k : ℝ) * (k * r ^ 2 - e) = r ^ 2 - e / k := by field_simp
    linarith [show 2 * e / k = 2 * (e / k) by ring]
  have d3 : dist ((k : ℝ≥0)⁻¹ • h) z ≤ √(2 * e / k) :=
    (le_abs_self _).trans (Real.abs_le_sqrt d2)
  exact (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add d1 d3)

abbrev aux_sym_118 (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem aux_eq_lem_16584 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = aux_sym_9362 K (aux_sym_118 N)) (s₁ s₂ : ℤ) : D.aux_sym_378 v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  rw [aux_sym_10033.AuxStruct29.aux_sym_378, hg]
  simp [aux_sym_9362, aux_sym_118]
  ring

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n k : ℕ}

theorem zmod_eq_lem_161 (hn : 0 < n) (x : ℤ) : zmodDef_112 (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [zmodDef_112, ← ZMod.cast_eq_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem aux_injective_lem_13 : Function.Injective (algHomZmodDef_7 (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem eq_of_zmod_nnreal_lem_26 {ζ : AuxNs5297 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : ZmodDistNnrealStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) (h_step_42058 : AuxNs2909 fun ω α => E' α ω) (a) :
    aux_sym_10020.aux_sym_2804 (ζ E a) = aux_sym_10020.aux_sym_2804 (ζ E' a) := by
  have h1 := h.gram E a a hE
  have h2 := h.gram E' a a h_step_42058
  rw [← h2] at h1
  simp only [aux_sym_10020.aux_sym_6129, dist_self] at h1
  have n1 : 0 ≤ aux_sym_10020.aux_sym_2804 (ζ E a) := dist_nonneg
  have aux_sym_6544 : 0 ≤ aux_sym_10020.aux_sym_2804 (ζ E' a) := dist_nonneg
  nlinarith [sq_nonneg (aux_sym_10020.aux_sym_2804 (ζ E a) - aux_sym_10020.aux_sym_2804 (ζ E' a)),
    sq_nonneg (aux_sym_10020.aux_sym_2804 (ζ E a) + aux_sym_10020.aux_sym_2804 (ζ E' a))]

omit [NeZero p] in
theorem zmod_eq_lem_171 (D : aux_sym_10033.AuxStruct29 W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = aux_sym_9362 _ (aux_sym_118 (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.aux_sym_10349 (s₁, s₂)) :
    D.aux_sym_347 (s₁, s₂) = aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) D.z (algHomZmodDef_7 ((s₁ : ZMod p) / s₂)) := by
  have hnd : Function.Injective fun v => algHomZmodDef_7 (p := p) (N v : ZMod p) := aux_injective_lem_13.comp hN
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 D off, aux_decl_254, aux_sym_1256.aux_eq_lem_16461 p _ _ _ D (fun v => algHomZmodDef_7 (N v : ZMod p))
    (fun w => by simp) (fun v => ?lin) (fun v => (hnd.extend_apply _ _ v).symm)]
  case lin =>
    rw [aux_sym_10033.AuxStruct29.aux_sym_378, hg]
    simp [aux_sym_9362, aux_sym_118, algHomZmodDef_7, aux_sym_10033.aux_sym_283]
  have hc : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
    exact (map_ne_zero _).2 h₂
  have key := aux_sym_10033.sum_eq_lem_482 D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [aux_sym_6440.aux_eq_lem_6083]) (by simp) (aux_sym_10033.aux_sym_283 (algHomZmodDef_7 ((s₁ : ZMod p) / s₂))) _ hc
  simp only [Pi.zero_apply, Int.cast_zero, Finset.sum_const_zero, aux_sym_6440.aux_eq_lem_6083] at key
  rw [← key]
  congr 1
  simp only [algHomZmodDef_7, map_div₀, map_intCast]
  simp [aux_sym_10033.aux_sym_283, Prod.smul_mk, mul_div_cancel₀ _ hc]

end Field

theorem zmod_dist_le_lem_17 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {N : Fin k → ℤ} (hg : ∀ v, E.aux_sym_9587 v = aux_sym_118 (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (aux_sym_6347 : ∀ E', E.AuxNs3959 P E' → E'.aux_sym_10349 (s₁, s₂) → dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 (s₁, s₂)))) (E'.aux_sym_347 (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 (s₁, s₂)))) (aux_decl_254 (K := AlgebraicClosure (ZMod P)) P (fun v => algHomZmodDef_7 (N v : ZMod P))
      (fun v => A.auxDef_6224 P (E.z v)) (algHomZmodDef_7 ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have aux_sym_9569 : Pairwise fun v w =>
      ¬((P : ℕ) : ℤ) ∣ E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0 := by
    intro v w hvw hd
    apply hvw (hN _)
    rw [hg, hg] at hd
    simp [aux_sym_118] at hd
    show ((N v : ℤ) : ZMod P) = N w
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
    rw [show N w - N v = -(-N w + N v) by ring]
    exact dvd_neg.2 hd
  obtain ⟨E', h_step_42058⟩ := E.aux_exists_lem_289 P aux_sym_9569
  have h_step_11311 : ∀ v, E'.g v = aux_sym_9362 _ (aux_sym_118 (N v)) := fun v => by rw [h_step_42058.1 v, hg]
  have off : E'.aux_sym_10349 ((s₁ : aux_sym_7243 P), (s₂ : aux_sym_7243 P)) := by
    refine ⟨fun h0 => h₂ ?_, fun v => ?_⟩
    · have h' : algebraMap (ZMod P) (aux_sym_7243 P) (s₂ : ZMod P) = 0 := by
        rw [map_intCast]
        simpa using congrArg Prod.snd h0
      exact (map_eq_zero _).1 h'
    · rw [aux_eq_lem_16584 E' (h_step_11311 v)]
      rw [← map_intCast (algebraMap (ZMod P) (aux_sym_7243 P))]
      exact (map_ne_zero _).2 (h₁ v)
  have key := aux_sym_6347 E' h_step_42058 off
  rwa [zmod_eq_lem_171 (W := A.res P) E' h_step_11311 hN h₂ off, show E'.z = _ from funext h_step_42058.2.1] at key

end aux_sym_4249.AuxNs1028.AuxNs2799
