module

public import Proofs.Measure.MeasureDetPrimeNe
public import Proofs.General.AuxModule39

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs2799

theorem dist_nnreal_le_lem_3 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : aux_sym_10020.aux_sym_2804 h ≤ k * r) (hz : aux_sym_10020.aux_sym_2804 z = r) (aux_sym_6129 : k * r ^ 2 - e ≤ aux_sym_10020.aux_sym_6129 h z) (aux_sym_3679 : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ aux_sym_10020.aux_sym_6129 u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hr : 0 ≤ r := hz ▸ aux_sym_10020.aux_sym_6881 z
  constructor
  · have aux_sym_10973 := aux_sym_10020.dist_le_lem_5 z h u
    rw [aux_sym_10020.aux_sym_876 z h, aux_sym_10020.aux_sym_876 z u, hz, dist_comm] at aux_sym_10973
    linarith [mul_le_mul_of_nonneg_left aux_sym_3679 hr]
  · refine (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
    · rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right aux_sym_3679 pos.le
    · have norm : (aux_sym_10020.aux_sym_2804 h / k) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (aux_sym_10020.aux_sym_6881 h) pos.le) ((div_le_iff₀' pos).2 hh) 2
      have prod : r ^ 2 - e / k ≤ aux_sym_10020.aux_sym_6129 h z / k := by
        rwa [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm]
      rw [aux_sym_10020.dist_lem, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_sym_1725, hz, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div, inv_mul_eq_div, mul_div_assoc]
      linarith

abbrev aux_sym_118 (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem aux_eq_lem_16584 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = aux_sym_9362 K (aux_sym_118 N)) (s₁ s₂ : ℤ) : D.aux_sym_378 v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_378, hg, aux_sym_9362, sub_eq_add_neg]

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n k : ℕ}

theorem zmod_eq_lem_161 (hn : 0 < n) (x : ℤ) : zmodDef_112 (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [zmodDef_112, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem aux_injective_lem_13 : Function.Injective (algHomZmodDef_7 (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem eq_of_zmod_nnreal_lem_26 {ζ : AuxNs5297 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : ZmodDistNnrealStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) (h_step_42058 : AuxNs2909 fun ω α => E' α ω) (a) :
    aux_sym_10020.aux_sym_2804 (ζ E a) = aux_sym_10020.aux_sym_2804 (ζ E' a) := by
  rw [← sq_eq_sq₀ (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _), ← aux_sym_10020.aux_sym_2604, ← aux_sym_10020.aux_sym_2604, h.gram E a a hE,
    h.gram E' a a h_step_42058]

omit [NeZero p] in
theorem zmod_eq_lem_171 (D : aux_sym_10033.AuxStruct29 W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = aux_sym_9362 _ (aux_sym_118 (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.aux_sym_10349 (s₁, s₂)) :
    D.aux_sym_347 (s₁, s₂) = aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) D.z (algHomZmodDef_7 ((s₁ : ZMod p) / s₂)) := by
  have h₂' : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rwa [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), map_ne_zero]
  have point : ((s₁, s₂) : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) =
      (s₂ : AlgebraicClosure (ZMod p)) • aux_sym_10033.aux_sym_283 (algHomZmodDef_7 ((s₁ : ZMod p) / (s₂ : ZMod p))) := by
    simp [aux_sym_10033.aux_sym_283, algHomZmodDef_7, mul_div_cancel₀ _ h₂']
  have aux_sym_6674 : ∀ v, ∃ c : AlgebraicClosure (ZMod p), D.g v 0 = c • aux_sym_10033.aux_sym_439 (algHomZmodDef_7 (N v : ZMod p)) 0 := fun v =>
    ⟨1, by ext j; fin_cases j <;> simp [hg, aux_sym_10033.aux_sym_439, algHomZmodDef_7, aux_sym_9362]⟩
  have scalar := aux_sym_10033.sum_eq_lem_482 D D (.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp)
    (fun w hw => absurd ⟨w, rfl⟩ hw) (aux_sym_10033.aux_sym_283 (algHomZmodDef_7 ((s₁ : ZMod p) / s₂))) _ h₂'
  rw [aux_eq_lem_7822 W.mass p (N := fun v => algHomZmodDef_7 (N v : ZMod p)) (aux_injective_lem_13.comp hN) fun v => ⟨_, D.int v⟩,
    aux_eq_lem_6417 W.mass D _ aux_sym_6674 (by simp [aux_sym_10033.aux_sym_283, algHomZmodDef_7]), ← D.aux_eq_lem_13012 off, point, scalar]
  simp
end Field

theorem zmod_dist_le_lem_17 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {N : Fin k → ℤ} (hg : ∀ v, E.aux_sym_9587 v = aux_sym_118 (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (aux_sym_6347 : ∀ E', E.AuxNs3959 P E' → E'.aux_sym_10349 (s₁, s₂) → dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 (s₁, s₂)))) (E'.aux_sym_347 (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 (s₁, s₂)))) (aux_decl_254 (K := AlgebraicClosure (ZMod P)) P (fun v => algHomZmodDef_7 (N v : ZMod P))
      (fun v => A.auxDef_6224 P (E.z v)) (algHomZmodDef_7 ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have up : ∀ {x : ℤ}, (x : ZMod P) ≠ 0 → (x : aux_sym_7243 P) ≠ 0 := fun hx e =>
    hx ((CharP.intCast_eq_zero_iff _ P _).2 ((CharP.intCast_eq_zero_iff (aux_sym_7243 P) P _).1 e))
  obtain ⟨E', red⟩ := E.aux_exists_lem_289 P fun v w hvw dvd => hvw (hN (by
    simpa [hg, neg_add_eq_zero, eq_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 dvd))
  have aux_sym_6674 : ∀ v, E'.g v = aux_sym_9362 _ (aux_sym_118 (N v)) := fun v => hg v ▸ red.1 v
  have off : E'.aux_sym_10349 (s₁, s₂) :=
    ⟨fun e => up h₂ (congrArg Prod.snd e), fun v => (aux_eq_lem_16584 E' (aux_sym_6674 v) s₁ s₂).trans_ne (up (h₁ v))⟩
  rw [← funext red.2.1, ← zmod_eq_lem_171 (W := A.res P) E' aux_sym_6674 hN h₂ off]
  exact aux_sym_6347 E' red off

end aux_sym_4249.AuxNs1028.AuxNs2799
