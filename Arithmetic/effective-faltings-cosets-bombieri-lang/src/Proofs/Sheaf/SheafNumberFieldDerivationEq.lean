module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.NumberField.NumberFieldDerivationNormEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5360
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956 AuxNs4790
open aux_sym_5167.AuxNs416.AuxNs5360 MvPolynomial

theorem norm_eq_of_number_field_lem_4 (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem norm_eq_of_number_field_lem_3 (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, norm_eq_of_number_field_lem_4 hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

private theorem aux_eq_lem_12001 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem aux_eq_zero_lem_891 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_eq_lem_12001 z (zero_mem _)]
  exact map_zero z.φ

private theorem aux_eq_lem_5263 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {c : K} (h : c ∈ z.A) (n : ℕ) :
    z.val (c ^ n) = z.val c ^ n := by
  rw [aux_eq_lem_12001 z (pow_mem h n), aux_eq_lem_12001 z h, ← map_pow]
  rfl

private theorem mvpoly_lem_249 {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    aux_sym_388 g (X i ^ a * X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem aux_lem_31601 {G : ℕ → ℕ} (hS : AuxNs32.AuxNs263 G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : aux_sym_9536 g y κ) (hφ : aux_sym_9536 g y φ) (hh : aux_sym_9536 g y h) (hj : aux_sym_9536 g y j)
    (h_step_1004 : φ ≠ 0) (hj0 : j ≠ 0) :
    aux_sym_9536 (G (2 * g)) y ((κ / (φ * j)) ^ d * h ^ m) := by
  let E : AuxNs1828 := ⟨K, Fin n, y, hy⟩
  have h2 : g ≤ 2 * g := by omega
  refine ((hS.2.1 E (2 * g) (Fin 4)).1 ![κ, φ, h, j] _ (fun l => ?_) ?_ :)
  · fin_cases l
    exacts [aux_sym_10705 h2 hκ, aux_sym_10705 h2 hφ, aux_sym_10705 h2 hh, aux_sym_10705 h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      mvpoly_lem_249 _ _ (by omega),
      mvpoly_lem_249 _ _ (by omega), ?_, ?_⟩
    · simp [h_step_1004, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

private theorem log_le_lem_438 {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (aux_sym_5952 : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have aux_sym_8200 : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have h_step_35628 : 0 < J := by
    rcases aux_sym_5952.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at aux_sym_8200
      exact absurd aux_sym_8200 (lt_irrefl 0)
  have h_step_24058 : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at aux_sym_8200
      exact absurd aux_sym_8200 (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have aux_sym_5417 := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' aux_sym_8200.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) h_step_24058.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at aux_sym_5417
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have aux_sym_8999 : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at h_step_24058
          exact absurd h_step_24058 (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log aux_sym_8999 hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have aux_sym_6653 : (0 : ℝ) < den := by linarith
  have h_step_50404 : 0 ≤ Real.log B := Real.log_nonneg hB
  have h_step_33835 : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have h_step_7688 : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right aux_sym_6653).1 h_step_7688
  linarith

variable {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ}

theorem norm_log_ne_zero_of_sheaf_lem (hPL : AuxNs1230) (h_step_29835 : sheafNumberFieldDerivationDef_2) {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    (hS : AuxNs32.AuxNs263 G) (h_step_13420 : numberFieldNormDef_5 G) {g : ℕ} (𝒜 : V.AuxStruct20 q s) (h𝒜 : 𝒜.AuxNs32 g)
    (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (𝒜.τ a) = if a = b then 1 else 0) {K : V.AuxNs84} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.auxDef_13528 (φ • aux_sym_245 𝒜.τ)) (hφ : aux_sym_9536 g 𝒜.τ φ) (hκ : 𝒜.aux_decl_540 g K i κ)
    (hU : ∃ x, x ∈ (𝒜.U i).1) {Y W : V.X.IdealSheafData} {c : ℚ≥0} {h j : Fin g → V.K}
    (hYW : auxDef_13720 Y c W) (hc : c.num + c.den ≤ g) (hY : sumDef_33 Y (𝒜.U i) h)
    (hW : sumDef_33 W (𝒜.U i) j) (h_step_10693 : ∀ l, aux_sym_9536 g 𝒜.τ (h l) ∧ aux_sym_9536 g 𝒜.τ (j l))
    {F : Type} [Field F] [NumberField F] (z : AuxStruct13 V.K F) (hz : auxDef_12161 (G (aux_sym_10864 G g)) 𝒜.τ z)
    (w : aux_sym_9762 F) (hb : ∀ l, w.norm (z.val (𝒜.t i l)) ≤ w.bound (aux_decl_18 (aux_sym_10864 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, aux_sym_9536 (G (aux_sym_10864 G g)) 𝒜.τ (u l)) ∧
      (aux_sym_3627 𝒜 aux_sym_1508).aux_sym_10671 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) - (c : ℝ) * Real.log (⨆ l, w.norm (z.val (h l))) +
          Real.log (⨆ l, w.norm (z.val (j l))) ≤
        Real.log (w.norm (z.val ((aux_sym_3627 𝒜 aux_sym_1508).aux_sym_10671 u))) +
          Real.log (w.bound (aux_decl_18 (G (aux_sym_10864 G g)))) := by
  obtain ⟨hm, aux_sym_7917, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have hg1 : g ≤ aux_sym_10864 G g := by have := (aux_sym_2227 hG (fun _ _ => 0) g 0).1; omega
  have h_step_2695 : G g ≤ G (aux_sym_10864 G g) := hG.1 hg1
  have h2g : G (2 * g) ≤ aux_sym_10864 G g := by
    have h1 : 2 * g ≤ G (g + 1) := by
      have h3 := hG.2 (g + 1)
      have h4 : (g + 1 + 2) * (g + 1 + 2) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
        rw [← sq]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have h2 := aux_sym_5016 hG (G (G (g + 1)))
    have h5 := hG.1 (hG.1 h1)
    show G (2 * g) ≤ G (G (G (g + 1)))
    have aux_sym_10106 : G (2 * g) ≤ G (G (g + 1)) := hG.1 h1
    omega
  have h_step_52450 : auxDef_12161 (G g) 𝒜.τ z := aux_lem_19923 h_step_2695 hz
  have h_step_47354 : g ≤ G g := (Nat.le_succ g).trans (aux_sym_5016 hG g)
  have h_step_1004 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_step_18868 : κ ≠ 0 := aux_ne_zero_lem_90 hU hκ.1
  obtain ⟨h_step_18673, -, -, h_step_34571⟩ := aux_lem_253 hG hS 𝒜.independent h_step_52450 hκ.2 h_step_18868
  obtain ⟨-, h_step_14368, h_step_45872, h_step_5731⟩ := aux_lem_253 hG hS 𝒜.independent h_step_52450 hφ h_step_1004
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := h_step_29835 k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ aux_sym_1508 K φ κ Y W c h j hU
    (𝒜.aux_sym_9165 i) aux_sym_2511 hK hκ.1 hYW hY hW
  have : Nonempty (Fin g) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have h_step_1986 : 0 < w.norm (z.val (j l₀)) :=
    hpos _ (aux_lem_253 hG hS 𝒜.independent h_step_52450 (h_step_10693 l₀).2 hl₀).2.2.2
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, aux_eq_zero_lem_891, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  obtain ⟨-, h_step_7771, h_step_53930, h_step_9721⟩ := aux_lem_253 hG hS 𝒜.independent h_step_52450 (h_step_10693 l).2 hjl
  have h_step_22019 : (⨆ l', w.norm (z.val (j l'))) = w.norm (z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (z.val (j l'))) (Set.finite_range _).bddAbove l)
  set b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num with h_step_48490
  have hbs : ∀ i', aux_sym_9536 (aux_sym_10864 G g) 𝒜.τ (b i') := fun i' =>
    aux_sym_10705 h2g (aux_lem_31601 hS 𝒜.independent (by omega) hκ.2 hφ (h_step_10693 i').1 (h_step_10693 l).2 h_step_1004 hjl)
  have aux_sym_989 : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero h_step_18868 (mul_ne_zero h_step_1004 hjl))) (pow_ne_zero _ hi₀)
  obtain ⟨u, i', hu, aux_sym_5952, hle⟩ := h_step_13420 (aux_sym_10864 G g) (aux_sym_3627 𝒜 aux_sym_1508) (aux_sym_3062 𝒜) s g c.den (𝒜.t i) b
    (of_derivation_lem_131 h𝒜 (aux_sym_2227 hG (fun _ _ => 0) g 0).1 aux_sym_1508) (of_derivation_lem_126 𝒜 aux_sym_1508 aux_sym_2511)
    (by have := h𝒜.1; omega) hg1 (by omega) (fun l' => aux_sym_10705 hg1 (h𝒜.2 i l')) hbs ⟨i₀, aux_sym_989⟩
    (fun O h_step_27837 h_step_44625 => hO l hjl O h_step_27837 h_step_44625) F z w hz hb
  refine ⟨u, hu, aux_sym_5952, ?_⟩
  have aux_sym_1977 : h i' ∈ z.A := h_step_52450 _ (aux_sym_10705 h_step_47354 (h_step_10693 i').1)
  have h_step_8698 : b i' = (κ * φ⁻¹ * (j l)⁻¹) ^ c.den * h i' ^ c.num := by
    rw [h_step_48490, div_eq_mul_inv, mul_inv, ← mul_assoc]
  have h_step_290 : κ * φ⁻¹ * (j l)⁻¹ ∈ z.A := mul_mem (mul_mem h_step_18673 h_step_14368) h_step_7771
  have hbv : z.val (b i') = (z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den * z.val (h i') ^ c.num := by
    rw [h_step_8698, aux_lem_585 z (pow_mem h_step_290 _) (pow_mem aux_sym_1977 _), aux_eq_lem_5263 z h_step_290, aux_eq_lem_5263 z aux_sym_1977,
      aux_lem_585 z (mul_mem h_step_18673 h_step_14368) h_step_7771, aux_lem_585 z h_step_18673 h_step_14368, h_step_45872, h_step_53930, div_eq_mul_inv]
  have aux_sym_9715 : w.norm (z.val (b i')) =
      (w.norm (z.val κ / z.val φ) * (w.norm (z.val (j l)))⁻¹) ^ c.den * w.norm (z.val (h i')) ^ c.num := by
    rw [hbv, (hm w ((z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den) (z.val (h i') ^ c.num)).1,
      norm_eq_of_number_field_lem_3 hPL, norm_eq_of_number_field_lem_3 hPL, (hm w (z.val κ / z.val φ) (z.val (j l))⁻¹).1,
      (hm w (z.val (j l)) (z.val (j l))).2.1]
  have hle' : 1 ≤ w.bound (aux_decl_18 (G (aux_sym_10864 G g))) *
      (w.norm (z.val (b i')) * w.norm (z.val ((aux_sym_3627 𝒜 aux_sym_1508).aux_sym_10671 u)) ^ c.den) := hle
  rw [aux_sym_9715] at hle'
  have hH : w.norm (z.val (h i')) ≤ ⨆ l', w.norm (z.val (h l')) :=
    le_ciSup (f := fun l' => w.norm (z.val (h l'))) (Set.finite_range _).bddAbove i'
  have key := log_le_lem_438 (hpos _ (div_ne_zero h_step_34571 h_step_5731)) (hpos _ h_step_9721) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (aux_sym_7917 w _ 1).1 c.den_pos hle'
  rw [h_step_22019, NNRat.cast_def]
  exact key

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5360
