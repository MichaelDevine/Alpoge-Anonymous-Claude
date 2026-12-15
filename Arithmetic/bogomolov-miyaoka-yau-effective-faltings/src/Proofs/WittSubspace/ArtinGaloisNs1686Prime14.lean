module
public import Proofs.PolynomialRings.ArtinGaloisNs1686PolynomialRingsEventually

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686
open NumberField Filter CoreArithmeticNs144 WittSubspaceNs58

namespace Local2

def primeDef_14 (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ where
  toFun := padicNormAbsPrimeDef w
  map_mul' x y := by
    cases w with
    | none => simp [padicNormAbsPrimeDef, abs_mul]
    | some q =>
      have := Fact.mk q.2
      simp [padicNormAbsPrimeDef, padicNorm.mul]
  nonneg' x := by
    cases w with
    | none => exact abs_nonneg _
    | some q =>
      have := Fact.mk q.2
      exact Rat.cast_nonneg.2 (padicNorm.nonneg x)
  eq_zero' x := by
    cases w with
    | none => simp [padicNormAbsPrimeDef]
    | some q =>
      have := Fact.mk q.2
      constructor
      · intro h
        have h' : ((padicNorm q x : ℚ) : ℝ) = 0 := h
        exact padicNorm.zero_of_padicNorm_eq_zero (p := q) (by exact_mod_cast h')
      · rintro rfl
        simp [padicNormAbsPrimeDef]
  add_le' x y := by
    cases w with
    | none => simpa [padicNormAbsPrimeDef] using abs_add_le (x : ℝ) y
    | some q =>
      have := Fact.mk q.2
      show ((padicNorm q (x + y) : ℚ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ) + ((padicNorm q y : ℚ) : ℝ)
      exact_mod_cast padicNorm.triangle_ineq x y

@[simp] theorem prime_le_lem_14 (w : Option Nat.Primes) (x : ℚ) : primeDef_14 w x = padicNormAbsPrimeDef w x := rfl

theorem prime_ne_zero_lem_26 (w : Option Nat.Primes) (x : ℚ) : 0 ≤ padicNormAbsPrimeDef w x := (primeDef_14 w).nonneg x

theorem witt_subspace_le_of_prime_lem_20 (w : Option Nat.Primes) (μ : ℝ) (hμ : 1 ≤ μ) (h2 : w = none → 2 ≤ μ) (a b : ℚ) :
    primeDef_14 w (a + b) ≤ μ * max (primeDef_14 w a) (primeDef_14 w b) := by
  have hm : 0 ≤ max (primeDef_14 w a) (primeDef_14 w b) := le_trans ((primeDef_14 w).nonneg a) (le_max_left _ _)
  cases w with
  | none =>
    have h := (primeDef_14 none).add_le a b
    have ha := le_max_left (primeDef_14 none a) (primeDef_14 none b)
    have hb := le_max_right (primeDef_14 none a) (primeDef_14 none b)
    have h_le_hyp_15306 := h2 rfl
    nlinarith
  | some q =>
    have := Fact.mk q.2
    have h : primeDef_14 (some q) (a + b) ≤ max (primeDef_14 (some q) a) (primeDef_14 (some q) b) := by
      show ((padicNorm q (a + b) : ℚ) : ℝ) ≤ max ((padicNorm q a : ℚ) : ℝ) ((padicNorm q b : ℚ) : ℝ)
      exact_mod_cast padicNorm.nonarchimedean
    nlinarith

theorem witt_subspace_le_of_prime_lem_22 {q : Nat.Primes} {x : ℚ} (h : ¬ (q : ℕ) ∣ x.den) : padicNormAbsPrimeDef (some q) x ≤ 1 := by
  have := Fact.mk q.2
  have h1 : padicNorm q x ≤ 1 := by
    rw [← Rat.num_div_den x, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h, div_one]
    exact padicNorm.of_int _
  show ((padicNorm q x : ℚ) : ℝ) ≤ 1
  exact_mod_cast h1

theorem witt_subspace_le_of_prime_lem {q : Nat.Primes} {x : ℚ} (h : 1 < padicNormAbsPrimeDef (some q) x) :
    ((q : ℕ) : ℝ) ≤ padicNormAbsPrimeDef (some q) x := by
  have := Fact.mk q.2
  have h' : (1 : ℚ) < padicNorm q x := by
    have : (1 : ℝ) < ((padicNorm q x : ℚ) : ℝ) := h
    exact_mod_cast this
  have hx : x ≠ 0 := by
    rintro rfl
    norm_num at h'
  have hq : (1 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h'
  have core_arithmetic_eq_lem_15176 : 0 < -padicValRat q x := (one_lt_zpow_iff_right₀ hq).1 h'
  have h2 := zpow_le_zpow_right₀ hq.le (show (1 : ℤ) ≤ -padicValRat q x by omega)
  rw [zpow_one, ← padicNorm.eq_zpow_of_nonzero hx] at h2
  show ((q : ℕ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ)
  exact_mod_cast h2

theorem witt_subspace_eq_zero_lem_200 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  unfold CoreArithmeticNs62.val
  rw [dif_pos z.A.zero_mem]
  exact z.φ.map_zero

theorem witt_subspace_eventually_lem_8 {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : MatrixLinearNs2800 U J F) (x y : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y) ^ 2) = (𝔸.val i x * 𝔸.val i y) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y) (x * y), 𝔸.val_mul x y] with i h1 h2
  rw [sq, h1, h2, sq]

theorem witt_subspace_eventually_lem_6 {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : MatrixLinearNs2800 U J F) (x y u : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y * u) ^ 2) = (𝔸.val i x * 𝔸.val i y * 𝔸.val i u) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y * u) (x * y * u), 𝔸.val_mul (x * y) u, 𝔸.val_mul x y] with i h1 h2 h3
  rw [sq, h1, h2, h3, sq]

theorem sum_mem_lem_276 {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) : X.MatrixLinearNs220 X.D := by
  refine ⟨X.vertical, ?_⟩
  rw [linearIndependent_iff']
  intro s g hg j hj
  have key : ∀ u : Finset (Fin X.s), (∑ i ∈ u, g i • X.D i) (X.T j) = ∑ i ∈ u, g i * X.D i (X.T j) := by
    intro u
    refine Finset.induction_on u (by simp) ?_
    intro a u ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]
  have h := key s
  rw [hg, Finset.sum_eq_single j] at h
  · simpa [X.dual] using h.symm
  · intro i _ hij
    rw [X.dual, if_neg hij, mul_zero]
  · intro hjs
    exact absurd hj hjs

theorem log_le_lem_760 {h_step_hyp_33508 h_step_hyp_45224 δ d c a e MatrixLinearNs2386 PolynomialRingsNs1928 CoreArithmeticNs4006 : ℝ} (hd : h_step_hyp_33508 = d) (hδ : 0 < δ) (h_lt_hyp_842 : 0 < d)
    (hc : 0 < c) (ha : 0 ≤ a) (he : 0 ≤ e) (hR : a * e = δ * d * c) (hle : e ≤ h_step_hyp_45224)
    (hloc : -Real.log c + MatrixLinearNs2386 ≤ PolynomialRingsNs1928 + CoreArithmeticNs4006) :
    Real.log h_step_hyp_33508 + Real.log δ ≤ Real.log h_step_hyp_45224 + (Real.log a - MatrixLinearNs2386) + PolynomialRingsNs1928 + CoreArithmeticNs4006 := by
  subst hd
  have hpos : 0 < a * e := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have matrix_linear_eq_zero_lem_1192 : 0 < e := lt_of_le_of_ne he fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' matrix_linear_eq_zero_lem_1192.ne', Real.log_mul (by positivity) hc.ne', Real.log_mul hδ.ne' h_lt_hyp_842.ne'] at h1
  have h2 := Real.log_le_log matrix_linear_eq_zero_lem_1192 hle
  linarith

theorem witt_subspace_prop_of_log_prime_lem {w : Option Nat.Primes} {P : Finset (Option Nat.Primes)} {CoreArithmeticNs646 n N : ℕ} {M μ c MatrixLinearNs2386 PolynomialRingsNs1928 CoreArithmeticNs4006 : ℝ}
    (hD0 : 0 < CoreArithmeticNs646) (hM : 2 ≤ M) (hn : n ≤ N) (hnone : none ∈ P)
    (hP : ∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ CoreArithmeticNs646) (hc : 0 < c)
    (h_mem_hyp_122 : w ∈ P → μ = M) (hμ1 : w ∉ P → μ = 1) (hc1 : 1 ≤ μ ^ n * c)
    (h_mem_hyp_772 : w ∈ P → CoreArithmeticNs4006 = N * Real.log M + Real.log CoreArithmeticNs646) (h_step_hyp_21114 : w ∉ P → CoreArithmeticNs4006 = 0)
    (hI0 : w = none → MatrixLinearNs2386 = 0) (hIq : ∀ q : Nat.Primes, w = some q → MatrixLinearNs2386 ≤ Real.log (q : ℕ)) (h_step_hyp_4904 : 0 ≤ PolynomialRingsNs1928)
    (h_zmod_eq_hyp_14 : ∀ q : Nat.Primes, w = some q → w ∉ P → PolynomialRingsNs1928 = Real.log (q : ℕ) ∨ ((q : ℕ) : ℝ) ≤ c ∨ MatrixLinearNs2386 = 0) :
    -Real.log c + MatrixLinearNs2386 ≤ PolynomialRingsNs1928 + CoreArithmeticNs4006 := by
  have prop_fld_1538 : 0 < M := by linarith
  have h_le_hyp_3986 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have h_log_le_hyp_1188 : 0 ≤ Real.log (CoreArithmeticNs646 : ℝ) := Real.log_nonneg (by exact_mod_cast hD0)
  by_cases hw : w ∈ P
  · rw [h_mem_hyp_772 hw]
    rw [h_mem_hyp_122 hw] at hc1
    have h := Real.log_le_log one_pos hc1
    rw [Real.log_one, Real.log_mul (pow_pos prop_fld_1538 _).ne' hc.ne', Real.log_pow] at h
    have hnN : (n : ℝ) * Real.log M ≤ N * Real.log M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_le_hyp_3986
    have hI : MatrixLinearNs2386 ≤ Real.log CoreArithmeticNs646 := by
      rcases w with _ | q
      · rw [hI0 rfl]
        exact h_log_le_hyp_1188
      · refine (hIq q rfl).trans (Real.log_le_log (by exact_mod_cast q.2.pos) ?_)
        exact_mod_cast Nat.le_of_dvd hD0 (hP q hw)
    linarith
  · rw [h_step_hyp_21114 hw]
    rw [hμ1 hw, one_pow, one_mul] at hc1
    have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
    rcases w with _ | q
    · exact absurd hnone hw
    · have h_step_hyp_35120 := hIq q rfl
      rcases h_zmod_eq_hyp_14 q rfl hw with h | h | h
      · linarith
      · have := Real.log_le_log (by exact_mod_cast q.2.pos) h
        linarith
      · linarith

end Local2

open Local2

theorem witt_subspace_eq_lem_718 : IsMatrixLinearEqPred1842 := by
  classical
  intro values points volume core_arithmetic_eq_lem_14346 split contDef_14 𝒮 X Φ b r t D v hΦ h_step_hyp_47926 ht hD core_arithmetic_eq_lem_15176 hvt
  obtain ⟨Δ, hΔ, hsplit⟩ := split 𝒮 X b r t D v h_step_hyp_47926 hD core_arithmetic_eq_lem_15176 hvt
  have h_step_hyp_17138 : ∀ val_fld_48 : Fin X.s → Φ, ∃ (E : Fin X.s → Derivation ℚ X.K X.K) (𝒯 : Finset (Fin b → X.K))
      (S G : Finset X.K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ artinGaloisDef_1028 X.κ t) ∧
      (abelianHeightsDef_608 X.D (fun k => (val_fld_48 k : X.K)) ≠ 0 → IsArtinGaloisPropPred130 X.κ E (fun k => (val_fld_48 k : X.K)) ∧
        (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ X.K)) ∧ ∀ σ : ArtinGaloisDefsNs6 X.K, σ.MatrixLinearNs364 G S → ∃ τ ∈ 𝒯,
          ∃ B : Fin b → Fin X.s, 1 ≤ σ.μ ^ n * σ.size (abelianHeightsDef_608 (E ∘ B) τ) ∧
            (σ.μ = 1 → (∀ j, σ.size (val_fld_48 j : X.K) = 1) →
              1 < σ.size (abelianHeightsDef_608 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)) := by
    intro val_fld_48
    by_cases h : abelianHeightsDef_608 X.D (fun k => (val_fld_48 k : X.K)) ≠ 0
    · obtain ⟨hbasis, E, hE⟩ := (core_arithmetic_eq_lem_14346 𝒮 X).1 _ h
      obtain ⟨𝒯, S, G, n, h_step_hyp_14498, hS, hσ⟩ := contDef_14 X.K X.κ X.s b _ E t hbasis hE ht
      exact ⟨E, 𝒯, S, G, n, h_step_hyp_14498, fun _ => ⟨hE, hS, hσ⟩⟩
    · exact ⟨X.D, ∅, ∅, ∅, 0, by simp, fun h' => absurd h' h⟩
  choose E 𝒯 S G n h_step_hyp_14498 h_mem_hyp_568 using h_step_hyp_17138
  have log_height_finrank_le_lem_62 : ∀ c : X.K, ∃ q : ℚ, c ∈ (⊥ : IntermediateField ℚ X.K) → algebraMap ℚ X.K q = c := by
    intro c
    by_cases hc : c ∈ (⊥ : IntermediateField ℚ X.K)
    · obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hc
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose ρ hρ using log_height_finrank_le_lem_62
  obtain ⟨WittSubspaceNs628, h_mem_hyp_4196⟩ : ∃ WittSubspaceNs628 : Finset X.K, ∀ val_fld_48, ∀ c ∈ S val_fld_48, c ∈ WittSubspaceNs628 :=
    ⟨Finset.univ.biUnion S, fun val_fld_48 c hc => Finset.mem_biUnion.2 ⟨val_fld_48, Finset.mem_univ _, hc⟩⟩
  obtain ⟨CoreArithmeticNs646, hD0, h_step_hyp_40472⟩ : ∃ CoreArithmeticNs646 : ℕ, 0 < CoreArithmeticNs646 ∧ ∀ c ∈ WittSubspaceNs628, (ρ c).den ∣ CoreArithmeticNs646 :=
    ⟨∏ c ∈ WittSubspaceNs628, (ρ c).den, Finset.prod_pos fun c _ => (ρ c).den_pos, fun c hc => Finset.dvd_prod_of_mem _ hc⟩
  obtain ⟨P, h_step_hyp_23272, hP1, hP2⟩ : ∃ P : Finset (Option Nat.Primes), none ∈ P ∧
      (∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ CoreArithmeticNs646) ∧ ∀ q : Nat.Primes, (q : ℕ) ∣ CoreArithmeticNs646 → some q ∈ P := by
    refine ⟨insert none (CoreArithmeticNs646.primeFactors.attach.image fun p => some ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩),
      Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with h | h
      · exact absurd h (Option.some_ne_none q)
      · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
        have hpq := Option.some_injective _ hp
        subst hpq
        exact Nat.dvd_of_mem_primeFactors p.2
    · intro q hq
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.2 ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, hq, hD0.ne'⟩⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨M, hM, h_ne_zero_hyp_806⟩ : ∃ M : ℝ, 2 ≤ M ∧ ∀ w ∈ P, ∀ c ∈ WittSubspaceNs628, padicNormAbsPrimeDef w (ρ c) ≤ M := by
    refine ⟨2 + ∑ w ∈ P, ∑ c ∈ WittSubspaceNs628, padicNormAbsPrimeDef w (ρ c), ?_, ?_⟩
    · have := Finset.sum_nonneg fun w (_ : w ∈ P) => Finset.sum_nonneg fun c (_ : c ∈ WittSubspaceNs628) => prime_ne_zero_lem_26 w (ρ c)
      linarith
    · intro w hw c hc
      have h1 : padicNormAbsPrimeDef w (ρ c) ≤ ∑ c' ∈ WittSubspaceNs628, padicNormAbsPrimeDef w (ρ c') :=
        Finset.single_le_sum (f := fun c' => padicNormAbsPrimeDef w (ρ c')) (fun c' _ => prime_ne_zero_lem_26 w _) hc
      have h2 : ∑ c' ∈ WittSubspaceNs628, padicNormAbsPrimeDef w (ρ c') ≤ ∑ w' ∈ P, ∑ c' ∈ WittSubspaceNs628, padicNormAbsPrimeDef w' (ρ c') :=
        Finset.single_le_sum (f := fun w' => ∑ c' ∈ WittSubspaceNs628, padicNormAbsPrimeDef w' (ρ c'))
          (fun w' _ => Finset.sum_nonneg fun c' _ => prime_ne_zero_lem_26 w' _) hw
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ val_fld_48, n val_fld_48 ≤ N :=
    ⟨∑ val_fld_48, n val_fld_48, fun val_fld_48 => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ val_fld_48)⟩
  obtain ⟨h_step_hyp_18678, h_step_hyp_28138, h_step_hyp_20118⟩ : ∃ h_step_hyp_18678 : Finset (Fin b → X.K), (∀ val_fld_48, ∀ τ ∈ 𝒯 val_fld_48, τ ∈ h_step_hyp_18678) ∧
      ∀ τ ∈ h_step_hyp_18678, ∀ a, τ a ∈ artinGaloisDef_1028 X.κ t := by
    refine ⟨Finset.univ.biUnion 𝒯, fun val_fld_48 τ h => Finset.mem_biUnion.2 ⟨val_fld_48, Finset.mem_univ _, h⟩, ?_⟩
    intro τ h a
    obtain ⟨val_fld_48, -, h'⟩ := Finset.mem_biUnion.1 h
    exact h_step_hyp_14498 val_fld_48 τ h' a
  obtain ⟨PolynomialRingsNs1066, h_diff_hyp_56, h_step_hyp_40434, h_step_hyp_45194, h_step_hyp_11264, h_cont_hyp_150⟩ : ∃ PolynomialRingsNs1066 : Finset X.K, (∀ f ∈ Φ, f ∈ PolynomialRingsNs1066) ∧ (∀ val_fld_48, ∀ g ∈ G val_fld_48, g ∈ PolynomialRingsNs1066) ∧
      (∀ val_fld_48, ∀ c ∈ S val_fld_48, c ∈ PolynomialRingsNs1066) ∧ (∀ val_fld_48, ∀ τ ∈ 𝒯 val_fld_48, ∀ a, τ a ∈ PolynomialRingsNs1066) ∧
      ∀ val_fld_48, ∀ τ ∈ 𝒯 val_fld_48, ∀ B : Fin b → Fin X.s, abelianHeightsDef_608 (E val_fld_48 ∘ B) τ ∈ PolynomialRingsNs1066 :=
    ⟨Φ ∪ Finset.univ.biUnion G ∪ Finset.univ.biUnion S ∪
        Finset.univ.biUnion (fun val_fld_48 => (𝒯 val_fld_48).biUnion fun τ => Finset.univ.image τ) ∪
        Finset.univ.biUnion (fun val_fld_48 => (𝒯 val_fld_48).biUnion fun τ =>
          Finset.univ.image fun B : Fin b → Fin X.s => abelianHeightsDef_608 (E val_fld_48 ∘ B) τ),
      fun f hf => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hf))),
      fun val_fld_48 g hg => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨val_fld_48, Finset.mem_univ _, hg⟩)))),
      fun val_fld_48 c hc => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨val_fld_48, Finset.mem_univ _, hc⟩))),
      fun val_fld_48 τ hτ a => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨val_fld_48, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩⟩)),
      fun val_fld_48 τ hτ B => Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨val_fld_48, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨B, Finset.mem_univ _, rfl⟩⟩⟩)⟩
  have hV := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨_, h_eq_hyp_7680⟩ := volume 𝒮 X Φ X.s X.D hΦ (sum_mem_lem_276 X)
  obtain ⟨_, h_eq_hyp_4322⟩ := volume 𝒮 X Φ r v hΦ core_arithmetic_eq_lem_15176
  have h_mem_hyp_2430 := points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι PolynomialRingsNs1066
  have h_eq_hyp_736 : ∀ᶠ i in 𝒮.U, ∀ val_fld_48 : Fin X.s → Φ, abelianHeightsDef_608 X.D (fun k => (val_fld_48 k : X.K)) ≠ 0 → ∀ c ∈ S val_fld_48,
      𝒮.𝔸.val i (X.ι c) = ρ c := by
    refine Filter.eventually_all.2 fun val_fld_48 => ?_
    by_cases hg : abelianHeightsDef_608 X.D (fun k => (val_fld_48 k : X.K)) ≠ 0
    · have hc : ∀ᶠ i in 𝒮.U, ∀ c ∈ S val_fld_48, 𝒮.𝔸.val i (X.ι c) = ρ c := by
        refine (Filter.eventually_all_finset _).2 fun c hc => ?_
        have h1 : X.ι (algebraMap ℚ X.K (ρ c)) = X.ι c := congrArg X.ι (hρ c ((h_mem_hyp_568 val_fld_48 hg).2.1 c hc))
        have h2 : X.ι (algebraMap ℚ X.K (ρ c)) = ((ρ c : ℚ) : 𝒮.𝔸.L) :=
          eq_ratCast (X.ι.comp (algebraMap ℚ X.K)) (ρ c)
        filter_upwards [hV.1 (ρ c)] with i hi
        rw [← h1, h2]
        exact hi.trans (Rat.cast_id (ρ c))
      filter_upwards [hc] with i hi _ using hi
    · exact Filter.Eventually.of_forall fun i h => absurd h hg
  have h_step_hyp_44362 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (X.ι Δ) ≠ 0 := hV.2.2.2.1 _ ((map_ne_zero X.ι).2 hΔ)
  have hmul : ∀ᶠ i in 𝒮.U, ∀ (val_fld_48 : Fin X.s → Φ) (B : Fin b → Fin X.s) (B' : Fin r → Fin X.s), ∀ τ ∈ 𝒯 val_fld_48,
      𝒮.𝔸.val i ((X.ι (abelianHeightsDef_608 D τ) * X.ι (abelianHeightsDef_608 v ((fun k => (val_fld_48 k : X.K)) ∘ B'))) ^ 2) =
        (𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 D τ)) * 𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 v ((fun k => (val_fld_48 k : X.K)) ∘ B')))) ^ 2 ∧
      𝒮.𝔸.val i ((X.ι Δ * X.ι (abelianHeightsDef_608 X.D fun k => (val_fld_48 k : X.K)) * X.ι (abelianHeightsDef_608 (E val_fld_48 ∘ B) τ)) ^ 2) =
        (𝒮.𝔸.val i (X.ι Δ) * 𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 X.D fun k => (val_fld_48 k : X.K))) *
          𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 (E val_fld_48 ∘ B) τ))) ^ 2 :=
    Filter.eventually_all.2 fun val_fld_48 => Filter.eventually_all.2 fun B => Filter.eventually_all.2 fun B' =>
      (Filter.eventually_all_finset _).2 fun τ _ =>
        (witt_subspace_eventually_lem_8 _ _ _).and (witt_subspace_eventually_lem_6 _ _ _ _)
  refine ⟨Δ, h_step_hyp_18678, P, N * Real.log M + Real.log CoreArithmeticNs646, hΔ, h_step_hyp_20118, ?_⟩
  filter_upwards [h_eq_hyp_7680, h_eq_hyp_4322, h_mem_hyp_2430, h_eq_hyp_736, h_step_hyp_44362, hmul] with i hi1 norm_le_lem_352 h_step_hyp_55344 h_le_hyp_7962 h_le_hyp_4972 h_le_hyp_6638
  obtain ⟨z, hz⟩ := h_step_hyp_55344
  intro w
  obtain ⟨h_step_hyp_25692, ⟨f, hf, hfne, h_nat_deg_hyp_6⟩, -⟩ := hi1.1 w
  obtain ⟨-, -, h_step_hyp_24042⟩ := norm_le_lem_352.1 w
  obtain ⟨val_fld_48, rfl⟩ : ∃ val_fld_48 : Fin X.s → Φ, (fun k => (val_fld_48 k : X.K)) = f := ⟨fun k => ⟨f k, (hf k).1⟩, rfl⟩
  obtain ⟨hE, -, hσ⟩ := h_mem_hyp_568 val_fld_48 hfne
  have hμ1 : (1 : ℝ) ≤ if w ∈ P then M else 1 := by
    split_ifs
    · linarith
    · exact le_rfl
  have h_le_hyp_15306 : w = none → (2 : ℝ) ≤ if w ∈ P then M else 1 := by
    rintro rfl
    rw [if_pos h_step_hyp_23272]
    exact hM
  have h_step_hyp_20162 : ArtinGaloisDefsNs6.MatrixLinearNs364 (ArtinGaloisDefsNs6.mk ℚ z (primeDef_14 w) (if w ∈ P then M else 1) hμ1 (witt_subspace_le_of_prime_lem_20 w _ hμ1 h_le_hyp_15306))
      (G val_fld_48) (S val_fld_48) := by
    refine ⟨fun g hg => (hz g (h_step_hyp_40434 val_fld_48 g hg)).1, fun c hc => ?_⟩
    show padicNormAbsPrimeDef w (z.val c) ≤ if w ∈ P then M else 1
    rw [(hz c (h_step_hyp_45194 val_fld_48 c hc)).2, h_le_hyp_7962 val_fld_48 hfne c hc]
    split_ifs with hw
    · exact h_ne_zero_hyp_806 w hw c (h_mem_hyp_4196 val_fld_48 c hc)
    · rcases w with _ | q
      · exact absurd h_step_hyp_23272 hw
      · exact witt_subspace_le_of_prime_lem_22 fun hq => hw (hP2 q (Nat.dvd_trans hq (h_step_hyp_40472 c (h_mem_hyp_4196 val_fld_48 c hc))))
  obtain ⟨τ, hτ, B, hc1, norm_le_lem_26⟩ := hσ _ h_step_hyp_20162
  simp only [ArtinGaloisDefsNs6.size] at hc1 norm_le_lem_26
  have h_le_hyp_15204 : abelianHeightsDef_608 (E val_fld_48 ∘ B) τ ≠ 0 := by
    intro h0
    rw [h0, witt_subspace_eq_zero_lem_200, map_zero, mul_zero] at hc1
    exact absurd hc1 (by norm_num)
  rw [(hz _ (h_cont_hyp_150 val_fld_48 τ hτ B)).2] at hc1 norm_le_lem_26
  simp only [prime_le_lem_14] at hc1 norm_le_lem_26
  have hc0 : 0 < padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 (E val_fld_48 ∘ B) τ))) :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos hc1) (pow_nonneg (zero_le_one.trans hμ1) _)
  have h_inj_hyp_308 : Function.Injective B := by
    intro a a' prop_fld_1970
    by_contra coeff_ne_zero_of_val_lem
    apply h_le_hyp_15204
    unfold abelianHeightsDef_608
    exact Matrix.det_zero_of_row_eq coeff_ne_zero_of_val_lem (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, prop_fld_1970])
  obtain ⟨B', hB'⟩ := hsplit _ (E val_fld_48) hE B h_inj_hyp_308
  have coreArithmeticDef_2274 := hB' τ (h_step_hyp_14498 val_fld_48 τ hτ)
  have h_step_hyp_32778 : abelianHeightsDef_608 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at coreArithmeticDef_2274
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) h_le_hyp_15204) coreArithmeticDef_2274.symm
  have h_eq_hyp_9036 := congrArg X.ι coreArithmeticDef_2274
  simp only [map_pow, map_mul] at h_eq_hyp_9036
  have hR := congrArg (fun x => primeDef_14 w (𝒮.𝔸.val i x)) h_eq_hyp_9036
  rw [(h_le_hyp_6638 val_fld_48 B B' τ hτ).1, (h_le_hyp_6638 val_fld_48 B B' τ hτ).2, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg ((primeDef_14 w).nonneg _) ((primeDef_14 w).nonneg _))
    (mul_nonneg (mul_nonneg ((primeDef_14 w).nonneg _) ((primeDef_14 w).nonneg _)) ((primeDef_14 w).nonneg _))).1 hR
  simp only [prime_le_lem_14] at hR'
  refine ⟨τ, h_step_hyp_28138 val_fld_48 τ hτ, h_step_hyp_32778, ?_⟩
  refine log_le_lem_760 h_nat_deg_hyp_6 (by simpa using (primeDef_14 w).pos h_le_hyp_4972) (h_nat_deg_hyp_6 ▸ h_step_hyp_25692) hc0 (prime_ne_zero_lem_26 _ _)
    (prime_ne_zero_lem_26 _ _) hR' (h_step_hyp_24042 _ fun k => hf (B' k)) ?_
  refine witt_subspace_prop_of_log_prime_lem (μ := if w ∈ P then M else 1) hD0 hM (hN val_fld_48) h_step_hyp_23272 hP1 hc0 (fun hw => if_pos hw)
    (fun hw => if_neg hw) hc1 (fun hw => if_pos hw) (fun hw => if_neg hw) ?_ ?_ ?_ ?_
  · rintro rfl
    rfl
  · rintro q rfl
    simp only [Option.elim_some]
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  · rcases w with _ | q
    · exact le_rfl
    · simp only [Option.elim_some]
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
      · exact le_rfl
  · rintro q rfl hw
    by_cases h_ne_zero_hyp_1862 : q ∈ 𝒮.E i
    · left
      simp only [Option.elim_some]
      rw [if_pos h_ne_zero_hyp_1862]
    · right
      have hunit : ∀ j, padicNormAbsPrimeDef (some q) (z.val (val_fld_48 j : X.K)) = 1 := fun j => by
        rw [(hz _ (h_diff_hyp_56 _ (hf j).1)).2]
        exact (hf j).2 q rfl h_ne_zero_hyp_1862
      rcases norm_le_lem_26 (if_neg hw) hunit with h | h
      · left
        exact witt_subspace_le_of_prime_lem h
      · right
        simp only [Option.elim_some]
        refine if_neg ?_
        push_neg
        intro k
        rw [← (hz _ (h_step_hyp_11264 val_fld_48 τ hτ k)).2]
        exact h k

end Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686
