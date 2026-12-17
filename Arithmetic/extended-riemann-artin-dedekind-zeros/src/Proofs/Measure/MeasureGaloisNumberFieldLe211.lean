module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
import Proofs.Galois.GaloisNumberFieldDistLe8
import Proofs.Galois.GaloisNumberFieldDist

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L}

private theorem aux_le_lem_402 {a a' b b' D aux_sym_10287 Dc α γ M : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (h_step_51803 : 0 ≤ aux_sym_10287) (h_step_3241 : 0 ≤ Dc) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hab : |a - b| ≤ α) (hab' : |a' - b'| ≤ α)
    (h1 : aux_sym_10287 ≤ D) (h2 : D ≤ aux_sym_10287 + γ) (h3 : |aux_sym_10287 - Dc| ≤ 2 * α) (hM : a ≤ M) (hM' : a' ≤ M) (h_step_21353 : aux_sym_10287 ≤ a + a') :
    |(a ^ 2 + a' ^ 2 - D ^ 2) / 2 - (b ^ 2 + b' ^ 2 - Dc ^ 2) / 2| ≤ (α + γ) * (10 * M + 10 * α + 10 * γ) := by
  obtain ⟨h_step_45814, h_step_21922⟩ := abs_le.mp hab
  obtain ⟨h_step_42926, h_step_33140⟩ := abs_le.mp hab'
  obtain ⟨h31, h32⟩ := abs_le.mp h3
  have aux_sym_7333 : 0 ≤ M := le_trans ha hM
  have e1 : |a ^ 2 - b ^ 2| ≤ α * (2 * M + α) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
    exact mul_le_mul hab (by linarith) (by linarith) hα
  have e2 : |a' ^ 2 - b' ^ 2| ≤ α * (2 * M + α) := by
    rw [show a' ^ 2 - b' ^ 2 = (a' - b') * (a' + b') by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ a' + b')]
    exact mul_le_mul hab' (by linarith) (by linarith) hα
  have aux_sym_7858 : |D ^ 2 - Dc ^ 2| ≤ (2 * α + γ) * (4 * M + 2 * α + γ) := by
    rw [show D ^ 2 - Dc ^ 2 = (D - Dc) * (D + Dc) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ D + Dc)]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨h_step_19138, h_step_46467⟩ := abs_le.mp e1
  obtain ⟨aux_sym_2964, h_step_45669⟩ := abs_le.mp e2
  obtain ⟨h_step_32287, h_step_48844⟩ := abs_le.mp aux_sym_7858
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hα aux_sym_7333, mul_nonneg hα hα, mul_nonneg hα hγ, mul_nonneg hγ aux_sym_7333,
    mul_nonneg hγ hγ]

private theorem eq_zero_of_nnreal_lem_42 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (sd : AuxStruct286) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (hH : H Z ≤ sd.T ^ 2) {s : ℝ≥0} (hs : s ≤ 1) :
    (s • aux_sym_9505 w.W Z).aux_sym_181 = 0 ∧
      w.aux_sym_49 (s • aux_sym_9505 w.W Z) (10 * (sd.T / sd.e)) (w.aux_sym_9065 * (sd.T + 1)) (sd.e * sd.T) ∧
      aux_sym_2804 (s • aux_sym_9505 w.W Z) ≤ sd.T := by
  have he := sd.aux_sym_1729
  have hT : 100 ≤ sd.T := sd.aux_sym_5686
  have h_step_14050 : sd.e ≤ 1 / sd.T := sd.aux_sym_2272
  have h_step_26057 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_step_14050; linarith
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hA := aux_sym_9833.Field.AuxNs305.aux_lem_15272 w aux_sym_5944 (N := sd.T) (e := sd.e * sd.T) (by linarith) (mul_pos he (by linarith)) h_step_26057 hH
  have hR : 10 * sd.T ^ 2 / (sd.e * sd.T) = 10 * (sd.T / sd.e) := by
    have he0 : sd.e ≠ 0 := he.ne'
    have aux_sym_4786 : sd.T ≠ 0 := by linarith
    field_simp
  rw [hR] at hA
  have aux_sym_10160 : 0 ≤ w.aux_sym_9065 := le_trans (Nat.cast_nonneg _) w.card_le_lem_138
  have hsA := aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.smul w hA s
  have hF0 : (aux_sym_9505 w.W Z).aux_sym_181 = 0 := (w.W.aux_eq_zero_lem_665 (aux_lem_15041 aux_sym_5944)).1
  have hn : aux_sym_2804 (aux_sym_9505 w.W Z) ≤ sd.T := by
    have h2 := aux_eq_lem_12804 (W := w.W) aux_sym_5944
    have h0 := aux_sym_6881 (aux_sym_9505 w.W Z)
    nlinarith
  refine ⟨by rw [aux_sym_6440.aux_sym_1080, hF0, mul_zero], ?_, ?_⟩
  · refine aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.mono w hsA ?_ ?_ ?_
    · exact mul_le_of_le_one_left (by have := div_pos (by linarith : (0 : ℝ) < sd.T) he; linarith) hs'
    · exact mul_le_of_le_one_left (mul_nonneg aux_sym_10160 (by linarith)) hs'
    · exact mul_le_of_le_one_left (mul_nonneg he.le (by linarith)) hs'
  · rw [aux_eq_lem_14871]
    calc (s : ℝ) * aux_sym_2804 (aux_sym_9505 w.W Z) ≤ 1 * sd.T := mul_le_mul hs' hn (aux_sym_6881 _) (by norm_num)
      _ = sd.T := one_mul _

private theorem aux_le_lem_658 {e T N : ℝ} (he : 0 < e) (hT : 100 ≤ T) (h_step_26057 : e * T ≤ 1) (aux_sym_6804 : 0 ≤ N) :
    (4 * e + 2 * (e * T) + (5 * e + 4 * (e * T))) *
      (10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T))) ≤ e * T ^ 3 * (N + 1) := by
  have h_step_52904 : 0 ≤ e * T := mul_nonneg he.le (by linarith)
  have hαγ : 4 * e + 2 * (e * T) + (5 * e + 4 * (e * T)) ≤ 7 * (e * T) := by
    have : 9 * e ≤ e * T := by nlinarith
    linarith
  have he1 : 100 * e ≤ 1 := by nlinarith
  have h_step_37502 : N ≤ T * N := by nlinarith
  have h_step_4526 : 0 ≤ T * N := mul_nonneg (by linarith) aux_sym_6804
  have hM : 10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T)) ≤ 11 * T * (N + 1) := by
    have : 11 * T * (N + 1) = 11 * (T * N) + 11 * T := by ring
    rw [this]
    linarith
  have hq : 0 ≤ e * T ^ 2 * (N + 1) := mul_nonneg (mul_nonneg he.le (sq_nonneg _)) (by linarith)
  calc _ ≤ 7 * (e * T) * (11 * T * (N + 1)) := mul_le_mul hαγ hM (by linarith) (by linarith)
    _ = 77 * (e * T ^ 2 * (N + 1)) := by ring
    _ ≤ T * (e * T ^ 2 * (N + 1)) := mul_le_mul_of_nonneg_right (by linarith) hq
    _ = e * T ^ 3 * (N + 1) := by ring

private theorem dist_le_lem_33 {X : Type} [PseudoMetricSpace X] (p₁ p₂ p₃ p₄ p₅ p₆ : X) :
    dist p₁ p₆ ≤ dist p₁ p₂ + dist p₂ p₃ + dist p₃ p₄ + dist p₄ p₅ + dist p₅ p₆ := by
  have h1 := dist_triangle4 p₁ p₂ p₃ p₄
  have h2 := dist_triangle4 p₁ p₄ p₅ p₆
  linarith

private theorem alg_hom_zmod_le_of_nnreal_lem_2 {sd : AuxStruct286} (hc : w.aux_sym_9065 ≤ sd.T) (aux_sym_7472 : w.AuxStruct101 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → aux_sym_1797 → 𝓞 L} {V' : ν' → aux_sym_1797 → 𝓞 L} {x x' : w.W.M.F} (hx : w.AuxNs6522 sd a V x)
    (hx' : w.AuxNs6522 sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : aux_sym_1797 → Δ} {Z' : aux_sym_1797 → Δ'}
    (aux_sym_5944 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_step_47210 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) :
    ∃ P ∈ sd.ω.S,
      (∀ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sd.n), w.algHomZmodDef_5 P sd.n sd.τ E V →
        dist (w.aux_sym_27 P x) (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ≤ sd.e) ∧
      (∀ E' : ν' × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sd.n), w.algHomZmodDef_5 P sd.n sd.τ E' V' →
        dist (w.aux_sym_27 P x') (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ≤ sd.e) ∧
      dist (w.aux_sym_27 P (x ⊞₂ s • aux_sym_9505 w.W Z)) (w.aux_sym_27 P x ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z)) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (w.aux_sym_27 P (x' ⊞₂ s' • aux_sym_9505 w.W Z')) (w.aux_sym_27 P x' ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z')) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (x ⊞₂ s • aux_sym_9505 w.W Z) (x' ⊞₂ s' • aux_sym_9505 w.W Z') ≤
        dist (w.aux_sym_27 P (x ⊞₂ s • aux_sym_9505 w.W Z)) (w.aux_sym_27 P (x' ⊞₂ s' • aux_sym_9505 w.W Z')) + 5 * sd.e + 4 * (sd.e * sd.T) := by
  obtain ⟨-, hxA, h_step_42628⟩ := hx
  obtain ⟨-, h_step_44455, h_step_23264⟩ := hx'
  obtain ⟨aux_sym_706, hfA, -⟩ := eq_zero_of_nnreal_lem_42 w sd aux_sym_5944 hH hs
  obtain ⟨h_step_14599, h_step_34885, -⟩ := eq_zero_of_nnreal_lem_42 w sd hZ' h_step_47210 hs'
  have he := sd.aux_sym_1729
  have hT : 100 ≤ sd.T := sd.aux_sym_5686
  have h_step_41943 : sd.T ≤ sd.G := sd.aux_sym_10381
  have h_step_14050 : sd.e ≤ 1 / sd.T := sd.aux_sym_2272
  have h_step_26057 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_step_14050; linarith
  have aux_sym_10160 : 0 ≤ w.aux_sym_9065 := le_trans (Nat.cast_nonneg _) w.card_le_lem_138
  have hR1 : 1 ≤ 10 * (sd.T / sd.e) := by
    have : 1 ≤ sd.T / sd.e := by rw [le_div_iff₀ he]; nlinarith
    linarith
  have h_step_50592 : 10 * (sd.T / sd.e) ≤ 10 * (sd.G / sd.e) := by
    have := (div_le_div_iff_of_pos_right he).2 h_step_41943
    linarith
  have h_step_11595 : 0 ≤ w.aux_sym_9065 * (sd.T + 1) := mul_nonneg aux_sym_10160 (by linarith)
  have hBf : w.aux_sym_9065 * (sd.T + 1) ≤ 3000 * w.aux_sym_9065 * sd.G := by
    nlinarith [mul_le_mul_of_nonneg_left (show sd.T + 1 ≤ 3000 * sd.G by linarith) aux_sym_10160]
  have hB := aux_sym_10207.AuxNs205.GaloisNumberFieldNs60.dist_le_lem_282 w sd aux_sym_7472 hc hxA h_step_44455 aux_sym_706 h_step_14599 hfA h_step_34885 hR1 h_step_50592 h_step_11595 hBf
  obtain ⟨P, hP, ⟨h1, h2⟩, h3, h4, h5⟩ :=
    AuxNs26.AuxNs6603.exists sd.ω (AuxNs26.AuxNs6603.aux_decl_400 sd.ω (AuxNs26.AuxNs6603.aux_decl_400 sd.ω h_step_42628 h_step_23264) hB) (by norm_num)
  refine ⟨P, hP, h1, h2, ?_, ?_, h5⟩
  · rw [← w.aux_sym_925 P s (aux_sym_9505 w.W Z)]
    exact h3
  · rw [← w.aux_sym_925 P s' (aux_sym_9505 w.W Z')]
    exact h4

theorem dist_le_of_alg_hom_zmod_lem {sd : AuxStruct286} (hc : w.aux_sym_9065 ≤ sd.T) (aux_sym_7472 : w.AuxStruct101 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → aux_sym_1797 → 𝓞 L} {V' : ν' → aux_sym_1797 → 𝓞 L} {x x' : w.W.M.F} (hx : w.AuxNs6522 sd a V x)
    (hx' : w.AuxNs6522 sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : aux_sym_1797 → Δ} {Z' : aux_sym_1797 → Δ'}
    (aux_sym_5944 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_step_47210 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {η : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sd.n)), w.algHomZmodDef_5 P sd.n sd.τ E V ∧
        w.algHomZmodDef_5 P sd.n sd.τ E' V' ∧
        dist ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z))
          ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z')) ≤ η) :
    dist (x ⊞₂ s • aux_sym_9505 w.W Z) (x' ⊞₂ s' • aux_sym_9505 w.W Z') ≤ η + sd.e * sd.T ^ 2 := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := alg_hom_zmod_le_of_nnreal_lem_2 hc aux_sym_7472 hx hx' aux_sym_5944 hZ' hH h_step_47210 hs hs'
  obtain ⟨E, E', hE, h_step_42058, hη⟩ := h P hP
  have aux_sym_8407 : dist (w.aux_sym_27 P x ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z)) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z)) ≤ sd.e := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h1 E hE
  have aux_sym_6691 : dist (w.aux_sym_27 P x' ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z')) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z')) ≤ sd.e := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2 E' h_step_42058
  rw [dist_comm] at aux_sym_6691 h4
  have t := dist_le_lem_33 (w.aux_sym_27 P (x ⊞₂ s • aux_sym_9505 w.W Z)) (w.aux_sym_27 P x ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z))
    ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z)) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z'))
    (w.aux_sym_27 P x' ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z')) (w.aux_sym_27 P (x' ⊞₂ s' • aux_sym_9505 w.W Z'))
  have he := sd.aux_sym_1729
  have hT : 100 ≤ sd.T := sd.aux_sym_5686
  have hk : 13 * sd.e + 8 * (sd.e * sd.T) ≤ sd.e * sd.T ^ 2 := by
    have : 13 + 8 * sd.T ≤ sd.T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this he.le]
  have s1 := t.trans (add_le_add (add_le_add (add_le_add (add_le_add h3 aux_sym_8407) hη) aux_sym_6691) h4)
  linarith

theorem le_of_alg_hom_zmod_lem {sd : AuxStruct286} (hc : w.aux_sym_9065 ≤ sd.T) (aux_sym_7472 : w.AuxStruct101 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → aux_sym_1797 → 𝓞 L} {V' : ν' → aux_sym_1797 → 𝓞 L} {x x' : w.W.M.F} (hx : w.AuxNs6522 sd a V x)
    (hx' : w.AuxNs6522 sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : aux_sym_1797 → Δ} {Z' : aux_sym_1797 → Δ'}
    (aux_sym_5944 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_step_47210 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {N : ℝ} (hN : aux_sym_2804 x ≤ N) (hN' : aux_sym_2804 x' ≤ N) {η₁ η₂ : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sd.n)), w.algHomZmodDef_5 P sd.n sd.τ E V ∧
        w.algHomZmodDef_5 P sd.n sd.τ E' V' ∧
        η₁ ≤ aux_sym_6129 ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z))
          ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z')) ∧
        aux_sym_6129 ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z))
          ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z')) ≤ η₂) :
    η₁ - sd.e * sd.T ^ 3 * (N + 1) ≤ aux_sym_6129 (x ⊞₂ s • aux_sym_9505 w.W Z) (x' ⊞₂ s' • aux_sym_9505 w.W Z') ∧
      aux_sym_6129 (x ⊞₂ s • aux_sym_9505 w.W Z) (x' ⊞₂ s' • aux_sym_9505 w.W Z') ≤ η₂ + sd.e * sd.T ^ 3 * (N + 1) := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := alg_hom_zmod_le_of_nnreal_lem_2 hc aux_sym_7472 hx hx' aux_sym_5944 hZ' hH h_step_47210 hs hs'
  obtain ⟨E, E', hE, h_step_42058, hη₁, hη₂⟩ := h P hP
  have hSp : P ∈ w.aux_sym_5458 := aux_sym_7472 hP
  have he := sd.aux_sym_1729
  have hT : 100 ≤ sd.T := sd.aux_sym_5686
  have h_step_14050 : sd.e ≤ 1 / sd.T := sd.aux_sym_2272
  have h_step_26057 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_step_14050; linarith
  have aux_sym_6804 : 0 ≤ N := le_trans (aux_sym_6881 x) hN
  have h_step_52904 : 0 ≤ sd.e * sd.T := mul_nonneg he.le (by linarith)
  have aux_sym_8407 : dist (w.aux_sym_27 P (x ⊞₂ s • aux_sym_9505 w.W Z)) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z)) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.aux_sym_27 P x ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z)) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z)) ≤ sd.e := by
      refine (dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h1 E hE
    linarith [dist_triangle (w.aux_sym_27 P (x ⊞₂ s • aux_sym_9505 w.W Z)) (w.aux_sym_27 P x ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z)) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z))]
  have aux_sym_6691 : dist (w.aux_sym_27 P (x' ⊞₂ s' • aux_sym_9505 w.W Z')) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z')) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.aux_sym_27 P x' ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z')) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z')) ≤ sd.e := by
      refine (dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2 E' h_step_42058
    linarith [dist_triangle (w.aux_sym_27 P (x' ⊞₂ s' • aux_sym_9505 w.W Z')) (w.aux_sym_27 P x' ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z')) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z'))]
  have hf := (eq_zero_of_nnreal_lem_42 w sd aux_sym_5944 hH hs).2.2
  have hf' := (eq_zero_of_nnreal_lem_42 w sd hZ' h_step_47210 hs').2.2
  have n1 : aux_sym_2804 (x ⊞₂ s • aux_sym_9505 w.W Z) ≤ N + sd.T := by
    have hd := dist_lem_19 x (s • aux_sym_9505 w.W Z) 0 0
    rw [aux_sym_4274] at hd
    exact hd.trans (add_le_add hN hf)
  have aux_sym_6544 : aux_sym_2804 (x' ⊞₂ s' • aux_sym_9505 w.W Z') ≤ N + sd.T := by
    have hd := dist_lem_19 x' (s' • aux_sym_9505 w.W Z') 0 0
    rw [aux_sym_4274] at hd
    exact hd.trans (add_le_add hN' hf')
  have r1 := (w.aux_eq_lem_16468 hSp (x ⊞₂ s • aux_sym_9505 w.W Z)).2
  have r2 := (w.aux_eq_lem_16468 hSp (x' ⊞₂ s' • aux_sym_9505 w.W Z')).2
  have hab : |aux_sym_2804 (x ⊞₂ s • aux_sym_9505 w.W Z) - aux_sym_2804 ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r1]
    exact (abs_dist_sub_le _ _ 0).trans aux_sym_8407
  have hab' : |aux_sym_2804 (x' ⊞₂ s' • aux_sym_9505 w.W Z') - aux_sym_2804 ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z'))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r2]
    exact (abs_dist_sub_le _ _ 0).trans aux_sym_6691
  have h_step_56180 : |dist (w.aux_sym_27 P (x ⊞₂ s • aux_sym_9505 w.W Z)) (w.aux_sym_27 P (x' ⊞₂ s' • aux_sym_9505 w.W Z')) - dist ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z)) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z'))| ≤
      2 * (4 * sd.e + 2 * (sd.e * sd.T)) := by
    have h_step_12493 := dist_dist_dist_le (w.aux_sym_27 P (x ⊞₂ s • aux_sym_9505 w.W Z)) (w.aux_sym_27 P (x' ⊞₂ s' • aux_sym_9505 w.W Z')) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z)) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z'))
    rw [Real.dist_eq] at h_step_12493
    exact h_step_12493.trans ((add_le_add aux_sym_8407 aux_sym_6691).trans (le_of_eq (by ring)))
  have h_step_21353 : dist (w.aux_sym_27 P (x ⊞₂ s • aux_sym_9505 w.W Z)) (w.aux_sym_27 P (x' ⊞₂ s' • aux_sym_9505 w.W Z')) ≤
      aux_sym_2804 (x ⊞₂ s • aux_sym_9505 w.W Z) + aux_sym_2804 (x' ⊞₂ s' • aux_sym_9505 w.W Z') := by
    rw [← r1, ← r2]
    have := dist_triangle (w.aux_sym_27 P (x ⊞₂ s • aux_sym_9505 w.W Z)) 0 (w.aux_sym_27 P (x' ⊞₂ s' • aux_sym_9505 w.W Z'))
    rw [dist_comm (0 : (w.A.res P).M.F)] at this
    exact this
  have key := aux_le_lem_402 (α := 4 * sd.e + 2 * (sd.e * sd.T)) (γ := 5 * sd.e + 4 * (sd.e * sd.T))
    (aux_sym_6881 _) (aux_sym_6881 _) (aux_sym_6881 _) (aux_sym_6881 _) dist_nonneg dist_nonneg
    (by linarith) (by linarith) hab hab' (w.dist_le_lem_156 P _ _) (h5.trans (le_of_eq (by ring))) h_step_56180 n1 aux_sym_6544 h_step_21353
  change |aux_sym_6129 (x ⊞₂ s • aux_sym_9505 w.W Z) (x' ⊞₂ s' • aux_sym_9505 w.W Z') - aux_sym_6129 ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a i) (E i)) ⊞₂ s • w.aux_sym_27 P (aux_sym_9505 w.W Z)) ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sd.n (a' i) (E' i)) ⊞₂ s' • w.aux_sym_27 P (aux_sym_9505 w.W Z'))| ≤ _ at key
  have hK := aux_le_lem_658 he hT h_step_26057 aux_sym_6804
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := abs_le.mp (key.trans hK)
  constructor <;> linarith

end aux_sym_10207.AuxNs205
