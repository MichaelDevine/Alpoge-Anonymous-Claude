import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Proofs.WittSubspace.WittSubspaceIntegersNsIntegersLogLe1324Part2
import Proofs.WittSubspace.PolynomialRingsNormsNs2NormsPolynomialRingsLt

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Arithmetic2.V.WittSubspaceNs60 Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs Arithmetic2.V.WittSubspaceNs60.WittSubspaceIntegersNs
open Arithmetic2.V.EffectiveForm
open Fintype (card)

private theorem witt_subspace_prop_lem_498 {σ F : Type} [Field F] [NumberField F] {κ : ℕ} {R R' : ℝ}
    {y : σ → 𝓞 F} (h : WittSubspaceNs612.WittSubspaceNs60.IsMvpolyPolyCoeffExistsPred24 κ R y) (hR : R ≤ R') :
        WittSubspaceNs612.WittSubspaceNs60.IsMvpolyPolyCoeffExistsPred24 κ R' y := by
  obtain ⟨H, h0, hh, hc, he⟩ := h
  exact ⟨H, h0, hh, fun a => (hc a).trans hR, he⟩

set_option maxHeartbeats 700000 in
theorem witt_subspace_prop_of_mvpoly_poly_lem_184 (finrank_lt_lem_48 : WittSubspaceNs612.WittSubspaceNs60.InfPlaceIdealNormIdealStruct20) {G : ℕ → ℕ}
    (hG : ∀ b, b < G b) (wide : MvpolyPolyCoeffStruct18 G) (algebra : WittSubspaceNs86.IsMvpolyPolyPrimeExistsPred60 G)
    (short : WittSubspaceNs86.IsFinrankMatrixLogExistsPred4 G)
    (bound : WittSubspaceNs86.MvpolyPolyCoeffStruct52 G) {γ α β σ : Type} [Fintype α] [Fintype β]
    [Finite σ] [DecidableEq σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {n k d a a' κ E g ArtinGaloisNs2926 W₀ MatrixLinearNs1132 T A K₁ k' : ℕ} {Γ : ℕ → ℕ} {r r₁ ρ : ℝ}
    [Fintype (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)] (hn : 0 < n) (hg1 : 1 ≤ g)
    (h_mem_hyp_4078 : a + E ≤ g) (hκ : κ ≤ g)
    (hden : Bounded2 g den) (hnum : ∀ l, Bounded2 g (num l)) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h_eq_hyp_2206 : r ≤ r₁) (h_le_hyp_2696 : (short d (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)).choose ≤ ArtinGaloisNs2926)
    (h_step_hyp_49882 : W₀ = κ * k + ArtinGaloisNs2926 + 2)
    (h_mem_hyp_3346 : MatrixLinearNs1132 = G g * (k + 1) + 2 * d) (hT : T = k + a * k + (d + 1 + E) * MatrixLinearNs1132 + 2 * W₀)
    (hA : A = (algebra d g n k a a' κ E hn).choose * T + 1 + a' * W₀ + d * a' * W₀)
    (hΓ : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j)
    (hK₁ : K₁ = k + d * (2 * MatrixLinearNs1132 + W₀ +
      Fintype.card (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) * W₀ +
      (Fintype.card (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)).factorial))
    (hk' : G (d + g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) + k + 2 + T +
      ∑ j ∈ Finset.range d, Γ j + G (g + 1) + K₁ ≤ k') (h_lt_hyp_1530 : 0 < k')
    (h_lt_hyp_894 : 0 < ρ) (h_le_hyp_10326 : ρ ≤ 1) (h_step_hyp_47754 : ρ ≤ r / (4 * (ArtinGaloisNs2926 + 1)))
    (h_step_hyp_31890 : ρ ≤ 1 / (8 * E * d ^ 2 + 1))
    (h_le_hyp_12874 : ρ ≤ (wide d
      (WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ))
      (β ⊕ Bool ⊕ (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) ×
          (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)) n (d + 1) k' hn h_lt_hyp_1530).choose /
      (G (g + 1) + 1)) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      WittSubspaceNs612.WittSubspaceNs60.PolynomialRingsNs2298 den num k ρ J c z τ M → 0 ≤ γ' →
      (d * γ' + 1) * J ≤ a * Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (.inl u))) →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∀ s : 𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
        WittSubspaceNs940.coeffDef_18 p _ n (β := β) (WittSubspaceNs612.WittSubspaceNs60.specialize (s ∘ c) den) ≠ 0 →
        WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs468 p _ n (WittSubspaceNs612.WittSubspaceNs60.specialize (s ∘ c) den)
            (fun l => WittSubspaceNs612.WittSubspaceNs60.specialize (s ∘ c) (num l)) e u τ γ' a
          a' κ E k) →
      WittSubspaceNs612.WittSubspaceNs60.IsMvpolyPolyCoeffExistsPred24 κ (r₁ * J) fun i => z (.inl (e i)) := by
  intro F _ _ hd J γ' c z τ M matrix_linear_exists_lem_288 hγ' hu hK
  have := Fintype.ofFinite σ
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := WittSubspaceNs612.WittSubspaceNs60.finrank_lt_lem_84
  obtain ⟨h_step_hyp_60964, hN₀⟩ := bound γ α den g hden
  have hbq :=
      fun q => bound γ (WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β
          (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ))
    (mvpolyPolyAbsDef_70 den num e u a E Subtype.val q) (g + 1)
    (WittSubspaceNs86.PolynomialRingsNormsNs2.polynomial_rings_prop_of_mvpoly_poly_lem_688 den num e u Subtype.val hg1 h_mem_hyp_4078 hκ
        (fun b => b.2) hden hnum q)
  obtain ⟨-, hc₀⟩ := (algebra d g n k a a' κ E hn).choose_spec
  generalize (algebra d g n k a a' κ E hn).choose = c₀ at hA hc₀
  obtain ⟨-, hC⟩ := (short d (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)).choose_spec
  generalize (short d (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)).choose = LinearRecurrenceNs138 at h_le_hyp_2696 hC
  obtain ⟨h_eq_hyp_8320, h_mem_hyp_874⟩ :=
    (wide d (WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ))
      (β ⊕ Bool ⊕ (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) ×
          (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)) n (d + 1) k' hn h_lt_hyp_1530).choose_spec
  generalize (wide d (WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ))
    (β ⊕ Bool ⊕ (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) ×
        (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)) n (d + 1) k' hn h_lt_hyp_1530).choose = ρ'
    at h_le_hyp_12874 h_eq_hyp_8320 h_mem_hyp_874
  classical
  have h_lt_hyp_2194 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_eq_hyp_8320) (by positivity)
  generalize hN₂ : G (g + 1) = N₂ at hbq hk' h_le_hyp_12874
  have hgk : g + 1 ≤ k' := by have := hG (g + 1); omega
  set m := Fintype.card (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) with hm
  by_contra h_step_hyp_55082
  have h_le_hyp_15032 : 1 ≤ discrLogAbsDef_6 F := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1
  have h_le_hyp_4602 : 1 ≤ ρ * J := h_le_hyp_15032.trans matrix_linear_exists_lem_288.discr
  have h_lt_hyp_1466 : 0 < J := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h h_lt_hyp_894.le
    linarith
  have h_le_hyp_3452 : ρ * J ≤ J := mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_10326
  have hJ1 : 1 ≤ J := h_le_hyp_4602.trans h_le_hyp_3452
  have h_le_hyp_554 : discrLogAbsDef_6 F ≤ J := matrix_linear_exists_lem_288.discr.trans h_le_hyp_3452
  have sumDef_264 : ¬ WittSubspaceNs612.WittSubspaceNs60.IsMvpolyPolyCoeffExistsPred24 κ (r * J) fun i => z (.inl (e i)) := fun h =>
    h_step_hyp_55082 (witt_subspace_prop_lem_498 h (mul_le_mul_of_nonneg_right h_eq_hyp_2206 h_lt_hyp_1466.le))
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_le_hyp_2560 : k ≤ k' := by omega
  have h_le_hyp_10986 : (2 : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 ≤ k')
  have matrix_linear_eq_lem_8390 : ∀ l, logHeightFinrankDef_2 (z l) ≤ k * J := fun l =>
    (matrix_linear_exists_lem_288.size l).1.trans (mul_le_mul_of_nonneg_right (matrix_linear_exists_lem_288.size l).2 h_lt_hyp_1466.le)
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l => le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 (z l)).trans (matrix_linear_exists_lem_288.size l).1) h_lt_hyp_1466
  set D : 𝓞 F := mvpolyPolyDef_56 c (z ∘ Sum.inl) den with hD
  have h_step_hyp_19788 : eval (z ∘ Sum.inl) (WittSubspaceNs612.WittSubspaceNs60.specialize c den) = D := polynomial_rings_eq_of_mvpoly_poly_lem_184 c _ den
  have hD0 : D ≠ 0 := matrix_linear_exists_lem_288.artin_galois_ne_zero_of_matrix_det_lem
  have h_le_hyp_6720 : logHeightFinrankDef_2 D ≤ G g * ((k + 1) * J) :=
    have h_le_hyp_7752 : (0 : ℝ) ≤ k * J := by positivity
    (hN₀ F c ((k + 1) * J) (by linarith) (fun j => by have := matrix_linear_exists_lem_288.small j; linarith)).2
      (z ∘ Sum.inl) (fun l => by have := matrix_linear_eq_lem_8390 (.inl l); simp only [Function.comp]; linarith)
  obtain ⟨ζ, prop_fld_972, h_step_hyp_54816, h_step_hyp_21948⟩ := WittSubspaceNs86.PolynomialRingsNormsNs2.core_arithmetic_exists_lem_1188 finrank_lt_lem_48 D hD0
  rw [hd] at h_step_hyp_54816 h_step_hyp_21948
  set ArtinGaloisNs516 : 𝓞 F := ζ * D with h_step_hyp_25874
  have h_ne_zero_hyp_146 : ArtinGaloisNs516 ≠ 0 := mul_ne_zero prop_fld_972 hD0
  set U : 𝓞 F := z (.inl u) ^ a * ArtinGaloisNs516 ^ E with hU
  set y : (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) → 𝓞 F :=
    fun b => eval (fun s => z (.inl (e s))) (monomial b.1 1) with hy
  have h_step_hyp_16562 : ∀ b, logHeightFinrankDef_2 (y b) ≤ κ * k * J := fun b => by
    have := deg_le_lem_22 witt_subspace_eq_of_mvpoly_poly_lem_350 b.1 (fun s => z (.inl (e s))) (k * J) (fun s => matrix_linear_eq_lem_8390 _)
    rw [b.2] at this
    linarith
  obtain ⟨w, hw1, h_step_hyp_40962, h_step_hyp_43018⟩ := WittSubspaceNs86.PolynomialRingsNormsNs2.log_le_lem_866
      (r * J + κ * k * J + ArtinGaloisNs2926 * discrLogAbsDef_6 F) (by positivity)
  have h_step_hyp_9172 : (ArtinGaloisNs2926 : ℝ) * discrLogAbsDef_6 F ≤ r * J / 4 := by
    have h1 : (ArtinGaloisNs2926 : ℝ) * discrLogAbsDef_6 F ≤ ArtinGaloisNs2926 * (ρ * J) :=
      mul_le_mul_of_nonneg_left matrix_linear_exists_lem_288.discr (Nat.cast_nonneg _)
    have h2 : ρ * (4 * (ArtinGaloisNs2926 + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp h_step_hyp_47754
    have h3 := mul_le_mul_of_nonneg_right h2 h_lt_hyp_1466.le
    have h4 : 0 ≤ ρ * J := by positivity
    linarith
  have hind : ∀ cc : (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) → 𝓞 F, (∀ i, logHeightFinrankDef_2 (cc i) ≤ r * J)
      →
      ∑ i, cc i * y i = 0 → cc = 0 :=
    fun cc hc hs => witt_subspace_eq_zero_of_deg_sum_lem witt_subspace_eq_of_mvpoly_poly_lem_350 κ (r * J) (by positivity) _ sumDef_264 cc hc hs
  obtain ⟨t, v, diff_det_eq_of_matrix_lem_6, log_height_finrank_log_le_lem_8⟩ := hC F hd y w (r * J) (κ * k * J) (by positivity) h_step_hyp_16562
    (by linarith [mul_le_mul_of_nonneg_right h_le_hyp_2696 (by linarith : (0 : ℝ) ≤ discrLogAbsDef_6 F)]) hind
  set mm : (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) →
      (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) → 𝓞 F :=
    fun b i => t b * y i + (w : 𝓞 F) * v b i with h_step_hyp_58610
  have h_step_hyp_34522 : logHeightFinrankDef_2 (w : 𝓞 F) = Real.log w := by
    have := combinatorics_graph_eq_lem_2140 witt_subspace_eq_of_mvpoly_poly_lem_350 (F := F) (w : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, Arithmetic2.artinGaloisDef]
    push_cast
    rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
  have hmm : ∀ b i, logHeightFinrankDef_2 (mm b i) ≤ Real.log w - r * J / 4 := fun b i => by
    have h1 := (log_height_finrank_log_le_lem_8 b i).1
    have h2 : LinearRecurrenceNs138 * discrLogAbsDef_6 F ≤ ArtinGaloisNs2926 * discrLogAbsDef_6 F := mul_le_mul_of_nonneg_right h_le_hyp_2696 (by linarith)
    change logHeightFinrankDef_2 (t b * y i + (w : 𝓞 F) * v b i) ≤ _
    linarith
  have h_eq_hyp_5808 : (W₀ : ℝ) = κ * k + ArtinGaloisNs2926 + 2 := by rw [h_step_hyp_49882]; push_cast; ring
  have h_le_hyp_6446 : r * J + κ * k * J + ArtinGaloisNs2926 * J + J ≤ W₀ * J := by
    rw [h_eq_hyp_5808]
    have := mul_le_of_le_one_left h_lt_hyp_1466.le hr1
    linarith
  have h_abs_le_hyp_124 : (ArtinGaloisNs2926 : ℝ) * discrLogAbsDef_6 F ≤ ArtinGaloisNs2926 * J := mul_le_mul_of_nonneg_left h_le_hyp_554 (Nat.cast_nonneg _)
  have h_log_le_hyp_642 : Real.log w ≤ W₀ * J := by linarith
  have h_log_le_hyp_1092 : r * J ≤ Real.log w := by
    have : 0 ≤ κ * k * J + ArtinGaloisNs2926 * discrLogAbsDef_6 F := by positivity
    linarith
  have h_eq_hyp_9386 : (MatrixLinearNs1132 : ℝ) = G g * (k + 1) + 2 * d := by rw [h_mem_hyp_3346]; push_cast; ring
  have h_eq_hyp_7458 : logHeightFinrankDef_2 D ≤ MatrixLinearNs1132 * J := by
    have : (0 : ℝ) ≤ 2 * d * J := by positivity
    rw [h_eq_hyp_9386]
    linarith
  have h_le_hyp_4138 : logHeightFinrankDef_2 ArtinGaloisNs516 ≤ MatrixLinearNs1132 * J := by
    have : logHeightFinrankDef_2 D + 2 * d * discrLogAbsDef_6 F ≤ MatrixLinearNs1132 * J := by
      rw [h_eq_hyp_9386]
      linarith [mul_le_mul_of_nonneg_left h_le_hyp_554 (by positivity : (0 : ℝ) ≤ 2 * d)]
    linarith
  have h_le_hyp_5576 : logHeightFinrankDef_2 ζ ≤ d * MatrixLinearNs1132 * J := by
    have h1 := finrank_le_lem_320 witt_subspace_eq_of_mvpoly_poly_lem_350 ζ D hD0
    rw [hd] at h1
    have h2 : ((d : ℝ) - 1) * logHeightFinrankDef_2 D ≤ ((d : ℝ) - 1) * (MatrixLinearNs1132 * J) :=
      mul_le_mul_of_nonneg_left h_eq_hyp_7458 (by linarith)
    linarith
  have h_le_hyp_9500 : logHeightFinrankDef_2 U ≤ a * k * J + E * MatrixLinearNs1132 * J := by
    have h1 := polynomial_rings_le_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 (z (.inl u) ^ a) (ArtinGaloisNs516 ^ E)
    have h2 := abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 (z (.inl u)) a
    have h3 := abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 ArtinGaloisNs516 E
    have h4 : (a : ℝ) * logHeightFinrankDef_2 (z (.inl u)) ≤ a * (k * J) :=
      mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_8390 _) (by positivity)
    have h5 : (E : ℝ) * logHeightFinrankDef_2 ArtinGaloisNs516 ≤ E * (MatrixLinearNs1132 * J) := mul_le_mul_of_nonneg_left h_le_hyp_4138 (by positivity)
    linarith
  have h_step_hyp_51238 : ∀ b i, logHeightFinrankDef_2 (mm b i) ≤ W₀ * J := fun b i => by
    have := hmm b i
    linarith [mul_nonneg hr0.le h_lt_hyp_1466.le]
  have hTR : (T : ℝ) = k + a * k + (d + 1 + E) * MatrixLinearNs1132 + 2 * W₀ := by rw [hT]; push_cast; ring
  have h_eq_hyp_6846 : (T : ℝ) * J = k * J + a * k * J + (d + 1 + E) * MatrixLinearNs1132 * J + 2 * W₀ * J := by
    rw [hTR]; ring
  have hnn : 0 ≤ k * J ∧ 0 ≤ a * k * J ∧ 0 ≤ MatrixLinearNs1132 * J ∧ 0 ≤ d * MatrixLinearNs1132 * J ∧ 0 ≤ E * MatrixLinearNs1132 * J ∧
      0 ≤ W₀ * J :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  set polynomial_rings_eq_lem_4492 := IsMvpolyPolyAbsEqPred2 z ζ ArtinGaloisNs516 U (w : 𝓞 F) t v y with hzx
  have h_step_hyp_1118 : ∀ x, logHeightFinrankDef_2 (polynomial_rings_eq_lem_4492 (.inr x)) ≤ T * J := by
    rintro (j | b | ⟨b, i, _ | _⟩)
    · fin_cases j
      · change logHeightFinrankDef_2 ζ ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change logHeightFinrankDef_2 ArtinGaloisNs516 ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change logHeightFinrankDef_2 U ≤ T * J
        linarith [hnn.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.2]
      · change logHeightFinrankDef_2 (w : 𝓞 F) ≤ T * J
        rw [h_step_hyp_34522]
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
    · change logHeightFinrankDef_2 (t b) ≤ T * J
      have := (log_height_finrank_log_le_lem_8 b b).2.1
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change logHeightFinrankDef_2 (v b i) ≤ T * J
      have := (log_height_finrank_log_le_lem_8 b i).2.2
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change logHeightFinrankDef_2 (mm b i) ≤ T * J
      have := h_step_hyp_51238 b i
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
  set h_step_hyp_50668 : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) → ℝ :=
    Sum.elim τ (fun x => logHeightFinrankDef_2 (polynomial_rings_eq_lem_4492 (.inr x)) / J) with h_step_hyp_2630
  have h_step_hyp_22412 : h_step_hyp_50668 (.inr (.inl 3)) = Real.log w / J := by
    change logHeightFinrankDef_2 (w : 𝓞 F) / J = _
    rw [h_step_hyp_34522]
  have h_step_hyp_39088 : h_step_hyp_50668 (.inr (.inl 1)) = logHeightFinrankDef_2 ArtinGaloisNs516 / J := rfl
  have h_mem_hyp_2636 : (k : ℝ) ≤ T := by exact_mod_cast (by rw [hT]; omega : k ≤ T)
  have h_le_hyp_10700 : ∀ l, 0 ≤ h_step_hyp_50668 l ∧ h_step_hyp_50668 l ≤ T := by
    rintro (l | x)
    · exact ⟨h_le_hyp_8702 l, (matrix_linear_exists_lem_288.size l).2.trans h_mem_hyp_2636⟩
    · exact ⟨div_nonneg (log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 _) h_lt_hyp_1466.le, (div_le_iff₀ h_lt_hyp_1466).mpr (h_step_hyp_1118 x)⟩
  set rr :=
      fun q : β ⊕ Bool ⊕ (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) ×
          (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) =>
    WittSubspaceNs612.WittSubspaceNs60.specialize c (mvpolyPolyAbsDef_70 den num e u a E Subtype.val q) with h_eq_hyp_2206
  have h_sum_hyp_324 : ∀ l, eval (z ∘ Sum.inl) (WittSubspaceNs612.WittSubspaceNs60.specialize c den) * z (.inr l) =
      eval (z ∘ Sum.inl) (WittSubspaceNs612.WittSubspaceNs60.specialize c (num l)) :=
    fun l => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_184, polynomial_rings_eq_of_mvpoly_poly_lem_184]; exact matrix_linear_exists_lem_288.rel l
  have h_step_hyp_12212 : ∀ q, (rr q).totalDegree ≤ k' ∧ (∀ a₀, logHeightFinrankDef_2 ((rr q).coeff a₀) ≤ ρ' * J) ∧
      eval polynomial_rings_eq_lem_4492 (rr q) = 0 := by
    intro q
    refine ⟨((hbq q).1 (𝓞 F) c).trans hgk, fun a₀ => ?_, ?_⟩
    · have hb := ((hbq q).2 F c (ρ * J) h_le_hyp_4602 (fun j => matrix_linear_exists_lem_288.small j)).1 a₀
      have h2 : ρ * (N₂ + 1) ≤ ρ' := (le_div_iff₀ (by positivity)).mp h_le_hyp_12874
      have h3 := mul_le_mul_of_nonneg_right h2 h_lt_hyp_1466.le
      linarith
    · have := polynomial_rings_eq_zero_of_mvpoly_poly_lem_176 (WittSubspaceNs612.WittSubspaceNs60.specialize c den)
        (fun l => WittSubspaceNs612.WittSubspaceNs60.specialize c (num l)) e u a E
        Subtype.val z ζ (w : 𝓞 F) t v h_sum_hyp_324 q
      rw [h_step_hyp_19788] at this
      change eval polynomial_rings_eq_lem_4492 (WittSubspaceNs612.WittSubspaceNs60.specialize c (mvpolyPolyAbsDef_70 den num e u a E Subtype.val q)) = 0
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1220]
      exact this
  set P : 𝓞 F := ArtinGaloisNs516 * D * (w : 𝓞 F) * (Matrix.of mm).det with hP
  have h_deg_tot_deg_le_hyp : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ d := by
    have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (w : ℤ)
    rw [RingOfIntegers.rank F, hd] at h
    rw [← h]
    congr 1
    simp
  have hw0 : (w : 𝓞 F) ≠ 0 := by
    intro h
    have := h_deg_tot_deg_le_hyp
    rw [h, Algebra.norm_zero] at this
    exact (pow_ne_zero d (by exact_mod_cast (by omega : w ≠ 0) : (w : ℤ) ≠ 0)) this.symm
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h_ne_zero_hyp_146 hD0) hw0) diff_det_eq_of_matrix_lem_6
  set M' : ℤ := M * Algebra.norm ℤ P with hM'
  have h_ne_zero_hyp_1564 : M' ≠ 0 := mul_ne_zero matrix_linear_exists_lem_288.modulus.1 (Algebra.norm_ne_zero_iff.mpr hP0)
  have h_le_hyp_14772 : Arithmetic2.artinGaloisDef M' ≤ k' * J := by
    have h1 := log_abs_le_lem_66 M (Algebra.norm ℤ P)
    have h2 := finrank_le_lem_26 witt_subspace_eq_of_mvpoly_poly_lem_350 P
    rw [hd] at h2
    have h3 := polynomial_rings_le_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 (ArtinGaloisNs516 * D * (w : 𝓞 F)) (Matrix.of mm).det
    have h4 := polynomial_rings_le_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 (ArtinGaloisNs516 * D) (w : 𝓞 F)
    have h5 := polynomial_rings_le_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 ArtinGaloisNs516 D
    have core_arithmetic_eq_lem_23628 := det_card_le_of_matrix_lem_10 witt_subspace_eq_of_mvpoly_poly_lem_350 (Matrix.of mm) (W₀ * J) (by positivity) (fun b i => h_step_hyp_51238 b i)
    rw [← hm] at core_arithmetic_eq_lem_23628
    have h7 : logHeightFinrankDef_2 P ≤ 2 * MatrixLinearNs1132 * J + W₀ * J + m * (W₀ * J) + m.factorial := by
      rw [h_step_hyp_34522] at h4
      simp only [hP]
      linarith
    have h_dvd_hyp_98 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h_eq_hyp_32 : (d : ℝ) * logHeightFinrankDef_2 P ≤ d * (2 * MatrixLinearNs1132 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_step_hyp_48100 : (K₁ : ℝ) * J ≤ k' * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K₁ ≤ k')) h_lt_hyp_1466.le
    have h_step_hyp_13094 : (K₁ : ℝ) * J =
        k * J + d * (2 * MatrixLinearNs1132 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) := by
      rw [hK₁]; push_cast; ring
    have h12 := matrix_linear_exists_lem_288.modulus.2
    linarith
  set s : ℝ := Real.log w / J - r / 4 with hs
  have h_log_le_hyp_272 : Real.log w / J ≤ W₀ := (div_le_iff₀ h_lt_hyp_1466).mpr h_log_le_hyp_642
  have h_log_le_hyp_1040 : r ≤ Real.log w / J := (le_div_iff₀ h_lt_hyp_1466).mpr h_log_le_hyp_1092
  set h_step_hyp_21276 : ℕ → ℝ := fun j => if j = 0 then d * (γ' + E * h_step_hyp_50668 (.inr (.inl 1))) else
    c₀ * T + ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * h_step_hyp_50668 (.inr (.inl 3)))
    with h_le_hyp_1282
  have h_abs_hyp_36 : ∀ i, 0 ≤ (a' + Γ i) * s + Γ i * (d - 1) * h_step_hyp_50668 (.inr (.inl 3)) := fun i => by
    rw [h_step_hyp_22412]
    have : 0 ≤ s := by rw [hs]; linarith
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  have h_eq_hyp_3012 : ∀ j < d + 1, (fun j => if j = 0 then 1 else Γ (j - 1)) j ≤ k' ∧ 0 ≤ h_step_hyp_21276 j ∧
      h_step_hyp_21276 j + 1 / k' ≤ (fun j => if j = 0 then 1 else Γ (j - 1)) j *
        (Arithmetic2.artinGaloisDef (Algebra.norm ℤ (polynomial_rings_eq_lem_4492 ((fun j => (Sum.inr (Sum.inl (if j = 0 then 2 else 3)) :
          WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ))) j))) /
              J) := by
    intro j hj
    rcases j with _ | j
    · have h_ne_zero_hyp_1506 : 0 ≤ logHeightFinrankDef_2 ArtinGaloisNs516 / J := div_nonneg (log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 _) h_lt_hyp_1466.le
      have h_step_hyp_32956 : polynomial_rings_eq_lem_4492 (.inr (.inl 2)) = U := rfl
      have hB : 0 ≤ (d : ℝ) * (γ' + E * (logHeightFinrankDef_2 ArtinGaloisNs516 / J)) := by positivity
      suffices hA' : (d : ℝ) * (γ' + E * (logHeightFinrankDef_2 ArtinGaloisNs516 / J)) + 1 / k' ≤ Arithmetic2.artinGaloisDef (Algebra.norm ℤ U) / J by
        refine ⟨by simp; omega, by simpa [h_le_hyp_1282, h_step_hyp_39088] using hB, by simpa [h_le_hyp_1282, h_step_hyp_39088, h_step_hyp_32956] using hA'⟩
      have h_step_hyp_17332 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
        intro h
        rw [h] at hu
        simp only [Arithmetic2.artinGaloisDef, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one,
          mul_zero] at hu
        have : 0 < (d * γ' + 1) * J := by positivity
        linarith
      have h_ne_zero_hyp_242 : Algebra.norm ℤ ArtinGaloisNs516 ≠ 0 := Algebra.norm_ne_zero_iff.mpr h_ne_zero_hyp_146
      have h_step_hyp_43338 : Arithmetic2.artinGaloisDef (Algebra.norm ℤ U) =
          a * Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (.inl u))) + E * Arithmetic2.artinGaloisDef (Algebra.norm ℤ ArtinGaloisNs516) := by
        rw [hU, map_mul, map_pow, map_pow, log_ne_zero_lem_20 (pow_ne_zero _ h_step_hyp_17332) (pow_ne_zero _ h_ne_zero_hyp_242),
          abs_le_lem_2358 h_step_hyp_17332, abs_le_lem_2358 h_ne_zero_hyp_242]
      rw [h_step_hyp_43338, le_div_iff₀ h_lt_hyp_1466]
      have h_eq_hyp_322 : ((d : ℝ) * (γ' + E * (logHeightFinrankDef_2 ArtinGaloisNs516 / J)) + 1 / k') * J =
          d * γ' * J + d * E * logHeightFinrankDef_2 ArtinGaloisNs516 + J / k' := by
        field_simp
      rw [h_eq_hyp_322]
      have h1 : (d : ℝ) * E * logHeightFinrankDef_2 ArtinGaloisNs516 ≤ d * E * (logHeightFinrankDef_2 D + 2 * d * discrLogAbsDef_6 F) :=
        mul_le_mul_of_nonneg_left h_step_hyp_54816 (by positivity)
      have h2 : (E : ℝ) * (d * (logHeightFinrankDef_2 D - 2 * d * discrLogAbsDef_6 F)) ≤ E * Arithmetic2.artinGaloisDef (Algebra.norm ℤ ArtinGaloisNs516) :=
        mul_le_mul_of_nonneg_left h_step_hyp_21948 (by positivity)
      have h3 : (d : ℝ) ^ 2 * E * discrLogAbsDef_6 F ≤ d ^ 2 * E * (ρ * J) :=
        mul_le_mul_of_nonneg_left matrix_linear_exists_lem_288.discr (by positivity)
      have h4 : ρ * (8 * E * d ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h_step_hyp_31890
      have h5 : 8 * E * (d : ℝ) ^ 2 * ρ * J ≤ J := by
        have := mul_le_mul_of_nonneg_right h4 h_lt_hyp_1466.le
        linarith [mul_nonneg h_lt_hyp_894.le h_lt_hyp_1466.le]
      have core_arithmetic_eq_lem_23628 : J / k' ≤ J / 2 := div_le_div_of_nonneg_left h_lt_hyp_1466.le (by norm_num) h_le_hyp_10986
      linarith
    · have h_lt_hyp_170 : j < d := by omega
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, h_le_hyp_1282]
      have h_sum_le_hyp_66 : Γ j ≤ ∑ i ∈ Finset.range d, Γ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h_lt_hyp_170)
      refine ⟨by omega, by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (j + 1)) => h_abs_hyp_36 i
        have : 0 ≤ (c₀ : ℝ) * T := by positivity
        linarith, ?_⟩
      change _ ≤ (Γ j : ℝ) * (Arithmetic2.artinGaloisDef (Algebra.norm ℤ (w : 𝓞 F)) / J)
      have h_step_hyp_24380 : Arithmetic2.artinGaloisDef (Algebra.norm ℤ (w : 𝓞 F)) = d * Real.log w := by
        rw [h_deg_tot_deg_le_hyp, abs_le_lem_2358 (by exact_mod_cast (by omega : w ≠ 0)), Arithmetic2.artinGaloisDef]
        push_cast
        rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
      rw [h_step_hyp_24380, Finset.sum_range_succ, h_step_hyp_22412]
      simp only [h_step_hyp_22412] at h_abs_hyp_36
      have hsum : ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * (Real.log w / J)) ≤
          j * ((a' : ℝ) * W₀) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) := by
        refine (Finset.sum_le_sum (g := fun i => (a' : ℝ) * W₀ + W₀ * d * Γ i)
          fun i _ => ?_).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum])
        have h1 : ((a' : ℝ) + Γ i) * s ≤ (a' + Γ i) * W₀ :=
          mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
        have h2 : (Γ i : ℝ) * (d - 1) * (Real.log w / J) ≤ Γ i * (d - 1) * W₀ :=
          mul_le_mul_of_nonneg_left h_log_le_hyp_272 (mul_nonneg (by positivity) (by linarith))
        linarith
      have hG' := hΓ j
      have h_step_hyp_11562 : (A : ℝ) = c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by rw [hA]; push_cast; ring
      rw [h_step_hyp_11562] at hG'
      have h3 : (j : ℝ) * (a' * W₀) ≤ d * (a' * W₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_lt_hyp_170.le) (by positivity)
      have h4 : (a' : ℝ) * s ≤ a' * W₀ :=
        mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
      have h5 : 1 / (k' : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h_log_eq_hyp_44 : (Γ j : ℝ) * s = Γ j * (Real.log w / J) - r / 4 * Γ j := by rw [hs]; ring
      have core_arithmetic_eq_lem_23628 : (Γ j : ℝ) * (d * Real.log w / J) = Γ j * d * (Real.log w / J) := by ring
      linarith only [hsum, hG', h3, h4, h5, h_log_eq_hyp_44, core_arithmetic_eq_lem_23628]
  obtain ⟨p, hp, h_step_hyp_49486, h_not_hyp_164, hkp, hnorm, h_mem_hyp_1406⟩ := h_mem_hyp_874 F hd J polynomial_rings_eq_lem_4492 rr
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else Γ (j - 1)) h_step_hyp_50668
    h_step_hyp_21276 M' (matrix_linear_exists_lem_288.discr.trans (mul_le_mul_of_nonneg_right (h_le_hyp_12874.trans (div_le_self h_lt_hyp_2194.le
      (by linarith [(Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)]))) h_lt_hyp_1466.le))
    (by
      rintro (l | x)
      · exact ⟨(matrix_linear_exists_lem_288.size l).1, (matrix_linear_exists_lem_288.size l).2.trans (by exact_mod_cast h_le_hyp_2560)⟩
      · refine ⟨le_of_eq (by simp only [h_step_hyp_2630, Sum.elim_inr]; field_simp), ?_⟩
        exact (h_le_hyp_10700 (.inr x)).2.trans (by exact_mod_cast (by omega : T ≤ k')))
    h_step_hyp_12212 h_eq_hyp_3012 h_ne_zero_hyp_1564 h_le_hyp_14772
  have := hp
  have h_eq_zero_hyp_4 : ∀ i, WittVector.constantCoeff (h_step_hyp_49486 i P) ≠ 0 := by
    intro i h
    apply h_not_hyp_164
    have h1 : WittVector.constantCoeff (∏ j, h_step_hyp_49486 j P) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hnorm P, map_intCast] at h1
    exact dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p _).mp h1) M
  have hcc : ∀ i, WittVector.constantCoeff (h_step_hyp_49486 i D) ≠ 0 := fun i => by
    have := h_eq_zero_hyp_4 i
    rw [hP, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at this
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))
  have heval : ∀ i, eval
      (fun l => h_step_hyp_49486 i (z (.inl l))) (WittSubspaceNs612.WittSubspaceNs60.specialize (h_step_hyp_49486 i ∘ c) den) = h_step_hyp_49486 i D :=
    fun i => by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_184, hD, deriv_sum_eq_of_mvpoly_poly_lem_70]
      rfl
  have h_le_hyp_9414 : ∀ i, WittSubspaceNs940.coeffDef_18 p (MatrixLinearNs370.AlgClosureLoc6 p) n (β := β)
      (WittSubspaceNs612.WittSubspaceNs60.specialize (h_step_hyp_49486 i ∘ c) den) ≠ 0 := by
    intro i h0
    have h1 := witt_subspace_eq_of_witt_mvpoly_lem_26 (K := MatrixLinearNs370.AlgClosureLoc6 p) (S := MatrixLinearNs370.AlgClosureLoc6 p) hn
      (WittSubspaceNs612.WittSubspaceNs60.specialize (h_step_hyp_49486 i ∘ c) den) (fun l => h_step_hyp_49486 i (z l))
    rw [h0, map_zero] at h1
    have h2 : WittSubspaceNs940.wittMvpolyPolyDef_6 p (MatrixLinearNs370.AlgClosureLoc6 p) ((fun l => h_step_hyp_49486 i (z l)) ∘ Sum.inl)
        (WittSubspaceNs612.WittSubspaceNs60.specialize (h_step_hyp_49486 i ∘ c) den) = h_step_hyp_49486 i D := by
      rw [← heval i]
      simp only [WittSubspaceNs940.wittMvpolyPolyDef_6, coe_eval₂Hom, Algebra.algebraMap_self, WittVector.map_id]
      rfl
    rw [h2] at h1
    exact hcc i (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1.symm)
  have h_eq_hyp_8878 := h_mem_hyp_1406
  have h_eq_hyp_9734 : (fun q : (β ⊕ Bool ⊕ (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) ×
      (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)) × Fin d =>
      eval₂ ((WittVector.map C).comp (h_step_hyp_49486 q.2))
        (fun l => threeSiteGhzOrWittVar p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β
            (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) × Fin d => n)
          (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2)) (rr q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => threeSiteGhzOrWittVar p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β
            (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) × Fin d => n)
          (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2))
        (WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyAbsDef_8 (WittSubspaceNs612.WittSubspaceNs60.specialize (h_step_hyp_49486 q.2 ∘ c) den)
            (fun l => WittSubspaceNs612.WittSubspaceNs60.specialize (h_step_hyp_49486 q.2 ∘ c) (num l))
          e u a E Subtype.val q.1) := by
    funext q
    rw [← eval₂_map, h_eq_hyp_2206, polynomial_rings_eq_of_mvpoly_poly_lem_600, polynomial_rings_eq_of_mvpoly_poly_lem_1220]
  rw [h_eq_hyp_9734] at h_eq_hyp_8878
  obtain ⟨i, hi⟩ := hc₀ Γ k'
      (by omega) p (MatrixLinearNs370.AlgClosureLoc6 p) α β σ (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)
    (fun i => WittSubspaceNs612.WittSubspaceNs60.specialize (h_step_hyp_49486 i ∘ c) den)
        (fun i l => WittSubspaceNs612.WittSubspaceNs60.specialize (h_step_hyp_49486 i ∘ c) (num l)) e u
    Subtype.val h_step_hyp_50668 γ' T s h_step_hyp_21276 (fun i => h_step_hyp_60964 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) h_le_hyp_10700
    (fun b i => by
      change logHeightFinrankDef_2 (mm b i) / J ≤ s
      rw [div_le_iff₀ h_lt_hyp_1466, hs, sub_mul, div_mul_cancel₀ _ h_lt_hyp_1466.ne']
      linarith [hmm b i])
    (fun i => hK p (by omega) (fun h => h_not_hyp_164 (dvd_mul_of_dvd_left h _)) (h_step_hyp_49486 i) (h_le_hyp_9414 i))
    (le_of_eq (by rw [h_le_hyp_1282]; simp))
    (fun j hj => le_of_eq (by rw [h_le_hyp_1282]; simp))
    (fun q => h_step_hyp_49486 q.2 (polynomial_rings_eq_lem_4492 q.1)) h_eq_hyp_8878
  have hdet' : (Matrix.of fun b j => h_step_hyp_49486 i (polynomial_rings_eq_lem_4492 (.inr (.inr (.inr (b, j, true)))))).det =
      h_step_hyp_49486 i (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have mvpoly_poly_tot_deg_le_lem_206 : h_step_hyp_49486 i ArtinGaloisNs516 * eval
      (fun l => h_step_hyp_49486 i (z (.inl l))) (WittSubspaceNs612.WittSubspaceNs60.specialize (h_step_hyp_49486 i ∘ c) den) *
      h_step_hyp_49486 i (w : 𝓞 F) * (Matrix.of fun b j => h_step_hyp_49486 i (polynomial_rings_eq_lem_4492 (.inr (.inr (.inr (b, j, true)))))).det =
      h_step_hyp_49486 i P := by
    rw [heval, hdet', hP]
    simp only [map_mul]
  exact h_eq_zero_hyp_4 i (by rw [← mvpoly_poly_tot_deg_le_lem_206]; exact hi)

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
