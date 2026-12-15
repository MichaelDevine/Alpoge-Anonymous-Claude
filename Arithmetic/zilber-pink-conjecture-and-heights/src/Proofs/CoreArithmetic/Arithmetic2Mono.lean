module
public import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFrames

@[expose] public section

noncomputable section
namespace Arithmetic2
open WittSubspaceNs70

theorem WittSubspaceNs848.MatrixLinearNs622.mono {T : WittSubspaceNs848} {J₀ Q J₁ Q₁ : ℕ} (h : T.MatrixLinearNs622 J₀ Q) (matrix_eq_zero_lem_168 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    T.MatrixLinearNs622 J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 matrix_eq_zero_lem_168) hJ') y ⟨hy.zero, hy.adm, fun v core_arithmetic_eq_lem_15176 l => le_trans ?_ (hy.small v core_arithmetic_eq_lem_15176 l), hy.wt, hy.norm_lt_of_prime_lem⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

def IsCardExistsPred90 (constantSizeC : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List WittSubspaceNs848, (∀ T ∈ 𝒯, T.MatrixLinearNs126 ∧ T.k ≤ constantSizeC k) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.MatrixLinearNs622 J₀ Q) → PolynomialRingsNs32 ι κ φ n s k ((J₀ + Q + 1) * constantSizeC k) ((Q + 1) * constantSizeC k)

def IsCardLePred122 (blockSize : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ blockSize k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → PolynomialRingsNs32 (ι × Fin d) (κ × Fin d) Unit n s (blockSize k) J₀ Q →
    MvpolyPolyDiscrStruct4 d ι κ n s k J₀ ((Q + 1) * blockSize k)

def IsComputableExistsPred222 : Prop := ∃ (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ), Computable supp_coeff_eq_lem_2 ∧ Computable kf ∧ ∀ l, IsArtinGaloisPropPred28 s l (supp_coeff_eq_lem_2 l) (kf l)

theorem card_le_lem_410 : ∃ s : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, IsArtinGaloisPropPred28 s l m κ :=
  PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.artin_galois_ne_zero_lem_574

theorem card_le_lem_1086 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (ArtinGaloisFramesNs r) ≤ polynomial_rings_eq_lem_3802 d r s l m κ ∧ 7 ≤ polynomial_rings_eq_lem_3802 d r s l m κ ∧ d + 1 ≤ polynomial_rings_eq_lem_3802 d r s l m κ ∧ m + 1 ≤ polynomial_rings_eq_lem_3802 d r s l m κ := by
  have h1 : m + 1 ≤ MatrixLinearNs1090 m * (l + s + 1) + SchemesCurvesNs400 d κ (d + 1) := by
    have : m + 1 ≤ MatrixLinearNs1090 m := by unfold MatrixLinearNs1090; nlinarith
    nlinarith [Nat.zero_le (SchemesCurvesNs400 d κ (d + 1)), Nat.zero_le (MatrixLinearNs1090 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (ArtinGaloisFramesNs r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = MatrixLinearNs1090 m * (l + s + 1) + SchemesCurvesNs400 d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [polynomial_rings_eq_lem_3802, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have core_arithmetic_eq_lem_23628 : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h_dvd_hyp_98 : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h_eq_hyp_32 : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem core_arithmetic_le_lem_4364 (d t : ℕ) : 2 ≤ matrixLinearDef_1332 d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold matrixLinearDef_1332
  nlinarith

theorem core_arithmetic_mem_lem_326 {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hC : IsCardExistsPred90 constantSizeC) (hO : IsCardLePred122 blockSize) (hF : IsFinrankLePred54 cF)
    (hA : MvpolyPolyPrimeStruct16) (hG : ArtinGaloisNs760) {s m κ d t : ℕ} (hd : 1 ≤ d) (hc : IsArtinGaloisPropPred28 s (idealNormIdealDiscrDef_2 s d t) m κ) :
    ∃ 𝒯 : List WittSubspaceNs848, (∀ T ∈ 𝒯, T.MatrixLinearNs126 ∧ T.k ≤ constantSizeC (blockSize (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) m κ))) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.MatrixLinearNs622 J₀ Q) → AbcStatement.ArtinGaloisNs1958 d (1 / (t + 1)) (coreArithmeticDef_1432 cF d t
        ((J₀ + Q + 1) * constantSizeC (blockSize (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) m κ)))
        (((Q + 1) * constantSizeC (blockSize (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) m κ)) + 1) * blockSize (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) m κ))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) m κ := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := card_le_lem_1086 s (idealNormIdealDiscrDef_2 s d t) m κ hd (core_arithmetic_le_lem_4364 d t)
  rw [← hk] at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have h_le_hyp_916 : k ≤ blockSize k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (ArtinGaloisFramesNs (matrixLinearDef_1332 d t) × Fin d) (Fin 7 × Fin d) Unit (m + 1) (d + 1) (blockSize k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos m) (h4.trans h_le_hyp_916) (h3.trans h_le_hyp_916)
  refine ⟨𝒯, hT, fun J₀ Q hH => hG cF hF hA s m κ d t _ _ hd hc ?_⟩
  rw [← hk]
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos m) h4 h3 (h J₀ Q hH)

theorem log_le_lem_490 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem core_arithmetic_eq_zero_lem_680 (ε A : ℝ) : AbcStatement.ArtinGaloisNs1958 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

theorem core_arithmetic_eq_lem_20890 {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : AbcStatement.ArtinGaloisNs1958 d ε A) : AbcStatement.ArtinGaloisNs1958 d ε' A := by
  intro F _ _ hF x h0 h1
  have h2 := h F hF x h0 h1
  have h3 := mul_le_mul_of_nonneg_right hε (log_le_lem_490 x)
  linarith

theorem abs_exists_lem_18 (hM : IsWittSubspaceExistsPred10) (𝒯 : List WittSubspaceNs848) (h : ∀ T ∈ 𝒯, T.MatrixLinearNs126) : ∃ J₀ Q, ∀ T ∈ 𝒯, T.MatrixLinearNs622 J₀ Q := by
  induction 𝒯 with
  | nil => exact ⟨0, 0, by simp⟩
  | cons T l ih =>
    obtain ⟨J, Q, hl⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    obtain ⟨J', Q', hT⟩ := hM T (h T List.mem_cons_self)
    refine ⟨max J J', max Q Q', List.forall_mem_cons.2 ⟨hT.mono (le_max_right _ _) (le_max_right _ _), fun T' hT' => ?_⟩⟩
    exact (hl T' hT').mono (le_max_left _ _) (le_max_left _ _)

theorem core_arithmetic_prop_lem_1362 {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC) (hO : IsCardLePred122 blockSize)
    (hF : IsFinrankLePred54 cF) (hA : MvpolyPolyPrimeStruct16) (hG : ArtinGaloisNs760) : AbcStatement.Uniform2 := by
  intro ε hε d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, core_arithmetic_eq_zero_lem_680 _ _⟩
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := card_le_lem_410
  obtain ⟨m, κ, hc⟩ := hs (idealNormIdealDiscrDef_2 s d t)
  obtain ⟨𝒯, hT, h⟩ := core_arithmetic_mem_lem_326 hC hO hF hA hG hd hc
  obtain ⟨J₀, Q, hH⟩ := abs_exists_lem_18 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, core_arithmetic_eq_lem_20890 ht.le (h J₀ Q hH)⟩

end Arithmetic2
