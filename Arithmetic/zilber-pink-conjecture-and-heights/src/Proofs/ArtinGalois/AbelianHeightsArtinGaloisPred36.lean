module
public import Proofs.ArtinGalois.AbelianHeightsPrimeSpectrumIff

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

def IsArtinGaloisPropPred36 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (D : Derivation L' K' K') (F : IntermediateField L' K') (t : K') :
    Prop :=
  ∀ y ∈ F, y ≠ 0 → t * (y⁻¹ * D y) ∈ O

def IsFinrankPrimeNePred2 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → (l : K') ∈ O → (l : K')⁻¹ ∉ O →
    ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) → (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∀ x : K', x ≠ 0 →
      (l : K') ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x) ∈ O

def IsArtinGaloisEqPred778 : Prop :=
  IsFinrankPrimeNePred2 → IsFinrankPrimeNeZeroPred

def IsFinrankPrimeExistsPred2 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    ∃ (N : Type) (_ : Field N) (_ : Algebra L' N) (_ : Algebra K' N)
      (_ : IsScalarTower L' K' N) (h_step_hyp_57674 : ValuationSubring N) (IsCoreArithmeticExistsPred84 : Derivation L' N N)
      (T : IntermediateField L' N) (k : ℕ) (M : ℕ → IntermediateField L' N),
      h_step_hyp_57674.comap (algebraMap K' N) = O ∧
      (∀ z : K', IsCoreArithmeticExistsPred84 (algebraMap K' N z) = algebraMap K' N (D z)) ∧
      F.map (IsScalarTower.toAlgHom L' K' N) ≤ T ∧
      ¬ l ∣ IntermediateField.relfinrank (F.map (IsScalarTower.toAlgHom L' K' N)) T ∧
      M 0 = T ∧
      (∀ i < k, M i ≤ M (i + 1) ∧ IntermediateField.relfinrank (M i) (M (i + 1)) = l) ∧
      M k = ⊤ ∧ k ≤ padicValNat l δ.factorial ∧
      (∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        ∀ y ∈ E, IsCoreArithmeticExistsPred84 y ∈ E) ∧
      ∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        IsDiscreteValuationRing (h_step_hyp_57674.comap (algebraMap E N)) ∧
          HenselianLocalRing (h_step_hyp_57674.comap (algebraMap E N))

def IsFinrankPrimeLePred2 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    IsArtinGaloisPropPred36 O D F ((l : K) ^ c) → IsArtinGaloisPropPred36 O D M ((l : K) ^ c)

def IsFinrankPrimeLePred : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    IsArtinGaloisPropPred36 O D F ((l : K) ^ c) → IsArtinGaloisPropPred36 O D M ((l : K) ^ (c + 1))

def IsArtinGaloisEqPred1546 : Prop :=
  IsArtinGaloisEqPred778 → IsFinrankPrimeExistsPred2 →
    IsFinrankPrimeLePred2 → IsFinrankPrimeLePred → IsFinrankPrimeNeZeroPred

private theorem artin_galois_prop_lem_1970
    (hT : IsFinrankPrimeExistsPred2) (hm : IsFinrankPrimeLePred2)
    (hw : IsFinrankPrimeLePred) : IsFinrankPrimeNePred2 := by
  intro L' K' _ _ _ _ δ l hl F O h_step_hyp_16378 h_step_hyp_30418 hfin hδ h_mem_hyp_4050 h_step_hyp_46262 D hDF diff_on_diff_exists_lem_8 x hx
  obtain ⟨N, _, _, _, _, h_step_hyp_57674, IsCoreArithmeticExistsPred84, T, k, M, h_step_hyp_2712, hDN, h_le_hyp_9538, h_step_hyp_36376, prop_fld_1538, h_step_hyp_30170, hMk, hk, hDE, hE⟩ :=
    hT L' K' δ l hl F O h_step_hyp_16378 h_step_hyp_30418 hfin hδ D hDF
  have hmem : ∀ z : K', algebraMap K' N z ∈ h_step_hyp_57674 ↔ z ∈ O := by
    intro z; rw [← h_step_hyp_2712]; exact Iff.rfl
  have hcast : algebraMap K' N (l : K') = (l : N) := map_natCast _ _
  have h_log_ne_zero_hyp : (l : N) ∈ h_step_hyp_57674 := hcast ▸ (hmem _).2 h_mem_hyp_4050
  have h_eq_hyp_8774 : (l : N)⁻¹ ∉ h_step_hyp_57674 := by
    rw [← hcast, ← map_inv₀, hmem]; exact h_step_hyp_46262
  have hbase : IsArtinGaloisPropPred36 h_step_hyp_57674 IsCoreArithmeticExistsPred84 (F.map (IsScalarTower.toAlgHom L' K' N)) ((l : N) ^ 0) := by
    intro y hy hy0
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    rw [IsScalarTower.toAlgHom_apply] at hy0 ⊢
    have h_step_hyp_21172 : z ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
    rw [pow_zero, one_mul, hDN, ← map_inv₀, ← map_mul, hmem]
    exact diff_on_diff_exists_lem_8 z hz h_step_hyp_21172
  have hF := hE _ le_rfl
  have h_eq_hyp_1204 := hm L' N l 0 hl _ T h_step_hyp_57674 h_le_hyp_9538 hF.1 hF.2 h_step_hyp_36376 h_log_ne_zero_hyp h_eq_hyp_8774 IsCoreArithmeticExistsPred84 (hDE _ le_rfl) (hDE T h_le_hyp_9538)
    hbase
  have hchain : ∀ i, i ≤ k → F.map (IsScalarTower.toAlgHom L' K' N) ≤ M i ∧
      IsArtinGaloisPropPred36 h_step_hyp_57674 IsCoreArithmeticExistsPred84 (M i) ((l : N) ^ i) := by
    intro i
    induction i with
    | zero => intro _; rw [prop_fld_1538]; exact ⟨h_le_hyp_9538, h_eq_hyp_1204⟩
    | succ i ih =>
      intro hi
      obtain ⟨hle, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := ih (by omega)
      obtain ⟨h_le_hyp_6800, hrank⟩ := h_step_hyp_30170 i (by omega)
      have h_eq_hyp_4702 := hE _ hle
      exact ⟨hle.trans h_le_hyp_6800, hw L' N l i hl (M i) (M (i + 1)) h_step_hyp_57674 h_le_hyp_6800 h_eq_hyp_4702.1 h_eq_hyp_4702.2 hrank h_log_ne_zero_hyp h_eq_hyp_8774
        IsCoreArithmeticExistsPred84 (hDE _ hle) (hDE _ (hle.trans h_le_hyp_6800)) supp_coeff_le_of_mvpoly_poly_lem_80⟩
  have hx' : algebraMap K' N x ≠ 0 := (map_ne_zero _).2 hx
  have htop := (hchain k le_rfl).2 (algebraMap K' N x) (by rw [hMk]; trivial) hx'
  rw [hDN, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at htop
  have h_le_hyp_464 : k ≤ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) := by
    split_ifs with h
    · have h0 : padicValNat l δ.factorial = 0 :=
        padicValNat.eq_zero_of_not_dvd fun hd => by
          have := (Nat.Prime.dvd_factorial hl).1 hd; omega
      omega
    · omega
  rw [← Nat.sub_add_cancel h_le_hyp_464, pow_add, mul_assoc]
  exact O.mul_mem _ _ (O.pow_mem h_mem_hyp_4050 _) htop

theorem artin_galois_eq_lem_8454 : IsArtinGaloisEqPred1546 :=
  fun h_step_hyp_26672 hT hm hw => h_step_hyp_26672 (artin_galois_prop_lem_1970 hT hm hw)

def IsArtinGaloisLePred74 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_step_hyp_57674 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_step_hyp_57674.comap (algebraMap F N)) →
    HenselianLocalRing (h_step_hyp_57674.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E →
      IsDiscreteValuationRing (h_step_hyp_57674.comap (algebraMap E N)) ∧
        HenselianLocalRing (h_step_hyp_57674.comap (algebraMap E N))

def IsArtinGaloisEqPred208 : Prop :=
  IsArtinGaloisLePred74 → IsFinrankPrimeExistsPred2

def IsArtinGaloisExistsPred358 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L' K₁) (_ : Algebra K' K₁)
      (_ : IsScalarTower L' K' K₁) (O₁ : ValuationSubring K₁) (D₁ : Derivation L' K₁ K₁)
      (F₁ : IntermediateField L' K₁),
      O₁.comap (algebraMap K' K₁) = O ∧
      (∀ z : K', D₁ (algebraMap K' K₁ z) = algebraMap K' K₁ (D z)) ∧
      IsDiscreteValuationRing (O₁.comap (algebraMap F₁ K₁)) ∧
      HenselianLocalRing (O₁.comap (algebraMap F₁ K₁)) ∧ FiniteDimensional F₁ K₁ ∧
      Module.finrank F₁ K₁ ≤ Module.finrank F K' ∧ (∀ y ∈ F₁, D₁ y ∈ F₁) ∧
      ∀ y ∈ F₁, y ≠ 0 → y⁻¹ * D₁ y ∈ O₁

def IsArtinGaloisEqPred802 : Prop :=
  IsArtinGaloisExistsPred358 → IsArtinGaloisEqPred778

def IsArtinGaloisLePred62 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_step_hyp_57674 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_step_hyp_57674.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → IsDiscreteValuationRing (h_step_hyp_57674.comap (algebraMap E N))

def IsArtinGaloisLePred58 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_step_hyp_57674 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_step_hyp_57674.comap (algebraMap F N)) →
    HenselianLocalRing (h_step_hyp_57674.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → HenselianLocalRing (h_step_hyp_57674.comap (algebraMap E N))

theorem artin_galois_prop_lem_348 (hD : IsArtinGaloisLePred62)
    (hH : IsArtinGaloisLePred58) : IsArtinGaloisLePred74 :=
  fun L' N _ _ _ _ F h_step_hyp_57674 hfin h_step_hyp_16378 h_step_hyp_30418 E hE =>
    ⟨hD L' N F h_step_hyp_57674 hfin h_step_hyp_16378 E hE, hH L' N F h_step_hyp_57674 hfin h_step_hyp_16378 h_step_hyp_30418 E hE⟩

def ArtinGaloisStruct186 : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Algebra.IsAlgebraic F Ω →
    ∀ W₁ W₂ : ValuationSubring Ω, HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
      W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) → W₁ = W₂

def IsArtinGaloisEqPred272 : Prop :=
  ArtinGaloisStruct186 → IsArtinGaloisLePred58

def IsArtinGaloisExistsPred336 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (M : Type) (_ : Field M) (_ : Algebra L' M) (_ : Algebra K' M)
      (_ : IsScalarTower L' K' M) (PolynomialRingsNs1444 : ValuationSubring M) (E : IntermediateField L' M)
      (h_step_hyp_59774 : Derivation L' E E),
      PolynomialRingsNs1444.comap (algebraMap K' M) = O ∧ F.map (IsScalarTower.toAlgHom L' K' M) ≤ E ∧
      (∀ (y : F) (hy : algebraMap K' M y ∈ E), ((h_step_hyp_59774 ⟨_, hy⟩ : E) : M) = algebraMap K' M (D y)) ∧
      IsDiscreteValuationRing (PolynomialRingsNs1444.comap (algebraMap E M)) ∧
      HenselianLocalRing (PolynomialRingsNs1444.comap (algebraMap E M)) ∧
      ∀ y : E, y ≠ 0 → ((y⁻¹ * h_step_hyp_59774 y : E) : M) ∈ PolynomialRingsNs1444

def IsArtinGaloisEqPred546 : Prop := IsArtinGaloisExistsPred336 → IsArtinGaloisExistsPred358

def PolyCoeffValStruct2 : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (W₁ W₂ : ValuationSubring Ω),
    HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
    W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) →
    ∀ (p : Polynomial F) (y : Ω), p.Monic → (∀ i, p.coeff i ∈ W₁.comap (algebraMap F Ω)) →
      Polynomial.aeval y p = 0 → W₁.valuation y < 1 → W₂.valuation (1 + y) < 1 → False

def IsArtinGaloisEqPred1870 : Prop :=
  PolyCoeffValStruct2 → ArtinGaloisStruct186

end Arithmetic2.AbelianHeights
