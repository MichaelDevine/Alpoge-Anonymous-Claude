module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

def intermediateFieldDerivationDef_4 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (D : Derivation L' K' K') (F : IntermediateField L' K') (t : K') :
    Prop :=
  ∀ y ∈ F, y ≠ 0 → t * (y⁻¹ * D y) ∈ O

def intermediateFieldDerivationFinrankDef_6 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → (l : K') ∈ O → (l : K')⁻¹ ∉ O →
    ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) → (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∀ x : K', x ≠ 0 →
      (l : K') ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x) ∈ O

def auxDef_4751 : Prop :=
  intermediateFieldDerivationFinrankDef_6 → intermediateFieldDerivationFinrankDef_3

def intermediateFieldDerivationFinrankDef_4 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    ∃ (N : Type) (_ : Field N) (_ : Algebra L' N) (_ : Algebra K' N)
      (_ : IsScalarTower L' K' N) (h_step_51049 : ValuationSubring N) (aux_sym_1559 : Derivation L' N N)
      (T : IntermediateField L' N) (k : ℕ) (M : ℕ → IntermediateField L' N),
      h_step_51049.comap (algebraMap K' N) = O ∧
      (∀ z : K', aux_sym_1559 (algebraMap K' N z) = algebraMap K' N (D z)) ∧
      F.map (IsScalarTower.toAlgHom L' K' N) ≤ T ∧
      ¬ l ∣ IntermediateField.relfinrank (F.map (IsScalarTower.toAlgHom L' K' N)) T ∧
      M 0 = T ∧
      (∀ i < k, M i ≤ M (i + 1) ∧ IntermediateField.relfinrank (M i) (M (i + 1)) = l) ∧
      M k = ⊤ ∧ k ≤ padicValNat l δ.factorial ∧
      (∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        ∀ y ∈ E, aux_sym_1559 y ∈ E) ∧
      ∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        IsDiscreteValuationRing (h_step_51049.comap (algebraMap E N)) ∧
          HenselianLocalRing (h_step_51049.comap (algebraMap E N))

def intermediateFieldDerivationAlgHomDef_10 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    intermediateFieldDerivationDef_4 O D F ((l : K) ^ c) → intermediateFieldDerivationDef_4 O D M ((l : K) ^ c)

def intermediateFieldDerivationAlgHomDef_2 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    intermediateFieldDerivationDef_4 O D F ((l : K) ^ c) → intermediateFieldDerivationDef_4 O D M ((l : K) ^ (c + 1))

def auxDef_9922 : Prop :=
  auxDef_4751 → intermediateFieldDerivationFinrankDef_4 →
    intermediateFieldDerivationAlgHomDef_10 → intermediateFieldDerivationAlgHomDef_2 → intermediateFieldDerivationFinrankDef_3

private theorem aux_lem_20959
    (hT : intermediateFieldDerivationFinrankDef_4) (hm : intermediateFieldDerivationAlgHomDef_10)
    (hw : intermediateFieldDerivationAlgHomDef_2) : intermediateFieldDerivationFinrankDef_6 := by
  intro L' K' _ _ _ _ δ l hl F O h_step_14422 h_step_26846 hfin hδ h_step_52099 h_step_40851 D hDF aux_sym_5417 x hx
  obtain ⟨N, _, _, _, _, h_step_51049, aux_sym_1559, T, k, M, h_step_2341, hDN, h_step_33908, h_step_32097, aux_sym_7333, h_step_26634, hMk, hk, hDE, hE⟩ :=
    hT L' K' δ l hl F O h_step_14422 h_step_26846 hfin hδ D hDF
  have hmem : ∀ z : K', algebraMap K' N z ∈ h_step_51049 ↔ z ∈ O := by
    intro z; rw [← h_step_2341]; exact Iff.rfl
  have hcast : algebraMap K' N (l : K') = (l : N) := map_natCast _ _
  have h_step_8977 : (l : N) ∈ h_step_51049 := hcast ▸ (hmem _).2 h_step_52099
  have h_step_50100 : (l : N)⁻¹ ∉ h_step_51049 := by
    rw [← hcast, ← map_inv₀, hmem]; exact h_step_40851
  have hbase : intermediateFieldDerivationDef_4 h_step_51049 aux_sym_1559 (F.map (IsScalarTower.toAlgHom L' K' N)) ((l : N) ^ 0) := by
    intro y hy hy0
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    rw [IsScalarTower.toAlgHom_apply] at hy0 ⊢
    have h_step_18726 : z ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
    rw [pow_zero, one_mul, hDN, ← map_inv₀, ← map_mul, hmem]
    exact aux_sym_5417 z hz h_step_18726
  have hF := hE _ le_rfl
  have h_step_6903 := hm L' N l 0 hl _ T h_step_51049 h_step_33908 hF.1 hF.2 h_step_32097 h_step_8977 h_step_50100 aux_sym_1559 (hDE _ le_rfl) (hDE T h_step_33908)
    hbase
  have hchain : ∀ i, i ≤ k → F.map (IsScalarTower.toAlgHom L' K' N) ≤ M i ∧
      intermediateFieldDerivationDef_4 h_step_51049 aux_sym_1559 (M i) ((l : N) ^ i) := by
    intro i
    induction i with
    | zero => intro _; rw [aux_sym_7333]; exact ⟨h_step_33908, h_step_6903⟩
    | succ i ih =>
      intro hi
      obtain ⟨hle, aux_sym_7917⟩ := ih (by omega)
      obtain ⟨h_step_24407, hrank⟩ := h_step_26634 i (by omega)
      have h_step_27188 := hE _ hle
      exact ⟨hle.trans h_step_24407, hw L' N l i hl (M i) (M (i + 1)) h_step_51049 h_step_24407 h_step_27188.1 h_step_27188.2 hrank h_step_8977 h_step_50100
        aux_sym_1559 (hDE _ hle) (hDE _ (hle.trans h_step_24407)) aux_sym_7917⟩
  have hx' : algebraMap K' N x ≠ 0 := (map_ne_zero _).2 hx
  have htop := (hchain k le_rfl).2 (algebraMap K' N x) (by rw [hMk]; trivial) hx'
  rw [hDN, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at htop
  have h_step_1651 : k ≤ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) := by
    split_ifs with h
    · have h0 : padicValNat l δ.factorial = 0 :=
        padicValNat.eq_zero_of_not_dvd fun hd => by
          have := (Nat.Prime.dvd_factorial hl).1 hd; omega
      omega
    · omega
  rw [← Nat.sub_add_cancel h_step_1651, pow_add, mul_assoc]
  exact O.mul_mem _ _ (O.pow_mem h_step_52099 _) htop

theorem aux_lem_26737 : auxDef_9922 :=
  fun h_step_23599 hT hm hw => h_step_23599 (aux_lem_20959 hT hm hw)

def intermediateFieldAlgHomComapDef_4 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_step_51049 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_step_51049.comap (algebraMap F N)) →
    HenselianLocalRing (h_step_51049.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E →
      IsDiscreteValuationRing (h_step_51049.comap (algebraMap E N)) ∧
        HenselianLocalRing (h_step_51049.comap (algebraMap E N))

def auxDef_1541 : Prop :=
  intermediateFieldAlgHomComapDef_4 → intermediateFieldDerivationFinrankDef_4

def intermediateFieldDerivationFinrankDef_5 : Prop :=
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

def auxDef_4931 : Prop :=
  intermediateFieldDerivationFinrankDef_5 → auxDef_4751

def intermediateFieldAlgHomComapDef_3 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_step_51049 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_step_51049.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → IsDiscreteValuationRing (h_step_51049.comap (algebraMap E N))

def intermediateFieldAlgHomComapDef_2 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_step_51049 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_step_51049.comap (algebraMap F N)) →
    HenselianLocalRing (h_step_51049.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → HenselianLocalRing (h_step_51049.comap (algebraMap E N))

theorem aux_lem_3777 (hD : intermediateFieldAlgHomComapDef_3)
    (hH : intermediateFieldAlgHomComapDef_2) : intermediateFieldAlgHomComapDef_4 :=
  fun L' N _ _ _ _ F h_step_51049 hfin h_step_14422 h_step_26846 E hE =>
    ⟨hD L' N F h_step_51049 hfin h_step_14422 E hE, hH L' N F h_step_51049 hfin h_step_14422 h_step_26846 E hE⟩

def algHomComapDef_3 : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Algebra.IsAlgebraic F Ω →
    ∀ W₁ W₂ : ValuationSubring Ω, HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
      W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) → W₁ = W₂

def auxDef_1918 : Prop :=
  algHomComapDef_3 → intermediateFieldAlgHomComapDef_2

def intermediateFieldDerivationAlgHomDef_5 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (M : Type) (_ : Field M) (_ : Algebra L' M) (_ : Algebra K' M)
      (_ : IsScalarTower L' K' M) (aux_sym_6624 : ValuationSubring M) (E : IntermediateField L' M)
      (h_step_52887 : Derivation L' E E),
      aux_sym_6624.comap (algebraMap K' M) = O ∧ F.map (IsScalarTower.toAlgHom L' K' M) ≤ E ∧
      (∀ (y : F) (hy : algebraMap K' M y ∈ E), ((h_step_52887 ⟨_, hy⟩ : E) : M) = algebraMap K' M (D y)) ∧
      IsDiscreteValuationRing (aux_sym_6624.comap (algebraMap E M)) ∧
      HenselianLocalRing (aux_sym_6624.comap (algebraMap E M)) ∧
      ∀ y : E, y ≠ 0 → ((y⁻¹ * h_step_52887 y : E) : M) ∈ aux_sym_6624

def auxDef_3371 : Prop := intermediateFieldDerivationAlgHomDef_5 → intermediateFieldDerivationFinrankDef_5

def polyAlgHomCoeffDef_5 : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (W₁ W₂ : ValuationSubring Ω),
    HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
    W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) →
    ∀ (p : Polynomial F) (y : Ω), p.Monic → (∀ i, p.coeff i ∈ W₁.comap (algebraMap F Ω)) →
      Polynomial.aeval y p = 0 → W₁.valuation y < 1 → W₂.valuation (1 + y) < 1 → False

def auxDef_11908 : Prop :=
  polyAlgHomCoeffDef_5 → algHomComapDef_3

end aux_sym_5167.aux_sym_6953
