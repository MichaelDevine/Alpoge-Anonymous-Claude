import Proofs.MatrixLinear.ArtinGaloisNs2BaseMultiplicativeSpectrumPoint
import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.ArtinGalois.MatrixLinearNs1896CoreArithmetic584

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F K : Type} [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem val_le_lem_4 (V : ValuationSubring F) {a b : F} (hb : b ≠ 0) : V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hb))]

theorem val_iff_lem_416 (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a ≤ (V.comap f).valuation b ↔ V.valuation (f a) ≤ V.valuation (f b) := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [val_le_lem_4 _ hb, val_le_lem_4 _ (by simpa using hb), ValuationSubring.mem_comap, map_div₀]

theorem val_iff_lem_466 (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a = (V.comap f).valuation b ↔ V.valuation (f a) = V.valuation (f b) := by
  simp only [le_antisymm_iff, val_iff_lem_416]

theorem val_exists_lem_154 (V : ValuationSubring K) (f : F →+* K) {ι : Type} (s : Finset ι) (g : ι → F) :
    ∃ a, (a = 0 ∨ ∃ i ∈ s, a = g i) ∧ s.sup (fun i => (V.comap f).valuation (g i)) = (V.comap f).valuation a ∧
      s.sup (fun i => V.valuation (f (g i))) = V.valuation (f a) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, .inl rfl, by simp [bot_eq_zero], by simp [bot_eq_zero]⟩
  obtain ⟨i, hi, h⟩ := s.exists_max_image (fun i => V.valuation (f (g i))) hs
  exact ⟨g i, .inr ⟨i, hi, rfl⟩,
    le_antisymm (Finset.sup_le fun j hj => (val_iff_lem_416 V f _ _).2 (h j hj))
      (Finset.le_sup (f := fun i => (V.comap f).valuation (g i)) hi),
    le_antisymm (Finset.sup_le h) (Finset.le_sup (f := fun i => V.valuation (f (g i))) hi)⟩

theorem val_iff_lem_346 (V : ValuationSubring F) (s : Finset F) (a : F) :
    a ∈ polynomial_rings_ne_zero_of_matrix_abs_lem s V ↔ V.valuation a ≤ s.sup V.valuation := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact Finset.le_sup hx
    | zero => simp
    | add x y _ _ hx hy => exact (V.valuation.map_add x y).trans (max_le hx hy)
    | smul c x _ hx =>
      have : c • x = (c : F) * x := rfl
      rw [this, map_mul]
      exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : a = 0 := by simpa [bot_eq_zero] using h
      simp [this]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_sup hs V.valuation
    obtain ⟨c, rfl⟩ := (V.valuation_le_iff _ _).1 (e ▸ h)
    exact Submodule.smul_mem _ c (Submodule.subset_span hi)

theorem matrix_linear_mem_lem_2108 {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} {U : Submodule V W} {c : F}
    (hc : c ∈ V) {w : W} (hw : w ∈ U) : c • w ∈ U := U.smul_mem ⟨c, hc⟩ hw

theorem val_iff_lem_422 {V : ValuationSubring F} (h : ∀ a, algebraMap Ω F a ∈ V) : V = ⊤ ∨ ∃ y : Place Ω F, y.R = V :=
  (em _).imp id fun h' => ⟨⟨V, h, h'⟩, rfl⟩

theorem val_iff_lem_288 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (y : Place Ω F) {a b : F} (hb : b ≠ 0) :
    y.R.valuation a ≤ y.R.valuation b ↔ y.suppSumProdDef (y.nat_deg_exists_lem b) a := by
  rw [val_le_lem_4 _ hb, hC.val_fld_892]
  by_cases ha : a = 0
  · simp [ha, Place.suppSumProdDef]
  · rw [y.matrix_linear_iff_lem_570 ha, y.matrix_linear_iff_lem_570 (div_ne_zero ha hb), y.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 ha hb, sub_nonneg]

theorem artin_galois_eq_lem_2210 {b : ArtinGaloisDefsNs6 L t} {V : ValuationSubring F} (h : MatrixLinearNs622 b.1 V) : Over L Ω V :=
  fun c => h _ (b.artin_galois_exists_lem_4 c)

theorem matrix_linear_eq_lem_9138 {p q : ArtinGaloisDefsNs6 L t → Prop} (h : WittSubspaceNs266 p) (hpq : ∀ b, p b → q b) : WittSubspaceNs266 q :=
  let ⟨a, h0, ha⟩ := h
  ⟨a, h0, fun b hb => hpq b (ha b hb)⟩

theorem matrix_linear_mem_lem_1184 (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) {ι : Type} (s : Finset ι) {p : ι → ArtinGaloisDefsNs6 L t → Prop}
    (h : ∀ i ∈ s, WittSubspaceNs266 (p i)) : WittSubspaceNs266 fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i s _ ih =>
    exact matrix_linear_eq_lem_9138 (mvpolyPolySumDef_62.both _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))) fun b hb => by
      simpa using hb

theorem artin_galois_ne_zero_lem_380 (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) (s : Finset Ω) :
    WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ a ∈ s, b.1 a ≤ 1 ∧ (a ≠ 0 → b.1 a = 1) :=
  matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 s fun a _ => by
    by_cases h : a = 0
    · exact ⟨1, one_ne_zero, by simp [h]⟩
    · exact ⟨a, h, fun b hb => ⟨hb.le, fun _ => hb⟩⟩

theorem artin_galois_exists_lem_386 (k : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) {p : ArtinGaloisDefsNs6 L t → Prop} (hp : WittSubspaceNs266 p) : ∃ b, p b := by
  obtain ⟨s, hs⟩ := (k.artin_galois_eq_lem_4804 h).finite CoreArithmeticNs172.IsWittSubspaceLePred2 p hp
  obtain ⟨hc, π, hπ, hs', -⟩ := (k.artin_galois_eq_lem_4804 h).card_le_lem_860 CoreArithmeticNs172.IsWittSubspaceLePred2
  obtain ⟨P, hP⟩ := @Infinite.exists_notMem_finset _ (@k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 L _ _ _ _ hc) (s.image π)
  obtain ⟨b, rfl⟩ := hπ P
  exact ⟨b, (hs b).resolve_right fun ⟨b', hb', e⟩ => hP (Finset.mem_image.2 ⟨b', hb', ((hs' b b').2 e).symm⟩)⟩

def sum_le_lem_4 {N N' : CoreArithmeticNs172 L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) : Ω ≃ₐ[N.1] Ω :=
  { γ.toRingEquiv with commutes' := fun a => γ.commutes ⟨a.1, h a.2⟩ }

theorem galois_exists_lem_2 {N N' : CoreArithmeticNs172 L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) (a : Ω) : sum_le_lem_4 h γ a = γ a := rfl

theorem schemes_curves_exists_of_scheme_lem_6 (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) {ι : Type} (s : Finset ι) (N : ι → CoreArithmeticNs172 L t) (N₀ : CoreArithmeticNs172 L t)
    (A : Finset Ω) : ∃ N' : CoreArithmeticNs172 L t, N₀.1 ≤ N'.1 ∧ (∀ i ∈ s, (N i).1 ≤ N'.1) ∧ (∀ a ∈ A, a ∈ N'.1) ∧
      IsGalois L⟮t⟯ N'.1 := by
  have : ∃ N₁ : CoreArithmeticNs172 L t, N₀.1 ≤ N₁.1 ∧ ∀ i ∈ s, (N i).1 ≤ N₁.1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨N₀, le_rfl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨N₁, h0, h1⟩ := ih
      have := N₁.2
      have := (N i).2
      refine ⟨⟨N₁.1 ⊔ (N i).1, inferInstance⟩, h0.trans le_sup_left, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact le_sup_right
      · exact (h1 j hj).trans le_sup_left
  obtain ⟨N₁, h0, h1⟩ := this
  obtain ⟨N', h2, h3, h4⟩ := mvpolyPolySumDef_62.level N₁ A
  exact ⟨N', h0.trans h2, fun i hi => (h1 i hi).trans h2, h3, h4⟩

def artinGaloisDef_1212 {ρ : ℕ} (κ : Fin ρ → Ω) : IsMultiplicativeSpectrumPoint F ρ →ₗ[F] F × F where
  toFun := rho κ
  map_add' g g' := by simp [rho, Finset.sum_add_distrib]
  map_smul' c g := by simp [rho, Finset.mul_sum]

theorem artin_galois_eq_lem_6238 {ρ : ℕ} (κ : Fin ρ → Ω) (g : IsMultiplicativeSpectrumPoint F ρ) : artinGaloisDef_1212 κ g = rho κ g := rfl

end Arithmetic2.Parshin.ArtinGaloisNs2
