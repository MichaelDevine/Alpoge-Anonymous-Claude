import Proofs.Valuation.ValuationDerivationMatrix3
import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap5

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F K : Type} [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem aux_lem_474 (V : ValuationSubring F) {a b : F} (hb : b ≠ 0) : V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hb))]

theorem comap_iff_of_ring_hom_lem_28 (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a ≤ (V.comap f).valuation b ↔ V.valuation (f a) ≤ V.valuation (f b) := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [aux_lem_474 _ hb, aux_lem_474 _ (by simpa using hb), ValuationSubring.mem_comap, map_div₀]

theorem comap_iff_of_ring_hom_lem_31 (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a = (V.comap f).valuation b ↔ V.valuation (f a) = V.valuation (f b) := by
  simp only [le_antisymm_iff, comap_iff_of_ring_hom_lem_28]

theorem comap_eq_zero_of_ring_hom_finset_lem (V : ValuationSubring K) (f : F →+* K) {ι : Type} (s : Finset ι) (g : ι → F) :
    ∃ a, (a = 0 ∨ ∃ i ∈ s, a = g i) ∧ s.sup (fun i => (V.comap f).valuation (g i)) = (V.comap f).valuation a ∧
      s.sup (fun i => V.valuation (f (g i))) = V.valuation (f a) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, .inl rfl, by simp [bot_eq_zero], by simp [bot_eq_zero]⟩
  obtain ⟨i, hi, h⟩ := s.exists_max_image (fun i => V.valuation (f (g i))) hs
  exact ⟨g i, .inr ⟨i, hi, rfl⟩,
    le_antisymm (Finset.sup_le fun j hj => (comap_iff_of_ring_hom_lem_28 V f _ _).2 (h j hj))
      (Finset.le_sup (f := fun i => (V.comap f).valuation (g i)) hi),
    le_antisymm (Finset.sup_le h) (Finset.le_sup (f := fun i => V.valuation (f (g i))) hi)⟩

theorem iff_of_finset_lem_49 (V : ValuationSubring F) (s : Finset F) (a : F) :
    a ∈ aux_sym_5846 s V ↔ V.valuation a ≤ s.sup V.valuation := by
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

theorem aux_lem_24988 {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} {U : Submodule V W} {c : F}
    (hc : c ∈ V) {w : W} (hw : w ∈ U) : c • w ∈ U := U.smul_mem ⟨c, hc⟩ hw

theorem aux_sym_9623 {V : ValuationSubring F} (h : ∀ a, algebraMap Ω F a ∈ V) : V = ⊤ ∨ ∃ y : aux_sym_9762 Ω F, y.R = V :=
  (em _).imp id fun h' => ⟨⟨V, h, h'⟩, rfl⟩

theorem aux_iff_lem_1184 [AuxNs699 Ω F] (hC : AuxNs2638) (y : aux_sym_9762 Ω F) {a b : F} (hb : b ≠ 0) :
    y.R.valuation a ≤ y.R.valuation b ↔ y.aux_decl_218 (y.aux_sym_61 b) a := by
  rw [aux_lem_474 _ hb, hC.aux_sym_1768]
  by_cases ha : a = 0
  · simp [ha, aux_sym_9762.aux_decl_218]
  · rw [y.aux_iff_lem_967 ha, y.aux_iff_lem_967 (div_ne_zero ha hb), y.aux_eq_lem_10546 hC.aux_sym_7194 ha hb, sub_nonneg]

theorem aux_lem_7139 {b : aux_sym_3292 L t} {V : ValuationSubring F} (h : AuxNs1608 b.1 V) : Over L Ω V :=
  fun c => h _ (b.alg_hom_le_lem c)

theorem aux_lem_21580 {p q : aux_sym_3292 L t → Prop} (h : AuxNs1717 p) (hpq : ∀ b, p b → q b) : AuxNs1717 q :=
  let ⟨a, h0, ha⟩ := h
  ⟨a, h0, fun b hb => hpq b (ha b hb)⟩

theorem mem_of_finset_lem_55 (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) {ι : Type} (s : Finset ι) {p : ι → aux_sym_3292 L t → Prop}
    (h : ∀ i ∈ s, AuxNs1717 (p i)) : AuxNs1717 fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i s _ ih =>
    exact aux_lem_21580 (aux_sym_6281.both _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))) fun b hb => by
      simpa using hb

theorem aux_lem_15195 (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) (s : Finset Ω) :
    AuxNs1717 fun b : aux_sym_3292 L t => ∀ a ∈ s, b.1 a ≤ 1 ∧ (a ≠ 0 → b.1 a = 1) :=
  mem_of_finset_lem_55 aux_sym_6281 s fun a _ => by
    by_cases h : a = 0
    · exact ⟨1, one_ne_zero, by simp [h]⟩
    · exact ⟨a, h, fun b hb => ⟨hb.le, fun _ => hb⟩⟩

theorem aux_exists_lem_222 (k : AuxStruct41) (h : AuxNs311 L t) {p : aux_sym_3292 L t → Prop} (hp : AuxNs1717 p) : ∃ b, p b := by
  obtain ⟨s, hs⟩ := (k.aux_sym_5298 h).finite AuxNs345.aux_decl_417 p hp
  obtain ⟨hc, π, hπ, hs', -⟩ := (k.aux_sym_5298 h).aux_sym_7738 AuxNs345.aux_decl_417
  obtain ⟨P, hP⟩ := @Infinite.exists_notMem_finset _ (@k.aux_sym_5632.fld_2430 L _ _ _ _ hc) (s.image π)
  obtain ⟨b, rfl⟩ := hπ P
  exact ⟨b, (hs b).resolve_right fun ⟨b', hb', e⟩ => hP (Finset.mem_image.2 ⟨b', hb', ((hs' b b').2 e).symm⟩)⟩

def aux_decl_171 {N N' : AuxNs345 L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) : Ω ≃ₐ[N.1] Ω :=
  { γ.toRingEquiv with commutes' := fun a => γ.commutes ⟨a.1, h a.2⟩ }

theorem eq_of_alg_hom_lem_133 {N N' : AuxNs345 L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) (a : Ω) : aux_decl_171 h γ a = γ a := rfl

theorem aux_lem_8729 (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) {ι : Type} (s : Finset ι) (N : ι → AuxNs345 L t) (N₀ : AuxNs345 L t)
    (A : Finset Ω) : ∃ N' : AuxNs345 L t, N₀.1 ≤ N'.1 ∧ (∀ i ∈ s, (N i).1 ≤ N'.1) ∧ (∀ a ∈ A, a ∈ N'.1) ∧
      IsGalois L⟮t⟯ N'.1 := by
  have : ∃ N₁ : AuxNs345 L t, N₀.1 ≤ N₁.1 ∧ ∀ i ∈ s, (N i).1 ≤ N₁.1 := by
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
  obtain ⟨N', h2, h3, h4⟩ := aux_sym_6281.level N₁ A
  exact ⟨N', h0.trans h2, fun i hi => (h1 i hi).trans h2, h3, h4⟩

def linearMapFinsetDef_5 {ρ : ℕ} (κ : Fin ρ → Ω) : aux_sym_5458 F ρ →ₗ[F] F × F where
  toFun := aux_sym_7793 κ
  map_add' g g' := by simp [aux_sym_7793, Finset.sum_add_distrib]
  map_smul' c g := by simp [aux_sym_7793, Finset.mul_sum]

theorem aux_eq_lem_9958 {ρ : ℕ} (κ : Fin ρ → Ω) (g : aux_sym_5458 F ρ) : linearMapFinsetDef_5 κ g = aux_sym_7793 κ g := rfl

end aux_sym_5167.AuxNs6225.AuxNs18
