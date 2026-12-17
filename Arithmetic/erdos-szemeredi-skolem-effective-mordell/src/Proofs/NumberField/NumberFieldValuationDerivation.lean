module
public import Proofs.NumberField.NumberFieldValuationAlgHom3
public import Proofs.NumberField.NumberFieldValuationSubmodule
public import Proofs.NumberField.NumberFieldValuationIdeal2
public import Proofs.NumberField.NumberFieldValuationKaehler

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual

open NumberField IsDedekindDomain AuxNs4886
open scoped NNReal

namespace AuxNs6258

section AuxNs3507

variable {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ}

def AuxNs5952 (v : Valuation F ℝ≥0) (T : Fin g → F) (f : F) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D aux_sym_7787 F f = ∑ i, a i • KaehlerDifferential.D aux_sym_7787 F (T i)

theorem alg_hom_of_valuation_nnreal_lem_3 (v : Valuation F ℝ≥0) (T : Fin g → F) (c : aux_sym_7787) :
    AuxNs5952 v T (algebraMap aux_sym_7787 F c) :=
  ⟨0, fun _ => by simp, by simp⟩

variable {v : Valuation F ℝ≥0} {T : Fin g → F} {x y : F}

theorem AuxNs5952.add (hx : AuxNs5952 v T x) (hy : AuxNs5952 v T y) : AuxNs5952 v T (x + y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a + b, fun i => (Valuation.map_add _ _ _).trans (max_le (ha i) (hb i)), ?_⟩
  rw [map_add, hxa, hyb, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

theorem AuxNs5952.mul (hx : AuxNs5952 v T x) (hy : AuxNs5952 v T y) (hx1 : v x ≤ 1) (hy1 : v y ≤ 1) :
    AuxNs5952 v T (x * y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨fun i => x * b i + y * a i, fun i => (Valuation.map_add _ _ _).trans (max_le ?_ ?_), ?_⟩
  · rw [map_mul]; exact mul_le_one' hx1 (hb i)
  · rw [map_mul]; exact mul_le_one' hy1 (ha i)
  · rw [Derivation.leibniz, hxa, hyb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [smul_smul, add_smul]

theorem AuxNs5952.aux_decl_130 (hx : AuxNs5952 v T x) (h1 : v x = 1) : AuxNs5952 v T x⁻¹ := by
  obtain ⟨a, ha, hxa⟩ := hx
  refine ⟨fun i => -x⁻¹ ^ 2 * a i, fun i => ?_, ?_⟩
  · rw [map_mul, Valuation.map_neg, map_pow, map_inv₀, h1, inv_one, one_pow, one_mul]
    exact ha i
  · rw [Derivation.leibniz_inv, hxa, Finset.smul_sum]
    simp only [smul_smul]

theorem of_number_field_ring_hom_lem_12 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {a : L →+* aux_sym_7787}
    {ψ : K →+* F} (aux_sym_446 : AuxNs3603 a ψ) {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K}
    {T : Fin g → K} (hch : AuxStruct170 w O T) (aux_sym_6589 : ∀ z ∈ O, v (ψ z) ≤ 1) {z : K} (hz : z ∈ O) :
    AuxNs5952 v (ψ ∘ T) (ψ z) := by
  obtain ⟨c, hc, hD⟩ := hch.span z hz
  letI : Algebra L aux_sym_7787 := a.toAlgebra
  letI : Algebra K F := ψ.toAlgebra
  letI : Algebra L F := (ψ.comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L aux_sym_7787 F := IsScalarTower.of_algebraMap_eq fun y => RingHom.congr_fun aux_sym_446.1 y
  exact ⟨fun i => ψ (c i), fun i => aux_sym_6589 _ (hc i),
    AuxNs6285.kaehler_alg_hom_lem (L₄ := aux_sym_7787) (aux_sym_2985 := F) T z c hD⟩

end AuxNs3507

section Constants

theorem aux_le_lem_3347 (s : aux_sym_3292) {L : Type} [Field L] [NumberField L] (a : L →+* aux_sym_7787) (r : 𝓞 L) :
    s.v (a r) ≤ 1 := by
  have hint : IsIntegral ℤ (a r) := (RingOfIntegers.isIntegral_coe r).map a.toIntAlgHom
  exact (Valuation.integer.integers s.v).mem_of_integral (hint.tower_top (A := s.v.integer))

theorem iff_of_valuation_lem_16 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem iff_of_number_field_ring_hom_lem_3 {s : aux_sym_3292} {L : Type} [Field L] [NumberField L] {a : L →+* aux_sym_7787}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.AuxNs4698 a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [iff_of_valuation_lem_16 _ ((map_ne_zero a).2 hc), iff_of_valuation_lem_16 _ hc, ← map_inv₀, hw]

theorem aux_lem_32368 (s : aux_sym_3292) {L : Type} [Field L] [NumberField L] (a : L →+* aux_sym_7787) :
    ∃ w : HeightOneSpectrum (𝓞 L), s.AuxNs4698 a w := by
  classical
  let f : 𝓞 L →+* aux_sym_7787 := a.comp (algebraMap (𝓞 L) L)
  have hle : ∀ r, s.v (f r) ≤ 1 := aux_le_lem_3347 s a
  let P : Ideal (𝓞 L) :=
    { carrier := {r | s.v (f r) < 1}
      add_mem' := fun {x y} (hx : s.v (f x) < 1) (hy : s.v (f y) < 1) => show s.v (f (x + y)) < 1 by
        rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := show s.v (f 0) < 1 by simp
      smul_mem' := fun c x (hx : s.v (f x) < 1) => show s.v (f (c * x)) < 1 by
        rw [map_mul, map_mul]; exact (mul_le_of_le_one_left' (hle c)).trans_lt hx }
  have hmem : ∀ r, r ∈ P ↔ s.v (f r) < 1 := fun _ => Iff.rfl
  have hP : P.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 := (hmem 1).1 (h ▸ Submodule.mem_top)
      simp at h1
    · by_contra aux_sym_8036
      simp only [not_or, hmem, not_lt] at aux_sym_8036
      have h2 := (hmem _).1 hxy
      rw [map_mul, map_mul, le_antisymm (hle x) aux_sym_8036.1, le_antisymm (hle y) aux_sym_8036.2, one_mul] at h2
      exact lt_irrefl _ h2
  have hp : (s.p : aux_sym_7787) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
  have aux_sym_8036 : P ≠ ⊥ := by
    intro h
    have hpP : (s.p : 𝓞 L) ∈ P := (hmem _).2 (by rw [map_natCast]; exact s.lt)
    rw [h, Ideal.mem_bot] at hpP
    have := congrArg f hpP
    rw [map_natCast, map_zero] at this
    exact hp this
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP, aux_sym_8036⟩
  refine ⟨w, fun c => ?_⟩
  have key := AuxNs3081.aux_lem_32455 L w (s.v.comap a).valuationSubring (fun r => hle r)
    (fun r hr x hx h1 => by
      have h2 : s.v (a ((r : L) * x)) < 1 := by
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le ((hmem r).1 hr) hx
      rw [h1, map_one, map_one] at h2
      exact lt_irrefl _ h2) c
  exact key

theorem of_number_field_ring_hom_lem_10 {s : aux_sym_3292} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* aux_sym_7787} {a' : L' →+* aux_sym_7787} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.AuxNs4698 a w) (hw' : s.AuxNs4698 a' w') :
    IsAbovePlaceInternal w w' := fun c => by
  rw [← iff_of_number_field_ring_hom_lem_3 hw', ← iff_of_number_field_ring_hom_lem_3 hw, ← RingHom.comp_apply, hb]

theorem of_number_field_ring_hom_lem_7 {L : Type} [Field L] [NumberField L] (a : L →+* aux_sym_7787) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L aux_sym_7787) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L aux_sym_7787 := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ aux_sym_7787) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

end Constants

end AuxNs6258

open AuxNs6258 in
theorem aux_lem_14125 (hA : AuxNs4642) (hB : AuxNs4170) : auxDef_12647 := by
  intro _ h_step_5902 _ h_step_5444 aux_sym_4697 L K F _ _ _ _ _ _ a ψ aux_sym_446 g s w O T h_step_12413 hch aux_sym_2060
  classical
  obtain ⟨wK, hwK, h_step_9606⟩ := hA L K w O (s.v.comap a) hch.smooth hch.above fun c => h_step_12413 c
  obtain ⟨v, hvc, h_step_6156⟩ := h_step_5902 L aux_sym_7787 K F a (algebraMap L K) (algebraMap aux_sym_7787 F) ψ s.v wK aux_sym_446
    (of_number_field_ring_hom_lem_7 a) fun x => (h_step_9606 x).symm
  have h_step_43541 : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => by rw [h_step_6156]; exact hwK x
  obtain ⟨hfin, aux_sym_10764⟩ := aux_sym_4697 L K F a ψ aux_sym_446
  have h_step_29544 : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : aux_sym_7787), (S : Set F) ⊆ K₁ ∧
      algebraMap aux_sym_7787 F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → AuxNs5952 v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* aux_sym_7787 := algebraMap L₁ aux_sym_7787
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, aux_sym_3246⟩ := aux_sym_10764 L₁ b a' hab
    obtain ⟨ψ', h_step_42591, h_step_53126, hrange⟩ := aux_sym_3246 K' hK'
    obtain ⟨w', hw'⟩ := aux_lem_32368 s a'
    letI : Algebra L L₁ := b.toAlgebra
    have h_step_25307 : IsAbovePlaceInternal w w' := of_number_field_ring_hom_lem_10 hab h_step_12413 hw'
    have h_step_6579 : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, h_step_53126]
    have h_step_14786 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, h_step_42591.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, h_step_27226, h_step_43002⟩ := hB L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' h_step_25307
      (fun x => by rw [Valuation.comap_apply, h_step_6579]; exact h_step_43541 x)
      (fun c => by rw [Valuation.comap_apply, h_step_14786]; exact hw' c)
    rw [Valuation.comap_apply, h_step_14786] at hr1
    simp only [Valuation.comap_apply, h_step_14786] at h_step_27226
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := h_step_27226 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [h_step_14786, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | aux_sym_1930
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n aux_sym_1930] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ AuxNs5952 v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, h_step_53126]
        exact ⟨(h_step_43541 o).2 ho, of_number_field_ring_hom_lem_12 aux_sym_446 hch (fun z hz => (h_step_43541 z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, h_step_42591.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), alg_hom_of_valuation_nnreal_lem_3 v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have h_step_1872 : Set.range a' = (L₁ : Set aux_sym_7787) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, h_step_1872]
      exact hS
    · rw [← RingHom.comp_apply, h_step_42591.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact h_step_27226 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, aux_sym_5826⟩ := h_step_43002 y hx1
      simp only [Valuation.comap_apply] at hvt
      have aux_sym_9449 : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have aux_sym_2075 : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← aux_sym_5826, map_mul, mul_inv_cancel_right₀ aux_sym_9449]
      rw [aux_sym_2075]
      exact (hA z hz).2.mul ((hA t ht).2.aux_decl_130 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨v, ⟨hvc, fun S => ?_⟩, ⟨((h_step_5444 L K F a ψ aux_sym_446 g 1 T).1).1 aux_sym_2060, fun i => (h_step_43541 _).2 (hch.mem i),
    fun f hf => ?_⟩, fun x => (h_step_43541 x).symm⟩
  · obtain ⟨K₁, π, hS, hπ, aux_sym_5293, h_step_13317, h_step_27226, -⟩ := h_step_29544 S
    exact ⟨K₁, π, hS, hπ, aux_sym_5293, h_step_13317, h_step_27226⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := h_step_29544 {f}
    exact hfr f (hS (by simp)) hf

public theorem aux_lem_18862 : auxDef_12647 := aux_lem_14125 AuxNs6258.aux_lem_10042 AuxNs6258.AuxNs4170.aux_lem_14390

end aux_sym_5167.aux_sym_6953.Dual
