module
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs289

namespace aux_sym_3292
variable {K : Type} [Field K] (σ : aux_sym_3292 K)

theorem aux_sym_6400 {g : K} (hg : g ∈ σ.z.A) : σ.z.val g = σ.z.φ ⟨g, hg⟩ := by
  simp only [AuxStruct13.val, hg, ↓reduceDIte]

theorem aux_sym_1094 (g : K) : 0 ≤ σ.size g := σ.w.nonneg _

theorem aux_lt_lem_433 : 0 < σ.μ := lt_of_lt_of_le one_pos σ.one_le

theorem aux_eq_zero_lem_4 : σ.size 0 = 0 := by
  rw [size, σ.aux_sym_6400 σ.z.A.zero_mem]
  show σ.w (σ.z.φ 0) = 0
  rw [map_zero, map_zero]

theorem aux_eq_lem_233 : σ.size 1 = 1 := by
  rw [size, σ.aux_sym_6400 σ.z.A.one_mem]
  show σ.w (σ.z.φ 1) = 1
  rw [map_one, map_one]

theorem aux_sym_9371 {a b : K} (ha : a ∈ σ.z.A) (hb : b ∈ σ.z.A) : σ.size (a * b) = σ.size a * σ.size b := by
  rw [size, size, size, σ.aux_sym_6400 ha, σ.aux_sym_6400 hb, σ.aux_sym_6400 (σ.z.A.mul_mem ha hb), ← map_mul σ.w,
    ← map_mul σ.z.φ]
  rfl

theorem aux_le_lem_4852 {a b : K} (ha : a ∈ σ.z.A) (hb : b ∈ σ.z.A) :
    σ.size (a + b) ≤ σ.μ * max (σ.size a) (σ.size b) := by
  have h : σ.z.val (a + b) = σ.z.val a + σ.z.val b := by
    rw [σ.aux_sym_6400 ha, σ.aux_sym_6400 hb, σ.aux_sym_6400 (σ.z.A.add_mem ha hb), ← map_add]
    rfl
  rw [size, h]
  exact σ.add_le _ _

theorem aux_sym_8390 {a : K} (ha : a ∈ σ.z.A) : σ.size (-a) = σ.size a := by
  have h : σ.z.val (-a) = -σ.z.val a := by
    rw [σ.aux_sym_6400 ha, σ.aux_sym_6400 (σ.z.A.neg_mem ha), ← map_neg]
    rfl
  rw [size, size, h, AbsoluteValue.map_neg]

theorem aux_eq_lem_12055 {g : K} (hg : g ≠ 0) (h₁ : g ∈ σ.z.A) (h₂ : g⁻¹ ∈ σ.z.A) :
    σ.size g * σ.size g⁻¹ = 1 := by
  rw [← σ.aux_sym_9371 h₁ h₂, mul_inv_cancel₀ hg, σ.aux_eq_lem_233]

end aux_sym_3292

section Limit
variable {K ι : Type} [Field K] (U : Ultrafilter ι) (σ : ι → aux_sym_3292 K) (hA : ∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A)

def subringEventuallyFilterDef : Subring K where
  carrier := {g | ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n}
  zero_mem' := ⟨0, Filter.Eventually.of_forall fun i => by rw [(σ i).aux_eq_zero_lem_4, pow_zero]; exact zero_le_one⟩
  one_mem' := ⟨0, Filter.Eventually.of_forall fun i => by rw [(σ i).aux_eq_lem_233, pow_zero]⟩
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    filter_upwards [hn, hm, hA a, hA b] with i h₁ h₂ ha hb
    rw [(σ i).aux_sym_9371 ha hb, pow_add]
    exact mul_le_mul h₁ h₂ ((σ i).aux_sym_1094 _) (pow_nonneg (σ i).aux_lt_lem_433.le _)
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m + 1, ?_⟩
    filter_upwards [hn, hm, hA a, hA b] with i h₁ h₂ ha hb
    have hμ := (σ i).one_le
    calc (σ i).size (a + b) ≤ (σ i).μ * max ((σ i).size a) ((σ i).size b) := (σ i).aux_le_lem_4852 ha hb
      _ ≤ (σ i).μ * (σ i).μ ^ max n m :=
        mul_le_mul_of_nonneg_left (max_le (h₁.trans (pow_le_pow_right₀ hμ (le_max_left n m)))
          (h₂.trans (pow_le_pow_right₀ hμ (le_max_right n m)))) (σ i).aux_lt_lem_433.le
      _ = (σ i).μ ^ (max n m + 1) := by rw [pow_succ, mul_comm]
  neg_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, by filter_upwards [hn, hA a] with i h ha; rwa [(σ i).aux_sym_8390 ha]⟩

theorem eventually_iff_lem_27 {g : K} :
    g ∈ subringEventuallyFilterDef U σ hA ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n := Iff.rfl

theorem aux_mem_lem_2086 (g : K) : g ∈ subringEventuallyFilterDef U σ hA ∨ g⁻¹ ∈ subringEventuallyFilterDef U σ hA := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact Or.inl (subringEventuallyFilterDef U σ hA).zero_mem
  by_cases h : ∀ᶠ i in U, (σ i).size g ≤ 1
  · exact Or.inl ((eventually_iff_lem_27 U σ hA).2 ⟨0, by simpa only [pow_zero] using h⟩)
  · refine Or.inr ((eventually_iff_lem_27 U σ hA).2 ⟨0, ?_⟩)
    filter_upwards [U.eventually_not.2 h, hA g, hA g⁻¹] with i hi h₁ h₂
    have h₃ := (σ i).aux_eq_lem_12055 hg h₁ h₂
    have h₄ := (σ i).aux_sym_1094 g⁻¹
    rw [pow_zero]
    rw [not_le] at hi
    nlinarith

def auxDef_4468 : ValuationSubring K :=
  ValuationSubring.ofSubring (subringEventuallyFilterDef U σ hA) (aux_mem_lem_2086 U σ hA)

theorem eventually_iff_lem_20 {g : K} :
    g ∈ auxDef_4468 U σ hA ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n :=
  ValuationSubring.mem_ofSubring _ _ _

theorem eventually_iff_lem_8 {g : K} (hg : g ≠ 0) :
    g⁻¹ ∉ auxDef_4468 U σ hA ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1 := by
  rw [eventually_iff_lem_20, not_exists]
  refine forall_congr' fun n => ?_
  rw [← Ultrafilter.eventually_not]
  refine Filter.eventually_congr ?_
  filter_upwards [hA g, hA g⁻¹] with i h₁ h₂
  have h := (σ i).aux_eq_lem_12055 hg h₁ h₂
  have hs : 0 < (σ i).size g := by
    rcases ((σ i).aux_sym_1094 g).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h
      exact absurd h zero_ne_one
  rw [not_le, eq_inv_of_mul_eq_one_right h, ← one_div, lt_div_iff₀ hs]

end Limit

theorem aux_iff_lem_1033 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx : x ≠ 0) :
    O.valuation x < 1 ↔ x⁻¹ ∉ O := by
  rw [← not_le, Valuation.one_le_val_iff _ hx, ValuationSubring.valuation_le_one_iff]

theorem alg_hom_iff_lem_67 {K : Type} [Field K] (h_step_47882 : ValuationSubring K) :
    ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K, algebraMap K _ g ∈ O ↔ g ∈ h_step_47882 := by
  set f := algebraMap K (AlgebraicClosure K)
  obtain ⟨O, hO⟩ := (h_step_47882.toLocalSubring.map f).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hO
  refine ⟨O, fun g => ⟨fun hg => ?_, fun hg => hle (Subring.mem_map.2 ⟨g, hg, rfl⟩)⟩⟩
  by_contra hg₀
  have aux_sym_8036 : g ≠ 0 := by
    rintro rfl
    exact hg₀ h_step_47882.zero_mem
  have hinv : g⁻¹ ∈ h_step_47882 := (h_step_47882.mem_or_inv_mem g).resolve_left hg₀
  let x : (h_step_47882.toLocalSubring.map f).toSubring := ⟨f g⁻¹, Subring.mem_map.2 ⟨g⁻¹, hinv, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle x) := by
    refine IsUnit.of_mul_eq_one ⟨f g, hg⟩ (Subtype.ext ?_)
    show f g⁻¹ * f g = 1
    rw [← map_mul, inv_mul_cancel₀ aux_sym_8036, map_one]
  obtain ⟨y, hy⟩ := (IsUnit.of_map (Subring.inclusion hle) x hu).exists_right_inv
  have h₁ : f g⁻¹ * (y : AlgebraicClosure K) = 1 := congrArg Subtype.val hy
  have h₂ : (y : AlgebraicClosure K) = f g := by
    rw [eq_inv_of_mul_eq_one_right h₁, map_inv₀, inv_inv]
  obtain ⟨z, hz, h_step_52450⟩ := Subring.mem_map.1 y.2
  rw [h₂] at h_step_52450
  exact hg₀ (f.injective h_step_52450 ▸ hz)

theorem aux_lem_4819 : algHomEventuallyDef := by
  intro K hK ι U σ hA
  obtain ⟨O, hO⟩ := alg_hom_iff_lem_67 (auxDef_4468 U σ hA)
  refine ⟨O, fun g => ⟨(hO g).trans (eventually_iff_lem_20 U σ hA), ?_⟩⟩
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero, map_zero]
    exact iff_of_true zero_lt_one fun n =>
      Filter.Eventually.of_forall fun i => by rw [(σ i).aux_eq_zero_lem_4, mul_zero]; exact zero_lt_one
  · rw [aux_iff_lem_1033 O ((map_ne_zero _).2 hg), ← map_inv₀, hO]
    exact eventually_iff_lem_8 U σ hA hg

end aux_sym_5167.V.AuxNs289
