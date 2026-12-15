import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs1786

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def core_arithmetic_eq_of_matrix_lem_476 (h : CoreArithmeticValuesNs L t) (s : Finset Ω) : CoreArithmeticNs172 L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ (s : Set Ω), by
    have := h.alg
    exact IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩

theorem artin_galois_le_lem_1682 (h : CoreArithmeticValuesNs L t) {s : Finset Ω} {x : Ω} (hx : x ∈ s) : x ∈ (core_arithmetic_eq_of_matrix_lem_476 h s).1 :=
  IntermediateField.subset_adjoin _ _ hx

theorem core_arithmetic_le_lem_6248 (h : CoreArithmeticValuesNs L t) {s : Finset Ω} {N : CoreArithmeticNs172 L t} (hs : ∀ x ∈ s, x ∈ N.1) :
    (core_arithmetic_eq_of_matrix_lem_476 h s).1 ≤ N.1 :=
  IntermediateField.adjoin_le_iff.mpr fun x hx => hs x hx

theorem artin_galois_iff_lem_136 (k : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) (N : CoreArithmeticNs172 L t) (π : ArtinGaloisDefsNs6 L t → Place L N.1)
    (h_step_hyp_30152 : ∀ b (a : N.1), matrixLinearDef_900 (b.1 a) = (π b).nat_deg_exists_lem a * b.tensor_liouville_prop_lem_2 N) [MatrixLinearNs232 L N.1] (b : ArtinGaloisDefsNs6 L t)
    (x : N.1) : x ∈ (π b).R ↔ b.1 x ≤ 1 := by
  rw [k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_892 L N.1 (π b) x]
  unfold Place.suppSumProdDef
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : (x : Ω) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hb : 0 < b.1 (x : Ω) := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).mpr hx'
  have hu := ((k.artin_galois_eq_lem_4804 h).deriv_norm_eventually_lem N b).1
  have hl := h_step_hyp_30152 b x
  unfold matrixLinearDef_900 at hl
  simp only [hx, false_or]
  have hb' : (0 : ℝ) < (b.1 (x : Ω) : ℝ) := by exact_mod_cast hb
  constructor
  · intro ho
    have h1 : (0 : ℝ) ≤ ((π b).nat_deg_exists_lem x : ℝ) * b.tensor_liouville_prop_lem_2 N :=
      mul_nonneg (by exact_mod_cast ho) hu.le
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := by linarith
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := (Real.log_nonpos_iff hb'.le).mp h2
    exact_mod_cast h3
  · intro hle
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := (Real.log_nonpos_iff hb'.le).mpr h3
    have h1 : (0 : ℝ) ≤ ((π b).nat_deg_exists_lem x : ℝ) * b.tensor_liouville_prop_lem_2 N := by linarith
    have h4 : (0 : ℝ) ≤ ((π b).nat_deg_exists_lem x : ℝ) := nonneg_of_mul_nonneg_left h1 hu
    exact_mod_cast h4

theorem artin_galois_eq_lem_1044 {k F : Type} [Field k] [Field F] [Algebra k F] (P Q : Place k F)
    (hPQ : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases hPQ
  rfl

theorem artin_galois_prop_lem_1140 (k : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) (N : CoreArithmeticNs172 L t) (b b' : ArtinGaloisDefsNs6 L t)
    (h_ne_zero_hyp_1932 : ∀ x ∈ N.1, b.1 x ≤ 1 ↔ b'.1 x ≤ 1) : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' := by
  obtain ⟨hc, π, -, hiff, h_step_hyp_30152, -⟩ := (k.artin_galois_eq_lem_4804 h).card_le_lem_860 N
  have := hc
  rw [← hiff]
  apply artin_galois_eq_lem_1044
  ext x
  rw [artin_galois_iff_lem_136 k h N π h_step_hyp_30152, artin_galois_iff_lem_136 k h N π h_step_hyp_30152]
  exact h_ne_zero_hyp_1932 x x.2

theorem artin_galois_eq_lem_5900 (k : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (N : CoreArithmeticNs172 L t) (a : Ω) (ha : a ∈ N.1)
    (h_subset_hyp_164 : algebraMap Ω K a ∉ V) : ∃ b : ArtinGaloisDefsNs6 L t, ∀ x ∈ N.1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  obtain ⟨hc, π, hsurj, -, h_step_hyp_30152, -⟩ := (k.artin_galois_eq_lem_4804 h).card_le_lem_860 N
  have := hc
  let R : ValuationSubring N.1 := V.comap ((algebraMap Ω K).comp (algebraMap N.1 Ω))
  have hR : ∀ x : N.1, x ∈ R ↔ algebraMap Ω K x ∈ V := fun x => Iff.rfl
  let P : Place L N.1 :=
    { R := R
      prop_fld_770 := fun c => by
        rw [hR]
        exact hV c
      ne_top := fun htop => h_subset_hyp_164 (by
        have : (⟨a, ha⟩ : N.1) ∈ R := by rw [htop]; exact ValuationSubring.mem_top _
        exact (hR _).mp this) }
  obtain ⟨b, hb⟩ := hsurj P
  refine ⟨b, fun x hx => ?_⟩
  have := artin_galois_iff_lem_136 k h N π h_step_hyp_30152 b ⟨x, hx⟩
  rw [hb] at this
  exact this.symm.trans (hR ⟨x, hx⟩)

end ArtinGaloisNs1786

namespace ArtinGaloisNs1786

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem artin_galois_iff_lem_754 (k : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (a : Ω) (h_subset_hyp_164 : algebraMap Ω K a ∉ V) :
    ∃ b : ArtinGaloisDefsNs6 L t, ∀ x, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  have hD : ∀ s : Finset Ω, ∃ b : ArtinGaloisDefsNs6 L t,
      ∀ x ∈ (core_arithmetic_eq_of_matrix_lem_476 h (insert a s)).1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := fun s =>
    artin_galois_eq_lem_5900 k h V hV _ a (artin_galois_le_lem_1682 h (Finset.mem_insert_self a s)) h_subset_hyp_164
  choose B hB using hD
  let f : Ω → ℝ≥0 := fun x => (B {x}).1 x
  have hf : ∀ s x, x ∈ (core_arithmetic_eq_of_matrix_lem_476 h (insert a s)).1 → f x = (B s).1 x := by
    intro s x hx
    have hle : (core_arithmetic_eq_of_matrix_lem_476 h (insert a {x})).1 ≤ (core_arithmetic_eq_of_matrix_lem_476 h (insert a s)).1 := by
      apply core_arithmetic_le_lem_6248
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact artin_galois_le_lem_1682 h (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.mp hy]
        exact hx
    have hs := artin_galois_prop_lem_1140 k h (core_arithmetic_eq_of_matrix_lem_476 h (insert a {x})) (B {x}) (B s) fun y hy =>
      (hB {x} y hy).trans (hB s y (hle hy)).symm
    exact hs x (artin_galois_le_lem_1682 h (by simp))
  have core_arithmetic_prop_lem_2620 : ∀ s x, x ∈ s → x ∈ (core_arithmetic_eq_of_matrix_lem_476 h (insert a s)).1 := fun s x hx =>
    artin_galois_le_lem_1682 h (Finset.mem_insert_of_mem hx)
  let v : Valuation Ω ℝ≥0 :=
    { toFun := f
      map_zero' := by
        show (B {0}).1 0 = 0
        exact map_zero _
      map_one' := by
        show (B {1}).1 1 = 1
        exact map_one _
      map_mul' := fun x y => by
        have hx := core_arithmetic_prop_lem_2620 {x, y} x (by simp)
        have hy := core_arithmetic_prop_lem_2620 {x, y} y (by simp)
        show f (x * y) = f x * f y
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x * y) (mul_mem hx hy), map_mul]
      map_add_le_max' := fun x y => by
        have hx := core_arithmetic_prop_lem_2620 {x, y} x (by simp)
        have hy := core_arithmetic_prop_lem_2620 {x, y} y (by simp)
        show f (x + y) ≤ max (f x) (f y)
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x + y) (add_mem hx hy)]
        exact Valuation.map_add _ _ _ }
  have core_arithmetic_eq_lem_15176 : ∀ x, v x = f x := fun _ => rfl
  have hcst : ∀ (N : CoreArithmeticNs172 L t) (c : L), algebraMap L Ω c ∈ N.1 := fun N c =>
    N.1.algebraMap_mem ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩
  have ht : ∀ N : CoreArithmeticNs172 L t, t ∈ N.1 := fun N =>
    N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have mvpoly_poly_submodule_exists_lem_6 : (∀ c : L, c ≠ 0 → v (algebraMap L Ω c) = 1) ∧
      (matrixLinearDef_900 (v t) = -1 ∨ ∃ c : L, matrixLinearDef_900 (v (t - algebraMap L Ω c)) = 1) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [core_arithmetic_eq_lem_15176, hf ∅ _ (hcst _ c)]
      exact (B ∅).2.1 c hc
    · have h2 := (B ∅).2.2
      rw [core_arithmetic_eq_lem_15176, hf ∅ t (ht _)]
      simp only [core_arithmetic_eq_lem_15176]
      rcases h2 with h2 | ⟨c, hc⟩
      · exact Or.inl h2
      · refine Or.inr ⟨c, ?_⟩
        rw [hf ∅ _ (sub_mem (ht _) (hcst _ c))]
        exact hc
  refine ⟨⟨v, mvpoly_poly_submodule_exists_lem_6⟩, fun x => ?_⟩
  show f x ≤ 1 ↔ _
  exact hB {x} x (core_arithmetic_prop_lem_2620 {x} x (by simp))

end ArtinGaloisNs1786

theorem ArtinGaloisNs1786 : IsMatrixLinearEqPred824 := by
  intro k L Ω _ _ _ t h K _ _ V
  refine ⟨⟨fun hV => ?_, fun ⟨b, hb⟩ c => ?_⟩, fun b hb => ?_⟩
  · by_cases core_arithmetic_eq_lem_7230 : ∀ a : Ω, algebraMap Ω K a ∈ V
    · obtain ⟨b⟩ := k.artin_galois_eq_lem_5900 h
      exact ⟨b, fun a _ => core_arithmetic_eq_lem_7230 a⟩
    · push Not at core_arithmetic_eq_lem_7230
      obtain ⟨a, h_subset_hyp_164⟩ := core_arithmetic_eq_lem_7230
      obtain ⟨b, hb⟩ := ArtinGaloisNs1786.artin_galois_iff_lem_754 k h V hV a h_subset_hyp_164
      exact ⟨b, fun x hx => (hb x).mp hx⟩
  · show algebraMap Ω K (algebraMap L Ω c) ∈ V
    apply hb
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  · by_cases core_arithmetic_eq_lem_7230 : ∀ a : Ω, algebraMap Ω K a ∈ V
    · exact Or.inl core_arithmetic_eq_lem_7230
    refine Or.inr fun c => ⟨fun hc => ?_, hb c⟩
    by_contra hbc
    push Not at hbc
    apply core_arithmetic_eq_lem_7230
    intro d
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hbc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b.1 d) hbc
    have hpos : 0 < b.1 c ^ n := pow_pos (lt_trans zero_lt_one hbc) n
    have hq : b.1 (d / c ^ n) ≤ 1 := by
      rw [map_div₀, map_pow]
      exact (div_le_one₀ hpos).mpr hn.le
    have hd : d = c ^ n * (d / c ^ n) := by
      field_simp
    rw [hd, map_mul, map_pow]
    exact V.mul_mem _ _ (V.pow_mem hc n) (hb _ hq)

end Arithmetic2.Parshin.CoreArithmeticNs12
