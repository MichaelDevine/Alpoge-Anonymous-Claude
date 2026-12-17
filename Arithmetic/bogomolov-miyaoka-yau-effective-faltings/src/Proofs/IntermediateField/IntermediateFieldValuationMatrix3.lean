import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_6241

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def aux_sym_5807 (h : AuxNs311 L t) (s : Finset Ω) : AuxNs345 L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ (s : Set Ω), by
    have := h.alg
    exact IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩

theorem mem_of_finset_lem_63 (h : AuxNs311 L t) {s : Finset Ω} {x : Ω} (hx : x ∈ s) : x ∈ (aux_sym_5807 h s).1 :=
  IntermediateField.subset_adjoin _ _ hx

theorem aux_sym_10111 (h : AuxNs311 L t) {s : Finset Ω} {N : AuxNs345 L t} (hs : ∀ x ∈ s, x ∈ N.1) :
    (aux_sym_5807 h s).1 ≤ N.1 :=
  IntermediateField.adjoin_le_iff.mpr fun x hx => hs x hx

theorem aux_iff_lem_444 (k : AuxStruct41) (h : AuxNs311 L t) (N : AuxNs345 L t) (π : aux_sym_3292 L t → aux_sym_9762 L N.1)
    (h_step_26621 : ∀ b (a : N.1), aux_sym_6360 (b.1 a) = (π b).aux_sym_61 a * b.aux_sym_303 N) [AuxNs699 L N.1] (b : aux_sym_3292 L t)
    (x : N.1) : x ∈ (π b).R ↔ b.1 x ≤ 1 := by
  rw [k.aux_sym_5632.aux_sym_1768 L N.1 (π b) x]
  unfold aux_sym_9762.aux_decl_218
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : (x : Ω) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hb : 0 < b.1 (x : Ω) := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).mpr hx'
  have hu := ((k.aux_sym_5298 h).aux_sym_4795 N b).1
  have hl := h_step_26621 b x
  unfold aux_sym_6360 at hl
  simp only [hx, false_or]
  have hb' : (0 : ℝ) < (b.1 (x : Ω) : ℝ) := by exact_mod_cast hb
  constructor
  · intro ho
    have h1 : (0 : ℝ) ≤ ((π b).aux_sym_61 x : ℝ) * b.aux_sym_303 N :=
      mul_nonneg (by exact_mod_cast ho) hu.le
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := by linarith
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := (Real.log_nonpos_iff hb'.le).mp h2
    exact_mod_cast h3
  · intro hle
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := (Real.log_nonpos_iff hb'.le).mpr h3
    have h1 : (0 : ℝ) ≤ ((π b).aux_sym_61 x : ℝ) * b.aux_sym_303 N := by linarith
    have h4 : (0 : ℝ) ≤ ((π b).aux_sym_61 x : ℝ) := nonneg_of_mul_nonneg_left h1 hu
    exact_mod_cast h4

theorem aux_eq_lem_1796 {k F : Type} [Field k] [Field F] [Algebra k F] (P Q : aux_sym_9762 k F)
    (hPQ : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases hPQ
  rfl

theorem aux_lem_11578 (k : AuxStruct41) (h : AuxNs311 L t) (N : AuxNs345 L t) (b b' : aux_sym_3292 L t)
    (h_step_51704 : ∀ x ∈ N.1, b.1 x ≤ 1 ↔ b'.1 x ≤ 1) : aux_sym_3292.aux_sym_7859 N b b' := by
  obtain ⟨hc, π, -, hiff, h_step_26621, -⟩ := (k.aux_sym_5298 h).aux_sym_7738 N
  have := hc
  rw [← hiff]
  apply aux_eq_lem_1796
  ext x
  rw [aux_iff_lem_444 k h N π h_step_26621, aux_iff_lem_444 k h N π h_step_26621]
  exact h_step_51704 x x.2

theorem aux_lem_18890 (k : AuxStruct41) (h : AuxNs311 L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (N : AuxNs345 L t) (a : Ω) (ha : a ∈ N.1)
    (h_step_34449 : algebraMap Ω K a ∉ V) : ∃ b : aux_sym_3292 L t, ∀ x ∈ N.1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  obtain ⟨hc, π, hsurj, -, h_step_26621, -⟩ := (k.aux_sym_5298 h).aux_sym_7738 N
  have := hc
  let R : ValuationSubring N.1 := V.comap ((algebraMap Ω K).comp (algebraMap N.1 Ω))
  have hR : ∀ x : N.1, x ∈ R ↔ algebraMap Ω K x ∈ V := fun x => Iff.rfl
  let P : aux_sym_9762 L N.1 :=
    { R := R
      alg_hom_fld_13 := fun c => by
        rw [hR]
        exact hV c
      ne_top := fun htop => h_step_34449 (by
        have : (⟨a, ha⟩ : N.1) ∈ R := by rw [htop]; exact ValuationSubring.mem_top _
        exact (hR _).mp this) }
  obtain ⟨b, hb⟩ := hsurj P
  refine ⟨b, fun x hx => ?_⟩
  have := aux_iff_lem_444 k h N π h_step_26621 b ⟨x, hx⟩
  rw [hb] at this
  exact this.symm.trans (hR ⟨x, hx⟩)

end aux_sym_6241

namespace aux_sym_6241

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem alg_hom_iff_lem_60 (k : AuxStruct41) (h : AuxNs311 L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (a : Ω) (h_step_34449 : algebraMap Ω K a ∉ V) :
    ∃ b : aux_sym_3292 L t, ∀ x, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  have hD : ∀ s : Finset Ω, ∃ b : aux_sym_3292 L t,
      ∀ x ∈ (aux_sym_5807 h (insert a s)).1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := fun s =>
    aux_lem_18890 k h V hV _ a (mem_of_finset_lem_63 h (Finset.mem_insert_self a s)) h_step_34449
  choose B hB using hD
  let f : Ω → ℝ≥0 := fun x => (B {x}).1 x
  have hf : ∀ s x, x ∈ (aux_sym_5807 h (insert a s)).1 → f x = (B s).1 x := by
    intro s x hx
    have hle : (aux_sym_5807 h (insert a {x})).1 ≤ (aux_sym_5807 h (insert a s)).1 := by
      apply aux_sym_10111
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact mem_of_finset_lem_63 h (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.mp hy]
        exact hx
    have hs := aux_lem_11578 k h (aux_sym_5807 h (insert a {x})) (B {x}) (B s) fun y hy =>
      (hB {x} y hy).trans (hB s y (hle hy)).symm
    exact hs x (mem_of_finset_lem_63 h (by simp))
  have aux_sym_7472 : ∀ s x, x ∈ s → x ∈ (aux_sym_5807 h (insert a s)).1 := fun s x hx =>
    mem_of_finset_lem_63 h (Finset.mem_insert_of_mem hx)
  let v : Valuation Ω ℝ≥0 :=
    { toFun := f
      map_zero' := by
        show (B {0}).1 0 = 0
        exact map_zero _
      map_one' := by
        show (B {1}).1 1 = 1
        exact map_one _
      map_mul' := fun x y => by
        have hx := aux_sym_7472 {x, y} x (by simp)
        have hy := aux_sym_7472 {x, y} y (by simp)
        show f (x * y) = f x * f y
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x * y) (mul_mem hx hy), map_mul]
      map_add_le_max' := fun x y => by
        have hx := aux_sym_7472 {x, y} x (by simp)
        have hy := aux_sym_7472 {x, y} y (by simp)
        show f (x + y) ≤ max (f x) (f y)
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x + y) (add_mem hx hy)]
        exact Valuation.map_add _ _ _ }
  have aux_sym_6589 : ∀ x, v x = f x := fun _ => rfl
  have hcst : ∀ (N : AuxNs345 L t) (c : L), algebraMap L Ω c ∈ N.1 := fun N c =>
    N.1.algebraMap_mem ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩
  have ht : ∀ N : AuxNs345 L t, t ∈ N.1 := fun N =>
    N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have aux_sym_2720 : (∀ c : L, c ≠ 0 → v (algebraMap L Ω c) = 1) ∧
      (aux_sym_6360 (v t) = -1 ∨ ∃ c : L, aux_sym_6360 (v (t - algebraMap L Ω c)) = 1) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [aux_sym_6589, hf ∅ _ (hcst _ c)]
      exact (B ∅).2.1 c hc
    · have h2 := (B ∅).2.2
      rw [aux_sym_6589, hf ∅ t (ht _)]
      simp only [aux_sym_6589]
      rcases h2 with h2 | ⟨c, hc⟩
      · exact Or.inl h2
      · refine Or.inr ⟨c, ?_⟩
        rw [hf ∅ _ (sub_mem (ht _) (hcst _ c))]
        exact hc
  refine ⟨⟨v, aux_sym_2720⟩, fun x => ?_⟩
  show f x ≤ 1 ↔ _
  exact hB {x} x (aux_sym_7472 {x} x (by simp))

end aux_sym_6241

theorem aux_sym_6241 : auxDef_6020 := by
  intro k L Ω _ _ _ t h K _ _ V
  refine ⟨⟨fun hV => ?_, fun ⟨b, hb⟩ c => ?_⟩, fun b hb => ?_⟩
  · by_cases aux_sym_3246 : ∀ a : Ω, algebraMap Ω K a ∈ V
    · obtain ⟨b⟩ := k.aux_lem_18890 h
      exact ⟨b, fun a _ => aux_sym_3246 a⟩
    · push Not at aux_sym_3246
      obtain ⟨a, h_step_34449⟩ := aux_sym_3246
      obtain ⟨b, hb⟩ := aux_sym_6241.alg_hom_iff_lem_60 k h V hV a h_step_34449
      exact ⟨b, fun x hx => (hb x).mp hx⟩
  · show algebraMap Ω K (algebraMap L Ω c) ∈ V
    apply hb
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  · by_cases aux_sym_3246 : ∀ a : Ω, algebraMap Ω K a ∈ V
    · exact Or.inl aux_sym_3246
    refine Or.inr fun c => ⟨fun hc => ?_, hb c⟩
    by_contra hbc
    push Not at hbc
    apply aux_sym_3246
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

end aux_sym_5167.AuxNs6225.AuxNs36
