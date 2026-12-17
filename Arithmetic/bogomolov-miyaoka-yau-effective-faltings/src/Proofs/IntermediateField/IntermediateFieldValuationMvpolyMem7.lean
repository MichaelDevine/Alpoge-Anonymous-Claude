import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956
open scoped ENNReal

namespace aux_sym_5167.AuxNs4562

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : AuxNs400 L K} {b : Fin (X.M + 1)}

theorem aux_mem_lem_2109 (X : AuxNs400 L K) (b i : Fin (X.M + 1)) : X.x i / X.x b ∈ X.aux_sym_7565 b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem aux_mem_lem_2205 (q : PrimeSpectrum (X.aux_sym_7565 b)) {a : K} (ha : a ∈ X.aux_sym_7565 b) : a ∈ X.aux_sym_5398 b q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using ha⟩

def aux_decl_367 (q : PrimeSpectrum (X.aux_sym_7565 b)) : Subalgebra L K where
  carrier := X.aux_sym_5398 b q
  mul_mem' := by
    rintro y w ⟨s, hs, h1⟩ ⟨t, ht, h2⟩
    refine ⟨s * t, fun h => (q.isPrime.mem_or_mem h).elim hs ht, ?_⟩
    have : ((s * t : X.aux_sym_7565 b) : K) * (y * w) = ((s : K) * y) * ((t : K) * w) := by push_cast; ring
    exact this ▸ mul_mem h1 h2
  add_mem' := by
    rintro y w ⟨s, hs, h1⟩ ⟨t, ht, h2⟩
    refine ⟨s * t, fun h => (q.isPrime.mem_or_mem h).elim hs ht, ?_⟩
    have : ((s * t : X.aux_sym_7565 b) : K) * (y + w) = (t : K) * ((s : K) * y) + (s : K) * ((t : K) * w) := by
      push_cast; ring
    exact this ▸ add_mem (mul_mem t.2 h1) (mul_mem s.2 h2)
  algebraMap_mem' r := aux_mem_lem_2205 q ((X.aux_sym_7565 b).algebraMap_mem r)

theorem aux_lem_30767 {q : PrimeSpectrum (X.aux_sym_7565 b)} {a : K} : a ∈ aux_decl_367 q ↔ a ∈ X.aux_sym_5398 b q := Iff.rfl

theorem aux_ne_zero_lem_578 {q : PrimeSpectrum (X.aux_sym_7565 b)} {s : X.aux_sym_7565 b} (hs : s ∉ q.asIdeal) : (s : K) ≠ 0 :=
  fun h => hs ((Subtype.ext h : s = 0) ▸ q.asIdeal.zero_mem)

theorem aux_mem_lem_290 {q : PrimeSpectrum (X.aux_sym_7565 b)} {s : X.aux_sym_7565 b} (hs : s ∉ q.asIdeal) :
    (s : K)⁻¹ ∈ X.aux_sym_5398 b q :=
  ⟨s, hs, by rw [mul_inv_cancel₀ (aux_ne_zero_lem_578 hs)]; exact one_mem _⟩

theorem aux_subset_lem_173 {p q : PrimeSpectrum (X.aux_sym_7565 b)} (h : p ≤ q) : X.aux_sym_5398 b q ⊆ X.aux_sym_5398 b p :=
  fun _ ⟨s, hs, hy⟩ => ⟨s, fun h' => hs (h h'), hy⟩

theorem aux_subset_lem_78 (q : PrimeSpectrum (X.aux_sym_7565 b)) : aux_decl_313 X b q ⊆ X.aux_sym_5398 b q :=
  fun _ ⟨s, a, hs, _, h⟩ => ⟨s, hs, h ▸ a.2⟩

theorem aux_mem_lem_1708 (q : PrimeSpectrum (X.aux_sym_7565 b)) {ι : Type} [Fintype ι] (z : ι → K) (i : ι) :
    z i ∈ aux_decl_369 (X.aux_sym_5398 b q) z := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, by simp⟩
  dsimp only
  split_ifs
  exacts [(aux_decl_367 q).one_mem, (aux_decl_367 q).zero_mem]

theorem aux_lem_33464 (X : AuxNs400 L K) (b : Fin (X.M + 1)) (y : K) :
    ∃ a s : K, a ∈ X.aux_sym_7565 b ∧ s ∈ X.aux_sym_7565 b ∧ s ≠ 0 ∧ y = a / s := by
  have htop : IntermediateField.adjoin L (Set.range fun i => X.x i / X.x b) = ⊤ := by
    rw [eq_top_iff, ← X.intermediate_field_fld_3, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have h : X.x i = (X.x i / X.x b) / (X.x 0 / X.x b) := by
      have := X.x_ne b
      rw [X.x_zero]; field_simp
    rw [h]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩)
  have hy : y ∈ IntermediateField.adjoin L (Set.range fun i => X.x i / X.x b) := htop ▸ trivial
  obtain ⟨a, ha, s, hs, h⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h0 : s = 0
  · exact ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, by simp [h, h0]⟩
  · exact ⟨a, s, ha, hs, h0, h⟩

def aux_decl_415 (O : ValuationSubring K) (h : ∀ a ∈ X.aux_sym_7565 b, a ∈ O) : PrimeSpectrum (X.aux_sym_7565 b) where
  asIdeal :=
    { carrier := {a | O.valuation (a : K) < 1}
      add_mem' := fun ha hb => O.valuation.map_add_lt ha hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        change O.valuation ((c : K) * a) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h c c.2))).trans_lt ha }
  isPrime := ⟨fun ht => by
    have h1 : O.valuation ((1 : X.aux_sym_7565 b) : K) < 1 := (Ideal.eq_top_iff_one _).1 ht
    simp at h1, fun {a c} hac => by
    by_contra! hn
    have ha : 1 ≤ O.valuation (a : K) := not_lt.1 hn.1
    have hc : 1 ≤ O.valuation (c : K) := not_lt.1 hn.2
    have h1 : O.valuation ((a : K) * c) < 1 := hac
    rw [map_mul] at h1
    exact absurd h1 (not_lt.2 (one_le_mul ha hc))⟩

theorem aux_iff_lem_361 {O : ValuationSubring K} {h : ∀ a ∈ X.aux_sym_7565 b, a ∈ O} {a : X.aux_sym_7565 b} :
    a ∈ (aux_decl_415 O h).asIdeal ↔ O.valuation (a : K) < 1 := Iff.rfl

theorem aux_subset_lem_157 (O : ValuationSubring K) (h : ∀ a ∈ X.aux_sym_7565 b, a ∈ O) :
    X.aux_sym_5398 b (aux_decl_415 O h) ⊆ O := by
  rintro y ⟨s, hs, hy⟩
  have h1 : 1 ≤ O.valuation (s : K) := not_lt.1 hs
  have h2 := (O.valuation_le_one_iff _).2 (h _ hy)
  rw [map_mul] at h2
  exact (O.valuation_le_one_iff _).1 ((le_mul_of_one_le_left' h1).trans h2)

theorem comap_iff_of_ring_hom_lem_24 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a c : E) :
    (O.comap φ).valuation a ≤ (O.comap φ).valuation c ↔ O.valuation (φ a) ≤ O.valuation (φ c) := by
  by_cases hc : c = 0
  · simp [hc]
  have h1 : 0 < (O.comap φ).valuation c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h2 : 0 < O.valuation (φ c) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero φ).2 hc))
  rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]

theorem comap_iff_of_ring_hom_lem_4 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a : E) :
    (O.comap φ).valuation a < 1 ↔ O.valuation (φ a) < 1 := by
  have h := comap_iff_of_ring_hom_lem_24 φ O 1 a
  rw [map_one, map_one, map_one] at h
  rw [← not_le, ← not_le, h]

theorem AuxNs5700.aux_lem_166 {O : ValuationSubring K} {π : K} (h : AuxNs5700 O π) : O.valuation π < 1 :=
  (h.2 π).2 le_rfl

theorem AuxNs5700.eq {O : ValuationSubring K} {π π' : K} (h : AuxNs5700 O π) (h' : AuxNs5700 O π') :
    O.valuation π = O.valuation π' :=
  le_antisymm ((h'.2 π).1 h.aux_lem_166) ((h.2 π').1 h'.aux_lem_166)

theorem AuxNs5204.aux_sym_233 {E : IntermediateField L K} {O : ValuationSubring K} {D : ValuationSubring E} {e : ℕ}
    (h : AuxNs5204 E O D e) : 0 < e := by
  obtain ⟨rfl, π, u, -, hu, he⟩ := h
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have h1 : O.valuation (u : K) < 1 := (comap_iff_of_ring_hom_lem_4 (algebraMap E K) O u).1 hu.aux_lem_166
  rw [he, h0, pow_zero] at h1
  exact lt_irrefl _ h1

theorem le_of_intermediate_field_ennreal_lem_2 {μ : ValuationSubring K → ℝ≥0∞} (hμ : ∀ O, 1 ≤ μ O) (E : IntermediateField L K)
    (D : ValuationSubring E) : 1 ≤ intermediateFieldEnnrealNnrealDef X μ E D :=
  le_iInf fun O => le_iInf fun _ => le_iInf fun h => one_le_mul (by exact_mod_cast h.2.aux_sym_233) (hμ O)

end aux_sym_5167.AuxNs4562
