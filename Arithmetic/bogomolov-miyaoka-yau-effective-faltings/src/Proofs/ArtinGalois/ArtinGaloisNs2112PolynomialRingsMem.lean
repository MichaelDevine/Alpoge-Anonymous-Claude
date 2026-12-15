import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting
open scoped ENNReal

namespace Arithmetic2.ArtinGaloisNs2112

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ArtinGaloisNs80 L K} {b : Fin (X.M + 1)}

theorem polynomial_rings_mem_lem_478 (X : ArtinGaloisNs80 L K) (b i : Fin (X.M + 1)) : X.x i / X.x b ∈ X.artin_galois_eq_lem_7100 b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem ideal_prime_mem_lem_18 (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) {a : K} (ha : a ∈ X.artin_galois_eq_lem_7100 b) : a ∈ X.localRing b q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using ha⟩

def core_arithmetic_eq_lem_236 (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) : Subalgebra L K where
  carrier := X.localRing b q
  mul_mem' := by
    rintro y w ⟨s, hs, h1⟩ ⟨t, ht, h2⟩
    refine ⟨s * t, fun h => (q.isPrime.mem_or_mem h).elim hs ht, ?_⟩
    have : ((s * t : X.artin_galois_eq_lem_7100 b) : K) * (y * w) = ((s : K) * y) * ((t : K) * w) := by push_cast; ring
    exact this ▸ mul_mem h1 h2
  add_mem' := by
    rintro y w ⟨s, hs, h1⟩ ⟨t, ht, h2⟩
    refine ⟨s * t, fun h => (q.isPrime.mem_or_mem h).elim hs ht, ?_⟩
    have : ((s * t : X.artin_galois_eq_lem_7100 b) : K) * (y + w) = (t : K) * ((s : K) * y) + (s : K) * ((t : K) * w) := by
      push_cast; ring
    exact this ▸ add_mem (mul_mem t.2 h1) (mul_mem s.2 h2)
  algebraMap_mem' r := ideal_prime_mem_lem_18 q ((X.artin_galois_eq_lem_7100 b).algebraMap_mem r)

theorem val_iff_lem_444 {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)} {a : K} : a ∈ core_arithmetic_eq_lem_236 q ↔ a ∈ X.localRing b q := Iff.rfl

theorem zmod_exists_lem_38 {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)} {s : X.artin_galois_eq_lem_7100 b} (hs : s ∉ q.asIdeal) : (s : K) ≠ 0 :=
  fun h => hs ((Subtype.ext h : s = 0) ▸ q.asIdeal.zero_mem)

theorem artin_galois_mem_of_ideal_prime_lem_4 {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)} {s : X.artin_galois_eq_lem_7100 b} (hs : s ∉ q.asIdeal) :
    (s : K)⁻¹ ∈ X.localRing b q :=
  ⟨s, hs, by rw [mul_inv_cancel₀ (zmod_exists_lem_38 hs)]; exact one_mem _⟩

theorem prime_subset_lem_6 {p q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)} (h : p ≤ q) : X.localRing b q ⊆ X.localRing b p :=
  fun _ ⟨s, hs, hy⟩ => ⟨s, fun h' => hs (h h'), hy⟩

theorem prime_mem_lem_10 (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) : polynomial_rings_eq_lem_76 X b q ⊆ X.localRing b q :=
  fun _ ⟨s, a, hs, _, h⟩ => ⟨s, hs, h ▸ a.2⟩

theorem artin_galois_mem_of_prime_lem_42 (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) {ι : Type} [Fintype ι] (z : ι → K) (i : ι) :
    z i ∈ submodule_abs_le_of_matrix_lem (X.localRing b q) z := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, by simp⟩
  dsimp only
  split_ifs
  exacts [(core_arithmetic_eq_lem_236 q).one_mem, (core_arithmetic_eq_lem_236 q).zero_mem]

theorem polynomial_rings_exists_of_ideal_prime_lem_8 (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1)) (y : K) :
    ∃ a s : K, a ∈ X.artin_galois_eq_lem_7100 b ∧ s ∈ X.artin_galois_eq_lem_7100 b ∧ s ≠ 0 ∧ y = a / s := by
  have htop : IntermediateField.adjoin L (Set.range fun i => X.x i / X.x b) = ⊤ := by
    rw [eq_top_iff, ← X.adjoin_x, IntermediateField.adjoin_le_iff]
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

def polynomial_rings_prop_lem_22 (O : ValuationSubring K) (h : ∀ a ∈ X.artin_galois_eq_lem_7100 b, a ∈ O) : PrimeSpectrum (X.artin_galois_eq_lem_7100 b) where
  asIdeal :=
    { carrier := {a | O.valuation (a : K) < 1}
      add_mem' := fun ha hb => O.valuation.map_add_lt ha hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        change O.valuation ((c : K) * a) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h c c.2))).trans_lt ha }
  isPrime := ⟨fun ht => by
    have h1 : O.valuation ((1 : X.artin_galois_eq_lem_7100 b) : K) < 1 := (Ideal.eq_top_iff_one _).1 ht
    simp at h1, fun {a c} hac => by
    by_contra! hn
    have ha : 1 ≤ O.valuation (a : K) := not_lt.1 hn.1
    have hc : 1 ≤ O.valuation (c : K) := not_lt.1 hn.2
    have h1 : O.valuation ((a : K) * c) < 1 := hac
    rw [map_mul] at h1
    exact absurd h1 (not_lt.2 (one_le_mul ha hc))⟩

theorem val_iff_lem_100 {O : ValuationSubring K} {h : ∀ a ∈ X.artin_galois_eq_lem_7100 b, a ∈ O} {a : X.artin_galois_eq_lem_7100 b} :
    a ∈ (polynomial_rings_prop_lem_22 O h).asIdeal ↔ O.valuation (a : K) < 1 := Iff.rfl

theorem artin_galois_subset_lem_32 (O : ValuationSubring K) (h : ∀ a ∈ X.artin_galois_eq_lem_7100 b, a ∈ O) :
    X.localRing b (polynomial_rings_prop_lem_22 O h) ⊆ O := by
  rintro y ⟨s, hs, hy⟩
  have h1 : 1 ≤ O.valuation (s : K) := not_lt.1 hs
  have h2 := (O.valuation_le_one_iff _).2 (h _ hy)
  rw [map_mul] at h2
  exact (O.valuation_le_one_iff _).1 ((le_mul_of_one_le_left' h1).trans h2)

theorem val_iff_lem_336 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a c : E) :
    (O.comap φ).valuation a ≤ (O.comap φ).valuation c ↔ O.valuation (φ a) ≤ O.valuation (φ c) := by
  by_cases hc : c = 0
  · simp [hc]
  have h1 : 0 < (O.comap φ).valuation c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h2 : 0 < O.valuation (φ c) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero φ).2 hc))
  rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]

theorem val_iff_lem_86 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a : E) :
    (O.comap φ).valuation a < 1 ↔ O.valuation (φ a) < 1 := by
  have h := val_iff_lem_336 φ O 1 a
  rw [map_one, map_one, map_one] at h
  rw [← not_le, ← not_le, h]

theorem ArtinGaloisNs2620.val_lt_of_irred_lem {O : ValuationSubring K} {π : K} (h : ArtinGaloisNs2620 O π) : O.valuation π < 1 :=
  (h.2 π).2 le_rfl

theorem ArtinGaloisNs2620.eq {O : ValuationSubring K} {π π' : K} (h : ArtinGaloisNs2620 O π) (h' : ArtinGaloisNs2620 O π') :
    O.valuation π = O.valuation π' :=
  le_antisymm ((h'.2 π).1 h.val_lt_of_irred_lem) ((h.2 π').1 h'.val_lt_of_irred_lem)

theorem ArtinGaloisNs2368.nat_deg_exists_lem_2 {E : IntermediateField L K} {O : ValuationSubring K} {D : ValuationSubring E} {e : ℕ}
    (h : ArtinGaloisNs2368 E O D e) : 0 < e := by
  obtain ⟨rfl, π, u, -, hu, he⟩ := h
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have h1 : O.valuation (u : K) < 1 := (val_iff_lem_86 (algebraMap E K) O u).1 hu.val_lt_of_irred_lem
  rw [he, h0, pow_zero] at h1
  exact lt_irrefl _ h1

theorem artin_galois_le_lem_3280 {μ : ValuationSubring K → ℝ≥0∞} (hμ : ∀ O, 1 ≤ μ O) (E : IntermediateField L K)
    (D : ValuationSubring E) : 1 ≤ artinGaloisDef_496 X μ E D :=
  le_iInf fun O => le_iInf fun _ => le_iInf fun h => one_le_mul (by exact_mod_cast h.2.nat_deg_exists_lem_2) (hμ O)

end Arithmetic2.ArtinGaloisNs2112
