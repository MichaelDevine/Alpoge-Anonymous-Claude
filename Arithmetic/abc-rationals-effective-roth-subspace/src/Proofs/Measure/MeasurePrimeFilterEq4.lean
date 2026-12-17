module

public import Proofs.Measure.MeasurePolyPrime2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_6479
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_10541 {X : Type*} [MetricSpace X] [aux_sym_10020 X] {x y : X} (h : aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 ≤ 2 * aux_sym_6129 x y) :
    x = y := by
  have h₁ := dist_lem x y
  have h₂ : dist x y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)

theorem aux_le_lem_3954 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x y : X) : 2 * aux_sym_6129 x y ≤ aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 := by
  have h₁ := dist_lem x y
  nlinarith [sq_nonneg (dist x y)]

theorem aux_eq_lem_13527 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {y : OnePoint K → aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 (y a) (y b)) (hz : aux_sym_6440.AuxNs5301 (y a) (y b) (y c)) (s : OnePoint K) :
    aux_sym_10283 p {a, b, c} y s = y c := by
  have aux_sym_5649 : aux_sym_5591 (y a) (y b) (y c) := (hn.aux_sym_6701 _).1 hz
  have hn' : y b ⊞₂ y a = 0 := by rw [aux_sym_7494]; exact hn
  let y₀ : OnePoint K → aux_sym_6424 M := fun v => if v = a then 0 else y v
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  have hy : ∀ v, y v = y₀ v ⊞₂ α v • y a := fun v => by
    by_cases aux_sym_6589 : v = a <;> simp [y₀, α, aux_sym_6589]
  have hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), aux_sym_6440.AuxNs5301 (y a) (y b) (y₀ v) := fun v aux_sym_6589 => by
    rw [hn.aux_sym_6701]
    simp only [Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
    rcases aux_sym_6589 with rfl | rfl | rfl
    · simp [y₀]
    · simpa [y₀, hab.symm, aux_sym_5591] using (aux_lem_7677 hn').symm
    · simpa [y₀, hac.symm, aux_sym_5591] using aux_sym_5649
  have hsum : ∑ v ∈ ({a, b, c} : Finset (OnePoint K)), α v = 1 := by simp [α]
  have hsub : aux_sym_10283 p {a, b, c} y₀ s = aux_sym_10283 p {b, c} y₀ s :=
    eq_of_finset_lem_73 p y₀ s (Finset.subset_insert _ _) fun v aux_sym_6589 hv' => by
      rcases Finset.mem_insert.1 aux_sym_6589 with rfl | aux_sym_6589
      · simp [y₀]
      · exact absurd aux_sym_6589 hv'
  rw [aux_eq_lem_12947 p _ y _ s fun v _ => hy v, sum_eq_of_nnreal_lem_13 p _ y₀ s hn hk α, hsum, one_smul, hsub,
    aux_eq_lem_6162 p y₀ s hbc]
  simp only [y₀, hab.symm, hac.symm, ite_false]
  rw [aux_sym_7494 (y b)]
  exact aux_sym_5591.aux_lem_114 hn' aux_sym_5649.symm

theorem aux_lem_25664 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : aux_sym_6424 M) : ∃ l : OnePoint K → aux_sym_6424 M, l a = x ∧ l b = y ∧ l c = z ∧ ∀ ξ : aux_sym_3096 p M,
      AuxNs4528.AuxNs6552 {a, b, c} l ξ = AuxNs4528.aux_sym_281 a x ξ + AuxNs4528.aux_sym_281 b y ξ + AuxNs4528.aux_sym_281 c z ξ - ξ.aux_sym_92 := by
  let l : OnePoint K → aux_sym_6424 M := fun v => if v = a then x else if v = b then y else z
  have la : l a = x := by simp [l]
  have lb : l b = y := by simp [l, hab.symm]
  have lc : l c = z := by simp [l, hac.symm, hbc.symm]
  refine ⟨l, la, lb, lc, fun ξ => ?_⟩
  rw [AuxNs4528.AuxNs6552, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, la, lb, lc, add_assoc]

theorem aux_le_lem_6351 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : aux_sym_6424 M}
    (hn : aux_sym_6440.aux_sym_9799 n n') (hz : aux_sym_5591 n n' z) {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) :
    AuxNs4528.aux_sym_281 a n ξ + AuxNs4528.aux_sym_281 b n' ξ + AuxNs4528.aux_sym_281 c z ξ - ξ.aux_sym_92 ≤ aux_sym_6129 ξ (AuxNs4528.aux_sym_2745 _ z) := by
  classical
  obtain ⟨l, la, lb, lc, hl⟩ := aux_lem_25664 (p := p) hab hac hbc n n' z
  have hh : aux_sym_48 p {a, b, c} l = AuxNs4528.aux_sym_2745 _ z := AuxNs4528.aux_eq_lem_763 _ _ fun s => by
    rw [aux_eq_lem_14502, AuxNs4528.aux_eq_lem_12057, aux_eq_lem_13527 hab hac hbc (by rwa [la, lb]) (by rwa [la, lb, lc, hn.aux_sym_6701]), lc]
  have h := (aux_lem_17755 p {a, b, c} l).le ξ hξ
  rwa [hh, hl] at h

theorem aux_lem_25337 (u : aux_sym_6424 M) : (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) u).AuxNs1207 := by simp [AuxNs4528.AuxNs1207, AuxNs4528.aux_eq_zero_lem_167]

theorem aux_le_lem_7620 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : aux_sym_6424 M) {ξ : aux_sym_3096 p M}
    (hξ : ξ.AuxNs1207) : AuxNs4528.aux_sym_281 a x ξ + AuxNs4528.aux_sym_281 b y ξ + AuxNs4528.aux_sym_281 c z ξ - ξ.aux_sym_92 + (aux_sym_6129 x u + aux_sym_6129 y u + aux_sym_6129 z u) ≤
      AuxNs4528.aux_sym_281 a x (ξ ⊞₂ AuxNs4528.aux_sym_2745 _ u) + AuxNs4528.aux_sym_281 b y (ξ ⊞₂ AuxNs4528.aux_sym_2745 _ u) + AuxNs4528.aux_sym_281 c z (ξ ⊞₂ AuxNs4528.aux_sym_2745 _ u) -
        AuxNs4528.aux_sym_92 (ξ ⊞₂ AuxNs4528.aux_sym_2745 _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := aux_lem_25664 (p := p) hab hac hbc x y z
  have h := AuxNs4528.aux_le_lem_7187 {a, b, c} l hξ (aux_lem_25337 u)
  simpa only [hl, AuxNs4528.aux_eq_lem_1582, AuxNs4528.aux_sym_92, AuxNs4528.aux_eq_zero_lem_167, ENNReal.toReal_zero, sub_zero] using h

theorem aux_le_lem_10328 {a b : OnePoint K} (hab : a ≠ b) {n n' : aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 n n') {ξ : aux_sym_3096 p M}
    (hξ : ξ.AuxNs1207) : AuxNs4528.aux_sym_281 a n ξ + AuxNs4528.aux_sym_281 b n' ξ ≤ ξ.aux_sym_92 := by
  have h := aux_sym_1955 p hab n n' hξ
  rw [show n ⊞₂ n' = 0 from hn, ← aux_sym_10020.nnreal_eq_zero_lem_2 (0 : aux_sym_6424 M), AuxNs4528.eq_of_nnreal_lem_331, aux_sym_10020.nnreal_eq_zero_lem_2, aux_eq_zero_lem_235] at h
  linarith

theorem aux_le_lem_357 (s : OnePoint K) (z : aux_sym_6424 M) (ξ : aux_sym_3096 p M) : 2 * AuxNs4528.aux_sym_281 s z ξ ≤ aux_sym_2804 z ^ 2 + aux_sym_2804 ξ ^ 2 := by
  have h₁ := AuxNs4528.aux_le_lem_9326 ξ s z
  have h₂ := aux_le_lem_3954 z (ξ.aux_sym_347 s)
  rw [AuxNs4528.aux_eq_lem_8989] at h₂
  linarith

theorem aux_eq_lem_1502 {s : OnePoint K} {z : aux_sym_6424 M} {ξ : aux_sym_3096 p M} (h : aux_sym_2804 z ^ 2 + aux_sym_2804 ξ ^ 2 ≤ 2 * AuxNs4528.aux_sym_281 s z ξ) :
    ξ.aux_sym_347 s = z := by
  have h₁ := AuxNs4528.aux_le_lem_9326 ξ s z
  exact (aux_eq_lem_10541 (by rw [AuxNs4528.aux_eq_lem_8989]; linarith)).symm

structure Frame (η : aux_sym_3096 p M) (a b c : OnePoint K) (n n' y : aux_sym_6424 M) : Prop where
  aux_sym_1303 : a ≠ b
  ac : a ≠ c
  aux_sym_10091 : b ≠ c
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 n n'
  fin : η.AuxNs1207
  dg : η.aux_sym_92 ≤ AuxNs4528.aux_sym_281 a n η + AuxNs4528.aux_sym_281 b n' η
  full : aux_sym_2804 y ^ 2 + aux_sym_2804 η ^ 2 ≤ 2 * AuxNs4528.aux_sym_281 c y η

namespace Frame
variable {η : aux_sym_3096 p M} {a b c : OnePoint K} {n n' y z : aux_sym_6424 M}

theorem le_of_nnreal_lem_39 (h : Frame η a b c n n' y) (hz : aux_sym_5591 n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    aux_sym_6129 y z ≤ aux_sym_6129 η (AuxNs4528.aux_sym_2745 _ z) + ε * aux_sym_2804 z ^ 2 / 2 := by
  have h₁ := aux_le_lem_6351 h.aux_sym_1303 h.ac h.aux_sym_10091 h.aux_sym_2786 (hz.smul ε) h.fin
  rw [AuxNs4528.eq_of_nnreal_lem_331, eq_of_nnreal_lem_359] at h₁
  have h₂ := AuxNs4528.dist_le_lem_345 η c y (ε • z)
  have h₃ := dist_lem y (ε • z)
  rw [eq_of_nnreal_lem_359, aux_eq_lem_14871] at h₃
  have h₄ : aux_sym_2804 y = aux_sym_2804 η := by rw [← aux_eq_lem_1502 h.full, AuxNs4528.aux_eq_lem_8989]
  have h₅ := sq_nonneg (dist y (ε • z) - aux_sym_2804 η)
  have hε' : (0 : ℝ) < ε := hε
  have h₆ : ε * aux_sym_6129 y z ≤ ε * (aux_sym_6129 η (AuxNs4528.aux_sym_2745 _ z) + ε * aux_sym_2804 z ^ 2 / 2) := by
    have h₇ := h.full
    rw [h₄] at h₃ h₇
    nlinarith [h.dg]
  exact le_of_mul_le_mul_left h₆ hε'

theorem aux_eq_lem_8995 (h : Frame η a b c n n' y) (hz : aux_sym_5591 n n' z) : aux_sym_6129 η (AuxNs4528.aux_sym_2745 _ z) = aux_sym_6129 y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ => ?_)
  · simpa only [AuxNs4528.aux_eq_lem_12057, aux_eq_lem_1502 h.full] using AuxNs4528.aux_le_lem_412 η (AuxNs4528.aux_sym_2745 _ z) c
  · have hpos : 0 < δ / (aux_sym_2804 z ^ 2 + 1) := by positivity
    have h₁ : aux_sym_6129 y z ≤ aux_sym_6129 η (AuxNs4528.aux_sym_2745 _ z) + δ / (aux_sym_2804 z ^ 2 + 1) * aux_sym_2804 z ^ 2 / 2 :=
      h.le_of_nnreal_lem_39 hz (ε := ⟨_, hpos.le⟩) hpos
    have h₂ : δ / (aux_sym_2804 z ^ 2 + 1) * aux_sym_2804 z ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem aux_sym_9200 (h : Frame η a b c n n' y) (hz : aux_sym_5591 n n' z) :
    AuxNs4528.aux_sym_281 a z η = AuxNs4528.aux_sym_281 a n η + aux_sym_6129 y (z ⊞₂ n') := by
  have hn' : n' ⊞₂ n = 0 := by rw [aux_sym_7494]; exact h.aux_sym_2786
  have hk : aux_sym_5591 n n' (z ⊞₂ n') := hz.box h.aux_sym_2786 (aux_lem_7677 hn').symm
  have h₁ := AuxNs4528.aux_le_lem_10053 η a n (z ⊞₂ n')
  rw [aux_sym_7494 n, aux_sym_5591.aux_lem_114 hn' hz.symm, aux_sym_876, h.aux_eq_lem_8995 hk] at h₁
  have h₂ := aux_sym_1955 p h.aux_sym_1303 z n' h.fin
  rw [h.aux_eq_lem_8995 hk] at h₂
  linarith [h.dg]
end Frame

end aux_sym_4249.aux_sym_1256.aux_sym_6479
