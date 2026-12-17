module

public import Proofs.Measure.MeasurePolyPrime4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_6479
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_10541 {X : Type*} [MetricSpace X] [aux_sym_10020 X] {x y : X}
    (h : aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 ≤ 2 * aux_sym_6129 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_lem x y])

theorem aux_le_lem_3954 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x y : X) :
    2 * aux_sym_6129 x y ≤ aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 := by
  nlinarith [dist_lem x y]

theorem aux_lem_25337 (u : aux_sym_6424 M) : (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) u).AuxNs1207 := by
  simp [AuxNs4528.AuxNs1207, AuxNs4528.aux_eq_zero_lem_167]

private theorem aux_sym_7034 {N : Finset (OnePoint K)} {y y' : OnePoint K → aux_sym_6424 M} {h h' : aux_sym_3096 p M}
    (H : AuxNs4528.AuxNs3240 N y h) (H' : AuxNs4528.AuxNs3240 N y' h') (e : ∀ v ∈ N, y v = y' v) : h = h' :=
  dist_le_zero.1 ((H.aux_le_lem_87 H').trans (Finset.sum_nonpos fun v aux_sym_6589 => by rw [e v aux_sym_6589, dist_self]))

private theorem aux_eq_lem_13032 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {n n' z : aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 n n') (hz : aux_sym_5591 n n' z)
    {y : OnePoint K → aux_sym_6424 M} (ha : y a = n) (hb : y b = n') (hc : y c = z) :
    aux_sym_48 p {a, b, c} y = AuxNs4528.aux_sym_2745 _ z := by
  let w₀ : OnePoint K → aux_sym_6424 M := fun v => if v = c then z else 0
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  let β : OnePoint K → ℝ≥0 := fun v => if v = b then 1 else 0
  let w₁ : OnePoint K → aux_sym_6424 M := fun v => w₀ v ⊞₂ α v • n
  let w₂ : OnePoint K → aux_sym_6424 M := fun v => w₁ v ⊞₂ β v • n'
  have p₀ : ∀ v, aux_sym_5591 n n' (w₀ v) := fun v => by
    by_cases h : v = c <;> simp [w₀, h, hz, aux_lem_28813]
  have p₁ : ∀ v, aux_sym_5591 n n' (w₁ v) := fun v => (p₀ v).box hn ((aux_lem_7677 hn).smul _)
  have H₀ : AuxNs4528.AuxNs3240 {a, b, c} w₀ (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) z) := by
    refine ⟨aux_lem_25337 z, fun ξ hξ => ?_, ?_⟩
    · simpa [AuxNs4528.AuxNs6552, hab, hac, hbc, w₀, AuxNs4528.aux_eq_zero_lem_1836] using aux_sym_1955 p hbc 0 z hξ
    · rw [AuxNs4528.sum_eq_lem_863, ← aux_sym_2604, AuxNs4528.aux_eq_lem_8995]
      simp [w₀, hab, hac, hbc, aux_sym_2604]
  have e₀ := aux_sym_7034 (aux_lem_17755 p _ w₀) H₀ fun _ _ => rfl
  refine (aux_sym_7034 (aux_lem_17755 p _ y) (aux_lem_17755 p _ w₂) fun v aux_sym_6589 => ?_).trans
    (AuxNs4528.aux_eq_lem_763 _ _ fun s => ?_)
  · simp at aux_sym_6589
    rcases aux_sym_6589 with rfl | rfl | rfl <;>
      simp [w₂, w₁, w₀, α, β, ha, hb, hc, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · rw [aux_eq_lem_14502, AuxNs4528.aux_eq_lem_12057, sum_eq_of_nnreal_lem_13 p _ w₁ s hn.symm
      (fun v _ => (hn.symm.aux_sym_6701 _).mpr (p₁ v).symm) β,
      sum_eq_of_nnreal_lem_13 p _ w₀ s hn (fun v _ => (hn.aux_sym_6701 _).mpr (p₀ v)) α,
      ← aux_eq_lem_14502, e₀, AuxNs4528.aux_eq_lem_12057]
    simpa [α, β, hab, hac, hbc] using hz.aux_lem_114 hn

theorem aux_eq_lem_13527 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {y : OnePoint K → aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 (y a) (y b))
    (hz : aux_sym_6440.AuxNs5301 (y a) (y b) (y c)) (s : OnePoint K) :
    aux_sym_10283 p {a, b, c} y s = y c := by
  rw [← aux_eq_lem_14502, aux_eq_lem_13032 (p := p) hab hac hbc hn ((hn.aux_sym_6701 _).mp hz) rfl rfl rfl, AuxNs4528.aux_eq_lem_12057]

theorem aux_lem_25664 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x y z : aux_sym_6424 M) : ∃ l : OnePoint K → aux_sym_6424 M, l a = x ∧ l b = y ∧ l c = z ∧
      ∀ ξ : aux_sym_3096 p M,
        AuxNs4528.AuxNs6552 {a, b, c} l ξ = AuxNs4528.aux_sym_281 a x ξ + AuxNs4528.aux_sym_281 b y ξ + AuxNs4528.aux_sym_281 c z ξ - ξ.aux_sym_92 := by
  refine ⟨fun v => if v = a then x else if v = b then y else z, by simp, by simp [hab.symm],
    by simp [hac.symm, hbc.symm], fun ξ => ?_⟩
  simp [AuxNs4528.AuxNs6552, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc]

theorem aux_le_lem_6351 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : aux_sym_6424 M}
    (hn : aux_sym_6440.aux_sym_9799 n n') (hz : aux_sym_5591 n n' z) {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) :
    AuxNs4528.aux_sym_281 a n ξ + AuxNs4528.aux_sym_281 b n' ξ + AuxNs4528.aux_sym_281 c z ξ - ξ.aux_sym_92 ≤ aux_sym_6129 ξ (AuxNs4528.aux_sym_2745 _ z) := by
  classical
  obtain ⟨l, ha, hb, hc, hl⟩ := aux_lem_25664 (p := p) hab hac hbc n n' z
  have h := (aux_lem_17755 p {a, b, c} l).le ξ hξ
  rwa [hl, aux_eq_lem_13032 hab hac hbc hn hz ha hb hc] at h

theorem aux_le_lem_7620 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : aux_sym_6424 M)
    {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) :
    AuxNs4528.aux_sym_281 a x ξ + AuxNs4528.aux_sym_281 b y ξ + AuxNs4528.aux_sym_281 c z ξ - ξ.aux_sym_92 + (aux_sym_6129 x u + aux_sym_6129 y u + aux_sym_6129 z u) ≤
      AuxNs4528.aux_sym_281 a x (ξ ⊞₂ AuxNs4528.aux_sym_2745 _ u) + AuxNs4528.aux_sym_281 b y (ξ ⊞₂ AuxNs4528.aux_sym_2745 _ u) +
        AuxNs4528.aux_sym_281 c z (ξ ⊞₂ AuxNs4528.aux_sym_2745 _ u) - AuxNs4528.aux_sym_92 (ξ ⊞₂ AuxNs4528.aux_sym_2745 _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := aux_lem_25664 (p := p) hab hac hbc x y z
  have h := AuxNs4528.aux_le_lem_7187 {a, b, c} l hξ (aux_lem_25337 (p := p) u)
  simp only [hl, AuxNs4528.aux_eq_lem_1582] at h
  linarith [show (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) u).aux_sym_92 = 0 by simp [AuxNs4528.aux_sym_92, AuxNs4528.aux_eq_zero_lem_167]]

theorem aux_le_lem_10328 {a b : OnePoint K} (hab : a ≠ b) {n n' : aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 n n')
    {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) : AuxNs4528.aux_sym_281 a n ξ + AuxNs4528.aux_sym_281 b n' ξ ≤ ξ.aux_sym_92 := by
  have h := (aux_sym_1955 p hab n n' hξ).trans (AuxNs4528.aux_le_lem_412 _ _ a)
  rw [AuxNs4528.aux_eq_lem_12057, show n ⊞₂ n' = 0 from hn, aux_eq_zero_lem_235] at h
  linarith

theorem aux_le_lem_357 (s : OnePoint K) (z : aux_sym_6424 M) (ξ : aux_sym_3096 p M) :
    2 * AuxNs4528.aux_sym_281 s z ξ ≤ aux_sym_2804 z ^ 2 + aux_sym_2804 ξ ^ 2 := by
  have h := aux_le_lem_3954 z (ξ.aux_sym_347 s)
  rw [AuxNs4528.aux_eq_lem_8989] at h
  linarith [AuxNs4528.aux_le_lem_9326 (ξ := ξ) (s := s) (z := z)]

theorem aux_eq_lem_1502 {s : OnePoint K} {z : aux_sym_6424 M} {ξ : aux_sym_3096 p M}
    (h : aux_sym_2804 z ^ 2 + aux_sym_2804 ξ ^ 2 ≤ 2 * AuxNs4528.aux_sym_281 s z ξ) : ξ.aux_sym_347 s = z :=
  (aux_eq_lem_10541 (by rw [AuxNs4528.aux_eq_lem_8989]; linarith [AuxNs4528.aux_le_lem_9326 (ξ := ξ) (s := s) (z := z)])).symm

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
  have hy : aux_sym_2804 η = aux_sym_2804 y := by rw [← AuxNs4528.aux_eq_lem_8989 (s := c), aux_eq_lem_1502 h.full]
  have h₁ := aux_le_lem_6351 h.aux_sym_1303 h.ac h.aux_sym_10091 h.aux_sym_2786 (hz.smul ε) h.fin
  have h₂ := AuxNs4528.dist_le_lem_345 (ξ := η) (s := c) (z := y) (z' := ε • z)
  have h₃ := dist_lem y (ε • z)
  have hf := h.full
  rw [AuxNs4528.eq_of_nnreal_lem_331, ← one_smul ℝ≥0 η, aux_sym_3973, one_smul] at h₁
  rw [← one_smul ℝ≥0 y, aux_sym_3973, one_smul, aux_eq_lem_14871] at h₃
  rw [hy] at h₂ hf
  simp only [NNReal.coe_one, one_mul] at h₁ h₃
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ε from hε)
  nlinarith [sq_nonneg (aux_sym_2804 y - dist y (ε • z)), h.dg]

theorem aux_eq_lem_8995 (h : Frame η a b c n n' y) (hz : aux_sym_5591 n n' z) : aux_sym_6129 η (AuxNs4528.aux_sym_2745 _ z) = aux_sym_6129 y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun e he => ?_)
  · simpa [AuxNs4528.aux_eq_lem_12057, aux_eq_lem_1502 h.full] using
      AuxNs4528.aux_le_lem_412 (ξ := η) (η := AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) z) (s := c)
  · have hq : 0 < aux_sym_2804 z ^ 2 + 1 := by positivity
    have h₁ : aux_sym_6129 y z ≤ aux_sym_6129 η (AuxNs4528.aux_sym_2745 _ z) + e / (aux_sym_2804 z ^ 2 + 1) * aux_sym_2804 z ^ 2 / 2 :=
      h.le_of_nnreal_lem_39 hz (ε := ⟨_, (div_pos      he hq).le⟩) (NNReal.coe_pos.1 (div_pos he hq))
    have h₂ : e / (aux_sym_2804 z ^ 2 + 1) * aux_sym_2804 z ^ 2 ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀  hq]
      nlinarith
    linarith

theorem aux_sym_9200 (h : Frame η a b c n n' y) (hz : aux_sym_5591 n n' z) :
    AuxNs4528.aux_sym_281 a z η = AuxNs4528.aux_sym_281 a n η + aux_sym_6129 y (z ⊞₂ n') := by
  have hip := h.aux_eq_lem_8995 (hz.box h.aux_sym_2786 (aux_lem_7677 h.aux_sym_2786.symm).symm)
  refine le_antisymm ?_ ?_
  · linarith [hip ▸ aux_sym_1955 p h.aux_sym_1303 z n' h.fin, h.dg]
  · have h₁ := AuxNs4528.aux_le_lem_10053 (ξ := η) (s := a) (z := n) (z' := z ⊞₂ n')
    rw [aux_sym_7494 n, hz.symm.aux_lem_114 h.aux_sym_2786.symm, aux_sym_876, hip] at h₁
    linarith

end Frame

end aux_sym_4249.aux_sym_1256.aux_sym_6479
