module

public import Proofs.Measure.MeasureTendstoEventuallyLe14
import Proofs.Measure.MeasureIntegralFilterEq8
import Proofs.Measure.MeasureFilterDistLe14

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028.MeasureFilterNs27
open aux_sym_10020

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem finset_sum_mem_lem_69 (hY : AuxNs278.aux_decl_987 r Y) (aux_sym_5944 : AuxNs278.aux_decl_987 r Z)
    (h0 : Y (-r) = Z (-r)) (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (AuxNs278.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  let P : L → Prop := fun a => a = ⊥ ∨ ∃ j, a = Y j ∨ a = Z j
  have cmp : ∀ a b, P a → P b → a ≤ b ∨ b ≤ a := by
    rintro a b (rfl | ⟨i, rfl | rfl⟩) (rfl | ⟨j, rfl | rfl⟩)
    all_goals first
      | exact Or.inl bot_le | exact Or.inr bot_le | exact hc i j | exact (hc j i).symm
      | exact ((le_total i j).imp (hY.anti ·) (hY.anti ·)).symm
      | exact ((le_total i j).imp (aux_sym_5944.anti ·) (aux_sym_5944.anti ·)).symm
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * r ≤ 2 ^ q := ⟨2 * r, Nat.lt_two_pow_self.le⟩
  have key (χ : L → ℝ) (h₀ : χ ⊥ = 0) := AuxNs278.sum_le_lem_271 hY aux_sym_5944 hq h0 P
    (fun j => ⟨.inr ⟨j, .inl rfl⟩, .inr ⟨j, .inr rfl⟩⟩)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (sup_eq_right.2 h).symm ▸ hb)
      fun h => (sup_eq_left.2 h).symm ▸ ha)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (inf_eq_left.2 h).symm ▸ ha)
      fun h => (inf_eq_right.2 h).symm ▸ hb)
    χ h₀ 0 fun a b ha hb => by
      rcases cmp a b ha hb with h | h
      · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
      · rw [sup_eq_left.2 h, inf_eq_right.2 h]; linarith
  have h₁ := key (-χ ·) (by simp [h₀])
  simp only [mul_zero, sub_zero, ← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] at h₁
  exact le_antisymm h₁ (by simpa using key χ h₀)

end Order

section AuxNs1832
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem finset_sum_eq_lem_44 (f : ℤ → ℝ) {a b c : ℤ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    ∑ i ∈ Finset.Ioc a b, f i + ∑ i ∈ Finset.Ioc b c, f i = ∑ i ∈ Finset.Ioc a c, f i := by
  rw [← Finset.sum_union (Finset.disjoint_left.2 fun i hi hi' => by
    simp only [Finset.mem_Ioc] at hi hi'; omega)]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_Ioc]; omega

private theorem aux_eq_lem_12851 (h : aux_sym_10033.AuxNs2652 y ρ) {i : ℤ} (hi : i ≤ -(ρ : ℤ)) : y.step i = ⊤ := by
  have le := y.anti (show (i : ℝ) ≤ -(ρ : ℝ) by exact_mod_cast hi)
  rw [h.2.1] at le
  exact top_unique le

private theorem aux_eq_lem_7783 (h : aux_sym_10033.AuxNs2652 y ρ) {i : ℤ} (hi : (ρ : ℤ) < i) : y.step i = ⊥ := by
  have le := y.anti (show (ρ : ℝ) + 1 ≤ i by exact_mod_cast Int.add_one_le_iff.2 hi)
  rw [h.2.2] at le
  exact le_bot_iff.1 le

private theorem finset_sum_mem_lem_73 (h : aux_sym_10033.AuxNs2652 y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  have e1 := finset_sum_eq_lem_44 (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ -(ρ : ℤ) by omega) (show -(ρ : ℤ) ≤ ρ by omega)
  have e2 := finset_sum_eq_lem_44 (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ ρ by omega) (show (ρ : ℤ) ≤ (ρ + k : ℕ) by omega)
  have t1 : ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (-(ρ : ℤ)), φ (y.step i) = k * φ ⊤ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [aux_eq_lem_12851 h (Finset.mem_Ioc.1 hi).2],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (-(ρ : ℤ) - -((ρ + k : ℕ) : ℤ)).toNat = k by omega]
  have t2 : ∑ i ∈ Finset.Ioc (ρ : ℤ) (ρ + k : ℕ), φ (y.step i) = k * φ ⊥ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [aux_eq_lem_7783 h (Finset.mem_Ioc.1 hi).1],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (((ρ + k : ℕ) : ℤ) - ρ).toNat = k by omega]
  linarith

private theorem aux_lem_23393 (h : aux_sym_10033.AuxNs2652 y ρ) (h' : aux_sym_10033.AuxNs2652 y' ρ') (c : ℝ) :
    (y ⊞₂ y').step c =
      AuxNs278.conv (ρ + ρ') (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) ⌈c⌉ := by
  have hy : AuxNs3783 y 1 ((ρ + ρ' : ℕ) : ℝ) := aux_iff_lem_984.2 (h.aux_sym_224 (Nat.le_add_right ρ ρ'))
  have hy' : AuxNs3783 y' 1 ((ρ + ρ' : ℕ) : ℝ) := aux_iff_lem_984.2 (h'.aux_sym_224 (Nat.le_add_left ρ' ρ))
  rw [AuxNs3783.aux_lem_3057 one_pos hy hy' c]
  simp only [div_one, mul_one, Nat.floor_natCast]

private theorem aux_lem_19965 (h : aux_sym_10033.AuxNs2652 y ρ) (h' : aux_sym_10033.AuxNs2652 y' ρ') :
    aux_sym_10033.AuxNs2652 (y ⊞₂ y') (ρ + ρ') := by
  refine ⟨fun a => by rw [aux_lem_23393 h h', aux_lem_23393 h h', Int.ceil_intCast], ?_, ?_⟩
  · have le := aux_sym_6440.aux_le_lem_5322 y y' (-(ρ : ℝ)) (-(ρ' : ℝ))
    rw [h.2.1, h'.2.1, top_inf_eq,
      show -(ρ : ℝ) + -(ρ' : ℝ) = -((ρ + ρ' : ℕ) : ℝ) by push_cast; ring] at le
    exact top_unique le
  · rw [aux_lem_23393 h h', show ((ρ + ρ' : ℕ) : ℝ) + 1 = ((ρ + ρ' + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    refine le_bot_iff.1 (Finset.sup_le fun j _ => ?_)
    dsimp only
    rcases le_or_gt j ρ with hj | hj
    · rw [aux_eq_lem_7783 h' (show (ρ' : ℤ) < ρ + ρ' + 1 - j by omega)]; exact inf_le_right
    · rw [aux_eq_lem_7783 h hj]; exact inf_le_left

theorem finset_sum_mem_lem_58 (h : aux_sym_10033.AuxNs2652 y ρ) (h' : aux_sym_10033.AuxNs2652 y' ρ') (hc : auxDef_7304 y y')
    (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) +
        ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ρ + ρ' := ⟨_, rfl⟩
  rw [← hr]
  have hb : aux_sym_10033.AuxNs2652 (y ⊞₂ y') r := hr ▸ aux_lem_19965 h h'
  have hconv : ∀ x : ℤ,
      AuxNs278.conv r (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) x = (y ⊞₂ y').step x :=
    fun x => by rw [hr, aux_lem_23393 h h', Int.ceil_intCast]
  have hy := (AuxNs3783.aux_eq_lem_10484 one_pos (aux_iff_lem_984.2 (h.aux_sym_224 (Nat.le_add_right ρ ρ'))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  have hy' := (AuxNs3783.aux_eq_lem_10484 one_pos (aux_iff_lem_984.2 (h'.aux_sym_224 (Nat.le_add_left ρ' ρ))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  simp only [mul_one] at hy hy'
  have h0 : y.step ((-(r : ℤ) : ℤ) : ℝ) = y'.step ((-(r : ℤ) : ℤ) : ℝ) := by
    rw [aux_eq_lem_12851 (h.aux_sym_224 (hr ▸ Nat.le_add_right ρ ρ')) le_rfl,
      aux_eq_lem_12851 (h'.aux_sym_224 (hr ▸ Nat.le_add_left ρ' ρ)) le_rfl]
  have main := finset_sum_mem_lem_69 hy hy' h0 (fun i j => hc i j) (fun S => φ S - φ ⊥) (sub_self _)
  simp only [hconv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Int.card_Ioc, nsmul_eq_mul] at main
  have a1 := finset_sum_mem_lem_73 hb φ r
  have a2 := finset_sum_mem_lem_73 h φ ρ'
  have a3 := finset_sum_mem_lem_73 h' φ ρ
  rw [← hr] at a2
  rw [show ρ' + ρ = r by omega] at a3
  have hrR : (r : ℝ) = ρ + ρ' := by rw [hr]; push_cast; ring
  rw [show -((r + r : ℕ) : ℤ) = -(2 * r : ℤ) by push_cast; ring,
    show ((r + r : ℕ) : ℤ) = 2 * r by push_cast; ring] at a1
  rw [show (2 * (r : ℤ) - -(2 * r)).toNat = 4 * r by omega,
    show ((r : ℤ) - -r).toNat = 2 * r by omega] at main
  push_cast at main
  linear_combination -a1 + main + a2 + a3 - (φ ⊤ + φ ⊥) * hrR

theorem aux_lem_7496 (U : M.Sub Unit) : aux_sym_10033.AuxNs2652 (aux_sym_6440.aux_sym_294 U : M.F) 1 := by
  refine ⟨fun a => ?_, aux_sym_6440.aux_eq_lem_13615 U (by norm_num),
    aux_sym_6440.aux_eq_lem_12890 U (by norm_num)⟩
  have h0 : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  have h1 : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_le, Int.ceil_le]
  simp only [aux_sym_6440.aux_sym_4019, h0, h1]

end AuxNs1832

section AuxNs1675
variable {L : Type*} [aux_sym_7861 L] {y y' w w' : aux_sym_6440 L}

def AuxNs5889 (w y : aux_sym_6440 L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem AuxNs5889.aux_lem_32116 (h : AuxNs5889 w y) (h' : AuxNs5889 w' y') (hc : auxDef_7304 y y') : auxDef_7304 w w' := by
  intro a b
  rcases h a with ha | ha | ⟨c, hca⟩
  · exact Or.inr (by rw [ha]; exact le_top)
  · exact Or.inl (by rw [ha]; exact bot_le)
  rcases h' b with hb | hb | ⟨e, h_step_42796⟩
  · exact Or.inl (by rw [hb]; exact le_top)
  · exact Or.inr (by rw [hb]; exact bot_le)
  · rw [hca, h_step_42796]; exact hc c e

theorem AuxNs5889.aux_sym_366 (h : AuxNs5889 w y) (c : ℝ) : AuxNs5889 (w.aux_sym_366 c) y := fun a => by
  rw [aux_sym_6440.aux_sym_3903]; exact h (a - c)

theorem of_nnreal_lem_188 (y : aux_sym_6440 L) (a : ℝ≥0) : AuxNs5889 (y.aux_decl_133 a) y := fun b => by
  rw [aux_sym_6440.aux_sym_7525]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem of_nnreal_lem_256 (y : aux_sym_6440 L) (t : ℝ≥0) : AuxNs5889 (t • y) y := fun b => by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_sym_10020.zero_smul', aux_sym_6440.aux_sym_8603]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨b / t, aux_sym_6440.aux_sym_10291 ht y b⟩)

theorem aux_lem_28177 {U U' : L} (h : U' ≤ U) : auxDef_7304 (aux_sym_6440.aux_sym_294 U) (aux_sym_6440.aux_sym_294 U') := by
  intro a b
  simp only [aux_sym_6440.aux_sym_4019]
  split_ifs <;> simp [h]

end AuxNs1675

section AuxNs1028
variable {A : aux_sym_279} (d : AuxNs273 A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem sum_eq_lem_127 (h : aux_sym_10033.AuxNs2652 y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  rw [AuxNs273.D,
    (aux_iff_lem_984.2 h).integral_lem_8 one_pos d.deg d.aux_lem_32774 d.aux_eq_zero_lem_858 (r := ρ) (by simp)]
  simp

theorem aux_lem_14374 (aux_sym_10730 : A.AuxNs1526 y) (h_step_11047 : A.AuxNs1526 y') (h : aux_sym_10033.AuxNs2652 y ρ) (h' : aux_sym_10033.AuxNs2652 y' ρ')
    (hc : auxDef_7304 y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [sum_eq_lem_127 d (aux_lem_19965 h h'), sum_eq_lem_127 d h, sum_eq_lem_127 d h', finset_sum_mem_lem_58 h h' hc d.deg]
  ring

theorem aux_eq_lem_13767 (h : aux_sym_10033.AuxNs2652 y ρ) (h' : aux_sym_10033.AuxNs2652 y' ρ') (hc : auxDef_7304 y y') (z : A.M.F) (r : ℕ)
    (t : ℚ) :
    d.aux_sym_8246 (y ⊞₂ y') z (ρ + ρ') r t = d.aux_sym_8246 y z ρ r t + d.aux_sym_8246 y' z ρ' r t := by
  simp only [AuxNs273.aux_sym_8246]
  exact finset_sum_mem_lem_58 h h' hc fun S =>
    d.aux_decl_785 (aux_sym_279.auxDef_3996 z r) (matrixDef_321 t r) S - aux_sym_3844.aux_sym_6360 S * (z.aux_sym_181 * Real.log |(t : ℝ)|)

theorem aux_eq_lem_8618 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.aux_sym_139 ℓ (aux_sym_6440.aux_sym_294 U) (aux_sym_6440.aux_sym_294 U') = A.auxDef_9267 ℓ U U' := by
  have hU : AuxNs3783 (aux_sym_6440.aux_sym_294 U : A.M.F) 1 ((1 : ℕ) : ℝ) := aux_iff_lem_984.2 (aux_lem_7496 U)
  have hU' : AuxNs3783 (aux_sym_6440.aux_sym_294 U' : A.M.F) 1 ((1 : ℕ) : ℝ) := aux_iff_lem_984.2 (aux_lem_7496 U')
  rw [aux_sym_279.finset_sum_eq_lem_149 ℓ one_pos hU hU']
  simp only [AuxNs3783.aux_lem_27740 one_pos hU hU']
  simp only [Nat.cast_one, div_one, Nat.floor_one, mul_one, one_mul]
  rw [show Finset.Ioc (-2 : ℤ) 2 = {-1, 0, 1, 2} by decide,
    show Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} by decide]
  have r1 : (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (⊤ : A.M.Sub Unit)) (A.aux_sym_2528 ℓ ⊤ ⊔ A.aux_sym_2528 ℓ U) = 0 :=
    (A.pl ℓ).T.aux_sym_7315 le_sup_left
  have r2 :
      (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (⊤ : A.M.Sub Unit)) (A.aux_sym_2528 ℓ U' ⊔ (A.aux_sym_2528 ℓ ⊤ ⊔ A.aux_sym_2528 ℓ U)) = 0 :=
    (A.pl ℓ).T.aux_sym_7315 (le_sup_left.trans le_sup_right)
  have aux_sym_1252 : ∀ S : A.M.Sub Unit, (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ S) (A.aux_sym_2528 ℓ S) = 0 := fun S =>
    (A.pl ℓ).T.aux_sym_7315 le_rfl
  simp [aux_sym_6440.aux_sym_4019]
  rw [r1, r2, ite_eq_left (by norm_num), aux_sym_279.aux_eq_lem_7196, bot_sup_eq, bot_sup_eq, aux_sym_1252, sup_comm U' U,
    sup_comm (A.aux_sym_2528 ℓ U') (A.aux_sym_2528 ℓ U)]
  simp [aux_sym_279.auxDef_9267]

theorem log_sum_of_nnreal_lem {U U' : A.M.Sub Unit} (h : A.AuxNs457 U) (h' : A.AuxNs457 U') (t : ℝ≥0) (c c' : ℝ) :
    d.logSumDef_11 ((t • aux_sym_6440.aux_sym_294 U).aux_sym_366 c) ((t • aux_sym_6440.aux_sym_294 U').aux_sym_366 c') =
      t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ U U') := by
  have aux_sym_903 : (t • aux_sym_6440.aux_sym_294 U).aux_sym_366 c ⊞₂ (t • aux_sym_6440.aux_sym_294 U').aux_sym_366 c' =
      (t • (aux_sym_6440.aux_sym_294 (U ⊔ U') ⊞₂ aux_sym_6440.aux_sym_294 (U ⊓ U'))).aux_sym_366 (c' + c) := by
    rw [aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494 (t • aux_sym_6440.aux_sym_294 U) ((t • aux_sym_6440.aux_sym_294 U').aux_sym_366 c'),
      aux_sym_6440.aux_eq_lem_14433, aux_sym_6440.aux_eq_lem_752, aux_sym_10020.aux_sym_7494 (t • aux_sym_6440.aux_sym_294 U') (t • aux_sym_6440.aux_sym_294 U),
      ← aux_sym_10020.aux_sym_7451, aux_sym_6440.aux_eq_lem_11909]
  have hsup := aux_sym_279.aux_lem_28282 h h'
  have hinf := aux_sym_279.aux_lem_2807 h h'
  have hD : d.D ((t • aux_sym_6440.aux_sym_294 U).aux_sym_366 c ⊞₂ (t • aux_sym_6440.aux_sym_294 U').aux_sym_366 c') =
      -(t * (d.deg (U ⊔ U') + d.deg (U ⊓ U'))) := by
    rw [aux_sym_903, d.aux_sym_2338,
      aux_lem_14374 d (aux_sym_279.AuxNs1526.aux_sym_294 hsup) (aux_sym_279.AuxNs1526.aux_sym_294 hinf) (aux_lem_7496 _) (aux_lem_7496 _)
      (aux_lem_28177 inf_le_sup), d.aux_eq_lem_1792, d.aux_eq_lem_1792]
    ring
  have hcol : ∀ ℓ : Nat.Primes,
      A.aux_sym_139 ℓ ((t • aux_sym_6440.aux_sym_294 U).aux_sym_366 c) ((t • aux_sym_6440.aux_sym_294 U').aux_sym_366 c') =
      t * A.auxDef_9267 ℓ U U' := fun ℓ => by rw [aux_sym_279.aux_eq_lem_3577, aux_sym_279.eq_of_nnreal_lem_59, aux_eq_lem_8618]
  simp only [AuxNs273.logSumDef_11, hD, d.aux_sym_2338, d.aux_eq_lem_1792, hcol, mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem aux_lem_29105 (aux_sym_10730 : A.AuxNs1526 y) (hy : aux_sym_10033.AuxNs2652 y ρ) (a : ℝ≥0) : ∃ w, A.AuxNs1526 w ∧ d.D w ≤ d.D y ∧
    dist w (y.aux_decl_133 a).aux_sym_2728 ≤ 2 ∧ aux_sym_10033.AuxNs2652 w (2 * ⌈(a : ℝ)⌉₊) ∧ AuxNs5889 w y := by
  have hm := AuxNs2793.aux_sym_1852 A
  set n := ⌈(a : ℝ)⌉₊
  have hx : aux_sym_10033.AuxNs2652 (y.aux_decl_133 n) n := AuxNs2793.aux_lem_25550 hy n
  set m := (y.aux_decl_133 n).aux_sym_181 with h_step_20199
  have hmn : |m| ≤ n := AuxNs2793.aux_le_lem_169 hm hx.aux_sym_7862 (Nat.cast_nonneg _)
  have k₁ : -m ≤ (⌈-m⌉ : ℤ) := Int.le_ceil _
  have k₂ : ((⌈-m⌉ : ℤ) : ℝ) < -m + 1 := Int.ceil_lt_add_one _
  refine ⟨(y.aux_decl_133 n).aux_sym_366 (⌈-m⌉ : ℤ), (aux_sym_10730.aux_decl_133 n).aux_sym_366 _, ?_, ?_, ?_,
    (of_nnreal_lem_188 y n).aux_sym_366 _⟩
  · rw [AuxNs2793.aux_eq_lem_9841]; exact d.le_of_nnreal_lem_203 aux_sym_10730 n
  · have e₁ : dist ((y.aux_decl_133 n).aux_sym_366 (⌈-m⌉ : ℤ)) (y.aux_decl_133 n).aux_sym_2728 ≤ 1 := by
      rw [← aux_sym_6440.aux_eq_lem_14391 hm (y.aux_decl_133 n) (⌈-m⌉ : ℤ), AuxNs2793.dist_eq_lem_154 hm]
      simp only [aux_sym_6440.aux_eq_lem_11344, hm, mul_one, ← h_step_20199]
      rw [abs_le]; constructor <;> linarith
    have e₂ : dist (y.aux_decl_133 n).aux_sym_2728 (y.aux_decl_133 a).aux_sym_2728 ≤ 1 := by
      refine (aux_sym_6440.dist_le_lem_184 hm _ _).trans ((AuxNs2793.dist_le_of_nnreal_lem_4 hm y _ _).trans ?_)
      have c₁ : (a : ℝ) ≤ n := Nat.le_ceil _
      have c₂ : (n : ℝ) < a + 1 := Nat.ceil_lt_add_one a.coe_nonneg
      push_cast
      rw [abs_le]; constructor <;> linarith
    linarith [dist_triangle ((y.aux_decl_133 n).aux_sym_366 (⌈-m⌉ : ℤ)) (y.aux_decl_133 n).aux_sym_2728 (y.aux_decl_133 a).aux_sym_2728]
  · refine (hx.aux_sym_366 _).aux_sym_224 ?_
    rw [abs_le] at hmn
    have v₁ : -(n : ℤ) ≤ ⌈-m⌉ := by exact_mod_cast (show -(n : ℝ) ≤ (⌈-m⌉ : ℤ) by linarith)
    have v₂ : ⌈-m⌉ < (n : ℤ) + 1 := by exact_mod_cast (show ((⌈-m⌉ : ℤ) : ℝ) < n + 1 by linarith)
    omega

end AuxNs1028

end aux_sym_4249.AuxNs1028.MeasureFilterNs27
