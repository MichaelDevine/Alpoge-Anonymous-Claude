module

public import Proofs.Measure.MeasureTendstoEventuallyLe5
import Proofs.Measure.MeasureIntegralFilterEq2
import Proofs.Measure.MeasureFilterDistLe2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028.MeasureFilterNs27
open aux_sym_10020

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem finset_sum_le_lem_135 (hY : AuxNs278.aux_decl_987 r Y) (aux_sym_5944 : AuxNs278.aux_decl_987 r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (AuxNs278.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => aux_sym_5944.anti h) fun h => aux_sym_5944.anti h
  have main := AuxNs278.sum_le_lem_271 hY aux_sym_5944 (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]

private theorem finset_sum_mem_lem_69 (hY : AuxNs278.aux_decl_987 r Y) (aux_sym_5944 : AuxNs278.aux_decl_987 r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (AuxNs278.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (finset_sum_le_lem_135 hY aux_sym_5944 h0 hc χ h₀)
  have neg := finset_sum_le_lem_135 hY aux_sym_5944 h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order

section AuxNs1832
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem finset_sum_mem_lem_73 (h : aux_sym_10033.AuxNs2652 y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring

theorem finset_sum_mem_lem_58 (h : aux_sym_10033.AuxNs2652 y ρ) (h' : aux_sym_10033.AuxNs2652 y' ρ') (hc : auxDef_7304 y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := aux_iff_lem_984.2 (h.mono (Nat.le_add_right ρ ρ'))
  have h_step_470 := aux_iff_lem_984.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.aux_eq_lem_10484 one_pos floor.le
  obtain ⟨aux_sym_5944, top'⟩ := h_step_470.aux_eq_lem_10484 one_pos floor.le
  have merge := finset_sum_mem_lem_69 hY aux_sym_5944 (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.aux_lem_27740 one_pos h_step_470 i
  simp only [floor] at conv
  simp only [AuxNs278.conv, ← conv] at merge
  have wide := finset_sum_mem_lem_73 h φ ρ'
  have h_step_41389 := finset_sum_mem_lem_73 h' φ ρ
  have h_step_18126 := finset_sum_mem_lem_73 (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at h_step_41389
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at h_step_18126
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, h_step_41389, h_step_18126] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith

theorem aux_lem_7496 (U : M.Sub Unit) : aux_sym_10033.AuxNs2652 (aux_sym_6440.aux_sym_294 U : M.F) 1 := by
  refine ⟨fun a => ?_, aux_sym_6440.aux_eq_lem_13615 U (by simp), aux_sym_6440.aux_eq_lem_12890 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [aux_sym_6440.aux_sym_4019, low, high]
end AuxNs1832

section AuxNs1675
variable {L : Type*} [aux_sym_7861 L] {y y' w w' : aux_sym_6440 L}

def AuxNs5889 (w y : aux_sym_6440 L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem AuxNs5889.aux_lem_32116 (h : AuxNs5889 w y) (h' : AuxNs5889 w' y') (hc : auxDef_7304 y y') : auxDef_7304 w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'

theorem AuxNs5889.aux_sym_366 (h : AuxNs5889 w y) (c : ℝ) : AuxNs5889 (w.aux_sym_366 c) y := fun a => h (a - c)

theorem of_nnreal_lem_188 (y : aux_sym_6440 L) (a : ℝ≥0) : AuxNs5889 (y.aux_decl_133 a) y := fun b => by
  rw [aux_sym_6440.aux_sym_7525]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]

theorem of_nnreal_lem_256 (y : aux_sym_6440 L) (t : ℝ≥0) : AuxNs5889 (t • y) y := fun b => by
  rw [aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_lem_33349, aux_sym_6440.aux_sym_7735]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]

theorem aux_lem_28177 {U U' : L} (h : U' ≤ U) : auxDef_7304 (aux_sym_6440.aux_sym_294 U) (aux_sym_6440.aux_sym_294 U') := fun a b => by
  rw [aux_sym_6440.aux_sym_4019, aux_sym_6440.aux_sym_4019]
  split_ifs <;> simp [h]
end AuxNs1675

section AuxNs1028
variable {A : aux_sym_279} (d : AuxNs273 A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem sum_eq_lem_127 (aux_sym_10730 : A.AuxNs1526 y) (h : aux_sym_10033.AuxNs2652 y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.aux_eq_lem_2290, d.aux_eq_lem_12969] using d.finset_sum_eq_lem_72 (aux_sym_279.AuxNs3.triv A) aux_sym_10730 h

theorem aux_lem_14374 (aux_sym_10730 : A.AuxNs1526 y) (h_step_11047 : A.AuxNs1526 y') (h : aux_sym_10033.AuxNs2652 y ρ) (h' : aux_sym_10033.AuxNs2652 y' ρ') (hc : auxDef_7304 y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [sum_eq_lem_127 d (aux_sym_10730.box h_step_11047) (h.box h'), sum_eq_lem_127 d aux_sym_10730 h, sum_eq_lem_127 d h_step_11047 h', finset_sum_mem_lem_58 h h' hc, neg_add]

theorem aux_eq_lem_13767 (h : aux_sym_10033.AuxNs2652 y ρ) (h' : aux_sym_10033.AuxNs2652 y' ρ') (hc : auxDef_7304 y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.aux_sym_8246 (y ⊞₂ y') z (ρ + ρ') r t = d.aux_sym_8246 y z ρ r t + d.aux_sym_8246 y' z ρ' r t :=
  finset_sum_mem_lem_58 h h' hc fun U =>
    d.aux_decl_785 (aux_sym_279.auxDef_3996 z r) (matrixDef_321 t r) U - aux_sym_3844.aux_sym_6360 U * (z.aux_sym_181 * Real.log |(t : ℝ)|)

theorem aux_eq_lem_8618 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.aux_sym_139 ℓ (aux_sym_6440.aux_sym_294 U) (aux_sym_6440.aux_sym_294 U') = A.auxDef_9267 ℓ U U' := by
  have m := aux_iff_lem_984.2 (aux_lem_7496 U)
  have m' := aux_iff_lem_984.2 (aux_lem_7496 U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have h_step_4964 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [aux_sym_279.finset_sum_eq_lem_149 ℓ one_pos m m']
  simp only [m.aux_lem_27740 one_pos m', div_one, Nat.floor_natCast, levels, h_step_4964]
  norm_num [aux_sym_6440.aux_sym_4019, aux_sym_279.aux_eq_lem_7196, aux_sym_279.auxDef_9267]
  rw [(A.pl ℓ).T.aux_sym_7315 le_sup_left, (A.pl ℓ).T.aux_sym_7315 (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.aux_sym_7315 le_rfl, sup_comm U', sup_comm (A.aux_sym_2528 ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]

theorem log_sum_of_nnreal_lem {U U' : A.M.Sub Unit} (h : A.AuxNs457 U) (h' : A.AuxNs457 U') (t : ℝ≥0) (c c' : ℝ) :
    d.logSumDef_11 ((t • aux_sym_6440.aux_sym_294 U).aux_sym_366 c) ((t • aux_sym_6440.aux_sym_294 U').aux_sym_366 c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ U U') := by
  have box : (t • aux_sym_6440.aux_sym_294 U).aux_sym_366 c ⊞₂ (t • aux_sym_6440.aux_sym_294 U').aux_sym_366 c' =
      (t • (aux_sym_6440.aux_sym_294 (U ⊔ U') ⊞₂ aux_sym_6440.aux_sym_294 (U ⊓ U'))).aux_sym_366 (c' + c) := by
    rw [aux_sym_6440.aux_eq_lem_14433, aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_7494, aux_sym_6440.aux_eq_lem_752, ← aux_sym_7451, aux_sym_6440.aux_eq_lem_11909]
  have chain := aux_lem_14374 d (aux_sym_279.AuxNs1526.aux_sym_294 (h.sup h')) (aux_sym_279.AuxNs1526.aux_sym_294 (h.inf h')) (aux_lem_7496 _) (aux_lem_7496 _)
    (aux_lem_28177 inf_le_sup)
  simp only [AuxNs273.logSumDef_11, box, d.aux_sym_2338, chain, d.aux_eq_lem_1792, aux_sym_279.aux_eq_lem_3577, aux_sym_279.eq_of_nnreal_lem_59, aux_eq_lem_8618,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem aux_lem_29105 (aux_sym_10730 : A.AuxNs1526 y) (hy : aux_sym_10033.AuxNs2652 y ρ) (a : ℝ≥0) : ∃ w, A.AuxNs1526 w ∧ d.D w ≤ d.D y ∧
    dist w (y.aux_decl_133 a).aux_sym_2728 ≤ 2 ∧ aux_sym_10033.AuxNs2652 w (2 * ⌈(a : ℝ)⌉₊) ∧ AuxNs5889 w y := by
  have hm := AuxNs2793.aux_sym_1852 A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.aux_decl_133 n).aux_sym_181
  have mean : |m| ≤ n := AuxNs2793.aux_le_lem_169 hm (aux_sym_6440.of_nnreal_lem_371 y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.aux_decl_133 n).aux_sym_366 (⌈-m⌉ : ℤ), (aux_sym_10730.aux_decl_133 n).aux_sym_366 _, (AuxNs2793.aux_eq_lem_9841 d _ _).trans_le (d.le_of_nnreal_lem_203 aux_sym_10730 n),
    ?_, ((AuxNs2793.aux_lem_25550 hy n).aux_sym_366 _).mono (by omega), (of_nnreal_lem_188 y n).aux_sym_366 _⟩
  have shift : dist ((y.aux_decl_133 n).aux_sym_366 (⌈-m⌉ : ℤ)) (y.aux_decl_133 n).aux_sym_2728 ≤ 1 := by
    have e : (y.aux_decl_133 n).aux_sym_366 (⌈-m⌉ : ℤ) = (y.aux_decl_133 n).aux_sym_2728.aux_sym_366 (⌈-m⌉ + m) := by
      rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_752]
      congr 1
      ring
    rw [e, aux_sym_6440.dist_eq_lem_42 hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.aux_decl_133 n).aux_sym_2728 (y.aux_decl_133 a).aux_sym_2728 ≤ 1 := by
    refine (aux_sym_6440.dist_le_lem_184 hm _ _).trans ((AuxNs2793.dist_le_of_nnreal_lem_4 hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.aux_decl_133 n).aux_sym_366 (⌈-m⌉ : ℤ)) (y.aux_decl_133 n).aux_sym_2728 (y.aux_decl_133 a).aux_sym_2728]
end AuxNs1028

end aux_sym_4249.AuxNs1028.MeasureFilterNs27
