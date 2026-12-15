module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1354
public import Proofs.CombinatoricsGraph.AnalyticZeroFreePrimeZmodZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

abbrev coreArithmeticDef_1906 (H N' : ℕ) : Finset CombinatoricsGraphNs16 := {val_iff_lem_8 H 0, val_iff_lem_8 N' 1, val_iff_lem_8 N' 2}

abbrev CoreArithmeticStruct342 (H N' : ℕ) : Type := (m : coreArithmeticDef_1906 H N') → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))

theorem combinatorics_graph_iff_lem_296 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : ConvexMeasureTypeclass.size (val_iff_lem_8 q l) = q := by
  show (val_iff_lem_8 q l).1 + 2 = q
  simp only [val_iff_lem_8]
  omega

theorem core_arithmetic_lt_lem_334 (m : CombinatoricsGraphNs16) : 0 < ConvexMeasureTypeclass.size m := by
  show 0 < m.1 + 2
  omega

variable {H N' : ℕ}

theorem core_arithmetic_mem_lem_932 : val_iff_lem_8 H 0 ∈ coreArithmeticDef_1906 H N' := Finset.mem_insert_self _ _

theorem core_arithmetic_mem_lem_1026 : val_iff_lem_8 N' 1 ∈ coreArithmeticDef_1906 H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem core_arithmetic_mem_lem_458 : val_iff_lem_8 N' 2 ∈ coreArithmeticDef_1906 H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

def coreArithmeticDef_962 (x : CoreArithmeticStruct342 H N') : ℤ := ((x ⟨val_iff_lem_8 H 0, core_arithmetic_mem_lem_932⟩ : ℕ) : ℤ)

def coreArithmeticDef_1524 (x : CoreArithmeticStruct342 H N') : ℤ := ((x ⟨val_iff_lem_8 N' 1, core_arithmetic_mem_lem_1026⟩ : ℕ) : ℤ)

def coreArithmeticDef_1716 (x : CoreArithmeticStruct342 H N') : ℤ := ((x ⟨val_iff_lem_8 N' 2, core_arithmetic_mem_lem_458⟩ : ℕ) : ℤ)

def coreArithmeticDef_1178 (x : CoreArithmeticStruct342 H N') : ℤ := coreArithmeticDef_962 x + (H : ℤ) * coreArithmeticDef_1524 x

def coreArithmeticDef_1340 (x : CoreArithmeticStruct342 H N') : ℤ := coreArithmeticDef_1716 x - coreArithmeticDef_1524 x

def IsCoreArithmeticLePred80 (v : ℤ) (x : CoreArithmeticStruct342 H N') : ℤ := coreArithmeticDef_1178 x + v * coreArithmeticDef_1340 x

theorem core_arithmetic_le_lem_5400 (hH : 2 ≤ H) (x : CoreArithmeticStruct342 H N') : 0 ≤ coreArithmeticDef_962 x ∧ coreArithmeticDef_962 x < H := by
  have h : ((x ⟨val_iff_lem_8 H 0, core_arithmetic_mem_lem_932⟩ : ℕ)) < H := lt_of_lt_of_eq (x ⟨val_iff_lem_8 H 0, core_arithmetic_mem_lem_932⟩).isLt (combinatorics_graph_iff_lem_296 hH 0)
  unfold coreArithmeticDef_962
  omega

theorem core_arithmetic_le_lem_1134 (hN : 2 ≤ N') (x : CoreArithmeticStruct342 H N') : 0 ≤ coreArithmeticDef_1524 x ∧ coreArithmeticDef_1524 x < N' := by
  have h : ((x ⟨val_iff_lem_8 N' 1, core_arithmetic_mem_lem_1026⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨val_iff_lem_8 N' 1, core_arithmetic_mem_lem_1026⟩).isLt (combinatorics_graph_iff_lem_296 hN 1)
  unfold coreArithmeticDef_1524
  omega

theorem core_arithmetic_le_lem_2276 (hN : 2 ≤ N') (x : CoreArithmeticStruct342 H N') : 0 ≤ coreArithmeticDef_1716 x ∧ coreArithmeticDef_1716 x < N' := by
  have h : ((x ⟨val_iff_lem_8 N' 2, core_arithmetic_mem_lem_458⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨val_iff_lem_8 N' 2, core_arithmetic_mem_lem_458⟩).isLt (combinatorics_graph_iff_lem_296 hN 2)
  unfold coreArithmeticDef_1716
  omega

theorem zmod_le_lem_56 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : towerBound) : core_arithmetic_iff_lem_206 (artinGaloisDef_50 q l) o = ((o (val_iff_lem_8 q l) : ℕ) : ℤ) := by
  unfold core_arithmetic_iff_lem_206 artinGaloisDef_50
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (o (val_iff_lem_8 q l)).isLt (combinatorics_graph_iff_lem_296 hq l))]

theorem core_arithmetic_le_lem_5830 (hH : 2 ≤ H) (hN : 2 ≤ N') (o : towerBound) : coreArithmeticDef_852 H N' o = coreArithmeticDef_1178 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) := by
  unfold coreArithmeticDef_852 coreArithmeticDef_1178 coreArithmeticDef_962 coreArithmeticDef_1524
  rw [zmod_le_lem_56 hH, zmod_le_lem_56 hN]
  rfl

theorem core_arithmetic_eq_lem_16154 (hN : 2 ≤ N') (o : towerBound) : coreArithmeticDef_2252 N' o = coreArithmeticDef_1340 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) := by
  unfold coreArithmeticDef_2252 coreArithmeticDef_1340 coreArithmeticDef_1524 coreArithmeticDef_1716
  rw [zmod_le_lem_56 hN, zmod_le_lem_56 hN]
  rfl

def coreArithmeticDef_2698 (H N' : ℕ) (r a a' : ℤ) : CoreArithmeticStruct342 H N' := fun m =>
  ⟨((if (m : CombinatoricsGraphNs16) = val_iff_lem_8 H 0 then r else if (m : CombinatoricsGraphNs16) = val_iff_lem_8 N' 1 then a else a') %
      (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16) : ℤ)).toNat, by
    have h1 := core_arithmetic_lt_lem_334 (m : CombinatoricsGraphNs16)
    have h2 := Int.emod_nonneg (if (m : CombinatoricsGraphNs16) = val_iff_lem_8 H 0 then r else if (m : CombinatoricsGraphNs16) = val_iff_lem_8 N' 1 then a else a')
      (show (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16) : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (if (m : CombinatoricsGraphNs16) = val_iff_lem_8 H 0 then r else if (m : CombinatoricsGraphNs16) = val_iff_lem_8 N' 1 then a else a')
      (show (0 : ℤ) < ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16) by omega)
    omega⟩

theorem core_arithmetic_eq_lem_20800 {k s : ℕ} (h : k < s) : (((k : ℤ) % (s : ℤ)).toNat) = k := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast k

theorem core_arithmetic_ne_lem_36 (x : CoreArithmeticStruct342 H N') : coreArithmeticDef_2698 H N' (coreArithmeticDef_962 x) (coreArithmeticDef_1524 x) (coreArithmeticDef_1716 x) = x := by
  have h_step_hyp_48100 : val_iff_lem_8 N' 1 ≠ val_iff_lem_8 H 0 := by
    intro h
    have h' := congrArg (fun n : CombinatoricsGraphNs16 => n.2) h
    simp only [val_iff_lem_8] at h'
    omega
  have h_le_hyp_11598 : val_iff_lem_8 N' 2 ≠ val_iff_lem_8 H 0 := by
    intro h
    have h' := congrArg (fun n : CombinatoricsGraphNs16 => n.2) h
    simp only [val_iff_lem_8] at h'
    omega
  have h21 : val_iff_lem_8 N' 2 ≠ val_iff_lem_8 N' 1 := by
    intro h
    have h' := congrArg (fun n : CombinatoricsGraphNs16 => n.2) h
    simp only [val_iff_lem_8] at h'
    omega
  funext m
  obtain ⟨m, hm⟩ := m
  apply Fin.ext
  have hm' := hm
  simp only [coreArithmeticDef_1906, Finset.mem_insert, Finset.mem_singleton] at hm'
  have hlt := (x ⟨m, hm⟩).isLt
  rcases hm' with rfl | rfl | rfl
  · dsimp only [coreArithmeticDef_2698]
    rw [if_pos rfl]
    exact core_arithmetic_eq_lem_20800 hlt
  · dsimp only [coreArithmeticDef_2698]
    rw [if_neg h_step_hyp_48100, if_pos rfl]
    exact core_arithmetic_eq_lem_20800 hlt
  · dsimp only [coreArithmeticDef_2698]
    rw [if_neg h_le_hyp_11598, if_neg h21]
    exact core_arithmetic_eq_lem_20800 hlt

theorem core_arithmetic_eq_lem_10642 (hH : 2 ≤ H) (x : CoreArithmeticStruct342 H N') :
    coreArithmeticDef_2698 H N' (coreArithmeticDef_1178 x % H) (coreArithmeticDef_1178 x / H) (coreArithmeticDef_1178 x / H + coreArithmeticDef_1340 x) = x := by
  obtain ⟨h0, h1⟩ := core_arithmetic_le_lem_5400 hH x
  have h_ne_zero_hyp_280 : (H : ℤ) ≠ 0 := by omega
  have hr : coreArithmeticDef_1178 x % H = coreArithmeticDef_962 x := by
    unfold coreArithmeticDef_1178
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  have ha : coreArithmeticDef_1178 x / H = coreArithmeticDef_1524 x := by
    unfold coreArithmeticDef_1178
    rw [Int.add_mul_ediv_left _ _ h_ne_zero_hyp_280, Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  rw [hr, ha, show coreArithmeticDef_1524 x + coreArithmeticDef_1340 x = coreArithmeticDef_1716 x by unfold coreArithmeticDef_1340; ring]
  exact core_arithmetic_ne_lem_36 x

end AnalyticZeroFree
