module
public import Proofs.CoreArithmetic.CoreArithmeticNs242DiscrAbsLe
public import Proofs.AbelianHeights.CoreArithmeticNs242AbelianHeightsLe
public import Proofs.AbelianHeights.CoreArithmeticNs242HelpersAbelianHeights322
public import Proofs.LinearRecurrence.CoreArithmeticNs242ProofSumLePred32
public import Proofs.AbelianHeights.CoreArithmeticNs242LocalSumLePred64
public import Proofs.CombinatoricsGraph.CoreArithmeticNs242SumLePred52
public import Proofs.AbelianHeights.CoreArithmeticNs242AbelianHeightsLePart2
public import Proofs.AbelianHeights.CoreArithmeticNs242LogHeightFinrank
public import Proofs.AbelianHeights.CoreArithmeticNs242LePrimeSpectrum
public import Proofs.CombinatoricsGraph.CoreArithmeticNs242LocalCombinatoricsGraph250
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart50
public import Proofs.AbelianHeights.CorollariesLePrimeSpectrumPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart11

@[expose] public section

namespace CoreArithmeticNs242

open AbcStatement Corollaries Polynomial

def coreArithmeticDef_2240 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := A d 0 + 5

def coreArithmeticDef_2912 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 20 * A d 3 + 100

def coreArithmeticDef_2560 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 1000 * A d 49 + 5000

def coreArithmeticDef_1998 (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  IsSumLePred32 (abelianHeightsDef_322 (IsAbelianHeightsLePred114 (coreArithmeticDef_2240 A))) d k

def coreArithmeticDef_316 (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  IsSumLePred64 (coreArithmeticDef_2912 A) d k

def coreArithmeticDef_386 (A : ℕ → ℕ → ℕ) : ℕ := IsAbelianHeightsLePred112 (coreArithmeticDef_1998 A 1 3)

def coreArithmeticDef_720 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := IsAbelianHeightsLePred108 (fun n => IsSumLePred52 A 1 n 0) n

def coreArithmeticDef_1036 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  IsAbelianHeightsLePred84 (fun n => IsSumLePred52 A 1 n 0) n

def coreArithmeticDef_2046 (A : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  combinatoricsGraphDef_250 (coreArithmeticDef_2912 A) k H

private theorem core_arithmetic_prop_lem_622 {A : ℕ → ℕ → ℕ} (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) (d n : ℕ) {ε : ℝ}
    (h : 1 / ((n : ℝ) + 1) = ε) : ArtinGaloisNs1958 d ε (A d n) :=
  h ▸ hA d n

theorem core_arithmetic_eq_lem_13340 {a : ℕ → ℕ} (ha : ∀ d, ArtinGaloisNs1958 d 1 (a d)) : IsCoreArithmeticEqPred2990 (fun d => a d + 5) := by
  intro d
  have h := abelian_heights_eq_lem_2506 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem core_arithmetic_eq_lem_6800 {a : ℕ → ℕ} (ha : ∀ d, ArtinGaloisNs1958 d (1 / 4) (a d)) :
    IsCoreArithmeticEqPred1934 (fun d => 20 * a d + 100) := by
  intro d
  have h := abelian_heights_eq_lem_2366 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem core_arithmetic_eq_lem_12292 {a : ℕ → ℕ} (ha : ∀ d, ArtinGaloisNs1958 d (1 / 50) (a d)) :
    IsCoreArithmeticEqPred1084 (fun d => 1000 * a d + 5000) := by
  intro d
  have h := abelian_heights_ne_zero_lem_390 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

variable {A : ℕ → ℕ → ℕ}

theorem core_arithmetic_eq_lem_14548 (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) : IsCoreArithmeticEqPred2990 (coreArithmeticDef_2240 A) :=
  core_arithmetic_eq_lem_13340 (a := fun d => A d 0) fun d => core_arithmetic_prop_lem_622 hA d 0 (by norm_num)

theorem core_arithmetic_eq_lem_5610 (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) : IsCoreArithmeticEqPred1934 (coreArithmeticDef_2912 A) :=
  core_arithmetic_eq_lem_6800 (a := fun d => A d 3) fun d => core_arithmetic_prop_lem_622 hA d 3 (by norm_num)

theorem core_arithmetic_eq_lem_13690 (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) : IsCoreArithmeticEqPred1084 (coreArithmeticDef_2560 A) :=
  core_arithmetic_eq_lem_12292 (a := fun d => A d 49) fun d => core_arithmetic_prop_lem_622 hA d 49 (by norm_num)

theorem core_arithmetic_prop_lem_430 (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) :
    IsCoreArithmeticLePred228 (coreArithmeticDef_1998 A) :=
  linear_recurrence_prop_lem_72
    (abelian_heights_prop_lem_574 (abelian_heights_prop_lem_700 (core_arithmetic_eq_lem_14548 hA)))

theorem core_arithmetic_prop_lem_3502 (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) :
    IsAbsLePred122 (coreArithmeticDef_316 A) :=
  abelian_heights_prop_lem_734 (core_arithmetic_eq_lem_5610 hA)

theorem core_arithmetic_eq_lem_13222 (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) : IsCoreArithmeticEqPred524 (coreArithmeticDef_386 A) :=
  abelian_heights_prop_lem_510 (core_arithmetic_prop_lem_430 hA 1 3 le_rfl)

theorem core_arithmetic_prop_lem_1842 (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) :
    IsCoreArithmeticLePred348 (IsSumLePred52 A) := combinatorics_graph_prop_lem_1460 hA

private theorem core_arithmetic_prop_lem_1880 (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) (n : ℕ) (hn : 3 ≤ n) :
    PrimeSpectrumDiscrFinrankStruct6 1 n 1 (IsSumLePred52 A 1 n 0) :=
  combinatorics_graph_prop_lem_1460 hA 1 n 0 1 hn (by norm_num)

theorem core_arithmetic_eq_lem_14144 (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) : IsCoprimeNcardCoeffLePred (coreArithmeticDef_720 A) :=
  abelian_heights_prop_lem_740 (c := fun n => IsSumLePred52 A 1 n 0) (core_arithmetic_prop_lem_1880 hA)

theorem core_arithmetic_eq_lem_22162 (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) : IsCoreArithmeticLePred210 (coreArithmeticDef_1036 A) :=
  abelian_heights_prop_lem_350 (c := fun n => IsSumLePred52 A 1 n 0) (core_arithmetic_prop_lem_1880 hA)

theorem core_arithmetic_prop_lem_1458 (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) :
    IsCoreArithmeticEqPred246 (coreArithmeticDef_2046 A) :=
  combinatorics_graph_prop_lem_854 (core_arithmetic_eq_lem_5610 hA)

private theorem computable_eq_lem_612 (hA : Computable₂ A) (n : ℕ) : Computable fun d => A d n :=
  hA.comp Computable.id (Computable.const n)

theorem computable_eq_lem_830 (hA : Computable₂ A) : Computable (coreArithmeticDef_2240 A) :=
  Primrec.nat_add.to_comp.comp (computable_eq_lem_612 hA 0) (Computable.const 5)

theorem computable_eq_lem_604 (hA : Computable₂ A) : Computable (coreArithmeticDef_2912 A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 20) (computable_eq_lem_612 hA 3)) (Computable.const 100)

theorem computable_eq_lem_364 (hA : Computable₂ A) : Computable (coreArithmeticDef_2560 A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 1000) (computable_eq_lem_612 hA 49))
    (Computable.const 5000)

theorem computable_prop_lem_4 (hA : Computable₂ A) :
    Computable₂ (coreArithmeticDef_1998 A) :=
  computable_prop_lem_126
    (computable_prop_lem_48 (computable_prop_lem_26 (computable_eq_lem_830 hA)))

theorem computable_prop_lem_82 (hA : Computable₂ A) :
    Computable₂ (coreArithmeticDef_316 A) :=
  computable_prop_lem_114 (computable_eq_lem_604 hA)

theorem computable_eq_lem_718 (hA : Computable₂ A) :
    Computable fun n => IsSumLePred52 A 1 n 0 := by
  have h : Computable fun n : ℕ => (fun p : ℕ × ℕ × ℕ => IsSumLePred52 A p.1 p.2.1 p.2.2)
      ((1 : ℕ), n, (0 : ℕ)) :=
    (computable_eq_lem_514 hA).comp
      ((Computable.const (1 : ℕ)).pair (Computable.id.pair (Computable.const (0 : ℕ))))
  exact h

theorem computable_eq_lem_396 (hA : Computable₂ A) : Computable (coreArithmeticDef_720 A) :=
  computable_le_lem_4 (computable_eq_lem_718 hA)

theorem computable_eq_lem_152 (hA : Computable₂ A) : Computable (coreArithmeticDef_1036 A) :=
  computable_prop_lem_140 (computable_eq_lem_718 hA)

theorem computable_prop_lem_32 (hA : Computable₂ A) :
    Computable₂ (coreArithmeticDef_2046 A) :=
  computable_prop_lem_60 (computable_eq_lem_604 hA)

theorem core_arithmetic_eq_lem_19282 : IsArtinGaloisEqPred1490 := fun h d => by
  obtain ⟨a, ha⟩ := core_arithmetic_exists_lem_536 h
  exact ⟨_, core_arithmetic_eq_lem_13340 ha d⟩

theorem core_arithmetic_eq_lem_7030 : IsArtinGaloisEqPred812 := fun hU => by
  obtain ⟨A, hA⟩ := core_arithmetic_eq_lem_17302 hU
  exact ⟨fun d k hk => ⟨_, core_arithmetic_prop_lem_3502 hA d k hk⟩,
    fun d k hk => ⟨_, core_arithmetic_prop_lem_430 hA d k hk⟩⟩

theorem core_arithmetic_eq_lem_7706 : IsArtinGaloisEqPred2200 := fun hU => by
  obtain ⟨A, hA⟩ := core_arithmetic_eq_lem_17302 hU
  exact ⟨_, core_arithmetic_eq_lem_13222 hA⟩

theorem core_arithmetic_eq_lem_15924 : IsArtinGaloisEqPred34 := fun hU d n ε hn hε => by
  obtain ⟨A, hA⟩ := core_arithmetic_eq_lem_17302 hU
  refine ⟨_, combinatorics_graph_prop_lem_1460 hA d n ⌈1 / ε⌉₊ ε hn ?_⟩
  have hN : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ ε * (⌈1 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hN hε.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem core_arithmetic_eq_lem_25030 : IsArtinGaloisEqPred1394 := fun hU n hn => by
  obtain ⟨A, hA⟩ := core_arithmetic_eq_lem_17302 hU
  exact ⟨_, core_arithmetic_eq_lem_14144 hA n hn⟩

theorem core_arithmetic_eq_lem_14740 : IsArtinGaloisEqPred2056 := fun hU n hn => by
  obtain ⟨A, hA⟩ := core_arithmetic_eq_lem_17302 hU
  exact ⟨_, core_arithmetic_eq_lem_22162 hA n hn⟩

theorem core_arithmetic_eq_lem_13776 : IsPrimeSpectrumEqPred10 := fun hU => by
  obtain ⟨A, hA⟩ := core_arithmetic_eq_lem_17302 hU
  exact core_arithmetic_prop_lem_472 (core_arithmetic_prop_lem_1458 hA)

theorem core_arithmetic_eq_lem_5696 : IsArtinGaloisEqPred1920 := fun h d => by
  obtain ⟨a, ha⟩ := core_arithmetic_exists_lem_536 h
  exact ⟨_, core_arithmetic_eq_lem_12292 ha d⟩

end CoreArithmeticNs242
