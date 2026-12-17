import Statements.FueterPolyaConjecture
import Proofs.General.AuxLemmas1195

theorem FueterPolyaConjectureProofB.aux_eq_lem_11606 :
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing = @_root_.aux_sym_5167.AuxNs288.AuxNs2543.NoRatPairingInternal ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective = @_root_.aux_sym_5167.AuxNs288.AuxNs2543.RatInjectiveInternal :=
  ⟨rfl, rfl⟩

theorem FueterPolyaConjectureProofB.aux_sym_5464 : @FueterPolyaConjecture.Arithmetic.ConstantTuple.constantSizeC = @_root_.aux_sym_5167.aux_sym_10514.aux_sym_5464 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_712 : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.aux_sym_5167.E.aux_sym_5792.aux_decl_712 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_896 : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.aux_sym_5167.E.aux_sym_5792.aux_decl_896 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.aux_sym_5167.E.aux_sym_5792.aux_decl_896
  rw [FueterPolyaConjectureProofB.aux_decl_712]

theorem FueterPolyaConjectureProofB.aux_decl_982 : @FueterPolyaConjecture.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.aux_sym_5167.E.aux_decl_982 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_915 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantM = @_root_.aux_sym_5167.E.aux_decl_915 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_628 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantC = @_root_.aux_sym_5167.E.aux_decl_628 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantC _root_.aux_sym_5167.E.aux_decl_628
  rw [FueterPolyaConjectureProofB.aux_sym_5464]

theorem FueterPolyaConjectureProofB.aux_sym_3576 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantH = @_root_.aux_sym_5167.E.aux_sym_3576 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_1003 : @FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant = @_root_.aux_sym_5167.E.aux_decl_1003 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant _root_.aux_sym_5167.E.aux_decl_1003
  rw [FueterPolyaConjectureProofB.aux_decl_915, FueterPolyaConjectureProofB.aux_decl_628, FueterPolyaConjectureProofB.aux_sym_3576]

theorem FueterPolyaConjectureProofB.aux_sym_9577 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero = @_root_.aux_sym_5167.E.aux_sym_9577 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero _root_.aux_sym_5167.E.aux_sym_9577
  rw [FueterPolyaConjectureProofB.aux_decl_896, FueterPolyaConjectureProofB.aux_decl_982, FueterPolyaConjectureProofB.aux_decl_1003]

theorem FueterPolyaConjectureProofB.aux_sym_1105 : @FueterPolyaConjecture.Arithmetic.primitiveElementConstant = @_root_.aux_sym_5167.aux_sym_1105 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_541 : @FueterPolyaConjecture.Arithmetic.normFormConstant = @_root_.aux_sym_5167.aux_decl_541 := rfl

theorem FueterPolyaConjectureProofB.cRel : @FueterPolyaConjecture.Arithmetic.kappa1 = @_root_.aux_sym_5167.auxDef_4974 := rfl

theorem FueterPolyaConjectureProofB.aux_sym_10515 : @FueterPolyaConjecture.Arithmetic.blockSize = @_root_.aux_sym_5167.aux_sym_10515 := by
  delta FueterPolyaConjecture.Arithmetic.blockSize _root_.aux_sym_5167.aux_sym_10515
  rw [FueterPolyaConjectureProofB.aux_sym_1105, FueterPolyaConjectureProofB.aux_decl_541, FueterPolyaConjectureProofB.cRel]

theorem FueterPolyaConjectureProofB.aux_decl_681 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa2 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_681 := rfl

theorem FueterPolyaConjectureProofB.aux_sym_1329 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa3 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_1329 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_895 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa4 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_895 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_916 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_916 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_916
  rw [FueterPolyaConjectureProofB.aux_decl_895]

theorem FueterPolyaConjectureProofB.aux_sym_949 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa6 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_949 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_749 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_749 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_749
  rw [FueterPolyaConjectureProofB.aux_sym_949]

theorem FueterPolyaConjectureProofB.aux_decl_901 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_901 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_901
  rw [FueterPolyaConjectureProofB.aux_sym_949, FueterPolyaConjectureProofB.aux_decl_749]

theorem FueterPolyaConjectureProofB.aux_sym_9521 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_9521 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_9521
  rw [FueterPolyaConjectureProofB.aux_decl_901]

theorem FueterPolyaConjectureProofB.aux_sym_10064 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_10064 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_10064
  rw [FueterPolyaConjectureProofB.aux_sym_949, FueterPolyaConjectureProofB.aux_sym_9521]

theorem FueterPolyaConjectureProofB.aux_sym_5748 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_5748 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_5748
  rw [FueterPolyaConjectureProofB.aux_decl_901, FueterPolyaConjectureProofB.aux_sym_9521]

theorem FueterPolyaConjectureProofB.aux_decl_672 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_672 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_672
  rw [FueterPolyaConjectureProofB.aux_decl_916, FueterPolyaConjectureProofB.aux_sym_10064, FueterPolyaConjectureProofB.aux_sym_5748]

theorem FueterPolyaConjectureProofB.aux_sym_9509 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_9509 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_9509
  rw [FueterPolyaConjectureProofB.aux_decl_901, FueterPolyaConjectureProofB.aux_sym_9521, FueterPolyaConjectureProofB.aux_sym_10064]

theorem FueterPolyaConjectureProofB.aux_decl_663 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_663 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_663
  rw [FueterPolyaConjectureProofB.aux_decl_901, FueterPolyaConjectureProofB.aux_sym_9521, FueterPolyaConjectureProofB.aux_decl_672]

theorem FueterPolyaConjectureProofB.aux_decl_847 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_847 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_847
  rw [FueterPolyaConjectureProofB.aux_decl_916, FueterPolyaConjectureProofB.aux_sym_9521]

theorem FueterPolyaConjectureProofB.aux_decl_701 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_701 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_701
  rw [FueterPolyaConjectureProofB.aux_decl_681, FueterPolyaConjectureProofB.aux_sym_10064, FueterPolyaConjectureProofB.aux_decl_663]

theorem FueterPolyaConjectureProofB.aux_decl_753 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_753 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_753
  rw [FueterPolyaConjectureProofB.aux_sym_5748, FueterPolyaConjectureProofB.aux_decl_672, FueterPolyaConjectureProofB.aux_sym_9509, FueterPolyaConjectureProofB.aux_decl_701]

theorem FueterPolyaConjectureProofB.kappa18_apply_eq (N q d t u : ℕ) : ∀ j : ℕ, FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 N q d t u j = _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_731 N q d t u j
  | 0 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_731]
  | 1 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_731, FueterPolyaConjectureProofB.aux_decl_701]
  | j + 2 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_731, FueterPolyaConjectureProofB.kappa18_apply_eq N q d t u (j + 1), FueterPolyaConjectureProofB.aux_decl_701, FueterPolyaConjectureProofB.aux_decl_753]

theorem FueterPolyaConjectureProofB.aux_decl_731 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_731 := by
  funext N q d t u j
  exact FueterPolyaConjectureProofB.kappa18_apply_eq N q d t u j

theorem FueterPolyaConjectureProofB.aux_decl_1010 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_1010 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_1010
  rw [FueterPolyaConjectureProofB.aux_decl_701, FueterPolyaConjectureProofB.aux_decl_753, FueterPolyaConjectureProofB.aux_decl_731]

theorem FueterPolyaConjectureProofB.aux_decl_917 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_917 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_917
  rw [FueterPolyaConjectureProofB.aux_decl_916]

theorem FueterPolyaConjectureProofB.aux_sym_10538 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_10538 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_sym_10538
  rw [FueterPolyaConjectureProofB.aux_sym_5748, FueterPolyaConjectureProofB.aux_sym_9509, FueterPolyaConjectureProofB.aux_decl_847, FueterPolyaConjectureProofB.aux_decl_917]

theorem FueterPolyaConjectureProofB.aux_decl_965 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_965 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_965
  rw [FueterPolyaConjectureProofB.aux_decl_916, FueterPolyaConjectureProofB.aux_sym_10064, FueterPolyaConjectureProofB.aux_sym_5748, FueterPolyaConjectureProofB.aux_decl_672, FueterPolyaConjectureProofB.aux_sym_9509, FueterPolyaConjectureProofB.aux_decl_663, FueterPolyaConjectureProofB.aux_decl_847, FueterPolyaConjectureProofB.aux_decl_701, FueterPolyaConjectureProofB.aux_decl_753, FueterPolyaConjectureProofB.aux_decl_731, FueterPolyaConjectureProofB.aux_decl_1010, FueterPolyaConjectureProofB.aux_decl_917, FueterPolyaConjectureProofB.aux_sym_10538]

theorem FueterPolyaConjectureProofB.aux_decl_848 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_848 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_848
  rw [FueterPolyaConjectureProofB.aux_decl_916, FueterPolyaConjectureProofB.aux_sym_9509, FueterPolyaConjectureProofB.aux_decl_847]

theorem FueterPolyaConjectureProofB.aux_decl_636 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa24 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_636 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_705 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_705 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_705
  rw [FueterPolyaConjectureProofB.aux_sym_9509, FueterPolyaConjectureProofB.aux_decl_636]

theorem FueterPolyaConjectureProofB.aux_decl_594 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_594 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_594
  rw [FueterPolyaConjectureProofB.aux_sym_1329, FueterPolyaConjectureProofB.aux_decl_916, FueterPolyaConjectureProofB.aux_decl_847, FueterPolyaConjectureProofB.aux_decl_917]

theorem FueterPolyaConjectureProofB.aux_decl_693 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa27 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_693 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_933 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_933 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_933
  rw [FueterPolyaConjectureProofB.aux_decl_848, FueterPolyaConjectureProofB.aux_decl_705, FueterPolyaConjectureProofB.aux_decl_594, FueterPolyaConjectureProofB.aux_decl_693]

theorem FueterPolyaConjectureProofB.aux_decl_534 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_534 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_534
  rw [FueterPolyaConjectureProofB.aux_decl_965]

theorem FueterPolyaConjectureProofB.aux_decl_882 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa30 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_882 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_962 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa31 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_962 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_688 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa32 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_688 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_637 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa33 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_637 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_475 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa34 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_475 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_465 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa35 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_465 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_523 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa36 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_523 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_586 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa37 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_586 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_678 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa38 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_678 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_823 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_823 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_823
  rw [FueterPolyaConjectureProofB.aux_decl_586, FueterPolyaConjectureProofB.aux_decl_678]

theorem FueterPolyaConjectureProofB.aux_decl_815 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa40 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_815 := rfl

theorem FueterPolyaConjectureProofB.aux_decl_1021 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 = @_root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_1021 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 _root_.aux_sym_5167.AuxNs191.AuxNs380.aux_decl_1021
  rw [FueterPolyaConjectureProofB.aux_sym_9577, FueterPolyaConjectureProofB.aux_sym_10515, FueterPolyaConjectureProofB.aux_decl_933, FueterPolyaConjectureProofB.aux_decl_534, FueterPolyaConjectureProofB.aux_decl_882, FueterPolyaConjectureProofB.aux_decl_962]

theorem FueterPolyaConjectureProofB.aux_decl_532 : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant = @_root_.aux_sym_5167.AuxNs288.AuxNs2543.aux_decl_532 := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant _root_.aux_sym_5167.AuxNs288.AuxNs2543.aux_decl_532
  rw [FueterPolyaConjectureProofB.aux_decl_688, FueterPolyaConjectureProofB.aux_decl_637, FueterPolyaConjectureProofB.aux_decl_475, FueterPolyaConjectureProofB.aux_decl_465, FueterPolyaConjectureProofB.aux_decl_523, FueterPolyaConjectureProofB.aux_decl_823, FueterPolyaConjectureProofB.aux_decl_815, FueterPolyaConjectureProofB.aux_decl_1021]

theorem FueterPolyaConjectureProofB.aux_decl_479 : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.sumOfTwoBounds = @_root_.aux_sym_5167.AuxNs288.AuxNs2543.aux_decl_479 := rfl

theorem FueterPolyaConjectureProofB.termsConst : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst = @_root_.aux_sym_5167.AuxNs288.AuxNs2543.termsConstInternal := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst _root_.aux_sym_5167.AuxNs288.AuxNs2543.termsConstInternal
  rw [FueterPolyaConjectureProofB.aux_decl_532, FueterPolyaConjectureProofB.aux_decl_479]

theorem FueterPolyaConjectureProofB.rationalStatement_eq :
    FueterPolyaConjecture.RationalStatement _root_.aux_sym_5167.AuxNs288.AuxNs2543.termsConstInternal = ((type_of% @aux_sym_5167.AuxNs288.AuxNs2543.noRatPairing) ∧
      (type_of% @aux_sym_5167.AuxNs288.AuxNs2543.ratInjective_of_eq_termsConst)) :=
  rfl

theorem FueterPolyaConjectureProofB.aux_sym_1626 :
    FueterPolyaConjecture.RationalCase = ((type_of% @aux_sym_5167.AuxNs288.AuxNs2543.noRatPairing) ∧
      (type_of% @aux_sym_5167.AuxNs288.AuxNs2543.ratInjective_of_eq_termsConst)) :=
  (congrArg FueterPolyaConjecture.RationalStatement FueterPolyaConjectureProofB.termsConst).trans FueterPolyaConjectureProofB.rationalStatement_eq

theorem FueterPolyaConjectureProofB.aux_sym_8590 : FueterPolyaConjecture.RationalCase :=
  FueterPolyaConjectureProofB.aux_sym_1626.mpr ⟨@aux_sym_5167.AuxNs288.AuxNs2543.noRatPairing, @aux_sym_5167.AuxNs288.AuxNs2543.ratInjective_of_eq_termsConst⟩

theorem FueterPolyaConjectureProofB.aux_sym_545 (h : FueterPolyaConjecture.IntegerStatement) : FueterPolyaConjecture.Statement :=
  ⟨h, FueterPolyaConjectureProofB.aux_sym_8590⟩
