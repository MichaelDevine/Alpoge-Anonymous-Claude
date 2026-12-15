module
public import Proofs.CoreArithmetic.FieldMatrixEq2282
public import Proofs.CoreArithmetic.FieldCoreArithmeticMem
public import Proofs.CoreArithmetic.FieldCoreArithmetic1626
public import Proofs.CoreArithmetic.FieldCoreArithmeticLePart6
public import Proofs.CoreArithmetic.FieldCoreArithmeticIdeal
public import Proofs.WittSubspace.FieldWittSubspaceIdeal

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace CoreArithmeticNs994
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ}

def wittSubspaceDef_1020 (hf : 0 < f) (h_ne_hyp_174 : CoreArithmeticStableNs T ω f) (B : MatrixLinearNs1482 T ω f) : Closed2 where
  toCoreArithmeticNs3872 := h_ne_hyp_174.Q
  o := h_ne_hyp_174.matrixLinearDef_1018 B
  L := matrixLinearDef_298 h_ne_hyp_174 B
  matrix_mem_lem_52 := matrix_linear_mem_lem_1784
  fin := core_arithmetic_ne_lem_210 hf
  core_arithmetic_prop_of_matrix_lem_134 := matrix_mem_lem_214
  matrix_mem_fld := matrix_mem_lem_268
  map_mem' t s h := by classical exact core_arithmetic_mem_of_matrix_lem_2 t s h
  prop_fld_1266 := core_arithmetic_mem_lem_252
  closed A A' hA h := core_arithmetic_mem_of_tendsto_lem_10 hf A A' hA h
  shift := coreArithmeticDef_716 h_ne_hyp_174 B
  shift_add s t κ _ A := core_arithmetic_eq_lem_16032 s t κ A
  prop_fld_192 s κ _ A A' := core_arithmetic_eq_lem_23208 hf s κ A A'
  prop_fld_1018 s κ _ hs := card_le_lem_884 hf s κ hs
  linear_recurrence_eq_lem_956 s {ι κ} _ _ t A A' := by
    change matrixLinearDef_270 h_ne_hyp_174 (-s) (A.1.map t ⊔ A'.1) = (matrixLinearDef_270 h_ne_hyp_174 (-s) A.1).map t ⊔ matrixLinearDef_270 h_ne_hyp_174 (-s) A'.1
    rw [core_arithmetic_eq_lem_10330 _ (matrix_lt_lem_144 t _ A.2.1) A'.2.1, core_arithmetic_eq_of_matrix_lem_506 _ t A.2.1]
  matrix_fld_4 s {ι κ} _ _ t A A' := by
    change matrixLinearDef_270 h_ne_hyp_174 (-s) (A.1 ⊓ A'.1.tensorLiouvilleDef_10 t) = matrixLinearDef_270 h_ne_hyp_174 (-s) A.1 ⊓ (matrixLinearDef_270 h_ne_hyp_174 (-s) A'.1).tensorLiouvilleDef_10 t
    exact core_arithmetic_eq_of_matrix_lem_514 _ t A.2.1 A'.2.1
  matrix_fld r {ι κ} _ _ _ t s h A := by
    classical
    exact ⟨core_arithmetic_eq_of_matrix_lem_506 _ t A.2.1, core_arithmetic_eq_of_matrix_lem_704 _ h A.2.1⟩
  prop_fld_314 r {ι κ} _ _ A A' := by
    change matrixLinearDef_270 h_ne_hyp_174 (-r) (A.1.convex_measure_eq_lem_4092 A'.1) = (matrixLinearDef_270 h_ne_hyp_174 (-r) A.1).convex_measure_eq_lem_4092 (matrixLinearDef_270 h_ne_hyp_174 (-r) A'.1)
    exact core_arithmetic_eq_lem_10306 _ A.2.1 A'.2.1
  C := IsTendstoNeZeroPred2 h_ne_hyp_174 B
  prop_fld_1106 := core_arithmetic_le_lem_1178
  bot_mem' _ _ := matrix_lt_lem_20
  matrix_mem_fld_2 := matrix_lt_lem_144
  convex_measure_prop_of_matrix_lem_4 := core_arithmetic_ne_of_matrix_lem_2
  prop_fld_1370 := core_arithmetic_mem_lem_826
  tensorPower r := fun A => matrixLinearDef_270 h_ne_hyp_174 r A
  submodule_lt_lem_10 r := fun S hS => matrix_linear_mem_lem_2304 hS r
  prop_fld_156 t := fun A => by
    change matrixLinearDef_270 h_ne_hyp_174 t A.1 = matrixLinearDef_270 h_ne_hyp_174 (-(-t)) A.1
    rw [neg_neg]
  polynomial_rings_le_lem_388 t ht := fun S hS => core_arithmetic_le_lem_6030 t ht S hS
  core_arithmetic_eq_lem_20178 t φ := fun S hS => core_arithmetic_mem_lem_590 t φ S hS
  prop_fld_1992 φ := fun S hS => core_arithmetic_mem_lem_276 φ S hS
  card_eq_of_matrix_lem_10 := core_arithmetic_prop_lem_1626 hf
  limit S hS h := core_arithmetic_eq_lem_19892 hf S hS h
  tails := tendsto_mem_lem_10 hf

variable {h_ne_hyp_174 : CoreArithmeticStableNs T ω f} {B : MatrixLinearNs1482 T ω f} {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem witt_subspace_eq_of_matrix_lem_66 (t : Matrix κ' κ O) (S : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) :
    h_ne_hyp_174.J κ' (h_ne_hyp_174.iso κ' (((h_ne_hyp_174.iso κ).symm S).map t)) = matrixMatrixDef_244 T ω t (h_ne_hyp_174.J κ S) := by
  have h := h_ne_hyp_174.matrix_fld_8 t ((h_ne_hyp_174.iso κ).symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem witt_subspace_eq_of_matrix_lem_40 (t : Matrix κ' κ O) (S : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ') :
    h_ne_hyp_174.J κ (h_ne_hyp_174.iso κ (((h_ne_hyp_174.iso κ').symm S).tensorLiouvilleDef_10 t)) = matrixDef_162 T ω t (h_ne_hyp_174.J κ' S) := by
  have h := h_ne_hyp_174.matrix_fld_6 t ((h_ne_hyp_174.iso κ').symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem matrix_lt_lem_162 (t : Matrix κ' κ O) : ∀ S ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ, h_ne_hyp_174.iso κ' (((h_ne_hyp_174.iso κ).symm S).map t) ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ' := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [witt_subspace_eq_of_matrix_lem_66]
  exacts [T.matrix_mem_fld_2 _ _ hS.1, MatrixLinearNs1482.ArtinGaloisNs846.polynomial_rings_le_of_nat_deg_lem B hS.2 t]

theorem witt_subspace_mem_of_matrix_lem (t : Matrix κ' κ O) : ∀ S ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ, ∀ S' ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ',
    S ⊓ h_ne_hyp_174.iso κ (((h_ne_hyp_174.iso κ').symm S').tensorLiouvilleDef_10 t) ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [h_ne_hyp_174.core_arithmetic_eq_lem_17202, witt_subspace_eq_of_matrix_lem_40]
  exacts [T.convex_measure_prop_of_matrix_lem_4 _ _ hS.1 _ hS'.1, MatrixLinearNs1482.ArtinGaloisNs846.mono B hS.2 inf_le_left]

theorem witt_subspace_eq_of_matrix_lem_68 (r : ℝ) (t : Matrix κ' κ O) {S : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ} (hS : S ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ) :
    matrixLinearDef_270 h_ne_hyp_174 r (h_ne_hyp_174.iso κ' (((h_ne_hyp_174.iso κ).symm S).map t)) = h_ne_hyp_174.iso κ' (((h_ne_hyp_174.iso κ).symm (matrixLinearDef_270 h_ne_hyp_174 r S)).map t) := by
  apply (h_ne_hyp_174.J κ').injective
  rw [matrix_linear_eq_lem_8652 (matrix_lt_lem_162 t S hS), witt_subspace_eq_of_matrix_lem_66, witt_subspace_eq_of_matrix_lem_66, matrix_linear_eq_lem_8652 hS]
  exact Closed2.convex_measure_eq_of_matrix_lem_154 _ _ hS.1

theorem witt_subspace_eq_of_matrix_lem_136 (r : ℝ) (t : Matrix κ' κ O) {S : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ} (hS : S ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ)
    {S' : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ'} (hS' : S' ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ') :
    matrixLinearDef_270 h_ne_hyp_174 r (S ⊓ h_ne_hyp_174.iso κ (((h_ne_hyp_174.iso κ').symm S').tensorLiouvilleDef_10 t)) =
      matrixLinearDef_270 h_ne_hyp_174 r S ⊓ h_ne_hyp_174.iso κ (((h_ne_hyp_174.iso κ').symm (matrixLinearDef_270 h_ne_hyp_174 r S')).tensorLiouvilleDef_10 t) := by
  apply (h_ne_hyp_174.J κ).injective
  rw [matrix_linear_eq_lem_8652 (witt_subspace_mem_of_matrix_lem t S hS S' hS'), h_ne_hyp_174.core_arithmetic_eq_lem_17202, h_ne_hyp_174.core_arithmetic_eq_lem_17202, witt_subspace_eq_of_matrix_lem_40, witt_subspace_eq_of_matrix_lem_40, matrix_linear_eq_lem_8652 hS, matrix_linear_eq_lem_8652 hS']
  exact Closed2.convex_measure_eq_of_matrix_lem_60 _ _ hS.1 hS'.1

theorem matrix_le_lem_190 (t : Matrix κ' κ O) :
    h_ne_hyp_174.iso κ' (((h_ne_hyp_174.iso κ).symm ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ)).map t) ≤ (h_ne_hyp_174.matrixLinearDef_1018 B).pow κ' := by
  rw [← (h_ne_hyp_174.J κ').le_iff_le, witt_subspace_eq_of_matrix_lem_66, matrix_eq_lem_2282, matrix_eq_lem_2282]
  exact B.op t

end CoreArithmeticNs994

theorem witt_subspace_prop_of_ideal_prime_lem_8 [IsDedekindDomain O] {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (zmodDef_48 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal O), h_ideal_hyp_140.IsPrime → ((P : ℕ) : O) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → ε N ∈ h_ideal_hyp_140 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (diff_det_eq_of_matrix_lem_6 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ B : MatrixLinearNs1482 T ω f, B.u = u := by
  classical
  have hε' : IsIdealMemPred8 P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem_iff.mpr h2
  obtain ⟨u', hu'⟩ := witt_subspace_exists_of_prime_lem_2 T ω hT hε'
  exact ⟨{ u := u, u' := u'
           pure := fun κ _ => (witt_subspace_prop_of_prime_lem_80 T ω hT hε hu).1
           pure' := fun κ _ => (witt_subspace_prop_of_prime_lem_80 T ω hT hε' hu').1
           schemes_curves_eq_lem_248 := fun κ _ _ => (witt_subspace_prop_of_prime_lem_80 T ω hT hε hu).2
           prop_fld_476 := fun κ _ _ => (witt_subspace_prop_of_prime_lem_80 T ω hT hε' hu').2
           op := fun t => witt_subspace_le_of_matrix_prime_lem_4 T ω hT hε hu t
           sup := fun κ _ => (witt_subspace_eq_of_prime_lem_26 T ω hT hε hu hu').1
           inf := fun κ _ => (witt_subspace_eq_of_prime_lem_26 T ω hT hε hu hu').2
           rk := fun κ _ => witt_subspace_prop_of_ideal_prime_lem_4 hT hε 𝔓 val zmodDef_48 hP prop_fld_734 hε0 hu f hf hcard diff_det_eq_of_matrix_lem_6 κ }, rfl⟩

end AnalyticZeroFree.Field
