module
public import Proofs.WittSubspace.FieldWittSubspaceExists
public import Proofs.WittSubspace.FieldWittSubspace1020
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3028

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure ArtinGaloisStableNs (T : Closed2) (ω : Module.Basis D ℤ O) (P : Nat.Primes) (𝔓 : Ideal O)
    (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : Closed2
  val_fld_5954 : CoreArithmeticNs3730.{0} O
  iso : ∀ (κ : Type) [Fintype κ], val_fld_5954.toCoreArithmeticNs170.Sub κ ≃o T'.Sub κ
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  prop_fld_1138 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ IsMatrixLePred38 T ω S
  prop_fld_1316 : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  prop_fld_88 : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  core_arithmetic_eq_zero_lem_1004 : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.tensorPower (-φ) (u κ))) atTop (𝓝 0)
  combinatorics_graph_mem_lem_310 : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.tensorPower r S) = T.tensorPower r (J κ S)
  abs_lt_lem_276 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = matrixMatrixDef_244 T ω (toCoreArithmeticNs16 t) (J κ S)
  matrix_fld_28 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.tensorLiouvilleDef_10 t) = matrixDef_162 T ω (toCoreArithmeticNs16 t) (J κ' S)
  matrix_fld_8 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ),
    J κ' (iso κ' (((iso κ).symm S).map t)) = matrixMatrixDef_244 T ω t (J κ S)
  matrix_fld_6 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ'),
    J κ (iso κ (((iso κ').symm S).tensorLiouvilleDef_10 t)) = matrixDef_162 T ω t (J κ' S)
  prop_fld_112 : ∀ {κ : Type} [Fintype κ] (A B : val_fld_5954.toCoreArithmeticNs170.Sub κ), T'.rel (iso κ A) (iso κ B) = val_fld_5954.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : val_fld_5954.toCoreArithmeticNs170.Sub κ),
    iso κ' (A.map (toCoreArithmeticNs16 t)) = (iso κ A).map t
  matrix_fld_22 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : val_fld_5954.toCoreArithmeticNs170.Sub κ'),
    iso κ (B.tensorLiouvilleDef_10 (toCoreArithmeticNs16 t)) = (iso κ' B).tensorLiouvilleDef_10 t
  prop_fld_232 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : val_fld_5954.toCoreArithmeticNs170.Sub κ) (B : val_fld_5954.toCoreArithmeticNs170.Sub κ'),
    iso (κ ⊕ κ') (A.convex_measure_eq_lem_4092 B) = (iso κ A).convex_measure_eq_lem_4092 (iso κ' B)
  prop_fld_2064 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T'.C κ'
  prop_fld_2102 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ, ∀ S' ∈ T'.C κ',
    S ⊓ iso κ (((iso κ').symm S').tensorLiouvilleDef_10 t) ∈ T'.C κ
  matrix_linear_mem_of_submodule_lem_156 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    T'.tensorPower r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T'.tensorPower r S)).map t)
  prop_fld_140 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    ∀ S' ∈ T'.C κ', T'.tensorPower r (S ⊓ iso κ (((iso κ').symm S').tensorLiouvilleDef_10 t)) =
      T'.tensorPower r S ⊓ iso κ (((iso κ').symm (T'.tensorPower r S')).tensorLiouvilleDef_10 t)
  prop_fld_2112 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T'.o.pow κ)).map t) ≤ T'.o.pow κ'
  val : O → ℕ
  matrix_linear_prop_lem_254 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  val_fld_5942 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T'.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T'.tensorPower (val a : ℝ) S

namespace ArtinGaloisStableNs
variable {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (val_fld_6550 : ArtinGaloisStableNs T ω P 𝔓 u f)

open Classical in
def IsIdealPrimeIffPred4 {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : val_fld_6550.T'.Sub κ :=
  if h : ∃ A, val_fld_6550.J κ A = S then h.choose else ⊥

end ArtinGaloisStableNs

theorem witt_subspace_prop_of_ideal_prime_lem_10 [IsDedekindDomain O] (T : Closed2) (ω : Module.Basis D ℤ O) {P : Nat.Primes}
    (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (zmodDef_48 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal O), h_ideal_hyp_140.IsPrime → ((P : ℕ) : O) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → ε N ∈ h_ideal_hyp_140 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (diff_det_eq_of_matrix_lem_6 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ val_fld_6550 : ArtinGaloisStableNs T ω P 𝔓 u f, val_fld_6550.val = val := by
  classical
  obtain ⟨h_ne_hyp_174⟩ := convex_measure_ne_zero_lem_112 T ω f hf
  obtain ⟨B, hB⟩ := witt_subspace_prop_of_ideal_prime_lem_8 hT hε 𝔓 val zmodDef_48 hP prop_fld_734 hε0 hu f hf hcard diff_det_eq_of_matrix_lem_6
  subst hB
  exact ⟨{ T' := CoreArithmeticNs994.wittSubspaceDef_1020 hf h_ne_hyp_174 B
           val_fld_5954 := h_ne_hyp_174.val_fld_5954
           iso := h_ne_hyp_174.iso
           J := h_ne_hyp_174.J
           prop_fld_1138 := h_ne_hyp_174.prop_fld_1138
           prop_fld_1316 := h_ne_hyp_174.prop_fld_1316
           prop_fld_88 := CoreArithmeticNs994.matrix_eq_lem_2282
           core_arithmetic_eq_zero_lem_1004 := fun _ => Iff.rfl
           combinatorics_graph_mem_lem_310 := fun r => fun S hS => CoreArithmeticNs994.matrix_linear_eq_lem_8652 hS r
           abs_lt_lem_276 := h_ne_hyp_174.abs_lt_lem_276
           matrix_fld_28 := h_ne_hyp_174.matrix_fld_28
           matrix_fld_8 := CoreArithmeticNs994.witt_subspace_eq_of_matrix_lem_66
           matrix_fld_6 := CoreArithmeticNs994.witt_subspace_eq_of_matrix_lem_40
           prop_fld_112 := h_ne_hyp_174.prop_fld_112
           iso_map := h_ne_hyp_174.iso_map
           matrix_fld_22 := h_ne_hyp_174.matrix_fld_22
           prop_fld_232 := h_ne_hyp_174.prop_fld_232
           prop_fld_2064 := CoreArithmeticNs994.matrix_lt_lem_162
           prop_fld_2102 := CoreArithmeticNs994.witt_subspace_mem_of_matrix_lem
           matrix_linear_mem_of_submodule_lem_156 := fun r => fun t S hS => CoreArithmeticNs994.witt_subspace_eq_of_matrix_lem_68 r t hS
           prop_fld_140 := fun r => fun t S hS S' hS' => CoreArithmeticNs994.witt_subspace_eq_of_matrix_lem_136 r t hS hS'
           prop_fld_2112 := CoreArithmeticNs994.matrix_le_lem_190
           val := val
           matrix_linear_prop_lem_254 := zmodDef_48
           val_fld_5942 := hP
           scalar := fun a ha S hS => (h_ne_hyp_174.J _).injective (by
             refine (CoreArithmeticNs994.witt_subspace_eq_of_matrix_lem_66 (a • (1 : Matrix _ _ O)) S).trans ?_
             change matrixDef_708 T ω a (h_ne_hyp_174.J _ S) = h_ne_hyp_174.J _ (CoreArithmeticNs994.matrixLinearDef_270 h_ne_hyp_174 (val a : ℝ) S)
             rw [CoreArithmeticNs994.matrix_linear_eq_lem_8652 hS]
             exact core_arithmetic_prop_of_ideal_prime_lem_14 hT hε 𝔓 val zmodDef_48 hP prop_fld_734 hε0 B hu hS.1 (h_ne_hyp_174.core_arithmetic_exists_lem_1260 S) hS.2 a ha) }, rfl⟩

theorem witt_subspace_mem_of_ideal_prime_lem_2 {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.MatrixLinearNs P)
    {ε : ℕ → O} (hε : IsIdealMemPred8 P ε) {𝔓 : Ideal O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : CoreArithmeticStruct310 T ω ε u) {f : ℕ} (val_fld_6550 : ArtinGaloisStableNs T ω P 𝔓 u f) {Γ : Type} [Group Γ] (a : T.ConvexMeasureNs1594 Γ) :
    ∃ a' : val_fld_6550.T'.ConvexMeasureNs1594 Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ val_fld_6550.T'.C κ, val_fld_6550.J κ (a'.app g S) = a.app g (val_fld_6550.J κ S) :=
  core_arithmetic_mem_of_prime_lem_2 hT hε hu ⟨val_fld_6550.T', val_fld_6550.J, val_fld_6550.prop_fld_1138, val_fld_6550.prop_fld_1316, val_fld_6550.prop_fld_88, val_fld_6550.core_arithmetic_eq_zero_lem_1004, val_fld_6550.combinatorics_graph_mem_lem_310, val_fld_6550.abs_lt_lem_276, val_fld_6550.matrix_fld_28⟩ a

end AnalyticZeroFree.Field
