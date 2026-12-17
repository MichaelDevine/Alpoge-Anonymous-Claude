module
public import Proofs.Matrix.MatrixIdealPrimeExists
public import Proofs.Matrix.MatrixDetIdeal
public import Proofs.Matrix.MatrixTendstoNhdsDefs8

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure AuxNs521 (T : aux_sym_223) (ω : Module.Basis D ℤ O) (P : Nat.Primes) (𝔓 : Ideal O)
    (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : aux_sym_223
  aux_sym_9743 : AuxStruct318.{0} O
  iso : ∀ (κ : Type) [Fintype κ], aux_sym_9743.toAuxStruct26.Sub κ ≃o T'.Sub κ
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  fld_1459 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ auxDef_13445 T ω S
  ennreal_nnreal_fld : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  fld_102 : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  aux_sym_10279 : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.aux_sym_9569 (-φ) (u κ))) atTop (𝓝 0)
  aux_sym_8449 : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.aux_sym_9569 r S) = T.aux_sym_9569 r (J κ S)
  aux_sym_6333 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = matrixDef_296 T ω (toAuxStruct4 t) (J κ S)
  matrix_fld_25 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.aux_sym_254 t) = matrixDef_54 T ω (toAuxStruct4 t) (J κ' S)
  matrix_fld_10 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ),
    J κ' (iso κ' (((iso κ).symm S).map t)) = matrixDef_296 T ω t (J κ S)
  matrix_fld_9 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ'),
    J κ (iso κ (((iso κ').symm S).aux_sym_254 t)) = matrixDef_54 T ω t (J κ' S)
  fld_122 : ∀ {κ : Type} [Fintype κ] (A B : aux_sym_9743.toAuxStruct26.Sub κ), T'.rel (iso κ A) (iso κ B) = aux_sym_9743.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : aux_sym_9743.toAuxStruct26.Sub κ),
    iso κ' (A.map (toAuxStruct4 t)) = (iso κ A).map t
  matrix_fld_19 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : aux_sym_9743.toAuxStruct26.Sub κ'),
    iso κ (B.aux_sym_254 (toAuxStruct4 t)) = (iso κ' B).aux_sym_254 t
  fld_296 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : aux_sym_9743.toAuxStruct26.Sub κ) (B : aux_sym_9743.toAuxStruct26.Sub κ'),
    iso (κ ⊕ κ') (A.aux_sym_6126 B) = (iso κ A).aux_sym_6126 (iso κ' B)
  matrix_fld_21 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T'.C κ'
  matrix_fld_22 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ, ∀ S' ∈ T'.C κ',
    S ⊓ iso κ (((iso κ').symm S').aux_sym_254 t) ∈ T'.C κ
  aux_sym_7005 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    T'.aux_sym_9569 r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T'.aux_sym_9569 r S)).map t)
  matrix_fld_3 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    ∀ S' ∈ T'.C κ', T'.aux_sym_9569 r (S ⊓ iso κ (((iso κ').symm S').aux_sym_254 t)) =
      T'.aux_sym_9569 r S ⊓ iso κ (((iso κ').symm (T'.aux_sym_9569 r S')).aux_sym_254 t)
  matrix_fld_23 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T'.o.pow κ)).map t) ≤ T'.o.pow κ'
  val : O → ℕ
  aux_sym_1310 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  fld_2623 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T'.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T'.aux_sym_9569 (val a : ℝ) S

namespace AuxNs521
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (aux_sym_10660 : AuxNs521 T ω P 𝔓 u f)

open Classical in
def auxDef_13705 {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : aux_sym_10660.T'.Sub κ :=
  if h : ∃ A, aux_sym_10660.J κ A = S then h.choose else ⊥

end AuxNs521

theorem eq_of_matrix_det_lem_93 [IsDedekindDomain O] (T : aux_sym_223) (ω : Module.Basis D ℤ O) {P : Nat.Primes}
    (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (aux_sym_1515 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal O), h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε N ∈ h_step_53303 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (aux_sym_6395 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ aux_sym_10660 : AuxNs521 T ω P 𝔓 u f, aux_sym_10660.val = val := by
  classical
  obtain ⟨h_step_21536⟩ := aux_lem_18517 T ω f hf
  obtain ⟨B, hB⟩ := eq_of_matrix_det_lem_67 hT hε 𝔓 val aux_sym_1515 hP aux_sym_3785 hε0 hu f hf hcard aux_sym_6395
  subst hB
  exact ⟨{ T' := AuxNs1813.auxDef_13766 hf h_step_21536 B
           aux_sym_9743 := h_step_21536.aux_sym_9743
           iso := h_step_21536.iso
           J := h_step_21536.J
           fld_1459 := h_step_21536.fld_1459
           ennreal_nnreal_fld := h_step_21536.ennreal_nnreal_fld
           fld_102 := AuxNs1813.aux_eq_lem_12465
           aux_sym_10279 := fun _ => Iff.rfl
           aux_sym_8449 := fun r => fun S hS => AuxNs1813.aux_eq_lem_10163 hS r
           aux_sym_6333 := h_step_21536.aux_sym_6333
           matrix_fld_25 := h_step_21536.matrix_fld_25
           matrix_fld_10 := AuxNs1813.eq_of_matrix_lem_422
           matrix_fld_9 := AuxNs1813.eq_of_matrix_lem_241
           fld_122 := h_step_21536.fld_122
           iso_map := h_step_21536.iso_map
           matrix_fld_19 := h_step_21536.matrix_fld_19
           fld_296 := h_step_21536.fld_296
           matrix_fld_21 := AuxNs1813.mem_of_matrix_lem_56
           matrix_fld_22 := AuxNs1813.mem_of_matrix_lem_27
           aux_sym_7005 := fun r => fun t S hS => AuxNs1813.eq_of_matrix_lem_437 r t hS
           matrix_fld_3 := fun r => fun t S hS S' hS' => AuxNs1813.of_matrix_lem_372 r t hS hS'
           matrix_fld_23 := AuxNs1813.aux_le_lem_8028
           val := val
           aux_sym_1310 := aux_sym_1515
           fld_2623 := hP
           scalar := fun a ha S hS => (h_step_21536.J _).injective (by
             refine (AuxNs1813.eq_of_matrix_lem_422 (a • (1 : Matrix _ _ O)) S).trans ?_
             change matrixDef_268 T ω a (h_step_21536.J _ S) = h_step_21536.J _ (AuxNs1813.aux_sym_1940 h_step_21536 (val a : ℝ) S)
             rw [AuxNs1813.aux_eq_lem_10163 hS]
             exact eq_of_ideal_lem_101 hT hε 𝔓 val aux_sym_1515 hP aux_sym_3785 hε0 B hu hS.1 (h_step_21536.aux_lem_30144 S) hS.2 a ha) }, rfl⟩

theorem eq_of_ideal_lem_67 {T : aux_sym_223} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.AuxNs4 P)
    {ε : ℕ → O} (hε : idealDef_36 P ε) {𝔓 : Ideal O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : auxDef_8472 T ω ε u) {f : ℕ} (aux_sym_10660 : AuxNs521 T ω P 𝔓 u f) {Γ : Type} [Group Γ] (a : T.AuxStruct247 Γ) :
    ∃ a' : aux_sym_10660.T'.AuxStruct247 Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ aux_sym_10660.T'.C κ, aux_sym_10660.J κ (a'.app g S) = a.app g (aux_sym_10660.J κ S) :=
  aux_eq_lem_6790 hT hε hu ⟨aux_sym_10660.T', aux_sym_10660.J, aux_sym_10660.fld_1459, aux_sym_10660.ennreal_nnreal_fld, aux_sym_10660.fld_102, aux_sym_10660.aux_sym_10279, aux_sym_10660.aux_sym_8449, aux_sym_10660.aux_sym_6333, aux_sym_10660.matrix_fld_25⟩ a

end aux_sym_9833.Field
