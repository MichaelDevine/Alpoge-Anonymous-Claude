module
public import Proofs.Matrix.MatrixFilterEnnrealEq3
public import Proofs.Topology.TendstoNhdsFilterMem2
public import Proofs.Topology.TendstoNhdsFilterEq7
public import Proofs.Topology.FilterEnnrealLe
public import Proofs.Ideal.IdealTendstoNhdsEq
public import Proofs.Matrix.MatrixDetIdealEq3

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace AuxNs1813
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ}

def auxDef_13766 (hf : 0 < f) (h_step_21536 : AuxNs5775 T ω f) (B : AuxNs3670 T ω f) : aux_sym_223 where
  toAuxStruct328 := h_step_21536.Q
  o := h_step_21536.aux_sym_7042 B
  L := aux_sym_2153 h_step_21536 B
  aux_sym_2712 := aux_mem_lem_1742
  fin := aux_ne_lem_221 hf
  aux_sym_10104 := mem_of_matrix_lem_43
  matrix_fld_12 := mem_of_matrix_lem_57
  map_mem' t s h := by classical exact mem_of_matrix_lem_2 t s h
  fld_1620 := aux_mem_lem_485
  closed A A' hA h := mem_of_tendsto_nhds_lem_10 hf A A' hA h
  shift := auxDef_3332 h_step_21536 B
  shift_add s t κ _ A := aux_eq_lem_10358 s t κ A
  fld_217 s κ _ A A' := aux_eq_lem_14984 hf s κ A A'
  fld_1308 s κ _ hs := ennreal_card_le_lem_2 hf s κ hs
  aux_sym_10422 s {ι κ} _ _ t A A' := by
    change aux_sym_1940 h_step_21536 (-s) (A.1.map t ⊔ A'.1) = (aux_sym_1940 h_step_21536 (-s) A.1).map t ⊔ aux_sym_1940 h_step_21536 (-s) A'.1
    rw [aux_eq_lem_6649 _ (mem_of_matrix_lem_49 t _ A.2.1) A'.2.1, eq_of_matrix_lem_507 _ t A.2.1]
  matrix_fld_4 s {ι κ} _ _ t A A' := by
    change aux_sym_1940 h_step_21536 (-s) (A.1 ⊓ A'.1.aux_sym_254 t) = aux_sym_1940 h_step_21536 (-s) A.1 ⊓ (aux_sym_1940 h_step_21536 (-s) A'.1).aux_sym_254 t
    exact eq_of_matrix_lem_517 _ t A.2.1 A'.2.1
  matrix_fld r {ι κ} _ _ _ t s h A := by
    classical
    exact ⟨eq_of_matrix_lem_507 _ t A.2.1, eq_of_matrix_lem_737 _ h A.2.1⟩
  fld_413 r {ι κ} _ _ A A' := by
    change aux_sym_1940 h_step_21536 (-r) (A.1.aux_sym_6126 A'.1) = (aux_sym_1940 h_step_21536 (-r) A.1).aux_sym_6126 (aux_sym_1940 h_step_21536 (-r) A'.1)
    exact aux_eq_lem_6644 _ A.2.1 A'.2.1
  C := aux_sym_2308 h_step_21536 B
  fld_1412 := aux_le_lem_1709
  bot_mem' _ _ := aux_mem_lem_255
  matrix_fld_28 := mem_of_matrix_lem_49
  aux_sym_1331 := mem_of_matrix_lem_31
  fld_1739 := aux_mem_lem_1737
  aux_sym_9569 r := fun A => aux_sym_1940 h_step_21536 r A
  aux_sym_7336 r := fun S hS => aux_mem_lem_2279 hS r
  fld_178 t := fun A => by
    change aux_sym_1940 h_step_21536 t A.1 = aux_sym_1940 h_step_21536 (-(-t)) A.1
    rw [neg_neg]
  aux_sym_2354 t ht := fun S hS => aux_le_lem_9515 t ht S hS
  aux_sym_8679 t φ := fun S hS => aux_mem_lem_1215 t φ S hS
  fld_2495 φ := fun S hS => aux_mem_lem_512 φ S hS
  aux_sym_3789 := i_sup_eq_lem_33 hf
  limit S hS h := aux_eq_lem_12827 hf S hS h
  tails := tendsto_nhds_mem_lem_6 hf

variable {h_step_21536 : AuxNs5775 T ω f} {B : AuxNs3670 T ω f} {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem eq_of_matrix_lem_422 (t : Matrix κ' κ O) (S : h_step_21536.Q.toAuxStruct26.Sub κ) :
    h_step_21536.J κ' (h_step_21536.iso κ' (((h_step_21536.iso κ).symm S).map t)) = matrixDef_296 T ω t (h_step_21536.J κ S) := by
  have h := h_step_21536.matrix_fld_10 t ((h_step_21536.iso κ).symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem eq_of_matrix_lem_241 (t : Matrix κ' κ O) (S : h_step_21536.Q.toAuxStruct26.Sub κ') :
    h_step_21536.J κ (h_step_21536.iso κ (((h_step_21536.iso κ').symm S).aux_sym_254 t)) = matrixDef_54 T ω t (h_step_21536.J κ' S) := by
  have h := h_step_21536.matrix_fld_9 t ((h_step_21536.iso κ').symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem mem_of_matrix_lem_56 (t : Matrix κ' κ O) : ∀ S ∈ aux_sym_2308 h_step_21536 B κ, h_step_21536.iso κ' (((h_step_21536.iso κ).symm S).map t) ∈ aux_sym_2308 h_step_21536 B κ' := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [eq_of_matrix_lem_422]
  exacts [T.matrix_fld_28 _ _ hS.1, AuxNs3670.AuxStruct101.aux_decl_385 B hS.2 t]

theorem mem_of_matrix_lem_27 (t : Matrix κ' κ O) : ∀ S ∈ aux_sym_2308 h_step_21536 B κ, ∀ S' ∈ aux_sym_2308 h_step_21536 B κ',
    S ⊓ h_step_21536.iso κ (((h_step_21536.iso κ').symm S').aux_sym_254 t) ∈ aux_sym_2308 h_step_21536 B κ := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [h_step_21536.aux_eq_lem_11115, eq_of_matrix_lem_241]
  exacts [T.aux_sym_1331 _ _ hS.1 _ hS'.1, AuxNs3670.AuxStruct101.mono B hS.2 inf_le_left]

theorem eq_of_matrix_lem_437 (r : ℝ) (t : Matrix κ' κ O) {S : h_step_21536.Q.toAuxStruct26.Sub κ} (hS : S ∈ aux_sym_2308 h_step_21536 B κ) :
    aux_sym_1940 h_step_21536 r (h_step_21536.iso κ' (((h_step_21536.iso κ).symm S).map t)) = h_step_21536.iso κ' (((h_step_21536.iso κ).symm (aux_sym_1940 h_step_21536 r S)).map t) := by
  apply (h_step_21536.J κ').injective
  rw [aux_eq_lem_10163 (mem_of_matrix_lem_56 t S hS), eq_of_matrix_lem_422, eq_of_matrix_lem_422, aux_eq_lem_10163 hS]
  exact aux_sym_223.aux_sym_10593 _ _ hS.1

theorem of_matrix_lem_372 (r : ℝ) (t : Matrix κ' κ O) {S : h_step_21536.Q.toAuxStruct26.Sub κ} (hS : S ∈ aux_sym_2308 h_step_21536 B κ)
    {S' : h_step_21536.Q.toAuxStruct26.Sub κ'} (hS' : S' ∈ aux_sym_2308 h_step_21536 B κ') :
    aux_sym_1940 h_step_21536 r (S ⊓ h_step_21536.iso κ (((h_step_21536.iso κ').symm S').aux_sym_254 t)) =
      aux_sym_1940 h_step_21536 r S ⊓ h_step_21536.iso κ (((h_step_21536.iso κ').symm (aux_sym_1940 h_step_21536 r S')).aux_sym_254 t) := by
  apply (h_step_21536.J κ).injective
  rw [aux_eq_lem_10163 (mem_of_matrix_lem_27 t S hS S' hS'), h_step_21536.aux_eq_lem_11115, h_step_21536.aux_eq_lem_11115, eq_of_matrix_lem_241, eq_of_matrix_lem_241, aux_eq_lem_10163 hS, aux_eq_lem_10163 hS']
  exact aux_sym_223.eq_of_matrix_lem_327 _ _ hS.1 hS'.1

theorem aux_le_lem_8028 (t : Matrix κ' κ O) :
    h_step_21536.iso κ' (((h_step_21536.iso κ).symm ((h_step_21536.aux_sym_7042 B).pow κ)).map t) ≤ (h_step_21536.aux_sym_7042 B).pow κ' := by
  rw [← (h_step_21536.J κ').le_iff_le, eq_of_matrix_lem_422, aux_eq_lem_12465, aux_eq_lem_12465]
  exact B.op t

end AuxNs1813

theorem eq_of_matrix_det_lem_67 [IsDedekindDomain O] {T : aux_sym_223} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (aux_sym_1515 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal O), h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε N ∈ h_step_53303 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (aux_sym_6395 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ B : AuxNs3670 T ω f, B.u = u := by
  classical
  have hε' : idealDef_36 P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem_iff.mpr h2
  obtain ⟨u', hu'⟩ := aux_exists_lem_66 T ω hT hε'
  exact ⟨{ u := u, u' := u'
           pure := fun κ _ => (aux_lem_30762 T ω hT hε hu).1
           pure' := fun κ _ => (aux_lem_30762 T ω hT hε' hu').1
           aux_sym_940 := fun κ _ _ => (aux_lem_30762 T ω hT hε hu).2
           fld_650 := fun κ _ _ => (aux_lem_30762 T ω hT hε' hu').2
           op := fun t => le_of_matrix_lem_93 T ω hT hε hu t
           sup := fun κ _ => (aux_eq_lem_4007 T ω hT hε hu hu').1
           inf := fun κ _ => (aux_eq_lem_4007 T ω hT hε hu hu').2
           rk := fun κ _ => card_eq_of_matrix_det_lem hT hε 𝔓 val aux_sym_1515 hP aux_sym_3785 hε0 hu f hf hcard aux_sym_6395 κ }, rfl⟩

end aux_sym_9833.Field
