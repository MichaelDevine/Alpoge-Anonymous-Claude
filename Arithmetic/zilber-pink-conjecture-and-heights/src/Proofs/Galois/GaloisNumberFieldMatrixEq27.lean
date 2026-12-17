module
public import Proofs.Galois.GaloisNumberFieldMatrix39
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Matrix.MatrixTendstoNhdsEq8
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Measure.MeasureMatrixEventuallyMem2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace GaloisNumberFieldNs91

theorem matrix_eq_lem_335 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : M.Sub ι) : (A.aux_sym_6126 B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) = A ⊔ B := by
  rw [AuxNs1472.matrix_eq_lem_157, AuxStruct26.Sub.of_matrix_lem_4, AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows]
  simp

theorem matrix_lem_7 {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {κ : Type} [DecidableEq κ] :
    (toF (toAuxStruct4 (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) : Matrix κ (κ ⊕ κ) 𝔽) =
      Matrix.fromCols (1 : Matrix κ κ 𝔽) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem matrix_eq_of_ideal_lem {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : aux_sym_3844.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S S' : M.Sub κ) :
    B.auxDef_9267 S S' = B.aux_sym_358 (toAuxStruct4 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.aux_sym_6126 S') := by
  unfold AuxNs281.auxDef_9267 AuxNs281.aux_sym_358 AuxNs281.aux_decl_385
  rw [matrix_lem_7, matrix_eq_lem_335, B.fld_2377, B.iso_map, OrderIso.apply_symm_apply,
    matrix_eq_lem_335]

theorem aux_eq_lem_7914 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    aux_sym_2775 ℚ f * aux_sym_2775 ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, aux_sym_2775, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section aux_sym_8954
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem aux_lem_15871 : aux_decl_305 b (aux_sym_10991 L (Sum.inl : κ → κ ⊕ κ')) =
    aux_sym_10991 ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * aux_sym_2775 ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply]
    · simp [aux_decl_305, aux_sym_10991, aux_sym_2775]
  · intro x _ hx
    simp [aux_sym_10991, hx]
  · simp

theorem aux_lem_4128 : aux_decl_305 b (aux_sym_10991 L (Sum.inr : κ' → κ ⊕ κ')) =
    aux_sym_10991 ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * aux_sym_2775 ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [aux_decl_305, aux_sym_10991, aux_sym_2775]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply]
  · intro x _ hx
    simp [aux_sym_10991, hx]
  · simp

end aux_sym_8954

theorem matrix_of_number_field_lem {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {κ : Type} [Fintype κ] [DecidableEq κ] :
    aux_decl_305 ω (toAuxStruct4 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1) : Matrix κ (κ ⊕ κ) (𝓞 L)) =
      (Matrix.fromCols (1 : Matrix (κ × D) (κ × D) ℤ) 1).submatrix id (Equiv.sumProdDistrib κ κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j <;> rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
    first
          | simp [aux_decl_305, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [aux_decl_305, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [aux_decl_305, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [aux_decl_305, Matrix.one_apply, Finsupp.single_apply]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_7366 (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.aux_sym_6126 S') =
      aux_sym_279.aux_decl_290 (Equiv.sumProdDistrib κ κ' h.D).symm (aux_sym_279.aux_decl_764 (h.e κ S) (h.e κ' S')) := by
  dsimp only [aux_sym_279.aux_decl_290, aux_sym_279.aux_decl_764]
  rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (s := aux_sym_2775 ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using aux_eq_lem_7914 (Equiv.sumProdDistrib κ κ' h.D).symm)
      (aux_eq_lem_7914 (Equiv.sumProdDistrib κ κ' h.D)),
    AuxStruct26.Sub.aux_eq_lem_12568, AuxStruct26.Sub.aux_eq_lem_12568, map_inf, h.matrix_fld_15, h.matrix_fld_15, AuxStruct26.Sub.eq_of_matrix_lem_9, AuxStruct26.Sub.aux_eq_lem_255,
    AuxStruct26.Sub.aux_eq_lem_255, aux_lem_15871, aux_lem_4128]

theorem matrix_of_ring_hom_lem_2 {O K : Type} [CommRing O] [CommRing K] (ι : O →+* K) {κ : Type} [DecidableEq κ] :
    ((toAuxStruct4 (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)).map ι : Matrix κ (κ ⊕ κ) K) =
      Matrix.fromCols (1 : Matrix κ κ K) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem aux_ne_lem_170 (h : AuxStruct6 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : h.W.M.Sub κ)
    (hS : h.W.AuxNs457 S) (hS' : h.W.AuxNs457 S') (p : aux_sym_360 L) : (h.aux_sym_7739 p).auxDef_9267 S S' ≠ ∞ := by
  classical
  have hX : h.A.AuxNs457 (aux_sym_279.aux_decl_764 (h.e κ S) (h.e κ S')) := aux_sym_279.aux_lem_33532 (h.aux_sym_10175 S hS) (h.aux_sym_10175 S' hS')
  have hfin : h.A.auxDef_10820 (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (aux_sym_279.aux_decl_764 (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : h.A.matrixEnnrealNnrealDef_2 p.1.P (aux_decl_305 h.ω (toAuxStruct4 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.aux_sym_6126 S')) =
        h.A.matrixEnnrealNnrealDef_2 p.1.P (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
          (aux_sym_279.aux_decl_764 (h.e κ S) (h.e κ S')) := by
    rw [aux_lem_7366, matrix_of_number_field_lem]
    exact aux_sym_279.eq_of_matrix_lem_39 p.1.P (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hle := h.aux_sym_10848 p.1.P {p} (fun q hq => by rw [Finset.mem_singleton.1 hq])
    (toAuxStruct4 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.aux_sym_6126 S')
  rw [Finset.sum_singleton, hA] at hle
  rw [matrix_eq_of_ideal_lem]
  exact ne_top_of_le_ne_top (aux_sym_279.aux_ne_lem_227 p.1.P hfin) hle

end GaloisNumberFieldNs91
end aux_sym_9833.Field
