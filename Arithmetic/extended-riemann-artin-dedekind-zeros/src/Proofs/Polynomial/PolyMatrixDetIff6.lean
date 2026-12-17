module

public import Proofs.Polynomial.PolyMatrixLinearMap6
public import Proofs.Matrix.MatrixFinsetSum12
public import Proofs.Polynomial.PolyMatrixDetNeZero3
public import Proofs.Matrix.MatrixDetPrimeEq4

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs4461

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

namespace AuxNs3930

theorem iff_of_matrix_lem_18 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (r : Matrix κ ι R) (x : ι → M.W) :
    x ∈ (AuxStruct26.Sub.aux_sym_254 r (⊥ : M.Sub κ)).1 ↔ aux_sym_47 M.W r x = 0 := by
  rw [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot]

theorem aux_eq_lem_327 (m : ℕ) : matrixDef_225 F m + matrixDef_72 F m = 1 := by
  ext p q
  simp only [matrixDef_225, matrixDef_72, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> omega

theorem matrix_eq_lem_201 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (x : ι → M.W) (q : ι) : aux_sym_47 M.W (Matrix.diagonal d) x q = d q • x q := by
  rw [aux_sym_9294]
  simp [Matrix.diagonal_apply, ite_smul]

theorem matrix_eq_lem_308 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (x : ι → M.W) (q : ι) :
    aux_sym_47 M.W (Matrix.diagonal fun p => if P p then (1 : R) else 0) x q = if P q then x q else 0 := by
  rw [matrix_eq_lem_201]
  split_ifs <;> simp

theorem aux_iff_lem_1295 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → ι) (x : ι → M.W) : x ∈ (AuxStruct26.Sub.aux_sym_254 (aux_sym_10991 R f) (⊥ : M.Sub κ)).1 ↔ x ∘ f = 0 := by
  rw [iff_of_matrix_lem_18, aux_eq_lem_8387]

theorem eq_of_matrix_lem_193 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (l h : Matrix ι ι R) (hlh : l + h = 1) (r : Matrix κ ι R) (x : ι → M.W)
    (hl : aux_sym_47 M.W l x = 0) : aux_sym_47 M.W (r * h) x = aux_sym_47 M.W r x := by
  rw [aux_sym_10662]
  congr 1
  have := aux_eq_lem_4112 l h x
  rw [hlh, aux_sym_324, hl, zero_add] at this
  exact this.symm

def aux_sym_7739 (b m : ℕ) : Matrix (Fin b × Fin k) (Fin b × Fin k) ℤ :=
  Matrix.of fun aux_sym_10603 h_step_6238 => if aux_sym_10603.2 = h_step_6238.2 then
    (((F.polyFinsetProdDef_3 aux_sym_10603.2).comp (Polynomial.X + Polynomial.C (F.node aux_sym_10603.2))) ^ (2 * F.aux_sym_7579 - m) *
      (Polynomial.X : ℤ[X]) ^ (h_step_6238.1 : ℕ)).coeff aux_sym_10603.1 else 0

theorem det_ne_zero_lem_52 (b m : ℕ) : (aux_sym_7739 F b m).det ≠ 0 := by
  rw [← Matrix.det_reindex_self (toLex : Fin b × Fin k ≃ Lex (Fin b × Fin k)),
    Matrix.det_of_lowerTriangular]
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, aux_sym_7739, Matrix.of_apply, if_true,
      Polynomial.coeff_mul_X_pow', le_refl, Nat.sub_self]
    rw [AuxNs2610.poly_coeff_eq_lem_33 F]
    exact pow_ne_zero _ (AuxNs2610.aux_sym_2307 F _)
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have h := Prod.Lex.lt_iff.1 hij
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, aux_sym_7739, Matrix.of_apply,
      Polynomial.coeff_mul_X_pow']
    split_ifs with h1 h2
    · exfalso
      rcases h with h | ⟨_, h'⟩
      · exact absurd h2 (not_le.2 (Fin.lt_def.1 h))
      · have h_step_48525 : (ofLex i).2 = (ofLex j).2 := h1
        rw [h_step_48525] at h'
        exact lt_irrefl _ h'
    · rfl
    · rfl

def auxDef_2243 (b m : ℕ) (h : m + b ≤ 2 * F.aux_sym_7579) (aux_sym_10603 : Fin b × Fin k) : Fin (2 * F.aux_sym_7579) × Fin k :=
  (⟨m + aux_sym_10603.1, by have := aux_sym_10603.1.isLt; omega⟩, aux_sym_10603.2)

theorem aux_injective_lem_185 {b m : ℕ} (h : m + b ≤ 2 * F.aux_sym_7579) : Function.Injective (auxDef_2243 F b m h) := by
  intro c c' he
  simp only [auxDef_2243, Prod.mk.injEq, Fin.mk.injEq] at he
  exact Prod.ext (Fin.ext (by omega)) he.2

theorem aux_eq_lem_2320 {b m : ℕ} (h : m + b ≤ 2 * F.aux_sym_7579) :
    polyMatrixCoeffDef_6 F b m = aux_sym_7739 F b m * aux_sym_10991 ℤ (auxDef_2243 F b m h) := by
  classical
  ext aux_sym_10603 q
  rw [Matrix.mul_apply]
  by_cases hq : ∃ h_step_6238, auxDef_2243 F b m h h_step_6238 = q
  · obtain ⟨h_step_6238, rfl⟩ := hq
    rw [Finset.sum_eq_single h_step_6238]
    · simp [polyMatrixCoeffDef_6, aux_sym_7739, aux_sym_10991, auxDef_2243]
    · intro c _ hc
      simp only [aux_sym_10991]
      rw [if_neg, mul_zero]
      intro he
      exact hc (aux_injective_lem_185 F h he.symm)
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [polyMatrixCoeffDef_6, Matrix.of_apply]
      split_ifs with h1
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        intro hle
        have hj := aux_sym_10603.1.isLt
        apply hq
        refine ⟨(⟨(q.1 : ℕ) - m, by omega⟩, q.2), ?_⟩
        exact Prod.ext (Fin.ext (by simp only [auxDef_2243]; omega)) rfl
      · rfl
    · intro c _
      simp only [aux_sym_10991]
      rw [if_neg, mul_zero]
      intro he
      exact hq ⟨c, he.symm⟩

end AuxNs3930

open AuxNs3930 in
theorem aux_le_lem_9804 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579)
    {B : ℕ → AuxNs4727 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).AuxNs586) {t : ℕ} (ht : t < 2 * F.aux_sym_7579 / b) :
    AuxNs5681.aux_decl_49 (A.pl ℓ).T ((A.aux_sym_2528 ℓ (F.auxDef_3948 b B)).map F.AuxNs51) (fun s => AuxNs5681.polyMatrixCoeffDef_9 F b (s * b)) t ≤
      (A.aux_sym_2528 ℓ (F.auxDef_3948 b B) ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_225 F (t * b)) ⊥).map F.AuxNs51 := by
  classical
  have hX : A.aux_sym_2528 ℓ (F.auxDef_3948 b B) ∈ (A.pl ℓ).T.C _ := (A.fld_288 ℓ _).1.1
  induction t with
  | zero =>
    have h0 : matrixDef_225 F (0 * b) = 0 := by
      ext p q
      simp [matrixDef_225, Matrix.diagonal_apply]
    rw [h0, AuxStruct26.Sub.matrix_eq_lem, inf_top_eq]
    exact le_rfl
  | succ t ih =>
    have ht' : t < 2 * F.aux_sym_7579 / b := by omega
    have hle : t * b + b ≤ 2 * F.aux_sym_7579 :=
      calc t * b + b = (t + 1) * b := (add_one_mul t b).symm
        _ ≤ 2 * F.aux_sym_7579 / b * b := Nat.mul_le_mul_right _ ht.le
        _ ≤ 2 * F.aux_sym_7579 := Nat.div_mul_le_self _ _
    rw [AuxNs5681.aux_decl_49]
    refine (inf_le_inf_right _ (ih ht')).trans ?_
    rw [← AuxStruct26.Sub.eq_of_matrix_lem_378, AuxStruct26.Sub.aux_eq_lem_255]
    refine AuxStruct26.Sub.aux_lem_91 _ ?_
    have hZC : A.aux_sym_2528 ℓ (F.auxDef_3948 b B) ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_225 F (t * b)) ⊥ ⊓
        AuxStruct26.Sub.aux_sym_254 (AuxNs5681.polyMatrixCoeffDef_9 F b (t * b) * F.AuxNs51) ⊥ ∈ (A.pl ℓ).T.C _ :=
      (A.pl ℓ).T.aux_sym_1331 _ _ ((A.pl ℓ).T.aux_sym_1331 _ _ hX _ ((A.pl ℓ).T.bot_mem' _)) _
        ((A.pl ℓ).T.bot_mem' _)
    have ha : A.aux_sym_2528 ℓ (F.auxDef_3948 b B) ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_225 F (t * b)) ⊥ ⊓
        AuxStruct26.Sub.aux_sym_254 (AuxNs5681.polyMatrixCoeffDef_9 F b (t * b) * F.AuxNs51) ⊥ ≤
        AuxStruct26.Sub.aux_sym_254 (aux_sym_7739 F b (t * b) * aux_sym_10991 ℤ (auxDef_2243 F b (t * b) hle)) ⊥ := by
      rw [AuxStruct26.Sub.aux_iff_lem_16]
      intro x hx
      rw [AuxStruct26.Sub.aux_eq_lem_33, AuxStruct26.Sub.aux_eq_lem_33] at hx
      have hx1 := (iff_of_matrix_lem_18 _ _).1 hx.1.2
      have hx2 := (iff_of_matrix_lem_18 _ _).1 hx.2
      rw [iff_of_matrix_lem_18, ← aux_eq_lem_2320, ← aux_eq_lem_681 F hle,
        eq_of_matrix_lem_193 _ _ (aux_eq_lem_327 F (t * b)) _ x hx1]
      exact hx2
    have aux_sym_989 : (A.aux_sym_2528 ℓ (F.auxDef_3948 b B) ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_225 F (t * b)) ⊥ ⊓
        AuxStruct26.Sub.aux_sym_254 (AuxNs5681.polyMatrixCoeffDef_9 F b (t * b) * F.AuxNs51) ⊥).map (aux_sym_10991 ℤ (auxDef_2243 F b (t * b) hle)) = ⊥ := by
      have hY := (A.pl ℓ).T.matrix_fld_28 (aux_sym_10991 ℤ (auxDef_2243 F b (t * b) hle)) _ hZC
      have hk := aux_sym_4249.AuxNs2181.eq_of_matrix_lem_573 A ℓ (aux_sym_4249.AuxNs2181.matrix_injective_of_det_lem (det_ne_zero_lem_52 F b (t * b))) hY
      rwa [inf_eq_left.2 (AuxStruct26.Sub.iff_of_matrix_lem_7.2 (by rw [AuxStruct26.Sub.aux_eq_lem_255]; exact ha))] at hk
    have hc := AuxStruct26.Sub.iff_of_matrix_lem_7.1 aux_sym_989.le
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    have hx' := hx
    rw [AuxStruct26.Sub.aux_eq_lem_33, AuxStruct26.Sub.aux_eq_lem_33] at hx'
    have hx1 := (iff_of_matrix_lem_18 _ _).1 hx'.1.2
    have hx3 := (aux_iff_lem_1295 _ x).1 (AuxStruct26.Sub.aux_iff_lem_16.1 hc hx)
    rw [iff_of_matrix_lem_18]
    funext q
    unfold matrixDef_225
    simp only [matrix_eq_lem_308, Pi.zero_apply]
    split_ifs with hq
    · by_cases hq' : (q.1 : ℕ) < t * b
      · have := congrFun hx1 q
        unfold matrixDef_225 at this
        simp only [matrix_eq_lem_308, if_pos hq', Pi.zero_apply] at this
        exact this
      · have aux_sym_5010 : (q.1 : ℕ) < t * b + b := by rwa [add_one_mul] at hq
        have e : auxDef_2243 F b (t * b) hle (⟨(q.1     : ℕ) - t * b, by omega⟩, q.2) = q :=
          Prod.ext (Fin.ext (by simp only [auxDef_2243]; omega)) rfl
        have := congrFun hx3 (⟨(q.1 : ℕ) - t * b,   by omega⟩, q.2)
        rw [Function.comp_apply, e] at this
        exact this
    · rfl

end aux_sym_10207.aux_sym_4778.AuxNs4461
