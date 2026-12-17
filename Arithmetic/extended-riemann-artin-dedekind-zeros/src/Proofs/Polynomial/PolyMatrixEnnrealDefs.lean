module
public import Proofs.Measure.MeasureMatrixTendsto15
public import Proofs.Measure.MeasurePolyMatrix14

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249 aux_sym_4249.aux_sym_10033 Polynomial

variable {𝔽 : Type} [Field 𝔽]

structure MatrixComapStruct (M : aux_sym_3844.{0} 𝔽) (T : aux_sym_223) where
  aux_sym_2528 : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), T.AuxNs94 (aux_sym_2528 S) ∧ T.aux_sym_332 (aux_sym_2528 S) = aux_sym_3844.aux_sym_6360 S
  bot : ∀ {ι : Type} [Fintype ι], aux_sym_2528 (⊥ : M.Sub ι) = ⊥
  aux_sym_6126 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    aux_sym_2528 (S.aux_sym_6126 S' : M.Sub (ι ⊕ κ)) = (aux_sym_2528 S).aux_sym_6126 (aux_sym_2528 S')
  comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    aux_sym_2528 (S ⊓ S'.aux_sym_254 (aux_sym_9362 𝔽 t)) = aux_sym_2528 S ⊓ (aux_sym_2528 S').aux_sym_254 t
  map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (aux_sym_2528 S).map t ≤ aux_sym_2528 (S.map (aux_sym_9362 𝔽 t))

structure AuxNs427 (M : aux_sym_3844.{0} 𝔽) where
  S : ∀ N : ℕ, M.Sub (Fin N)
  fib : ℤ → M.Sub Unit
  rk : ℝ
  dg : ℝ
  aux_sym_5371 : ∀ N : ℕ, aux_sym_3844.aux_sym_6360 (S N) ≤ N * rk
  fld_1967 : ∀ N : ℕ, N * rk - dg ≤ aux_sym_3844.aux_sym_6360 (S N)
  fld_2098 : ∀ N : ℕ, aux_sym_3844.aux_sym_6360 (S (N + 1)) - aux_sym_3844.aux_sym_6360 (S N) ≤ rk
  aux_sym_9817 : ∀ (N : ℕ) (u : ℤ), S (N + 1) ⊓ (⊥ : M.Sub Unit).aux_sym_254 (aux_sym_9362 𝔽 (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1))) =
    (S N).map (aux_sym_9362 𝔽 (auxDef_4167 (1 : ℤ) (-u) N))
  aux_sym_8785 : ∀ (N : ℕ) (u : ℤ), (S N).map (aux_sym_9362 𝔽 (aux_sym_8762 ((u, 1) : ℤ × ℤ) N)) ≤ fib u
  aux_sym_5305 : ∀ u : ℤ, aux_sym_3844.aux_sym_6360 (fib u) = rk

variable {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223}

def aux_sym_23 (b : MatrixComapStruct M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : T.Sub ι :=
  n.pow ι ⊓ T.aux_sym_9569 (-E) (b.aux_sym_2528 S)

def auxDef_14014 (b : MatrixComapStruct M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : ℝ :=
  (T.rel (aux_sym_23 b n E S) (aux_sym_23 b T.o E S)).toReal

def lam (b : MatrixComapStruct M T) (n : T.Sub Unit) (E : ℝ) (G : AuxNs427 M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  (T.rel ((aux_sym_23 b n E (G.S N)).map (aux_sym_8762 ((u, 1) : ℤ × ℤ) N)) (T.aux_sym_9569 t n)).toReal

def aux_sym_358 (b : MatrixComapStruct M T) (n : T.Sub Unit) (E : ℝ) (G : AuxNs427 M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  t * G.rk - lam b n E G N u t

def polyProdDef_10 (v : ℤ) (P J : ℕ) : ℤ[X] := ∏ j : Fin J, (X - C (v + (P : ℤ) * (j : ℕ)))

def polyMatrixCoeffDef_8 (b : ℤ[X]) (J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) %ₘ b).coeff r

def polyMatrixCoeffDef_13 (b : ℤ[X]) (k N : ℕ) : Matrix (Fin k) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) /ₘ b).coeff r

def matrixDef_85 (J N : ℕ) : Matrix (Fin N) (Fin J) ℤ := fun r i => if (r : ℕ) = i then 1 else 0

def matrixDef_345 (v : ℤ) (P J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun j i => (v + (P : ℤ) * (j : ℕ)) ^ (i : ℕ)

def auxDef_2006 (P J : ℕ) : ℕ := P ^ (J - 1) * (J - 1).factorial

end aux_sym_9833.Field.AuxNs4887
