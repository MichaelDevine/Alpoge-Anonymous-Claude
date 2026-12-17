module
public import Proofs.NumberField.NumberFieldMatrixFinrank49

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

abbrev toF {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι 𝔽 :=
  t.map (algebraMap O 𝔽)

abbrev toAuxStruct4 {O : Type} [CommRing O] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι O :=
  t.map (Int.castRingHom O)

structure AuxNs281 (𝔽 O : Type) [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    (M : aux_sym_3844.{0} 𝔽) (P : Nat.Primes) (𝔓 : Ideal O) where
  inj : Function.Injective (algebraMap O 𝔽)
  aux_sym_1852 : M.aux_sym_127 = 1
  T : aux_sym_223
  aux_sym_9743 : AuxStruct318.{0} O
  iso : ∀ (κ : Type) [Fintype κ], aux_sym_9743.toAuxStruct26.Sub κ ≃o T.Sub κ
  fld_122 : ∀ {κ : Type} [Fintype κ] (A B : aux_sym_9743.toAuxStruct26.Sub κ), T.rel (iso κ A) (iso κ B) = aux_sym_9743.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : aux_sym_9743.toAuxStruct26.Sub κ),
    iso κ' (A.map (toAuxStruct4 t)) = (iso κ A).map t
  matrix_fld_19 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : aux_sym_9743.toAuxStruct26.Sub κ'),
    iso κ (B.aux_sym_254 (toAuxStruct4 t)) = (iso κ' B).aux_sym_254 t
  fld_296 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : aux_sym_9743.toAuxStruct26.Sub κ) (B : aux_sym_9743.toAuxStruct26.Sub κ'),
    iso (κ ⊕ κ') (A.aux_sym_6126 B) = (iso κ A).aux_sym_6126 (iso κ' B)
  matrix_fld_21 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T.C κ'
  matrix_fld_22 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ, ∀ S' ∈ T.C κ',
    S ⊓ iso κ (((iso κ').symm S').aux_sym_254 t) ∈ T.C κ
  aux_sym_7005 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    T.aux_sym_9569 r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T.aux_sym_9569 r S)).map t)
  matrix_fld_3 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    ∀ S' ∈ T.C κ', T.aux_sym_9569 r (S ⊓ iso κ (((iso κ').symm S').aux_sym_254 t)) =
      T.aux_sym_9569 r S ⊓ iso κ (((iso κ').symm (T.aux_sym_9569 r S')).aux_sym_254 t)
  matrix_fld_23 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T.o.pow κ)).map t) ≤ T.o.pow κ'
  val : O → ℕ
  aux_sym_1310 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  fld_2623 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T.aux_sym_9569 (val a : ℝ) S
  aux_sym_2528 : ∀ {κ : Type} [Fintype κ], M.Sub κ →o T.Sub κ
  fld_288 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), T.AuxNs94 (aux_sym_2528 S) ∧ T.aux_sym_332 (aux_sym_2528 S) = aux_sym_3844.aux_sym_6360 S
  fld_2377 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    aux_sym_2528 (S.aux_sym_6126 S' : M.Sub (κ ⊕ κ')) = (aux_sym_2528 S).aux_sym_6126 (aux_sym_2528 S')
  aux_sym_4424 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ'),
    aux_sym_2528 (S ⊓ S'.aux_sym_254 (toF t)) = aux_sym_2528 S ⊓ iso κ (((iso κ').symm (aux_sym_2528 S')).aux_sym_254 t)
  aux_sym_6195 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    iso κ' (((iso κ).symm (aux_sym_2528 S)).map t) ≤ aux_sym_2528 (S.map (toF t))

namespace AuxNs281
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

def aux_decl_385 (t : Matrix κ' κ O) (S : B.T.Sub κ) : B.T.Sub κ' := B.iso κ' (((B.iso κ).symm S).map t)

def aux_sym_1175 (t : Matrix κ' κ O) (S : B.T.Sub κ') : B.T.Sub κ := B.iso κ (((B.iso κ').symm S).aux_sym_254 t)

def aux_sym_195 : aux_sym_9762 (M.Sub Unit) :=
  aux_sym_9762.auxDef_4783 B.T B.aux_sym_1852 B.aux_sym_2528 (fun S => (B.fld_288 S).1) (fun S => (B.fld_288 S).2)

def aux_sym_358 (t : Matrix κ' κ O) (S : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.aux_sym_2528 (S.map (toF t))) (B.aux_decl_385 t (B.aux_sym_2528 S))

def auxDef_9267 (S S' : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.aux_sym_2528 (S ⊔ S')) (B.aux_sym_2528 S ⊔ B.aux_sym_2528 S')

end AuxNs281

structure aux_sym_5890 {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : aux_sym_3844.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) (ι : O →+* aux_sym_7243 P)
    (R : aux_sym_3844.{0} (aux_sym_7243 P)) where
  ker : RingHom.ker ι = 𝔓
  fld_2877 : R.aux_sym_127 = 1
  red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toAuxStruct26.Sub κ
  aux_sym_9838 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), aux_sym_3844.aux_sym_6360 (M := R) (red S) = aux_sym_3844.aux_sym_6360 S
  aux_sym_8649 : red (⊤ : M.Sub Unit) = ⊤
  aux_sym_1430 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    red (S.aux_sym_6126 S' : M.Sub (κ ⊕ κ')) = (red S).aux_sym_6126 (red S')
  aux_sym_8319 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    (red S).map (t.map ι) ≤ red (S.map (toF t))
  matrix_fld_20 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    R.rel (red (S.map (toF t))) ((red S).map (t.map ι)) ≤ B.aux_sym_358 t S
  matrix_fld_26 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    aux_sym_3844.aux_sym_6360 (M := R) ((red S).map (t.map ι)) = B.T.aux_sym_332 (B.aux_decl_385 t (B.aux_sym_2528 S))

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

def auxDef_6224 (y : M.F) : R.F := aux_sym_6440.aux_decl_211 (Z.red (κ := Unit)) (fun S => Z.aux_sym_9838 S) Z.aux_sym_8649 y

end aux_sym_5890

end aux_sym_9833.Field
