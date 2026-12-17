module
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

def AuxNs99 {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] (b : Module.Basis D ℚ L) (A : aux_sym_279)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) : Prop :=
  ∀ a : L, S.map (aux_decl_305 b (a • (1 : Matrix κ κ L))) ≤ S

abbrev aux_sym_360 (L : Type) [Field L] [NumberField L] : Type := {p : Pair (𝓞 L) // aux_sym_8606 L p.P}

structure Ext (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  D : Type
  [aux_sym_9992 : Fintype D]
  [aux_sym_6630 : DecidableEq D]
  ω : Module.Basis D ℤ (𝓞 L)
  b : Module.Basis D ℚ L
  b_eq : ∀ j, b j = (ω j : L)
  A : aux_sym_279
  deg : AuxNs273 A
  aux_sym_8186 : deg.aux_decl_646 2000
  exact : auxDef_3585 A
  frob : matrixDef_145 A
  W : AuxStruct53 L
  dense : ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.AuxNs457 S' ∧ AuxStruct315.aux_decl_247 S S' < ε
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  card_fld_10 : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), aux_sym_3844.aux_sym_6360 (e κ S) = Fintype.card D * aux_sym_3844.aux_sym_6360 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (aux_decl_305 b t)
  matrix_fld_15 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.aux_sym_254 t) = (e κ' S).aux_sym_254 (aux_decl_305 b t)
  fld_320 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), AuxNs99 b A S → ∃ S', e κ S' = S
  aux_sym_10225 : ∀ (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  aux_sym_2495 : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = AuxStruct26.Sub.aux_decl_151 fun _ : D => U
  fld_1952 : ∀ (x : aux_sym_1917 aux_sym_247) (a : ℝ), x.AuxNs392 → (W.F x).step a = ext Unit ((A.F x).step a)
  aux_sym_10175 : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), W.AuxNs457 S → A.AuxNs457 (e κ S)
  aux_sym_11001 : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.AuxNs457 U → W.AuxNs457 (ext κ U)
  aux_sym_7594 : (L ≃ₐ[ℚ] L) → ∀ (κ : Type) [Fintype κ], W.M.Sub κ → W.M.Sub κ
  alg_hom_fld_7 : ∀ (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    e κ (aux_sym_7594 σ κ S) = (e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixAlgHomDef_6 b σ)
  scalar : ∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
    A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))) (e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (aux_sym_3844.aux_sym_6360 S)
  aux_sym_510 : ∀ (P : Nat.Primes), aux_sym_8606 L P → ∀ (ι : 𝓞 L →+* aux_sym_7243 P) (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : W.M.Sub κ), (A.red P (e κ ((W.act.hom g).app κ S))).map (matrixDef_116 ω ι κ) =
      ((A.res P).act.hom g).app κ ((A.red P (e κ S)).map (matrixDef_116 ω ι κ))
  aux_sym_1430 : ∀ (P : Nat.Primes), aux_sym_8606 L P → ∀ (ι : 𝓞 L →+* aux_sym_7243 P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (S : W.M.Sub κ) (S' : W.M.Sub κ'),
    (A.red P (e (κ ⊕ κ') (S.aux_sym_6126 S'))).map (matrixDef_116 ω ι (κ ⊕ κ')) =
      ((A.red P (e κ S)).map (matrixDef_116 ω ι κ)).aux_sym_6126 ((A.red P (e κ' S')).map (matrixDef_116 ω ι κ'))
  aux_sym_8319 : ∀ (P : Nat.Primes), aux_sym_8606 L P → ∀ (ι : 𝓞 L →+* aux_sym_7243 P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
    ((A.red P (e κ S)).map (matrixDef_116 ω ι κ)).map (t.map ι) ≤ (A.red P (e κ' (S.map (toF t)))).map (matrixDef_116 ω ι κ')
  fld_80 : ∀ (P : Nat.Primes), aux_sym_8606 L P → ∀ (ι : 𝓞 L →+* aux_sym_7243 P) (U : A.M.Sub Unit),
    (A.red P (e Unit (ext Unit U))).map (matrixDef_116 ω ι Unit) = A.red P U

attribute [instance] Ext.aux_sym_9992 Ext.aux_sym_6630

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def auxDef_6549 {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : ℝ := h.deg.deg (h.e κ S) / Fintype.card h.D

def AuxNs1526 (y : h.W.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, h.W.AuxNs457 (y.step a)

def logCardDef_9 (p : aux_sym_360 L) : ℝ := Real.log (p.1.P : ℕ) / Fintype.card h.D

end Ext

structure AuxStruct6 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends Ext L where
  aux_sym_7739 : ∀ p : aux_sym_360 L, AuxNs281 L (𝓞 L) W.M p.1.P p.1.aux_decl_50
  res : ∀ p : aux_sym_360 L, aux_sym_5890 (aux_sym_7739 p) p.1.ι (A.res p.1.P).M
  aux_sym_5909 : ∀ (p : aux_sym_360 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    (res p).red S = (A.red p.1.P (e κ S)).map (matrixDef_116 ω p.1.ι κ)
  aux_sym_2198 : ∀ p : aux_sym_360 L, (aux_sym_7739 p).T.AuxStruct247 (aux_sym_4202 aux_sym_247)
  aux_sym_8677 : ∀ (p : aux_sym_360 L) (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    (aux_sym_2198 p).app g ((aux_sym_7739 p).aux_sym_2528 S) = (aux_sym_7739 p).aux_sym_2528 ((W.act.hom g).app κ S)
  aux_sym_10596 : ∀ (p : aux_sym_360 L) (g : aux_sym_4202 aux_sym_247) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ (aux_sym_7739 p).T.C κ, (aux_sym_2198 p).app g ((aux_sym_7739 p).aux_decl_385 t S) = (aux_sym_7739 p).aux_decl_385 t ((aux_sym_2198 p).app g S)
  fld_2476 : ∀ (p : aux_sym_360 L), ∀ U ∈ W.aux_decl_72, ∀ U' ∈ W.aux_decl_72, (aux_sym_7739 p).aux_sym_2528 (U ⊔ U') = (aux_sym_7739 p).aux_sym_2528 U ⊔ (aux_sym_7739 p).aux_sym_2528 U'
  aux_sym_10848 : ∀ (P : Nat.Primes) (s : Finset (aux_sym_360 L)), (∀ p ∈ s, p.1.P = P) →
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
      ∑ p ∈ s, (aux_sym_7739 p).aux_sym_358 t S ≤ A.matrixEnnrealNnrealDef_2 P (aux_decl_305 ω t) (e κ S)

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def aux_sym_195 (p : aux_sym_360 L) : aux_sym_9762 (h.W.M.Sub Unit) := (h.aux_sym_7739 p).aux_sym_195

def auxDef_6224 (p : aux_sym_360 L) (y : h.W.M.F) : (h.A.res p.1.P).M.F := (h.res p).auxDef_6224 y

end AuxStruct6

end aux_sym_9833.Field
