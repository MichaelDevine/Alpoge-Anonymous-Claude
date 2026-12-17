module
public import Proofs.Measure.MeasureIntegralGalois19

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

structure AuxNs3692 (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : aux_sym_279) where
  W : AuxStruct53 L
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  card_fld_10 : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), aux_sym_3844.aux_sym_6360 (e κ S) = Fintype.card D * aux_sym_3844.aux_sym_6360 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (aux_decl_305 b t)
  matrix_fld_15 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.aux_sym_254 t) = (e κ' S).aux_sym_254 (aux_decl_305 b t)
  aux_sym_10776 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ), AuxNs99 b A (e κ S)
  fld_320 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), AuxNs99 b A S → ∃ S', e κ S' = S
  aux_sym_10225 : ∀ (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  aux_sym_2495 : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = AuxStruct26.Sub.aux_decl_151 fun _ : D => U
  fld_1952 : ∀ (x : aux_sym_1917 aux_sym_247) (a : ℝ), x.AuxNs392 → (W.F x).step a = ext Unit ((A.F x).step a)

def AuxNs3692.ringHomDef_154 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : aux_sym_279} (aux_sym_6979 : AuxNs3692 L b A) (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes}
    (ι : 𝓞 L →+* aux_sym_7243 P) {κ : Type} [Fintype κ] [DecidableEq κ] (S : aux_sym_6979.W.M.Sub κ) : (A.res P).M.Sub κ :=
  (A.red P (aux_sym_6979.e κ S)).map (matrixDef_116 ω ι κ)

def galoisNumberFieldMatrixDef_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : aux_sym_279)
    (ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L)),
    ∃ b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L, (∀ j, b j = (ω j : L)) ∧ ∃ aux_sym_6979 : AuxNs3692 L b A,
      (∀ {κ : Type} [Fintype κ] (S : aux_sym_6979.W.M.Sub κ), aux_sym_6979.W.AuxNs457 S → A.AuxNs457 (aux_sym_6979.e κ S)) ∧
      (∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.AuxNs457 U → aux_sym_6979.W.AuxNs457 (aux_sym_6979.ext κ U)) ∧
      (∀ {κ : Type} [Fintype κ] (S : aux_sym_6979.W.M.Sub κ), ∀ ε > 0, ∃ S', aux_sym_6979.W.AuxNs457 S' ∧ AuxStruct315.aux_decl_247 S S' < ε) ∧
      (∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : aux_sym_6979.W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
        A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))) (aux_sym_6979.e κ S) =
          (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (aux_sym_3844.aux_sym_6360 S)) ∧
      ∀ (P : Nat.Primes), aux_sym_8606 L P → ∀ ι : 𝓞 L →+* aux_sym_7243 P,
        (∀ (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] [DecidableEq κ] (S : aux_sym_6979.W.M.Sub κ),
          aux_sym_6979.ringHomDef_154 ω ι ((aux_sym_6979.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (aux_sym_6979.ringHomDef_154 ω ι S)) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : aux_sym_6979.W.M.Sub κ)
          (S' : aux_sym_6979.W.M.Sub κ'), aux_sym_6979.ringHomDef_154 ω ι (S.aux_sym_6126 S') = (aux_sym_6979.ringHomDef_154 ω ι S).aux_sym_6126 (aux_sym_6979.ringHomDef_154 ω ι S')) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
          (S : aux_sym_6979.W.M.Sub κ), (aux_sym_6979.ringHomDef_154 ω ι S).map (t.map ι) ≤ aux_sym_6979.ringHomDef_154 ω ι (S.map (toF t))) ∧
        ∀ U : A.M.Sub Unit, aux_sym_6979.ringHomDef_154 ω ι (aux_sym_6979.ext Unit U) = A.red P U

end aux_sym_9833.Field
