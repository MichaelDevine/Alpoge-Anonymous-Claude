module

public import Proofs.Measure.MeasureIntegrablePoly4
public import Proofs.Measure.MeasurePolyMatrix9
public import Proofs.Measure.MeasurePolyZmod4

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

structure AuxStruct330 (M : aux_sym_3844.{0} K) extends AuxStruct56 M where
  U : ℕ → M.toAuxStruct26.subalgebraDef_25
  V : ℕ → M.toAuxStruct26.subalgebraDef_25
  u : K → M.toAuxStruct26.subalgebraDef_25
  v : K → M.toAuxStruct26.subalgebraDef_25
  U_zero : U 0 = 1
  aux_sym_10124 : V 0 = 1
  aux_sym_6619 : ∀ i (l : ℕ), π i * U l = U l * π (i + l)
  fld_1276 : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  fld_1121 : ∀ α i (l : ℕ), π i * u α * π (i + l) = α ^ l • (U l * π (i + l))
  aux_sym_8579 : ∀ α i j, j < i → π i * u α * π j = 0
  fld_2204 : ∀ β i (l : ℕ), π (i + l) * v β * π i = β ^ l • (V l * π i)
  fld_998 : ∀ β i j, i < j → π i * v β * π j = 0
  aux_sym_4792 : ∀ α β, u (α + β) = u α * u β
  fld_991 : ∀ α β, v (α + β) = v α * v β
  join : ∀ i, (toAuxStruct56.aux_decl_218 i).linearMapDef_4 (u 1) = (toAuxStruct56.aux_sym_117 (-i)).linearMapDef_4 (v 1)

def AuxStruct330.AuxNs99 (S : AuxStruct330 M) (T : M.Sub Unit) : Prop :=
  (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T

structure AuxNs2888 (M : aux_sym_3844.{0} K) extends AuxStruct330 M where
  ρ : SpecialLinearGroup (Fin 2) K →* M.toAuxStruct26.subalgebraDef_25ˣ
  aux_sym_8972 : ∀ α, (ρ (auxDef_1167 α)).1 = u α
  aux_sym_6488 : ∀ β, (ρ (auxDef_6312 β)).1 = v β
  fld_561 : ∀ t : Kˣ, (ρ (auxDef_11672 t)).1 = toAuxStruct56.aux_sym_262 fun i => (t : K) ^ (-2 * i - 1)

def auxDef_7944 (s : OnePoint K) : SpecialLinearGroup (Fin 2) K :=
  s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ auxDef_1167

def AuxNs2888.aux_sym_1808 (S : AuxNs2888 M) (s : OnePoint K) : M.F := aux_decl_795 (S.ρ (auxDef_7944 s)) S.toAuxStruct56.aux_decl_88

def auxDef_8940 (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K :=
  fun i => ((Ring.choose (a * i + b) n : ℤ) : K)
end aux_sym_4249.aux_sym_1256
