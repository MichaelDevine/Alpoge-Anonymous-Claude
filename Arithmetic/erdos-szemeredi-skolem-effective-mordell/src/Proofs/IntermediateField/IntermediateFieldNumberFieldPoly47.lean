module
public import Proofs.Polynomial.PolyRingHomFinset7
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs2
public import Proofs.IntermediateField.IntermediateFieldPolyLinearMapEq2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

def AuxNs1294.auxDef_6500 (s : AuxNs1294) : ℕ := 4 * s.σ.auxDef_1669 ^ 2

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e) (A B : s.σ.Γ)

def auxDef_13943 (_C : AuxNs3311 la X e) (A B : s.σ.Γ) (j : Fin 3) : X.K :=
  auxDef_11738 e (la B) j / auxDef_11738 e (la A) 0

def aux_sym_2205 : X.K := C.auxDef_13943 A B 0 ^ s.σ.auxDef_1669 * C.aux_sym_382 B

abbrev aux_sym_8326 : X.F[X] := polyDef_142 s.σ.auxDef_1669 (C.G A)

abbrev polyDef_171 : X.F[X][Y] := (C.aux_sym_288 (.inl A)).polyFinsetCoeffDef (C.aux_sym_2205 A B)

abbrev coeffDef_39 : X.F := (((C.polyDef_171 A B).coeff 0).coeff (s.σ.auxDef_1669 * s.σ.auxDef_1669))⁻¹

abbrev aux_sym_8730 : X.F[X] := Polynomial.C (C.coeffDef_39 A B) * (C.polyDef_171 A B).coeff 0

structure AuxNs1638 (N : X.F[X][Y]) (u : X.K) : Prop where
  degree_lt : N.degree < s.σ.auxDef_1669
  eq : aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) N = u

structure AuxNs3973 (P : AuxNs484 X.F) : Prop where
  num : C.AuxNs1638 A P.num (C.auxDef_13943 A B 1 * C.aux_sym_382 A)
  den : C.AuxNs1638 A P.den (C.auxDef_13943 A B 0 * C.aux_sym_382 A)
  n_eq : P.n = C.aux_sym_8326 A ^ s.auxDef_6500
  nonzero : AuxNs6744 P.fld_462 P.fld_1584 P.n
  polar : C.AuxNs1638 A P.fld_2484 (aeval (C.aux_sym_10431 A) P.n / C.aux_sym_382 A ^ s.σ.auxDef_1669)
  eqn : P.χ = C.polyDef_171 A B
  lcInv : P.lcInv = C.coeffDef_39 A B
  wronskian : C.AuxNs1638 A P.fld_918 (aeval (C.aux_sym_10431 A) (P.n * P.polyCoeffDef_32 ^ s.auxDef_6500) /
    aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (aux_decl_533 (C.G A) P.den P.num))
  degree_lt : P.a.degree < (P.polyCoeffDef_32 ^ s.auxDef_6500).degree
  aux_sym_1393 : P.polyCoeffDef_32 ^ s.auxDef_6500 ∣ 1 - P.a * P.n

structure PolyAlgHomStruct {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : Prop where
  monic : AuxNs5820 (s.σ.auxDef_1669 * s.σ.auxDef_1669) (C.aux_sym_8730 A B)
  coprime : ∃ m n : (X.place l hl).reduction.algHomComapDef_15[X], m.Monic ∧ IsCoprime m n ∧
    m.map (algebraMap _ X.aux_sym_354) = (C.aux_sym_8730 A B).map (algebraMap X.F X.aux_sym_354) ∧
    n.map (algebraMap _ X.aux_sym_354) = (C.aux_sym_8326 A).map (algebraMap X.F X.aux_sym_354)
  aux_sym_2929 : ∀ j, algebraMap X.K X.L (C.auxDef_13943 A B j) ∈ (X.place l hl).reduction.W
  alg_hom_fld_24 : (X.place l hl).reduction.valuationDef (algebraMap X.K X.L (C.auxDef_13943 A B 0)) = 1
  exp_eq_lem_86 :
    (X.place l hl).reduction.valuationDef (algebraMap X.K X.L (aux_sym_1376 X.F (C.aux_sym_10431 A) (C.aux_sym_10431 B))) = 1

end AuxNs3311

end aux_sym_5167.aux_sym_3096
