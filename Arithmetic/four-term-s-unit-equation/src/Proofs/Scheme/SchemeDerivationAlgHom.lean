import Proofs.Scheme.SchemeValuationDerivation

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

def finsetSumDef_88 : Prop := ∀ c : Fin 4 → ℤ, (∀ i, c i ≠ 0) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite

def AuxNs366 (P : ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → K → Prop) :
    Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (la : K), ‖(2 : K)‖ = 1 / 2 → P K F D a la

def AuxNs2639 : Prop := AuxNs366 fun K F _ _ _ D a _ => aux_decl_37 D → AuxNs699 K F → aux_sym_4585 D → aux_sym_4461.aux_sym_9970 D a → auxDef_8992 (aux_sym_10853 a)
def auxDef_10922 : Prop := aux_sym_57 fun p _ F _ _ D => p = 2 → aux_decl_37 D ∧ AuxNs699 (PadicAlgCl p) F ∧ aux_sym_4585 D
def AuxNs257 : Prop := ∀ (R : Type) [Field R] [CharZero R],
  {u : Fin 4 → ℚ | u 0 = 1 ∧ (∀ i, u i ≠ 0) ∧ auxDef_8992 fun i => (u i : R)}.Finite

def AuxNs389 : Prop := AuxNs366 fun K F _ _ _ _ a _ => AuxNs699 K F → Transcendental K (a 1) → Spec K (a 1)
def auxDef_3610 : Prop := Over fun p _ F _ _ D => p = 2 → ∀ l (A : AuxStruct20 l D), A.AuxNs3805 → aux_decl_37 D →
  AuxNs699 (PadicAlgCl p) F → aux_sym_4585 D
def auxDef_265 : Prop := AuxNs366 fun _ _ _ _ _ D a la => aux_sym_4585 D → AuxStruct10 D a la → AuxNs218 D a la
def auxDef_10779 : Prop := AuxNs366 fun K F _ _ _ D a ζ => ζ ^ 8 = -1 → aux_decl_37 D → AuxNs699 K F → aux_sym_4585 D → aux_sym_4461.aux_sym_9970 D a →
  ∃ i la, let b := aux_sym_4461.aux_sym_425 (algebraMap K F ζ) i a; let b' := fun j => b j / b 3
    AuxStruct10 D b' la ∧ (AuxNs4317 K b' ∨ AuxNs385 K b' ∧ AuxNs3832 K b')
def One : Prop := AuxNs366 fun K _ _ _ _ D a la => AuxNs1374 D a la → AuxNs4317 K a ∨ AuxNs385 K a → ¬ aux_decl_607 K a → AuxNs5869 K a
def auxDef_14044 : Prop := AuxNs366 fun K F _ _ _ D a la => AuxNs1374 D a la → ∀ (v j k k' : K) (m : ℝ), 0 < m → ‖v‖ < 1 → ‖j‖ ≤ ‖v‖ →
  AuxStruct24 K (a 1) (aux_sym_2891 a ^ 2 + algebraMap K F j * aux_sym_2891 a - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  AuxStruct24 K (a 1) (auxDef_11174 a ^ 2 + algebraMap K F j * auxDef_11174 a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  Le K (a 1) (aux_sym_9366 D a la 0 1 - algebraMap K F k * a 0 * a 1) m → Le K (a 1) (aux_sym_9366 D a la 2 3 - algebraMap K F k' * a 2) m →
  v ≠ 0 → ∃ c : K, Le K (a 1) (aux_sym_9366 D a la 0 2 - algebraMap K F c * a 0 * a 2) (m / ‖v‖)
def AuxNs21 : Prop := AuxNs366 fun K _ _ _ _ D a la => AuxNs1374 D a la → AuxNs5869 K a →
  AuxNs5183 D a la ∧ aux_sym_5642 K (a 1) (a 0) (a 1) (a 2) (aux_sym_326 (1 / 2))
def AuxNs258 : Prop := AuxNs366 fun K _ _ _ _ D a la => AuxNs1374 D a la → AuxNs3832 K a → ¬ aux_decl_607 K a
def AuxNs6656 : Prop := AuxNs366 fun K _ _ _ _ D a la => AuxNs1374 D a la → AuxNs5183 D a la → aux_sym_7087 K a (aux_sym_326 (1 / 2)) →
  ∃ r < aux_sym_326 (1 / 2), aux_sym_7087 K a r
def AuxNs403 : Prop := AuxNs366 fun K _ _ _ _ D a la => AuxNs1374 D a la → AuxNs5183 D a la → ∀ r < aux_sym_326 (1 / 2), aux_sym_7087 K a r →
  aux_sym_7087 K a (aux_sym_326 (7 / 4))
def AuxNs2194 : Prop := AuxNs366 fun K _ _ _ _ D a la => AuxNs1374 D a la → AuxNs5183 D a la → aux_sym_7087 K a (aux_sym_326 (7 / 4)) → auxDef_8992 (aux_sym_10853 a)

def auxDef_9911 : Prop := AuxNs389 → auxDef_11376 → aux_sym_6426.AuxNs3808 → auxDef_3610
def auxDef_2307 : Prop := primeNormDef_2 → AuxNs400 → auxDef_3301 → normDef_33 → normDef_30 → auxDef_3610 → auxDef_10922
def auxDef_9083 : Prop := aux_sym_4461.AuxNs297 → aux_sym_4461.Choice → aux_sym_4461.auxDef_34 → aux_sym_4461.AuxNs1902 → aux_sym_4461.AuxNs5531 → aux_sym_4461.AuxNs23 → auxDef_10779
def auxDef_1244 : Prop := auxDef_14044 → AuxNs21
def auxDef_5490 : Prop := auxDef_14044 → AuxNs258
def auxDef_4625 : Prop := AuxNs389 → auxDef_265 → auxDef_10779 → One → AuxNs21 → AuxNs258 → AuxNs6656 → AuxNs403 → AuxNs2194 → AuxNs2639
def auxDef_10760 : Prop := AuxStruct209 → auxDef_10922 → aux_sym_4461.AuxNs1902 → aux_sym_4461.valuationDerivationDef_3 → AuxNs2639 → AuxNs257 → finsetSumDef_88

theorem aux_lem_23355 (r : aux_sym_4461.AuxNs297) (c : aux_sym_4461.Choice) (t : aux_sym_4461.auxDef_34) (w : aux_sym_4461.AuxNs1902) (p : aux_sym_4461.AuxNs5531)
    (y : aux_sym_4461.AuxNs23) (h1 : AuxNs389) (h2 : auxDef_265) (h3 : auxDef_9083) (h4 : One) (h5 : auxDef_14044) (aux_sym_10106 : auxDef_1244)
    (h7 : auxDef_5490) (h_step_21241 : AuxNs6656) (h_step_256 : AuxNs403) (h_step_42554 : AuxNs2194) (h_step_11541 : auxDef_4625) : AuxNs2639 :=
  h_step_11541 h1 h2 (h3 r c t w p y) h4 (aux_sym_10106 h5) (h7 h5) h_step_21241 h_step_256 h_step_42554

end aux_sym_5167.AuxNs1900
