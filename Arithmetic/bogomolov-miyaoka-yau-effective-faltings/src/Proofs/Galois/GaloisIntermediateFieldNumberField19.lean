import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace76
import Proofs.Galois.GaloisNumberFieldTrace

noncomputable section

open NumberField Height Module Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

def polyProdDef_14 {R K : Type} [CommRing R] [Field K] [Algebra R K] (f : R[X]) {d : ℕ} (α : Fin d → K) : Prop :=
  f.map (algebraMap R K) = C (algebraMap R K f.leadingCoeff) * ∏ i, (X - C (α i))

def aux_decl_97 {K : Type} [Field K] {d : ℕ} (w : AbsoluteValue K ℝ) (α : Fin d → K) : ℝ :=
  ⨆ p : Fin d × Fin d, w (α p.1 - α p.2)

def aux_sym_325 {F : Type} (L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (S : Set (FinitePlace F)) : Set (FinitePlace L) :=
  {v | ∃ w ∈ S, v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal}

def polyAlgHomFinsetDef : Prop := ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] [FaithfulSMul R K]
  (f : R[X]) (d : ℕ) (α : Fin d → K), f ≠ 0 → polyProdDef_14 f α → f.natDegree = d ∧ algebraMap R K f.discr =
    algebraMap R K f.leadingCoeff ^ (2 * d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def numberFieldFinrankAlgHomDef_31 : Prop := ∀ (F E ι : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Finite ι] (x : ι → F), logHeight (algebraMap F E ∘ x) = finrank F E * logHeight x

def numberFieldPlaceAlgHomDef_4 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (S T : Set (FinitePlace F)),
    0 ≤ primeSum_2 S ∧ (T.Finite → S ⊆ T → primeSum_2 S ≤ primeSum_2 T)) ∧
  (∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y → (placeDef_6 y).Finite) ∧
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    aux_sym_325 L (Set.univ : Set (FinitePlace F)) = Set.univ ∧ (∀ S : Set (FinitePlace F), S.Finite → (aux_sym_325 L S).Finite) ∧
    ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ aux_sym_325 L {w} → ∀ x : F,
      (v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1) ∧ (v (algebraMap F L x) = 1 ↔ w x = 1)) ∧
  ∀ m : ℤ, m ≠ 0 → {w : FinitePlace ℚ | w m < 1}.Finite ∧ primeSum_2 {w : FinitePlace ℚ | w m < 1} = Real.log (aux_sym_6549 m)

def galoisNumberFieldPlaceDef_4 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (S : Set (FinitePlace F)), S.Finite →
  (∀ w ∉ S, Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal) →
    Real.log |(NumberField.discr L : ℝ)| + primeSum_2 (aux_sym_325 L S) ≤
      finrank F L * (Real.log |(NumberField.discr F : ℝ)| + primeSum_2 S) + finrank ℚ L * Real.log (finrank F L)

def numberFieldPolyAlgHomDef_5 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (d : ℕ)
  (f : F[X]) (α : Fin d → L), f ≠ 0 → polyProdDef_14 f α → Function.Injective α → {w | ¬ AuxNs6688 f w}.Finite ∧
    ∀ w, AuxNs6688 f w → ∃ a b : F, a ≠ 0 ∧ ∀ v ∈ aux_sym_325 L {w}, ∀ i, v ((α i - algebraMap F L b) / algebraMap F L a) ≤ 1 ∧
      ∀ j, i ≠ j → v ((α i - α j) / algebraMap F L a) = 1

def galoisIntermediateFieldNumberFieldDef_6 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (d : ℕ) (β : Fin d → L) (w : FinitePlace F), IntermediateField.adjoin F (Set.range β) = ⊤ →
  (∀ (σ : L ≃ₐ[F] L) i, σ (β i) ∈ Set.range β) →
  (∀ v ∈ aux_sym_325 L {w}, ∀ i, v (β i) ≤ 1 ∧ ∀ j, i ≠ j → v (β i - β j) = 1) →
    Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def polyPrimeDef_9 : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (f : ℤ[X]) (d : ℕ) (α : Fin d → K),
  IsNonarchimedean w → 2 ≤ d → f ≠ 0 → polyProdDef_14 f α →
    w f.discr ≤ aux_decl_97 w α ^ (d * (d - 1)) ∧ w f.discr ≤ (w f.leadingCoeff * aux_decl_97 w α) ^ 2 ∧
      ∀ l : ℕ, l.Prime → w l < 1 → w (d * f.leadingCoeff) = 1 → aux_decl_97 w α < 1 → w f.discr ≤ w l ^ (d - 1)

def numberFieldPlacePolyDef_5 : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    polyProdDef_14 f α → w (q : K) ≤ aux_decl_97 w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * aux_sym_6549 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def aux_decl_493 : Prop :=
  (∀ m : ℤ, 1 ≤ aux_sym_6549 m ∧ (m ≠ 0 → aux_sym_6549 m ≤ |(m : ℝ)|) ∧ ∀ m' : ℤ, aux_sym_6549 (m * m') ≤ aux_sym_6549 m * aux_sym_6549 m') ∧
  ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ f : ℤ[X], f ≠ 0 → f.natDegree = d → 1 ≤ size f ∧ (∀ i, |(f.coeff i : ℝ)| ≤ size f) ∧
    |(f.discr : ℝ)| ≤ c * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ c * size f) ∧
    (∀ α : Fin d → ℂ, polyProdDef_14 f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ c * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ c * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def mvpolyPolyComplexDef : Prop := ∀ (f : ℤ[X]) (d : ℕ) (x y V : ℤ) (α : Fin d → ℂ), f.natDegree = d → polyProdDef_14 f α → IsCoprime x y →
  V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 → (V : ℂ) = f.leadingCoeff * ∏ i, (x - α i * y) ∧
    ∃ (g : ℤ[X]) (β : Fin d → ℂ), g.natDegree = d ∧ g.leadingCoeff = V ∧ g.discr = f.discr ∧
      (∀ i, β i ∈ g.rootSet ℂ) ∧ ∀ i j, β i - β j = (α i - α j) / ((x - α i * y) * (x - α j * y))

def complexNormFinsetDef_14 : Prop := ∀ d : ℕ, 2 ≤ d → ∃ c ≥ (0 : ℝ), ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ c * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def AuxNs972 : Prop := ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ c * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def auxDef_5376 : Prop := aux_sym_6953.galoisNumberFieldFinrankDef_11 → numberFieldPlaceAlgHomDef_4 → galoisNumberFieldPlaceDef_4
def auxDef_2402 : Prop := polyAlgHomFinsetDef → numberFieldPlaceAlgHomDef_4 → numberFieldPolyAlgHomDef_5
def auxDef_622 : Prop := numberFieldFinrankAlgHomDef_31 → numberFieldPlaceAlgHomDef_4 → galoisNumberFieldPlaceDef_4 → numberFieldPolyAlgHomDef_5 → galoisIntermediateFieldNumberFieldDef_6 → AuxNs395 →
  numberFieldPolyFinrankDef
def auxDef_2361 : Prop := numberFieldPlaceAlgHomDef_4 → AuxNs395 → finsetProdDef
def auxDef_13091 : Prop := polyAlgHomFinsetDef → polyPrimeDef_9
def auxDef_11495 : Prop := polyAlgHomFinsetDef → numberFieldPlaceAlgHomDef_4 → numberFieldPolyFinrankDef → numberFieldPlacePolyDef_5
def auxDef_7107 : Prop := polyAlgHomFinsetDef → aux_decl_493
def auxDef_2069 : Prop := polyAlgHomFinsetDef → aux_decl_493 → polyPrimeDef_9 → numberFieldPlacePolyDef_5 → polyComplexNormDef_18
def auxDef_12815 : Prop := aux_decl_493 → polyComplexNormDef_18 → AuxNs4516
def auxDef_11266 : Prop := polyAlgHomFinsetDef → mvpolyPolyComplexDef
def auxDef_8229 : Prop := aux_decl_493 → mvpolyPolyComplexDef → polyComplexNormDef_18 → AuxNs191
def auxDef_2639 : Prop := polyAlgHomFinsetDef → aux_decl_493 → mvpolyPolyComplexDef → complexNormFinsetDef_14 → polyComplexNormDef_18 → mvpolyPolyEvalDef_3
def AuxNs3212 : Prop := polyAlgHomFinsetDef → AuxNs972
def auxDef_9057 : Prop := aux_decl_493 → AuxNs972 → mvpolyPolyEvalDef_3 → coeffDef_37

def auxDef_902 : Prop := numberFieldPolyFinrankDef ∧ finsetProdDef ∧ polyComplexNormDef_18 ∧ AuxNs4516 ∧ AuxNs191 ∧ mvpolyPolyEvalDef_3 ∧ coeffDef_37

theorem aux_lem_17977 (aux_sym_654 : aux_sym_6953.galoisNumberFieldFinrankDef_11) (discr : polyAlgHomFinsetDef) (ext : numberFieldFinrankAlgHomDef_31)
    (aux_sym_10018 : numberFieldPlaceAlgHomDef_4) (aux_sym_8652 : auxDef_5376) (good : auxDef_2402) (aux_sym_4975 : galoisIntermediateFieldNumberFieldDef_6)
    (divisors : auxDef_622) (integers : auxDef_2361) (loc : auxDef_13091) (complex : auxDef_11495) (size : auxDef_7107)
    (aux_sym_7373 : auxDef_2069) (monic : auxDef_12815) (transform : auxDef_11266) (aux_sym_3359 : auxDef_8229) (aux_sym_9007 : complexNormFinsetDef_14)
    (aux_sym_1574 : auxDef_2639) (aux_sym_4519 : AuxNs3212) (aux_sym_3758 : auxDef_9057) (points : AuxNs395) : auxDef_902 :=
  have hd := divisors ext aux_sym_10018 (aux_sym_8652 aux_sym_654 aux_sym_10018) (good discr aux_sym_10018) aux_sym_4975 points
  have hs := size discr
  have hw := aux_sym_7373 discr hs (loc discr) (complex discr aux_sym_10018 hd)
  have ht := aux_sym_1574 discr hs (transform discr) aux_sym_9007 hw
  ⟨hd, integers aux_sym_10018 points, hw, monic hs hw, aux_sym_3359 hs (transform discr) hw, ht, aux_sym_3758 hs (aux_sym_4519 discr) ht⟩

end aux_sym_5167.aux_sym_7962.aux_sym_279
