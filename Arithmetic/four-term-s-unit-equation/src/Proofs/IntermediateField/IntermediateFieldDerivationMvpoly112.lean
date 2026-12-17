module
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Module IntermediateField Finset

def aux_decl_96 {R : Type} [CommRing R] [Algebra ℚ R] (δ : R → R) (f : R) : PowerSeries R :=
  PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • (fun g => δ g + f * g)^[m] 1

def mvpolyCoeffSumDef_23 {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ i, MvPolynomial.X i * ∑ β ∈ p.support, MvPolynomial.monomial β (D i (p.coeff β))

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]

structure AuxNs447 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) : Type 1 where
  E : Type
  [field : Field E]
  [charZero : CharZero E]
  [algebra : Algebra k E]
  [algebra' : Algebra P.L E]
  [aux_sym_8097 : IsScalarTower k P.L E]
  y : K →ₐ[k] E
  independent : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent P.L (y ∘ f)
  adjoin_eq : adjoin P.L (Set.range y) = ⊤
  pd : 𝓑.AuxNs73 ⊕ ι → Derivation k E E
  alg_hom_fld_35 : ∀ j c, pd j (algebraMap P.L E c) = algebraMap P.L E (P.pd j c)
  fld_897 : ∀ j f, pd j (y f) = 0

attribute [instance] AuxNs447.field AuxNs447.charZero AuxNs447.algebra AuxNs447.algebra' AuxNs447.aux_sym_8097

variable {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P)

def AuxNs447.aux_sym_350 (p : 𝓑.AuxNs73 ⊕ ι) : Y.E := Y.y 𝓑.t - algebraMap P.L Y.E (P.x p 𝓑.t)

def AuxNs447.kernel (p : 𝓑.AuxNs73 ⊕ ι) : Y.E := (∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l)) / Y.aux_sym_350 p

def auxDef_189 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (i : ι) (j : 𝓑.AuxNs73) : P.L :=
  ∑ a, aux_sym_317 P (.inr i) a * aux_decl_104 P a (P.x (.inl j) 𝓑.t)

def AuxNs447.aux_sym_308 (i : ι) (n : ℕ) : Y.E :=
  ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr i))^[n] (Y.kernel (.inr i) - ∑ j, auxDef_189 P i j • Y.kernel (.inl j))

def AuxNs447.mvpolyPowerSeriesSumDef {M : Type} [Fintype M] (p : M → ι) : PowerSeries (MvPolynomial M Y.E) :=
  aux_decl_96 (mvpolyCoeffSumDef_23 fun i g => ∑ j, auxDef_189 P (p i) j • Y.pd (.inl j) g)
    (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.aux_sym_308 (p i) 0))

structure AuxNs2209 : Type 1 where
  Λ : Type
  O : Λ → Subalgebra P.L Y.E
  pt : 𝓑.AuxNs73 ⊕ ι ↪ Λ
  inf : Λ
  aux_sym_7459 : ∀ p, pt p ≠ inf
  const : ∀ f, (∀ l, f ∈ O l) → ∃ c, algebraMap P.L Y.E c = f
  aux_sym_940 : ∀ j l, ∀ f ∈ O l, Y.pd j f ∈ O l
  fld_1873 : ∀ p l, l ≠ pt p → l ≠ inf → Y.kernel p ∈ O l
  fld_2741 : ∀ p, Y.kernel p - (Y.aux_sym_350 p)⁻¹ ∈ O (pt p)
  sum_fld_6 : ∀ r : 𝓑.AuxNs73 ⊕ ι →₀ P.L, (r.sum fun p c => c • Y.kernel p) ∈ O inf ↔ (r.sum fun p c => c • aux_sym_317 P p) = 0
  inf_split : ∀ (r : 𝓑.AuxNs73 ⊕ ι →₀ P.L) (h : Y.E), (∀ l, l ≠ inf → h ∈ O l) →
    (r.sum fun p c => c • Y.kernel p) + h ∈ O inf → ∃ c, algebraMap P.L Y.E c = h
  aux_sym_5695 : ∀ p, O (pt p) →ₐ[P.L] PowerSeries P.L
  fld_1275 : ∀ p, Y.aux_sym_350 p ≠ 0
  aux_sym_5673 : ∀ p, Y.aux_sym_350 p ∈ O (pt p)
  inv_mem : ∀ p p', p ≠ p' → (Y.aux_sym_350 p')⁻¹ ∈ O (pt p)
  aux_sym_6496 : ∀ p l, Y.y (𝓑.ω l) ∈ O (pt p)
  power_series_fld : ∀ p, aux_sym_5695 p ⟨_, aux_sym_5673 p⟩ = PowerSeries.X
  power_series_coeff_fld : ∀ p l n, PowerSeries.coeff n (aux_sym_5695 p ⟨_, aux_sym_6496 p l⟩) =
    ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l))
  div_mem : ∀ p f, PowerSeries.constantCoeff (aux_sym_5695 p f) = 0 → (f : Y.E) / Y.aux_sym_350 p ∈ O (pt p)

open Classical in
def AuxNs2209.coeff {Y : AuxNs447 P} (𝒪 : AuxNs2209 Y) (p : 𝓑.AuxNs73 ⊕ ι) (n : ℕ) (f : Y.E) : P.L :=
  if h : f ∈ 𝒪.O (𝒪.pt p) then PowerSeries.coeff n (𝒪.aux_sym_5695 p ⟨f, h⟩) else 0

def AuxNs447.auxDef_2833 (l : ι) (n : ℕ) (i : ι) : Y.E :=
  Y.aux_sym_308 l n - if l = i then (Y.aux_sym_350 (.inr i))⁻¹ ^ (n + 1) else 0

structure aux_sym_2892 (e : ℕ) where
  O : Subalgebra P.L Y.E
  mat : O →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L
  aux_sym_940 : ∀ j, ∀ f ∈ O, Y.pd j f ∈ O
  fld_2041 : ∀ j (f : O), mat ⟨_, aux_sym_940 j f f.2⟩ = (mat f).map (P.pd j)
  fld_1873 : ∀ p, Y.kernel p ∈ O
  fld_598 : ∀ p a b, mat ⟨_, fld_1873 p⟩ a b ∈ P.aux_sym_60 {p}
  trace_fld : ∀ p, (mat ⟨_, fld_1873 p⟩).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹

open Classical in
def aux_sym_2892.aux_decl_420 {Y : AuxNs447 P} {e : ℕ} (Φ : aux_sym_2892 Y e) (f : Y.E) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  if h : f ∈ Φ.O then Φ.mat ⟨f, h⟩ else 0

def AuxNs447.AuxNs562 {M : Type} [Fintype M] (p : M → ι) (κ : PowerSeries (MvPolynomial M P.L))
    (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)) : Prop :=
  (∀ l n, PowerSeries.X ^ (n + 1) ∣ γ l n) ∧ ∀ m β, (PowerSeries.coeff m (Y.mvpolyPowerSeriesSumDef p)).coeff β =
    algebraMap P.L Y.E ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ n ∈ range m, (PowerSeries.coeff m (γ l n)).coeff β • Y.aux_sym_308 (p l) n
end Defs

def aux_decl_606 : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (δ : Derivation ℚ R R),
  (∀ f g, aux_decl_96 δ (f + g) = aux_decl_96 δ f * aux_decl_96 δ g) ∧ (∀ f, δ f = 0 → aux_decl_96 δ f = powerSeriesDef_32 f) ∧
  (∀ f z m, δ z = f * z → z * PowerSeries.coeff m (aux_decl_96 δ f) = ((m.factorial : ℚ)⁻¹) • δ^[m] z) ∧
  ∀ (R₀ ι : Type) [CommRing R₀] [Algebra ℚ R₀] [Fintype ι] [DecidableEq ι] (δ₀ : Derivation ℚ R₀ R₀)
    (Φ : R →+* Matrix ι ι R₀), (∀ g, Φ (δ g) = (Φ g).map δ₀) → ∀ f,
      (Matrix.of fun a b => PowerSeries.mk fun m => Φ (PowerSeries.coeff m (aux_decl_96 δ f)) a b).det =
        aux_decl_96 δ₀ (Φ f).trace

def AuxNs6259 : Prop := ∀ (E M : Type) [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E),
  (∃ δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E), ∀ p, δ p = mvpolyCoeffSumDef_23 (fun i => D i) p) ∧
  ∀ (E' : Type) [CommRing E'] [Algebra ℚ E'] (D' : M → Derivation ℚ E' E') (φ : E →+* E'),
    (∀ i g, D' i (φ g) = φ (D i g)) → ∀ f m,
      PowerSeries.coeff m (aux_decl_96 (mvpolyCoeffSumDef_23 fun i => D' i) (MvPolynomial.map φ f)) =
        MvPolynomial.map φ (PowerSeries.coeff m (aux_decl_96 (mvpolyCoeffSumDef_23 fun i => D i) f))

def AuxNs5143 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K) (ι : Type)
  [DecidableEq ι] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P), Nonempty (AuxNs2209 Y)

def AuxNs6899 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K) (ι : Type)
  [DecidableEq ι] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P) (e : ℕ), Nonempty (aux_sym_2892 Y e)

def algHomFinsetCoeffDef_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)
  (ι : Type) [DecidableEq ι] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P) (𝒪 : AuxNs2209 Y),
    (∀ l n i, Y.auxDef_2833 l n i ∈ 𝒪.O (𝒪.pt (.inr i))) ∧
    (∀ l n v, v ∉ Set.range 𝒪.pt → Y.aux_sym_308 l n ∈ 𝒪.O v) ∧
    (∀ l j, Y.aux_sym_308 l 0 + auxDef_189 P l j • (Y.aux_sym_350 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ (I : Finset ι) (m : ℕ) (f : Y.E), (∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v) →
      (∀ j, Y.aux_sym_350 (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) → (∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i))) →
      (∀ i ∈ I, Y.aux_sym_350 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) → ∃ c : P.L, f = algebraMap P.L Y.E c +
        ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.aux_sym_350 (.inr i) ^ m * f) • Y.aux_sym_308 i n

def mvpolyPowerSeriesCoeffDef : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P) (𝒪 : AuxNs2209 Y) (p : M ↪ ι),
    (∀ m β v, (∀ j, v ≠ 𝒪.pt (.inl j)) → (∀ i, v ≠ 𝒪.pt (.inr (p i))) →
      (PowerSeries.coeff m (Y.mvpolyPowerSeriesSumDef p)).coeff β ∈ 𝒪.O v) ∧
    (∀ m β j, Y.aux_sym_350 (.inl j) * (PowerSeries.coeff m (Y.mvpolyPowerSeriesSumDef p)).coeff β ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ i, ∃ χ : PowerSeries (MvPolynomial M Y.E), (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      Y.mvpolyPowerSeriesSumDef p = powerSeriesDef_32 (MvPolynomial.X i * MvPolynomial.C (Y.aux_sym_350 (.inr (p i)))⁻¹) * χ

def mvpolyCoeffDef_6 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P) (𝒪 : AuxNs2209 Y) (p : M ↪ ι),
    ∃ κ γ χ, Y.AuxNs562 p κ γ ∧ PowerSeriesSumStruct MvPolynomial.X
      (fun l n i j => MvPolynomial.C (𝒪.coeff (.inr (p i)) j (Y.auxDef_2833 (p l) n (p i)))) κ γ χ

def mvpolyPowerSeriesMatrixDef_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P) (e : ℕ) (Φ : aux_sym_2892 Y e)
  (p : M ↪ ι) (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)),
    Y.AuxNs562 p κ γ → ∀ n : ℕ, PowerSeries.X ^ n ∣ PowerSeries.C (MvPolynomial.C (aux_decl_270 P e)) *
        (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n,
          γ l j • (Φ.aux_decl_420 (Y.aux_sym_308 (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a)).det -
      powerSeriesDef_32 (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) * mvpolyPowerSeriesDef P p (aux_decl_270 P e)

def coeffDef_40 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P)
  (p : M ↪ ι),
    (∀ 𝒪 : AuxNs2209 Y, ∃ Γ, ∀ S, FinsetStruct5 P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      𝒪.coeff (.inr (p i)) j (Y.auxDef_2833 (p l) n (p i)) ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3) ∧
    ∀ (e : ℕ) (Φ : aux_sym_2892 Y e), ∃ Γ, ∀ S, FinsetStruct5 P p Γ S → ∀ (l : M) (n : ℕ) a b,
      Φ.aux_decl_420 (Y.aux_sym_308 (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def AuxNs2053 : Prop := AuxNs6846 → aux_decl_606
def auxDef_5514 : Prop := kaehlerSubmoduleLinIndepDef_2 → derivationMatrixDetDef_22 → algHomFinsetCoeffDef_2
def AuxNs4349 : Prop := aux_decl_606 → AuxNs6259 → algHomFinsetCoeffDef_2 → mvpolyPowerSeriesCoeffDef
def auxDef_6443 : Prop := algHomFinsetCoeffDef_2 → mvpolyPowerSeriesCoeffDef → mvpolyCoeffDef_6
def AuxNs1482 : Prop := aux_decl_606 → AuxNs6259 → mvpolyPowerSeriesMatrixDef_2
def auxDef_1823 : Prop :=
  derivationLinIndepAlgHomDef → AuxNs5143 → AuxNs6899 → mvpolyCoeffDef_6 → mvpolyPowerSeriesMatrixDef_2 → coeffDef_40 → mvpolyPowerSeriesMatrixDef

end AuxNs3019.AuxNs6255
