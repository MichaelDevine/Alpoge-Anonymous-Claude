module
public import Proofs.Measure.MeasureMvpolyLinIndepDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct AuxNs60

def auxDef_11149 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (i : F.Open) (E : Fin g → F.fld_1262) (h : R), h ≠ 0 → F.den i * F.minor E ∣ h →
      ∃ π : AuxNs4935 F (aux_decl_45 K h), π.base = E

def auxDef_612 : Prop :=
  localizationAlgHomDef_4 → auxDef_5440 → measureLocalizationAlgHomDef → localizationSubmonoidDef → linearMapLocalizationAlgHomDef →
    finrankLocalizationAlgHomDef → localizationAlgHomSubmonoidDef_5 → mvpolyIdealAlgHomDef_3 → auxDef_11149

def algHomDef_129 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (k : Type) [Field k] (ρ : F.AuxNs353 k) (i : F.Open) (h : R) (L : Type) [Field L]
    [Algebra ρ.Red L] [IsFractionRing ρ.Red L] [Algebra (aux_decl_45 K h) L], h ≠ 0 → F.den i ∣ h →
    (∀ r, algebraMap (aux_decl_45 K h) L (algebraMap R _ r) = algebraMap ρ.Red L (ρ.red r)) →
      auxDef_12144 (aux_decl_45 K h) L F.coord

def auxDef_6654 : Prop := localizationAlgHomDef_4 → auxDef_5440 → algHomDef_129

def idealDef_21 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (i : F.Open), ∃ m : ℕ, F.den i ^ m ∈ Ideal.span (Set.range F.minor)

def auxDef_3225 : Prop := localizationAlgHomDef_4 → idealDef_21

def algHomDef_184 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (k : Type) [Field k] (ρ : F.AuxNs353 k) (L : Type) [Field L] [Algebra ρ.Red L]
    [IsFractionRing ρ.Red L] (z : L), (∀ i E, ρ.red (F.minor E) ≠ 0 → ∃ (n : ℕ) (w : ρ.Red),
      algebraMap ρ.Red L (ρ.red (F.den i * F.minor E)) ^ n * z = algebraMap ρ.Red L w) →
      ∃ w, algebraMap ρ.Red L w = z

def auxDef_1376 : Prop := idealDef_21 → algHomDef_184

def auxDef_13878 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : AuxNs4935 F B), auxDef_7052 F B T → ∃ 𝒟 : auxDef_12311 F B T, π.AuxNs1447 𝒟

def auxDef_11926 : Prop :=
  auxDef_13773 → auxDef_10788 → kaehlerAlgHomSumDef_3 → kaehlerMvpolyIdealDef → auxDef_13878

def auxDef_7090 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : AuxNs4935 F B) (𝒟 : auxDef_12311 F B T), auxDef_7052 F B T → π.AuxNs1447 𝒟 →
      ∃ μ : auxDef_5278 𝒟, π.algHomSumProdDef_2 μ

def auxDef_5216 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : AuxNs4935 F B) (𝒟 : auxDef_12311 F B T) (μ : auxDef_5278 𝒟), auxDef_7052 F B T →
    π.AuxNs1447 𝒟 → π.algHomSumProdDef_2 μ → μ.AuxStruct11

def auxDef_6955 : Prop := matrixDetAlgHomDef_2 → auxDef_5216

def algHomDef_43 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : AuxNs4935 F B) (𝒟 : auxDef_12311 F B T) (μ : auxDef_5278 𝒟),
    π.AuxNs1447 𝒟 → π.algHomSumProdDef_2 μ → ∀ (s : aux_sym_2433 B F.coord F.order)
      (z : 𝒟.aux_decl_58 F.order), (z : T ⊗[B] aux_sym_2624 B F.coord) =
        (1 : T) ⊗ₜ[B] linearMapDef_50 B F.coord F.origin F.order s → ∀ E j l,
      μ.form (E, j, l) (𝒟.linearMapDef_2 z) = algebraMap B T (π.form l
        ⟨_, π.fld_1200.aux_mem_lem_2168 F.aux_sym_9665 E j F.origin s.2⟩)

def auxDef_3900 : Prop := matrixDetAlgHomDef_2 → algHomDef_43

def auxDef_5317 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : AuxNs4935 F B) (𝒟 : auxDef_12311 F B T) (μ : auxDef_5278 𝒟), auxDef_7052 F B T →
    π.AuxNs1447 𝒟 → π.algHomSumProdDef_2 μ → μ.AuxNs506 F.rank

def auxDef_8661 : Prop := algHomDef_43 → auxDef_5317

def linIndepRingHomAlgHomDef : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : AuxNs4935 F B) (𝒟 : auxDef_12311 F B T) (μ : auxDef_5278 𝒟), auxDef_7052 F B T →
    π.AuxNs1447 𝒟 → π.algHomSumProdDef_2 μ → ∀ (A : Type) [Field A] (x : T →+* A),
      (F.aux_sym_8494 : A) ≠ 0 → (∃ e : 𝒟.aux_sym_7565 𝒟.origin →+* A, ∀ w, e (algebraMap _ _ w) = x w) ∧
        ∃ β : Fin F.rank → Fin F.order → F.fld_219,
          LinearIndependent A fun b => μ.aux_sym_77 x (𝒟.linearMapDef_2 (μ.func (β b)))

def auxDef_9251 : Prop := algHomDef_43 → auxDef_2388 → linIndepRingHomAlgHomDef

end aux_sym_5167.aux_sym_6953.AuxNs1443
