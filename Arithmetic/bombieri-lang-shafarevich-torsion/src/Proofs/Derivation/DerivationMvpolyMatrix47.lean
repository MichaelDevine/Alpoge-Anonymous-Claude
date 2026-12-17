module
public import Proofs.Derivation.DerivationMvpolyPolyDefs2
public import Proofs.MvPolynomial.MvpolyLinIndepIdealDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2540

open MvPolynomial AuxNs60 Matrix aux_sym_5167.AuxNs256 AuxNs1443

def algHomDef_139 {R K E : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
    {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : AuxNs4935 F B) (ι : E → F.fld_1262) (e : E)
    (a : Fin g) : B :=
  algebraMap R B (F.minor (Function.update π.base a (ι e))) * Ring.inverse (π.aux_sym_257 a)

def matrixDetAlgHomDef_4 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] (π : AuxNs4935 F B), 0 < g → ∀ I : Fin g → F.fld_1262,
      (Matrix.of fun i a => algHomDef_139 π id (I i) a).det = algebraMap R B (F.minor I)

def derivationAlgHomDef_8 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : AuxNs4935 F B) (f : F.Frame)
    (i : F.Member) (d : Derivation ℤ K K), algebraMap R K (F.jacobian f) ≠ 0 →
    (∀ j, d (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) →
      ∀ b : B, d (algebraMap B K b) = algebraMap B K ((π.aux_sym_9004 f).part i b)

def auxDef_7631 : Prop :=
  ∀ (R K E Θ : Type) [CommRing R] [Field K] [Algebra R K] [Fintype Θ] (g : ℕ)
    (F : AuxNs4083 R K g) (ι : E → F.fld_1262) (Λ : AuxNs4832 R E Θ g) (k : Type) [Field k]
    (ρ : F.AuxNs353 k) (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : AuxNs6725 ρ h T), 0 < g → h ≠ 0 → (∃ o, F.den o ∣ h) → derivationMatrixAlgHomDef_3 F ι Λ →
      ∃ c : DerivationMatrixDetStruct2 P.aux_decl_200 Λ, c.η = algHomDef_139 P.patch ι

def auxDef_7155 : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (ι : E → F.fld_1262) (k : Type) [Field k] (ρ : F.AuxNs353 k) (h h' : R) (T T' : Type)
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : AuxNs6725 ρ h T)
    (P' : AuxNs6725 ρ h' T') (φ : P.aux_decl_200.alg_hom_aux P'.aux_decl_200) (e : E),
      φ.matrix *ᵥ (fun i => φ.aux_sym_9295 (P.aux_decl_200.aux_sym_3970.base (algHomDef_139 P.patch ι e i))) =
        fun i => P'.aux_decl_200.aux_sym_3970.base (algHomDef_139 P'.patch ι e i)

def localizationDef_8 : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (ι : E → F.fld_1262) (k : Type) [Field k] (ρ : F.AuxNs353 k) (h : R)
    (P : AuxNs6725 ρ h (FractionRing ρ.Red)) (Γ : P.aux_decl_200.aux_sym_3970.RingHomAlgHomIUnionStruct),
    (letI := P.algebra; algHomDef_148 (𝒟 := P.aux_sym_3970) Γ) → F.fld_2171 = 1 →
    ∀ (t : kˣ) (φ : P.aux_decl_200.AuxNs6431 Γ t) (e : E),
      φ.matrix *ᵥ (fun i => φ.aux_sym_9295 (P.aux_decl_200.aux_sym_3970.base (algHomDef_139 P.patch ι e i))) =
        fun i => (t : k) • P.aux_decl_200.aux_sym_3970.base (algHomDef_139 P.patch ι e i)

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2540
