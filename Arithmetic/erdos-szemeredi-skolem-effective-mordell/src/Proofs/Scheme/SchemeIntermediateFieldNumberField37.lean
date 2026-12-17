import Proofs.IntermediateField.IntermediateFieldNumberField4
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section
namespace aux_sym_5167.aux_sym_6953.aux_sym_8254
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open AuxNs4886 aux_sym_5167.aux_sym_6953.Dual Module

abbrev schemeDef_252 (R : Type) [CommRing R] : Type 1 := Grp (Over (Spec (.of R)))

abbrev aux_sym_125 {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) (G : schemeDef_252 R) : schemeDef_252 S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapGrp.obj G

def schemeDef_175 (R : Type) [CommRing R] (r : ℕ) : schemeDef_252 R :=
  .mk ((Spec (.of (AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of R)))

variable {k : Type} [Field k]

def IsTorus2 (T : schemeDef_252 k) : Prop :=
  ∃ r, Nonempty (aux_sym_125 (algebraMap k (AlgebraicClosure k)) T ≅ schemeDef_175 _ r)

def auxDef_9210 (G : schemeDef_252 k) : Prop := ∃ (T : schemeDef_252 k) (B : AuxNs6036 k) (i : T ⟶ G)
  (π : G ⟶ .mk B.toOver), IsTorus2 T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η

def schemeDef_65 (G : schemeDef_252 k) : Prop :=
  ∃ (G₀ : schemeDef_252 k) (j : G₀ ⟶ G), IsOpenImmersion j.hom.hom.left ∧ auxDef_9210 G₀

variable {R : Type} [CommRing R] [Algebra R k] {A : AuxNs6036 k}

def AuxNs3158 (𝒩 : AuxNs4412 A R) (_ : GrpObj (Over.mk 𝒩.hom)) : Prop :=
  ∃ φ : Grp.mk A.toOver ⟶ aux_sym_125 (algebraMap R k) (.mk (Over.mk 𝒩.hom)),
    φ.hom.hom.left ≫ pullback.fst _ _ = 𝒩.aux_sym_7162

def ringHomDef_76 (𝒩 : AuxNs4412 A R) : Prop := ∃ law : GrpObj (Over.mk 𝒩.hom), AuxNs3158 𝒩 law ∧
  ∀ (κ : Type) [Field κ] (e : R →+* κ), Function.Surjective e →
    schemeDef_65 (aux_sym_125 e (.mk (Over.mk 𝒩.hom)))

def aux_sym_5639 [NumberField k] (m : AuxNs1953 k A.auxDef_212 A.dim) : Set ℝ := {H |
  AuxNs50 k A.auxDef_212 fun L' K' _ _ _ _ _ => auxDef_3860 m (smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K')) H}

def numberFieldDef_118 [NumberField k] (m : AuxNs1953 k A.auxDef_212 A.dim) : ℝ := sInf (aux_sym_5639 m)

def AuxNs2576 : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : AuxNs6036 k)
  (𝒩 : AuxNs4412 A R), 𝒩.schemeAlgHomDef_3 → ∃! law, AuxNs3158 𝒩 law

def numberFieldDef_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AuxNs6036 K) (𝒩 : AuxNs4412 A (𝓞 K)),
  ringHomDef_76 𝒩 → AuxNs4104.auxDef_7089 𝒩

def intermediateFieldNumberFieldRingHomDef_2 : Prop := ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
  (A : AuxNs6036 K) (m : AuxNs1953 K A.auxDef_212 A.dim) (b : K →+* L) (A' : AuxNs6036 L)
  [Algebra A.auxDef_212 A'.auxDef_212], m.AuxNs315 →
  IsCompositumInternal b (algebraMap K _) (algebraMap L _) (algebraMap A.auxDef_212 A'.auxDef_212) →
    ∀ 𝒢 𝒩 : AuxNs4412 A' (𝓞 L), ringHomDef_76 𝒢 → 𝒩.schemeAlgHomDef_3 ∨ 𝒩 = 𝒢 →
      ∀ H, auxDef_3860 m (𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef L A'.auxDef_212)) H ↔ numberFieldDef_118 m ≤ H

def auxDef_7964 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  intermediateFieldNumberFieldFinrankDef_63 C fun _ _ _ _ m H => IsGLB (aux_sym_5639 m) (numberFieldDef_118 m) ∧ numberFieldDef_118 m ≤ H

def intermediateFieldNumberFieldFinrankDef_10 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),
  0 < g → a < g / 2 → ∃ (A : AuxNs6036 K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (m : AuxNs1953 K A.auxDef_212 A.dim), A.dim = g ∧ (∀ w ∉ S, A.algHomDef_122 w) ∧ m.AuxNs315 ∧
      a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) + C < numberFieldDef_118 m

def aux_sym_8238 : Prop := ∀ (k : Type) [Field k], (∀ r, auxDef_9210 (schemeDef_175 k r)) ∧
  ∀ B : AuxNs6036 k, auxDef_9210 (.mk B.toOver)

def AuxNs5070 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AuxNs6036 K)
  (𝒩 : AuxNs4412 A (𝓞 K)), A.dim = g ∧ 𝒩.schemeAlgHomDef_3 ∧ ringHomDef_76 𝒩

end aux_sym_5167.aux_sym_6953.aux_sym_8254
