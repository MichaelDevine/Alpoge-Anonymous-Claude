import Proofs.NumberField.NumberFieldMvpolyFinrankDefs4
import Proofs.MvPolynomial.MvpolyMatrixDet56

noncomputable section

open MvPolynomial IsLocalRing aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E aux_sym_7646.SmoothCaseInternal

namespace aux_sym_7646.W

def AuxNs263 : Prop := ∀ (N n : ℕ) (A : Type) [CommRing A] (I : Ideal (aux_sym_123 N A)),
  (∀ d a b, AuxNs6188 n d a b I → aux_decl_873 n I ∧ (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ∧
    ∀ D, d ≤ D → AuxNs6188 n D a b I) ∧ (aux_decl_873 n I → (∀ g : GL (Fin N) A, aux_decl_873 n (move g I)) ∧
      (∀ (B : Type) [CommRing B] (ψ : A →+* B), aux_decl_873 n (I.map (map ψ))) ∧ (Nontrivial A → n + 1 ≤ N))

def mvpolyPolyAevalDef_4 : Prop := aux_sym_7783 fun σ D => ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L]
  (G : Fin c → aux_sym_123 c F) (x : Fin c → L) (t : aux_sym_123 c F), (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) →
  aeval x (aux_sym_14 G id id) ≠ 0 → t.totalDegree ≤ 1 →
    ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0

def AuxNs1551 : Prop := ∀ (N c D : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (O : ValuationSubring K) (ξ : Fin N → L) (κ : Fin c → Fin N) (I : Ideal (aux_sym_123 N O)) (t : Fin N → O)
  (x : Fin N → ResidueField O) (χ : Polynomial (IntermediateField.adjoin K (ξ '' (Set.range κ)ᶜ))),
  (∀ f, f ∈ I ↔ aeval ξ (map O.subtype f) = 0) → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (AlgebraicIndependent K fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Subring.closure (algebraMap K L '' O ∪ ξ '' (Set.range κ)ᶜ)) (ξ i)) → χ ≠ 0 → χ.natDegree ≤ D →
  Polynomial.aeval (∑ i, (t i : K) • ξ i) χ = 0 →
  (∀ (k : Type) [Field k] (φ : ResidueField O →+* k) (z : Fin N → k), (∀ f ∈ I, eval₂ (φ.comp (residue O)) z f = 0) →
    (∀ i ∉ Set.range κ, z i = φ (x i)) → ∑ i, φ (residue O (t i)) * (z i - φ (x i)) = 0 → z = φ ∘ x) →
    ∃ f ∈ I, ∃ m ≤ D, f.IsHomogeneous m ∧ ((∃ g ∈ I, eval₂ (residue O) x g ≠ 0) → eval₂ (residue O) x f ≠ 0) ∧
      ∀ G : Fin c → aux_sym_123 N O, (∀ j, G j ∈ I) → (∀ g ∈ I, eval₂ (residue O) x g = 0) →
        eval₂ (residue O) x (aux_sym_14 G id κ) ≠ 0 →
          ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * residue O (t (κ j))

def auxDef_171 : Prop := ∀ (N n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (I : Ideal (aux_sym_123 N k))
  (w : Fin (n + 1) → Fin N → k), aux_decl_873 n I → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → LinearIndependent k w →
  ∃ (g : GL (Fin N) k) (κ : Fin (N - (n + 1)) → Fin N), κ.Injective ∧
    (∀ (K : Type) [Field K] (φ : k →+* K) x, aux_sym_7508 (move g I) φ x → ∃ i ∉ Set.range κ, x i ≠ 0) ∧
      ∀ v : Fin N → k, g.val.mulVec v ∈ Submodule.span k (Set.range w) → (∀ i ∉ Set.range κ, v i = 0) → v = 0

def AuxNs427 : Prop := ∀ (N : ℕ) (A B : Type) [CommRing A] [IsLocalRing A] [CommRing B] (ι : A →+* B) (I : Ideal (aux_sym_123 N A))
  (S : Set (Fin N)) (ξ : Fin N → B), (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → (∀ f ∈ I, eval₂ ι ξ f = 0) →
  (∀ (k : Type) [Field k] (φ : ResidueField A →+* k) x, aux_sym_7508 I (φ.comp (residue A)) x → ∃ i ∈ S, x i ≠ 0) →
    ∀ i, IsIntegral (Subring.closure (Set.range ι ∪ ξ '' S)) (ξ i)

def idealComapDef_7 (Q : ∀ (h_step_52147 N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (aux_sym_123 N O)), Prop) : Prop :=
  aux_sym_7783 fun σ D => σ ≤ D ∧ ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (aux_sym_123 N K)),
    N + d ≤ σ → AuxNs6188 n d a b I → aux_decl_873 n (I.comap (map O.subtype)) → Q D N n K O (I.comap (map O.subtype))

def evalDef_30 : Prop := idealComapDef_7 fun D N n K _ O J => IsAlgClosed K → ∀ x : Fin N → ResidueField O, x ≠ 0 →
  (∀ f ∈ J, f.IsHomogeneous D → eval₂ (residue O) x f = 0) → aux_sym_7508 J (residue O) x ∧ ∃ (G : Fin (N - (n + 1)) → aux_sym_123 N O)
    (κ : _), (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (aux_sym_14 G id κ) ≠ 0

def submoduleRingHomDef_4 : Prop := idealComapDef_7 fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → aux_sym_123 N O), IsDiscreteValuationRing O →
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) →
    AuxNs257 (N - (n + 1)) G ∧ ∀ (k : Type) [Field k] (φ : O →+* k) x, aux_sym_7508 (gen G) φ x → aux_sym_7508 J φ x

def idealDef_31 : Prop := ∀ (N c : ℕ) (A k : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field k]
  (φ : A →+* k) (G : Fin c → aux_sym_123 N A) (κ : Fin c → Fin N) (x : Fin N → k), (∀ j, eval₂ φ x (G j) = 0) →
  eval₂ φ x (aux_sym_14 G id κ) ≠ 0 → ∃ P : Ideal (aux_sym_123 N A), P.IsPrime ∧ (∀ u, C u ∈ P → u = 0) ∧
    ∀ f, f ∈ P ↔ ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen G

def idealComapDef_4 (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (aux_sym_123 N O)), Prop) :
    Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (aux_sym_123 N K)),
  IsDiscreteValuationRing O → AuxNs6188 n d a b I → aux_decl_873 n (I.comap (map O.subtype)) →
    Q N n d a b K O (I.comap (map O.subtype))

def AuxNs200 : Prop := idealComapDef_4 fun N n _ _ _ _ _ O J => ∀ (q : ℕ) (G : Fin q → aux_sym_123 N O), (∀ j, G j ∈ J) →
  AuxNs257 (N - (n + 1)) G → (∀ (k : Type) [Field k] (φ : O →+* k) x, aux_sym_7508 (gen G) φ x → aux_sym_7508 J φ x) →
    ringHomEvalDef_3 (N - (n + 1)) G ∧ aux_decl_279 (gen G) = J

def Order : Prop := idealComapDef_4 fun N _ _ _ _ _ _ O J => ∀ π : O, Irreducible π → J.IsPrime ∧ Flat J ∧
  (aux_decl_279 (J ⊔ Ideal.span {C π})).IsPrime ∧ ∀ l, X l ∉ aux_decl_279 (J ⊔ Ideal.span {C π}) ∧ ∀ (f : aux_sym_123 N O) (m : ℕ), f ∉ J →
    f.IsHomogeneous m → ∃ (k e : ℕ) (f₀ : aux_sym_123 N O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ aux_decl_279 (J ⊔ Ideal.span {C π}) ∧
      X l ^ e * f - C π ^ k * f₀ ∈ J

def AuxNs321 : Prop := idealComapDef_4 fun N n d a b _ _ O J => ∀ (q : ℕ) (G : Fin q → aux_sym_123 N O),
  (∀ j, (G j).IsHomogeneous d) → n + 1 ≤ N → ringHomEvalDef_3 (N - (n + 1)) G → aux_decl_279 (gen G) = J → ∃ e γ, AuxNs3658 n a b e J γ

def idealDef_22 : Prop := aux_sym_7783 fun σ D => ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (aux_sym_123 N K)), N + d ≤ σ →
  AuxNs6188 n d a b I → AuxNs6188 n D a b I ∧ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → mvpolyIdealComapDef n O I →
    AuxNs919 n D a b O I

def aux_sym_8946 : Prop := (AuxNs954.AuxNs219 → SmoothCaseInternal.AuxNs219) ∧ (AuxNs954.auxDef_10070 → SmoothCaseInternal.auxDef_10070)

structure AuxStruct111 : Prop where
  aux_sym_8186 : AuxStruct3 → computableDef_20 → AuxNs263
  degBound : AuxStruct3 → computableDef_20 → mvpolyPolyAevalDef_4
  aux_sym_10260 : AuxStruct3 → computableDef_20 → AuxNs1551
  position : AuxStruct3 → computableDef_20 → idealRingHomAevalDef_2 → auxDef_171
  aux_sym_6678 : AuxStruct3 → computableDef_20 → AuxNs427
  fld_1367 : AuxStruct3 → computableDef_20 → AuxNs263 → mvpolyPolyAevalDef_4 → AuxNs1551 → auxDef_171 → AuxNs427 → evalDef_30
  fld_1881 : AuxStruct3 → computableDef_20 → AuxNs263 → evalDef_30 → submoduleRingHomDef_4
  fld_946 : AuxStruct3 → computableDef_20 → idealDef_31
  cut : AuxStruct3 → computableDef_20 → AuxNs263 → idealDef_31 → AuxNs200
  order : AuxStruct3 → computableDef_20 → Order
  generator : AuxStruct3 → computableDef_20 → localRingRingHomEvalDef → Order → AuxNs321
  fld_2042 : AuxStruct3 → computableDef_20 → AuxNs263 → submoduleRingHomDef_4 → AuxNs200 → AuxNs321 → idealDef_22
  aux_sym_1114 : AuxStruct3 → computableDef_20 → computableDef_113 → idealDef_22 → aux_sym_8946

theorem aux_lem_28438 (o : AuxStruct3) (e : computableDef_20) (q : AuxStruct111) (h_step_11862 : idealRingHomAevalDef_2) (h_step_47495 : localRingRingHomEvalDef)
    (h_step_9123 : computableDef_113) : aux_sym_8946 :=
  have h_step_4500 := q.aux_sym_8186 o e
  have h_step_20765 := q.degBound o e
  have h_step_38254 := q.aux_sym_10260 o e
  have h_step_2642 := q.position o e h_step_11862
  have h_step_32723 := q.aux_sym_6678 o e
  have h_step_55227 := q.fld_1367 o e h_step_4500 h_step_20765 h_step_38254 h_step_2642 h_step_32723
  have h_step_21431 := q.fld_1881 o e h_step_4500 h_step_55227
  have h_step_44756 := q.fld_946 o e
  have h_step_5210 := q.cut o e h_step_4500 h_step_44756
  have h_step_32991 := q.order o e
  have h_step_39994 := q.generator o e h_step_47495 h_step_32991
  have h_step_16112 := q.fld_2042 o e h_step_4500 h_step_21431 h_step_5210 h_step_39994
  have h_step_30949 := q.aux_sym_1114 o e h_step_9123 h_step_16112
  h_step_30949

end aux_sym_7646.W
