import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly65
import Proofs.Galois.GaloisIntermediateFieldNumberField14
import Proofs.MvPolynomial.MvpolyMatrixDet55

noncomputable section

open MvPolynomial NumberField Topology aux_sym_4033
open Filter hiding map

namespace aux_sym_7646

abbrev aux_sym_384 (s N : ℕ) : Type := Fin (s + 1) × Fin N

abbrev aux_sym_6570 (s N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (aux_sym_384 s N) A

abbrev AuxStruct7 (s N d : ℕ) : Type := ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin s × Fin N)) (s * d))

def finsetSumDef_19 (s N d : ℕ) : Finset (aux_sym_384 s N →₀ ℕ) :=
  (Finset.finsuppAntidiag Finset.univ ((s + 1) * d)).filter fun α => ∀ l, ∑ i, α (l, i) = d

section Defs
variable {s N p : ℕ} {A : Type} [CommRing A]

def aux_sym_6299 (g : Matrix (Fin N) (Fin N) A) (F : aux_sym_6570 s N A) : aux_sym_6570 s N A := aeval (fun q => ∑ j, C (g q.2 j) * X (q.1, j)) F

def mvpolyMatrixSumDef_6 (Y : Matrix (Fin N) (Fin N) A) (F : aux_sym_6570 s N A) : aux_sym_6570 s N A :=
  ∑ l, ∑ i, ∑ j, C (Y i j) * (X (l, j) * pderiv (l, i) F)

def derivationCoeffSumDef {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : aux_sym_6570 s N A) : aux_sym_6570 s N A :=
  ∑ α ∈ F.support, monomial α (D (F.coeff α))

def mvpolyRingHomCoeffDef (F : aux_sym_6570 s N A) : MvPolynomial (aux_sym_384 s N →₀ ℕ) ℤ →+* A := eval₂Hom (Int.castRingHom A) fun α => F.coeff α

def aux_decl_537 (I : Fin N × Fin N → aux_sym_384 s N →₀ ℕ) (F : aux_sym_6570 s N A) : Matrix (Fin N × Fin N) (Fin N × Fin N) A :=
  Matrix.of fun q r => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)

def auxDef_4469 (d : ℕ) (F : aux_sym_6570 s N A) : Prop := F.support ⊆ finsetSumDef_19 s N d

def aux_sym_6351 (d : ℕ) (F : aux_sym_6570 s N A) : AuxStruct7 s N d → aux_sym_123 N A := fun β =>
  (eval₂ (C.comp C) (fun q : aux_sym_384 s N => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1) F :
    MvPolynomial (Fin s × Fin N) (aux_sym_123 N A)).coeff β.1

def aux_sym_3187 (G : Fin (s + 1) → aux_sym_123 N A) : aux_sym_6570 s N A := (Matrix.of fun j l => rename (fun i => (l, i)) (G j)).det

def aux_sym_407 (d : ℕ) (F : aux_sym_6570 s N A) : Ideal (aux_sym_123 N A) := aux_decl_279 (gen (aux_sym_6351 d F))

def sumDef_192 {d : ℕ} (x : finsetSumDef_19 s N d → A) : aux_sym_6570 s N A := ∑ α : finsetSumDef_19 s N d, monomial α.1 (x α)

variable {K L : Type} [Field K] [Field L]

structure AuxNs2921 (n d a b : ℕ) (F : aux_sym_6570 s N L) : Prop where
  pos : 0 < d
  ne : F ≠ 0
  aux_sym_3079 : auxDef_4469 d F
  alt : ∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) F = Equiv.Perm.sign π • F
  rank : Module.finrank L (Submodule.span L (Set.range (aux_sym_6351 d F))) ≤ s + 1
  nice : submoduleDef_8 n d a b (aux_sym_6351 d F)
  trans : ∃ I, (aux_decl_537 I F).det ≠ 0

def AuxNs6688 (c d : ℕ) (O : ValuationSubring L) (F : aux_sym_6570 s N L) : Prop :=
  ∃ F₀ : aux_sym_6570 s N O, map O.subtype F₀ = F ∧ AuxNs257 c (aux_sym_6351 d F₀) ∧ ∃ I, IsUnit (aux_decl_537 I F₀).det

def auxDef_105 (c d : ℕ) (O : ValuationSubring K) (F : aux_sym_6570 s N K) : Prop :=
  ∃ (F' : aux_sym_6570 s N K) (g : GL (Fin N) (AlgebraicClosure K)), AuxNs6688 c d O F' ∧
    map (algebraMap K (AlgebraicClosure K)) F' = aux_sym_6299 g.val (map (algebraMap K (AlgebraicClosure K)) F)

def auxDef_33 (k : Type) [Field k] [Algebra k L] (O : ValuationSubring L) (F : aux_sym_6570 s N L) (g : GL (Fin N) L)
    (I : Fin N × Fin N → aux_sym_384 s N →₀ ℕ) : Prop := (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) ∧
  (∀ q, (aux_sym_6299 g.val F).coeff (I q) ∈ (algebraMap k L).range) ∧ O.valuation (aux_decl_537 I (aux_sym_6299 g.val F)).det = 1

def derivationMatrixDetDef_4 {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) :
    Prop := (∀ φ, 0 < W φ) ∧ ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ)
  (V : (Fin p → ℂ) → Matrix (Fin p) (Fin p) ℂ), IsOpen U → (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) →
  (∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (Pi.single j 1) = ∑ i, V y j i * Φ y (δ i a)) →
    ContinuousOn (fun y => W (Φ y)) U ∧ ∀ y ∈ U, ∃ c > (0 : ℝ), ∀ᶠ y' in 𝓝 y, ∀ v,
      complexAnalyticEventuallyDef_2 (fun t => W (Φ (y' + t • v))) 0 (c * ‖v‖ ^ 2)

def derivationRingHomAlgHomDef_9 {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : aux_sym_318 N (AuxStruct7 s N d)) (F : aux_sym_6570 s N A)
    (φ : A →ₐ[k] ℂ) (D : Derivation k A A) : complexDef_525 :=
  θ (aux_sym_10091 (φ : A →+* ℂ) (aux_sym_6351 d F)) (aux_sym_10091 (φ : A →+* ℂ) (aux_sym_6351 d (derivationCoeffSumDef D F)))

def aux_sym_18 {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : aux_sym_318 N (AuxStruct7 s N d))
    (δ : Fin p → Derivation k A A) (F : aux_sym_6570 s N A) (φ : A →ₐ[k] ℂ) : ℝ := matrixDetComplexDef_69 fun i => derivationRingHomAlgHomDef_9 d θ F φ (δ i)

def numberFieldFinrankAlgHomDef_33 (c M : ℕ) [NumberField K] (F : aux_sym_6570 s N K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
    ∀ α, AuxNs32 (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((aux_sym_6299 g.val (map (algebraMap K L) F)).coeff α)

end Defs

structure AuxNs5078 (s N c d : ℕ) where
  t : ℕ
  φ : Fin t → MvPolynomial (aux_sym_384 s N →₀ ℕ) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : aux_sym_6570 s N L), auxDef_4469 d F →
    (AuxNs6688 c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ l, O.valuation (mvpolyRingHomCoeffDef F (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (F : aux_sym_6570 s N ℂ) (R : ℝ), auxDef_4469 d F → 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    ∀ x ∈ aux_decl_194 (aux_sym_6351 d F), ‖x‖ = 1 → ∃ (ι : Fin c → AuxStruct7 s N d) (κ : Fin c → Fin N),
      ‖mvpolyRingHomCoeffDef F (φ l)‖ ≤ B * R ^ e * ‖eval x (aux_sym_14 (aux_sym_6351 d F) ι κ)‖

def auxDef_9113 : Prop := ∀ s N c d, Nonempty (AuxNs5078 s N c d)

def derivationMvpolyMatrixDef_5 : Prop := ∀ (s N : ℕ) (A : Type) [CommRing A] (F : aux_sym_6570 s N A), aux_sym_6299 1 F = F ∧
  (∀ g h, aux_sym_6299 h (aux_sym_6299 g F) = aux_sym_6299 (g * h) F) ∧ (∀ (a : A) g, aux_sym_6299 g (C a * F) = C a * aux_sym_6299 g F) ∧
  (∀ d, auxDef_4469 d F → (∀ g, auxDef_4469 d (aux_sym_6299 g F)) ∧ (∀ (a : A) g, aux_sym_6299 (a • g) F = C (a ^ ((s + 1) * d)) * aux_sym_6299 g F) ∧
    mvpolyMatrixSumDef_6 1 F = C (((s + 1) * d : ℕ) : A) * F ∧ sumDef_192 (fun α : finsetSumDef_19 s N d => F.coeff α.1) = F) ∧
  (∀ d (x : finsetSumDef_19 s N d → A), auxDef_4469 d (sumDef_192 x) ∧ ∀ α, (sumDef_192 x).coeff α.1 = x α) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), (∀ g, map f (aux_sym_6299 g F) = aux_sym_6299 (g.map f) (map f F)) ∧
    (∀ Y, map f (mvpolyMatrixSumDef_6 Y F) = mvpolyMatrixSumDef_6 (Y.map f) (map f F)) ∧ (∀ I, aux_decl_537 I (map f F) = (aux_decl_537 I F).map f) ∧
    (∀ φ, mvpolyRingHomCoeffDef (map f F) φ = f (mvpolyRingHomCoeffDef F φ)) ∧ ∀ d, auxDef_4469 d F → auxDef_4469 d (map f F)) ∧
  (∀ Y I q, (mvpolyMatrixSumDef_6 Y F).coeff (I q) = ∑ r, aux_decl_537 I F q r * Y r.1 r.2) ∧
  (∀ (g : GL (Fin N) A) Y, mvpolyMatrixSumDef_6 Y (aux_sym_6299 g.val F) = aux_sym_6299 g.val (mvpolyMatrixSumDef_6 (g.val * Y * (g⁻¹).val) F)) ∧
  (∀ (S : Subring A) (g : Matrix (Fin N) (Fin N) A), (∀ α, F.coeff α ∈ S) → (∀ i j, g i j ∈ S) →
    ∀ α, (aux_sym_6299 g F).coeff α ∈ S) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A), (∀ α, (derivationCoeffSumDef D F).coeff α = D (F.coeff α)) ∧
    (∀ d, auxDef_4469 d F → auxDef_4469 d (derivationCoeffSumDef D F)) ∧ (∀ g : Matrix (Fin N) (Fin N) A, derivationCoeffSumDef D (aux_sym_6299 g F) =
      aux_sym_6299 g (derivationCoeffSumDef D F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * aux_sym_6299 g (pderiv (l, i) F))) ∧
    ∀ g : GL (Fin N) A, derivationCoeffSumDef D (aux_sym_6299 g.val F) = aux_sym_6299 g.val (derivationCoeffSumDef D F) + mvpolyMatrixSumDef_6 ((g⁻¹).val * g.val.map D) (aux_sym_6299 g.val F)

def submoduleCoeffDef_2 : Prop := ∀ (s N d : ℕ), (∃ e : AuxStruct7 s N d → (Fin N →₀ ℕ) → aux_sym_384 s N →₀ ℕ,
    (∀ γ ∈ finsetSumDef_19 s N d, ∃ β α, e β α = γ) ∧
    ∀ (A : Type) [CommRing A] (F : aux_sym_6570 s N A) β α, (aux_sym_6351 d F β).coeff α = F.coeff (e β α)) ∧
  ∀ (A : Type) [CommRing A] (F : aux_sym_6570 s N A), auxDef_4469 d F → (∀ β, (aux_sym_6351 d F β).IsHomogeneous d) ∧
    (∀ g : GL (Fin N) A, Submodule.span A (Set.range (aux_sym_6351 d (aux_sym_6299 g.val F))) =
      Submodule.span A (Set.range fun β => subst g.val (aux_sym_6351 d F β))) ∧
    ∀ Y β, aux_sym_6351 d (mvpolyMatrixSumDef_6 Y F) β - aux_sym_47 Y (aux_sym_6351 d F β) ∈ Submodule.span A (Set.range (aux_sym_6351 d F))

def derivationMatrixDetDef_13 : Prop := ∀ (s N d : ℕ) (A : Type) [CommRing A] (G : Fin (s + 1) → aux_sym_123 N A), (∀ j, (G j).IsHomogeneous d) →
  auxDef_4469 d (aux_sym_3187 G) ∧ (∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) (aux_sym_3187 G) = Equiv.Perm.sign π • aux_sym_3187 G) ∧
  (∀ β, aux_sym_6351 d (aux_sym_3187 G) β ∈ Submodule.span A (Set.range G)) ∧
  (∀ α j, (aux_sym_3187 G).coeff α • G j ∈ Submodule.span A (Set.range (aux_sym_6351 d (aux_sym_3187 G)))) ∧
  (∀ α : Fin (s + 1) → Fin N →₀ ℕ, ∃ γ, (aux_sym_3187 G).coeff γ = (Matrix.of fun j l => (G j).coeff (α l)).det) ∧
  (∀ M : Matrix (Fin (s + 1)) (Fin (s + 1)) A, aux_sym_3187 (fun j => ∑ i, M j i • G i) = C M.det * aux_sym_3187 G) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), map f (aux_sym_3187 G) = aux_sym_3187 (aux_sym_10091 f G)) ∧
  (∀ Y, mvpolyMatrixSumDef_6 Y (aux_sym_3187 G) = ∑ j, aux_sym_3187 (Function.update G j (aux_sym_47 Y (G j)))) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A),
    derivationCoeffSumDef D (aux_sym_3187 G) = ∑ j, aux_sym_3187 (Function.update G j (aux_decl_520 D (G j)))

def auxDef_2363 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : aux_sym_6570 s N L), AuxNs2921 n d a b F →
  ∃ G : Fin (s + 1) → aux_sym_123 N L, F = aux_sym_3187 G ∧ ∀ f, f ∈ Submodule.span L (Set.range G) ↔ f ∈ aux_sym_407 d F ∧ f.IsHomogeneous d

def ringHomDef_35 : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : aux_sym_6570 s N K),
  (AuxNs2921 n d a b F → (∀ g : GL (Fin N) K, AuxNs2921 n d a b (aux_sym_6299 g.val F) ∧ aux_sym_407 d (aux_sym_6299 g.val F) = move g (aux_sym_407 d F)) ∧
    (∀ u : Kˣ, AuxNs2921 n d a b (C (u : K) * F) ∧ aux_sym_407 d (C (u : K) * F) = aux_sym_407 d F) ∧ AuxNs6688 (N - (n + 1)) d ⊤ F) ∧
  ∀ (L : Type) [Field L] (φ : K →+* L), AuxNs2921 n d a b (map φ F) ↔ AuxNs2921 n d a b F

def algHomDef_56 : Prop := ∀ (s N n d a b : ℕ) (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] (F : aux_sym_6570 s N A), auxDef_4469 d F →
    ringHomDef_177 A fun _ _ φ => AuxNs2921 n d a b (map φ F) → AuxNs2921 n d a b (map (algebraMap A E) F)

def auxDef_4491 : Prop := ∀ (s N c d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : aux_sym_6570 s N L) (g : GL (Fin N) L),
  auxDef_4469 d F → (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → AuxNs6688 c d O F → AuxNs6688 c d O (aux_sym_6299 g.val F)

def AuxNs332 : Prop := ∀ (s N n d a b : ℕ) (k E : Type) [Field k] [Field E] [CharZero E] [Algebra k E] (F : aux_sym_6570 s N E)
  (D : Derivation k E E), AuxNs2921 n d a b F → aux_sym_57 (aux_sym_6351 d F) (aux_sym_6351 d (derivationCoeffSumDef D F)) → ∃ Y, derivationCoeffSumDef D F = mvpolyMatrixSumDef_6 Y F

def auxDef_3702 : Prop := ∀ (s N c d : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (F : aux_sym_6570 s N L), Over k O → AuxNs6688 c d O F → ∃ g I, auxDef_33 k O F g I

def auxDef_13762 : Prop := ∀ (s N : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (F : aux_sym_6570 s N L) (g : GL (Fin N) L) (I : Fin N × Fin N → aux_sym_384 s N →₀ ℕ), auxDef_33 k O F g I →
  (∀ α, F.coeff α ∈ O) → (∀ α, ∃ c : (aux_sym_384 s N →₀ ℕ) → L, (∀ β, c β ∈ O) ∧ ∀ D : Derivation k L L,
      D ((aux_sym_6299 g.val F).coeff α) = ∑ β ∈ F.support, c β * D (F.coeff β)) ∧
    (∀ D : Derivation k L L, derivationCoeffSumDef D F = 0 → ∀ i j, D (g.val i j) = 0) ∧
    ∀ (D : Derivation k L L) Y, derivationCoeffSumDef D (aux_sym_6299 g.val F) = mvpolyMatrixSumDef_6 Y (aux_sym_6299 g.val F) → derivationCoeffSumDef D (aux_sym_6299 g.val F) = 0

def Base : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : aux_sym_6570 s N K),
  AuxNs6688 c d ⊤ (map (algebraMap K (AlgebraicClosure K)) F) →
  ∃ (p : ℕ) (τ : Fin p → K) (g : GL (Fin N) (AlgebraicClosure K)) (I : Fin N × Fin N → aux_sym_384 s N →₀ ℕ),
    AlgebraicIndependent k τ ∧ auxDef_33 k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) g I ∧
      ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ a, D (algebraMap K _ (τ a)) = 0) ↔
        derivationCoeffSumDef D (aux_sym_6299 g.val (map (algebraMap K (AlgebraicClosure K)) F)) = 0

def derivationAlgHomCoeffDef : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : aux_sym_6570 s N K)
  (𝒯 : Set (Set K)), auxDef_4469 d F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → auxDef_105 c d O F) →
    ∃ (q : ℕ) (g : Fin q → GL (Fin N) (AlgebraicClosure K)),
      (∀ j, ∃ I, auxDef_33 k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) (g j) I) ∧
      ∀ O : ValuationSubring (AlgebraicClosure K), Over k O → (∃ T ∈ 𝒯, T ⊆ O.comap (algebraMap K _)) → ∃ j,
        AuxNs6688 c d O (aux_sym_6299 (g j).val (map (algebraMap K (AlgebraicClosure K)) F)) ∧
        ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O.comap (algebraMap K _)).valuation (z i) = 1) ∧
          ∀ α, ∃ c : Fin q' → AlgebraicClosure K, (∀ i, c i ∈ O) ∧
            ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K),
              D ((aux_sym_6299 (g j).val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α) =
                ∑ i, c i * (D (algebraMap K _ (z i)) / algebraMap K _ (z i))

end aux_sym_7646
