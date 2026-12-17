import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace7
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal9

noncomputable section

open MvPolynomial IsLocalRing aux_sym_4033 IntermediateField aux_sym_7646.B aux_sym_7646.SmoothCaseInternal

namespace aux_sym_7646.D

def aux_sym_2069 {N : ℕ} {A : Type} [CommRing A] [IsLocalRing A] (J : Ideal (aux_sym_123 N A)) : Ideal (aux_sym_123 N A) :=
  (aux_decl_279 (J.map (map (residue A)))).comap (map (residue A))

def idealComapDef_3 (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (aux_sym_123 N K))
    (_ : Ideal (aux_sym_123 N O)), Prop) : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K)
  (I : Ideal (aux_sym_123 N K)), AuxNs6188 n d a b I → aux_decl_873 n (I.comap (map O.subtype)) → Q N n d a b K O I (I.comap (map O.subtype))

def submoduleIdealCardDef : Prop := ∀ (N m : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (I : Ideal (aux_sym_123 N K)),
  (∃ G : Fin (finsetDef_141 N m).card → aux_sym_123 N O, ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous m) ∧
    ∀ f : aux_sym_123 N K, f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : aux_sym_123 N O), f₀.IsHomogeneous m ∧ f - C c * map O.subtype f₀ ∈ I ∧
      ∀ g : aux_sym_123 N O, map O.subtype g ∈ I → g.IsHomogeneous m → map (residue O) g ≠ map (residue O) f₀

def auxDef_193 : Prop := idealComapDef_3 fun N _ _ _ _ K _ O I J => I.IsPrime ∧ (aux_sym_2069 J).IsPrime ∧ (∀ l, X l ∉ aux_sym_2069 J) ∧ ∃ e,
  ∀ (f : aux_sym_123 N K) (m : ℕ), e ≤ m → f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : aux_sym_123 N O), f₀.IsHomogeneous m ∧
    f₀ ∉ aux_sym_2069 J ∧ f - C c * map O.subtype f₀ ∈ I

def auxDef_210 : Prop := ∀ (N : ℕ) (A k : Type) [CommRing A] [IsLocalRing A] [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 →
  ∃ (k' : Type) (_ : Field k') (φ' : ResidueField A →+* k') (x' : Fin N → k'), x' ≠ 0 ∧ ∀ (f : aux_sym_123 N A) (m : ℕ),
    f.IsHomogeneous m → eval₂ φ x f = 0 → eval₂ (φ'.comp (residue A)) x' f = 0

def submoduleRingHomDef_3 : Prop := W.idealComapDef_7 fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → aux_sym_123 N O),
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) → AuxNs257 (N - (n + 1)) G ∧
    ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) x, aux_sym_7508 (gen G) (φ.comp (residue O)) x → aux_sym_7508 J (φ.comp (residue O)) x

def idealRingHomDef_19 : Prop := ∀ (N n : ℕ) (k J : Type) [Field k] [Fintype J] (I : Ideal (aux_sym_123 N k)) (G : J → aux_sym_123 N k), aux_decl_873 n I →
  (∀ j, G j ∈ I) → AuxNs257 (N - (n + 1)) G → (∀ (k' : Type) [Field k'] (φ : k →+* k') x, aux_sym_7508 (gen G) φ x → aux_sym_7508 I φ x) →
    ringHomEvalDef_3 (N - (n + 1)) G ∧ aux_decl_279 (gen G) = aux_decl_279 I

def auxDef_3958 : Prop := idealComapDef_3 fun N _ _ _ _ _ _ O _ J => ∀ (q D : ℕ) (G : Fin q → aux_sym_123 N O),
  (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) → aux_decl_279 (gen (aux_sym_10091 (residue O) G)) = aux_decl_279 (J.map (map (residue O))) → aux_decl_279 (gen G) = J

def auxDef_2988 : Prop := idealComapDef_3 fun N n d a b _ _ O _ J => ∀ (q : ℕ) (G : Fin q → aux_sym_123 N O),
  (∀ j, (G j).IsHomogeneous d) → AuxNs257 (N - (n + 1)) G → aux_decl_279 (gen G) = J → ∃ e γ, AuxNs3658 n a b e J γ

def idealDef_35 : Prop := ∀ N d : ℕ, ∃ D, ∀ (n a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (aux_sym_123 N K)),
  AuxNs6188 n d a b I → AuxNs6188 n D a b I ∧ ∀ O : ValuationSubring K, mvpolyIdealComapDef n O I → AuxNs919 n D a b O I

def mvpolyMatrixDef_18 : Prop := ∀ s N c d : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (finsetSumDef_19 s N d) ℚ)
  (a : finsetSumDef_19 s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ finsetSumDef_19 s N d) ℚ), MvpolyEvalStruct2 a ψ (aux_sym_10739 N 1) ∧
    ∀ (K : Type) [Field K] [CharZero K] (y : finsetSumDef_19 s N d → K), (∀ O, aux_sym_8606 ψ O y ↔ AuxNs6688 c d O (sumDef_192 y)) ∧ ∀ γ,
      sumDef_192 (aux_sym_8472 a γ y) = C (γ (.inr (0, 0))) * aux_sym_6299 (Matrix.of fun i j => γ (.inl (i, j))) (sumDef_192 y)

def mvpolyAlgHomFinsetDef_6 : Prop := ∀ (s N d p : ℕ) (E : Type) [Field E] [CharZero E] (x : finsetSumDef_19 s N d → E) (τ : Fin p → E)
  (g : GL (Fin N) (AlgebraicClosure E)) (u₀ : MvPolynomial (finsetSumDef_19 s N d) ℚ) (w : Fin p → MvPolynomial (finsetSumDef_19 s N d) ℚ),
  adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, AuxNs1402 (algebraMap E (AlgebraicClosure E) ∘ τ) ((aux_sym_6299 g.val (map (algebraMap E _) (sumDef_192 x))).coeff α)) →
    ∃ u : MvPolynomial (finsetSumDef_19 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
      ∃ c : Finset (aux_sym_6570 s N Ω), ∀ y, AuxNs4126 x y → aeval y (u * u₀) ≠ 0 → (∀ a, v a = aeval y (w a) / aeval y u₀) →
        ∃ h : GL (Fin N) Ω, aux_sym_6299 h.val (sumDef_192 y) ∈ c

def mvpolyAlgHomCoeffDef (a b : ℕ) : Prop := ∀ (s N n d t : ℕ) (E : Type) [Field E] [CharZero E] (x : finsetSumDef_19 s N d → E)
  (ψ : Fin t → MvPolynomial (finsetSumDef_19 s N d) ℚ), adjoin ℚ (Set.range x) = ⊤ → AuxNs2921 n d a b (sumDef_192 x) →
  (∀ O, aux_sym_8606 ψ O x → AuxNs6688 (N - (n + 1)) d O (sumDef_192 x)) → ∃ (p : ℕ) (τ : Fin p → E) (g : GL (Fin N) (AlgebraicClosure E)),
    numberFieldPlaceFinrankDef_76 x ψ τ ∧
      ∀ α, AuxNs1402 (algebraMap E (AlgebraicClosure E) ∘ τ) ((aux_sym_6299 g.val (map (algebraMap E _) (sumDef_192 x))).coeff α)

def finsetDef_425 {s N : ℕ} {K : Type} [Field K] (n d a b : ℕ) (T : Finset K) (F : aux_sym_6570 s N K) : Prop := AuxNs2921 n d a b F ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ (u : Kˣ) (g : GL (Fin N) K), comapDef_7 n d a b O (C (u : K) * aux_sym_6299 g.val F)

def intermediateFieldAlgHomFinsetDef : Prop := ∀ a b, 0 < a → mvpolyAlgHomCoeffDef a b → ∀ (s N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ c : Finset (aux_sym_6570 s N (AlgebraicClosure K)), ∀ F : aux_sym_6570 s N K, finsetDef_425 n d a b T F →
    ∃ h : GL (Fin N) (AlgebraicClosure K), aux_sym_6299 h.val (map (algebraMap K _) F) ∈ c

def auxDef_9578 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : aux_sym_6570 s N L), AuxNs2921 n d a b F →
  {g : GL (Fin N) L | aux_sym_6299 g.val F = F}.Finite

def matrixDef_31 : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (A : Matrix (Fin N) (Fin N) L) (c : L),
  O.valuation (e : L) = 1 → O.valuation c = 1 → A ^ e = c • (1 : Matrix _ _ L) →
  (∀ i j, O.valuation ((A - 1) i j) < 1) → ∃ ζ : L, A = ζ • (1 : Matrix _ _ L)

def algHomFinsetDef_13 : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F F' : aux_sym_6570 s N K) (g : GL (Fin N) Ω) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (e : ℕ), 0 < a →
  finsetDef_425 n d a b T F → finsetDef_425 n d a b T F' → map (algebraMap K Ω) F' = aux_sym_6299 g.val (map (algebraMap K Ω) F) →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → auxDef_11916 O σ → O.valuation (e : Ω) = 1 → (g.val.map σ * (g⁻¹).val) ^ e = 1 →
    ∃ ζ : Ω, g.val.map σ = ζ • g.val

def algHomFinsetDef_12 : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F₀ : aux_sym_6570 s N K), 0 < a → AuxNs193 K → finsetDef_425 n d a b T F₀ → ∃ c : Finset (aux_sym_6570 s N K), ∀ F,
    finsetDef_425 n d a b T F → (∃ g : GL (Fin N) Ω, map (algebraMap K Ω) F = aux_sym_6299 g.val (map (algebraMap K Ω) F₀)) →
      ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * aux_sym_6299 γ.val F ∈ c

def mvpolyDef_64 (N d q : ℕ) (j : Fin q) : aux_sym_123 N (MvPolynomial (Fin q × finsetDef_141 N d) ℚ) := aux_decl_791 fun α => X (j, α)

def mvpolyMatrixSumDef_16 : Prop := ∀ N c d q : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × finsetDef_141 N d) ℚ)
  (a : Fin q × finsetDef_141 N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × finsetDef_141 N d) ℚ),
  MvpolyEvalStruct2 a ψ (aux_sym_10739 N q) ∧ (∀ j, (mvpolyDef_64 N d q j).IsHomogeneous d) ∧ ∀ (K : Type) [Field K] [CharZero K],
    (∀ G : Fin q → aux_sym_123 N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, aux_sym_347 (mvpolyDef_64 N d q) y = G) ∧ ∀ y : _ → K,
      (∀ O, aux_sym_8606 ψ O y ↔ auxDef_3249 c O (aux_sym_347 (mvpolyDef_64 N d q) y)) ∧ ∀ γ j, aux_sym_347 (mvpolyDef_64 N d q) (aux_sym_8472 a γ y) j =
        ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (aux_sym_347 (mvpolyDef_64 N d q) y j')

def submoduleIdealDef_4 {N : ℕ} {K J : Type} [Field K] (D : ℕ) (I : Ideal (aux_sym_123 N K)) (G : J → aux_sym_123 N K) : Prop :=
  ∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous D

def idealFinsetDef_4 : Prop := ∀ N n d : ℕ, ∃ D q : ℕ, ∀ (K : Type) [Field K] [CharZero K] (T : Finset K) (I : Ideal (aux_sym_123 N K)),
  AuxNs6701.AuxNs168 n d T I → (∀ (g : GL (Fin N) K) (G : Fin q → aux_sym_123 N K), submoduleIdealDef_4 D (move g I) G →
    aux_decl_279 (gen G) = move g I ∧ auxDef_5538 n D G) ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      ∃ (g : GL (Fin N) K) (G : Fin q → aux_sym_123 N K), submoduleIdealDef_4 D (move g I) G ∧ auxDef_3249 (N - (n + 1)) O G

def idealAlgHomAevalDef {N n : ℕ} {K : Type} [Field K] (I : Ideal (aux_sym_123 N K)) (χ : aux_sym_123 (n + 1) K) : Prop := χ ≠ 0 ∧ ∃ (R : Type)
  (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    BirationalCaseInternal.auxDef_3164 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ Algebra.trdeg (AlgebraicClosure K) R = n ∧
      adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧ aeval t (map (algebraMap K (AlgebraicClosure K)) χ) = 0

def mvpolyAlgHomAevalDef_24 : Prop := mvpolyDef_141 fun N n d E _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → E) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure E) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → auxDef_704 (aux_sym_10091 (algebraMap E (AlgebraicClosure E)) (aux_sym_347 G y)) x →
  Algebra.trdeg (AlgebraicClosure E) R' = n → algHomSubringDef_8 n R' (algebraMap E (AlgebraicClosure E) ∘ τ) →
  ∃ (u : MvPolynomial ι ℚ) (χ : aux_sym_123 (n + 1) (MvPolynomial (Fin p) ℚ)), aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K]
    (y' : ι → K), AuxNs4126 y y' → aeval y' (u * u₀) ≠ 0 → auxDef_5538 n d (aux_sym_347 G y') → idealAlgHomAevalDef (aux_decl_279 (gen (aux_sym_347 G y')))
      (map (aeval fun a => aeval y' (w a) / aeval y' u₀ : _ →ₐ[ℚ] K).toRingHom χ)

def intermediateFieldIdealFinsetDef : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ c : Finset (aux_sym_123 (n + 1) K), ∀ I : Ideal (aux_sym_123 N K), AuxNs6701.AuxNs168 n d T I → ∃ χ ∈ c, idealAlgHomAevalDef I χ

def AuxNs4726 : Prop := ∀ (N n : ℕ) (K : Type) [Field K] (χ : aux_sym_123 (n + 1) K) (𝓘 : Set (Ideal (aux_sym_123 N K))),
  (∀ I ∈ 𝓘, idealAlgHomAevalDef I χ) → ∃ s : Finset (Ideal (aux_sym_123 N K)), ∀ I ∈ 𝓘, ∃ J ∈ s, J ∈ 𝓘 ∧ BirationalCaseInternal.AuxNs164 (AlgebraicClosure K) I J

def idealAlgHomComapDef {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (J : Ideal (aux_sym_123 N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := V.comap (algebraMap K R) = O ∧
  (∀ (f : aux_sym_123 N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ aux_sym_2069 J)) ∧
  ∀ w : R, ∃ (c : K) (f g : aux_sym_123 N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ aux_sym_2069 J ∧ g ∉ aux_sym_2069 J ∧
    w = algebraMap K R c * (aeval x (map O.subtype f) / aeval x (map O.subtype g))

def auxDef_5131 : Prop := idealComapDef_3 fun N _ _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R),
  BirationalCaseInternal.auxDef_3164 I x → ∃ V, idealAlgHomComapDef J x V

def derivationDef_112 : Prop := idealComapDef_3 fun N n _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R) V
  (y : Fin n → R) (D : Fin n → Derivation K R R), BirationalCaseInternal.auxDef_3164 I x → idealAlgHomComapDef J x V → aux_sym_9017.AuxStruct153 y D → auxDef_11617 O V D

def derivationAlgHomComapDef : Prop := ∀ (n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring K)
  (V : Bool → ValuationSubring R) (y : Fin n → R) (D : Fin n → Derivation K R R), aux_sym_9017.AuxStruct153 y D → GT.auxDef_13048 K R →
  (∀ i, (V i).comap (algebraMap K R) = O ∧ auxDef_11617 O (V i) D ∧
    ∀ w, ∃ c, (V i).valuation w = (V i).valuation (algebraMap K R c)) → V true = V false

def algHomDef_94 : Prop := ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (V : ValuationSubring R) (γ : R ≃ₐ[K] R) (e : ℕ),
  (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap K R c)) → auxDef_11916 V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def idealRingHomAlgHomDef : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (T : Finset K) (I I' : Ideal (aux_sym_123 N K)) (x x' : Fin N → R)
  (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), AuxNs6701.AuxNs168 n d T I → AuxNs6701.AuxNs168 n d T I' →
  BirationalCaseInternal.auxDef_3164 (I.map (map (algebraMap K Ω))) x → BirationalCaseInternal.auxDef_3164 (I'.map (map (algebraMap K Ω))) x' →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → O.valuation (Nat.card (R ≃ₐ[Ω] R) : Ω) = 1 → auxDef_11916 O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

end aux_sym_7646.D
