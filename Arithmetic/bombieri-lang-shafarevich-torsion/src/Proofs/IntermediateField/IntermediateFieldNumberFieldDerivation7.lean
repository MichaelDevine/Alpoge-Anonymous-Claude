import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs5

noncomputable section

open MvPolynomial NumberField IsDedekindDomain IsLocalRing aux_sym_4033

namespace aux_sym_7646

section Defs
variable {s N n a : ℕ} {A L : Type} [CommRing A] [Field L]

def Flat (I : Ideal (aux_sym_123 N A)) : Prop := ∀ (u : A) f, u ≠ 0 → C u * f ∈ I → f ∈ I

def idealLocalRingSumDef [IsLocalRing A] (I : Ideal (aux_sym_123 N A)) : Prop := ∀ l : Fin N → A, (∃ i, IsUnit (l i)) →
  ∃ Q P : Ideal (aux_sym_123 N A), Q.IsPrime ∧ P.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ (∀ u, C u ∈ Q → u = 0) ∧
    (maximalIdeal A).map C ≤ P ∧ ∑ i, C (l i) * X i ∉ P ∧ ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal A).map C

def AuxNs2918 (e e' : ℕ) (I I' : Ideal (aux_sym_123 N A)) (γ γ' : aux_decl_973 N n a A) (ι : A →+* L) (g : Matrix (Fin N) (Fin N) L)
    (c₀ : L) : Prop := ∀ (k : Type) [Field k] (φ : L →+* k) (x) (w : Fin (n + 1) → Fin N → k), aux_sym_7508 I (φ.comp ι) x →
  AuxNs564 I (φ.comp ι) x w → aux_sym_7508 I' (φ.comp ι) ((g.map φ).mulVec x) ∧
    AuxNs564 I' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) ∧ ∀ c, Val e γ (φ.comp ι) x w c →
      Val e' γ' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) (φ c₀ * c)

def AuxNs369 (O : ValuationSubring L) (F : aux_sym_6570 s N L) : Prop := (∀ α, F.coeff α ∈ O) ∧ ∃ α, O.valuation (F.coeff α) = 1

def comapDef_7 (n d a b : ℕ) (O : ValuationSubring L) (F : aux_sym_6570 s N L) : Prop :=
  AuxNs369 O F ∧ AuxNs6188 n d a b ((aux_sym_407 d F).comap (map O.subtype))

def auxDef_11589 (n d a b : ℕ) (O : ValuationSubring L) (F : aux_sym_6570 s N L) : Prop := AuxNs369 O F ∧ ∃ I : Ideal (aux_sym_123 N O),
  aux_decl_279 (I.map (map O.subtype)) = aux_sym_407 d F ∧ idealLocalRingSumDef I ∧ ∃ e γ, AuxNs3658 n a b e I γ

def AuxNs458 (F : aux_sym_6570 s N L) : Prop := ∀ (K : Type) [Field K] [Algebra L K] (O : ValuationSubring K)
  [PerfectField (ResidueField O)] (g : GL (Fin N) K), Over L O →
    aux_sym_6299 g.val (map (algebraMap L K) F) = map (algebraMap L K) F → ∀ i j, g.val i j ∈ O

end Defs

def matrixDetLinIndepDef_11 : Prop := ∀ (N n a e : ℕ) (A k : Type) [CommRing A] [Field k] (γ : aux_decl_973 N n a A) (φ : A →+* k) (x : Fin N → k)
  (w : Fin (n + 1) → Fin N → k), (∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) c,
    Val e γ φ x (fun i => ∑ j, M i j • w j) c ↔ Val e γ φ x w (c * M.det ^ a)) ∧
  (x ≠ 0 → LinearIndependent k w → ∀ c c', Val e γ φ x w c → Val e γ φ x w c' → c = c') ∧
  ∀ b I, AuxNs3658 n a b e I γ → (∀ c t, Val e γ φ x w c → Val e γ φ (t • x) (fun i => t • w i) (t ^ b * c)) ∧
    (aux_sym_7508 I φ x → AuxNs564 I φ x w → ∃ c, c ≠ 0 ∧ Val e γ φ x w c)

def idealLocalRingDef_3 : Prop := ∀ (N n d a b : ℕ) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (I : Ideal (aux_sym_123 N A)),
  AuxNs6188 n d a b I → Flat I → idealLocalRingSumDef I

def localRingDef_9 : Prop := ∀ (N c : ℕ) (A J : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [Fintype J]
  (G : J → aux_sym_123 N A), ringHomEvalDef_3 c G → AuxNs4866 (gen G) → idealLocalRingSumDef (gen G)

def auxDef_10453 : Prop := ∀ (N : ℕ) (k E : Type) [Field k] [Field E] [Algebra k E] (x w : Fin N → E),
  IntermediateField.adjoin k (Set.range x) = ⊤ → (∀ f : aux_sym_123 N k, aeval x f = 0 → ∑ i, aeval x (pderiv i f) * w i = 0) →
    ∃ D : Derivation k E E, ∀ i, D (x i) = w i

def auxDef_248 : Prop := ∀ (N n : ℕ) (k E : Type) [Field k] [PerfectField k] [Field E] [Algebra k E] (P : Ideal (aux_sym_123 N k))
  (x : Fin N → E) (D : Fin (n + 1) → Derivation k E E), P.IsPrime → (∀ (K : Type) [Field K] (φ : k →+* K) y,
    aux_sym_7508 P φ y → ∃ w : Fin (n + 1) → Fin N → K, AuxNs564 P φ y w) → (∀ f ∈ P, aeval x f = 0) →
  LinearIndependent E (fun i j => D i (x j)) → ∀ f, aeval x f = 0 → f ∈ P

def auxDef_10516 : Prop := ∀ (N n d a b : ℕ) (L ι : Type) [Field L] [Fintype ι] (I : Ideal (aux_sym_123 N L)) (u v : ι → aux_sym_123 N L)
  (r : ℕ), AuxNs6188 n d a b I → (∀ i, (u i).IsHomogeneous r ∧ (v i).IsHomogeneous r) →
  (∀ i j, u i * v j - u j * v i ∈ I) →
  (∀ (k : Type) [Field k] (φ : L →+* k) x, aux_sym_7508 I φ x → ∃ i, eval₂ φ x (v i) ≠ 0) → ∃ c : L, ∀ i, u i - C c * v i ∈ I

def auxDef_5211 : Prop := ∀ (N n d a b e e' : ℕ) (A L : Type) [CommRing A] [Field L] (ι : A →+* L) (I I' : Ideal (aux_sym_123 N A))
  (γ γ' : aux_decl_973 N n a A) (g : GL (Fin N) L), AuxNs3658 n a b e I γ → AuxNs3658 n a b e' I' γ' →
  AuxNs6188 n d a b (aux_decl_279 (I.map (map ι))) → aux_decl_279 (I.map (map ι)) = move g (aux_decl_279 (I'.map (map ι))) →
    ∃ c₀, AuxNs2918 e e' I I' γ γ' ι g.val c₀

def idealRingHomEvalDef : Prop := ∀ (N n a b e : ℕ) (A F : Type) [CommRing A] [Field F] (O : ValuationSubring F) (f : A →+* O)
  (I : Ideal (aux_sym_123 N A)) (γ : aux_decl_973 N n a A) (x : Fin N → O), AuxNs3658 n a b e I γ → (∃ i, IsUnit (x i)) →
  (∀ g ∈ I, eval₂ f x g = 0) → ∃ (w : Fin (n + 1) → Fin N → O) (c : Oˣ), Val e γ f x w c.val ∧
    AuxNs564 I (O.subtype.comp f) (fun i => x i) (fun i j => w i j) ∧
    AuxNs564 I ((residue O).comp f) (fun i => residue O (x i)) (fun i j => residue O (w i j)) ∧
    ∀ v : Fin N → O, (fun i => (v i : F)) ∈ aux_decl_207 I (O.subtype.comp f) (fun i => x i) →
      ∃ m : Fin (n + 1) → O, v = ∑ i, m i • w i

def matrixDetIdealDef : Prop := ∀ (N n d a b e e' : ℕ) (L : Type) [Field L] (O : ValuationSubring L)
  [PerfectField (ResidueField O)] (I I' : Ideal (aux_sym_123 N O)) (γ γ' : aux_decl_973 N n a O) (g : Matrix (Fin N) (Fin N) O) (c₀ : L),
  AuxNs3658 n a b e I γ → AuxNs3658 n a b e' I' γ' → idealLocalRingSumDef I → (∃ i j, IsUnit (g i j)) →
  AuxNs2918 e e' I I' γ γ' O.subtype (g.map O.subtype) c₀ →
    1 ≤ O.valuation c₀ ∧ (0 < a → O.valuation c₀ = 1 → AuxNs6188 n d a b I' → IsUnit g.det)

def AuxNs163 : Prop := ∀ (N n d a b e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (I I' : Ideal (aux_sym_123 N O)) (γ : aux_decl_973 N n a O) (g : GL (Fin N) L), 0 < a → AuxNs3658 n a b e I γ → idealLocalRingSumDef I →
  AuxNs6188 n d a b I' → Flat I' → aux_decl_279 (I.map (map O.subtype)) = move g (aux_decl_279 (I'.map (map O.subtype))) →
    ∃ t : Lˣ, ∀ i j, (t : L) * g.val i j ∈ O ∧ (t : L)⁻¹ * (g⁻¹).val i j ∈ O

def AuxNs101 : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (O : ValuationSubring K)
  (O' : ValuationSubring L) (f : O →+* O') (I : Ideal (aux_sym_123 N K)), (∀ x : O, (f x : L) = algebraMap K L x) →
    (I.comap (map O.subtype)).map (map O.subtype) = I ∧
    (I.map (map (algebraMap K L))).comap (map O'.subtype) = (I.comap (map O.subtype)).map (map f)

def algHomComapDef : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (F : aux_sym_6570 s N K), auxDef_4469 d F →
  (F ≠ 0 → (∃ u : Kˣ, AuxNs369 O (C (u : K) * F)) ∧ (AuxNs6188 n d a b (aux_sym_407 d F) → comapDef_7 n d a b ⊤ F)) ∧
  (∀ (u : Kˣ) (g : GL (Fin N) K), aux_sym_407 d (C (u : K) * aux_sym_6299 g.val F) = move g (aux_sym_407 d F)) ∧
  (comapDef_7 n d a b O F → auxDef_11589 n d a b O F ∧ (∀ (u : K) (g : GL (Fin N) K), O.valuation u = 1 →
      (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → comapDef_7 n d a b O (C u * aux_sym_6299 g.val F)) ∧
    ∀ (L : Type) [Field L] [Algebra K L] (O' : ValuationSubring L), O'.comap (algebraMap K L) = O →
      comapDef_7 n d a b O' (map (algebraMap K L) F))

def auxDef_3903 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (F : aux_sym_6570 s N L) (u : Lˣ) (g : GL (Fin N) L), 0 < a → 0 < d → auxDef_4469 d F → comapDef_7 n d a b O F →
  auxDef_11589 n d a b O (C (u : L) * aux_sym_6299 g.val F) → comapDef_7 n d a b O (C (u : L) * aux_sym_6299 g.val F) ∧
    (u = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O)

def matrixDef_278 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : aux_sym_6570 s N k)
  (Y : Matrix (Fin N) (Fin N) k), (q : k) ≠ 0 → auxDef_4469 d F → AuxNs458 F → IsNilpotent Y → mvpolyMatrixSumDef_6 Y F = 0 → Y = 0

def AuxNs4048 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : aux_sym_6570 s N k) (y : Fin N → k),
  (q : k) ≠ 0 → auxDef_4469 d F → AuxNs458 F → mvpolyMatrixSumDef_6 (Matrix.diagonal y) F = 0 → y = 0

def matrixDef_3 : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] [IsAlgClosed k] (F : aux_sym_6570 s N k) (Y : Matrix (Fin N) (Fin N) k),
  auxDef_4469 d F → mvpolyMatrixSumDef_6 Y F = 0 → ∃ (g : GL (Fin N) k) (y : Fin N → k) (Z : Matrix (Fin N) (Fin N) k), IsNilpotent Z ∧
    Y = g.val * (Matrix.diagonal y + Z) * (g⁻¹).val ∧ mvpolyMatrixSumDef_6 (Matrix.diagonal y) (aux_sym_6299 g.val F) = 0 ∧
      mvpolyMatrixSumDef_6 Z (aux_sym_6299 g.val F) = 0

def Stab : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (k : Type) [Field k] (F : aux_sym_6570 s N k), (q : k) ≠ 0 → 0 < a →
  0 < d → auxDef_4469 d F → F ≠ 0 → AuxNs6188 n d a b (aux_sym_407 d F) → ∃ I, (aux_decl_537 I F).det ≠ 0

def submoduleDef_39 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (O : ValuationSubring L) (F : aux_sym_6570 s N O),
  AuxNs2921 n d a b (map O.subtype F) → AuxNs369 O (map O.subtype F) → ∀ f : aux_sym_123 N O,
    f ∈ Submodule.span O (Set.range (aux_sym_6351 d F)) ↔ map O.subtype f ∈ aux_sym_407 d (map O.subtype F) ∧ f.IsHomogeneous d

def auxDef_10600 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (L : Type) [Field L] [CharZero L]
  (O : ValuationSubring L) (F : aux_sym_6570 s N L), 0 < a → O.valuation (q : L) = 1 → AuxNs2921 n d a b F → comapDef_7 n d a b O F →
    AuxNs6688 (N - (n + 1)) d O F

def idealCardDef_3 : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (aux_sym_123 N K)), 0 < a →
  AuxNs6188 n d a b I → mvpolyIdealDef_45 I →
    I = ⊥ ∨ ∃ s < (finsetDef_141 N d).card, ∃ F : aux_sym_6570 s N K, AuxNs2921 n d a b F ∧ aux_sym_407 d F = I

def numberFieldDetFinrankDef : Prop := ∀ s N d r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : aux_sym_6570 s N L) (g : GL (Fin N) L)
  (H : ℝ), Module.finrank ℚ L ≤ r → 1 ≤ H → auxDef_4469 d F → (∃ I, (aux_decl_537 I F).det ≠ 0) →
  (∀ α, AuxNs32 H (F.coeff α) ∧ AuxNs32 H ((aux_sym_6299 g.val F).coeff α)) → ∀ i j, AuxNs32 (c * H ^ c) (g.val i j)

def AuxNs5212 : Prop := ∀ s N n d a b r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : aux_sym_6570 s N L) (H : ℝ),
  Module.finrank ℚ L ≤ r → 1 ≤ H → AuxNs2921 n d a b F → (∀ α, AuxNs211 H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
    (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → auxDef_11589 n d a b O F

def aux_decl_493 : Prop := (∀ (L : Type) [Field L] [NumberField L] (O : ValuationSubring L), PerfectField (ResidueField O)) ∧
  ∀ s N d : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : aux_sym_6570 s N L) (H : ℝ), auxDef_4469 d F → 1 ≤ H →
    (∀ (g : Matrix (Fin N) (Fin N) L), (∀ α, AuxNs211 H (F.coeff α)) → (∀ i j, AuxNs211 H (g i j)) →
      ∀ α, AuxNs211 (c * H ^ c) ((aux_sym_6299 g F).coeff α)) ∧
    (0 < d → (∀ α, AuxNs32 H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, AuxNs211 (c * H ^ c) ((C ((t : L) ^ ((s + 1) * d)) * F).coeff α))

def numberFieldFinrankDef_100 (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : aux_sym_6570 s N K), 0 < M → AuxNs2921 n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → AuxNs6688 (N - (n + 1)) d O F) → numberFieldFinrankAlgHomDef_33 c M F

def AuxNs2143 (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : aux_sym_6570 s N K), 0 < M → AuxNs2921 n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → comapDef_7 n d a b O F) →
      ∃ g : GL (Fin N) K, ∀ α, AuxNs211 (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((aux_sym_6299 g.val F).coeff α)

def auxDef_12271 : Prop := ∀ s N n d a b r : ℕ, 0 < a → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (F : aux_sym_6570 s N K), AuxNs2921 n d a b F →
    AuxNs6188 n d a b (aux_sym_407 d F) → (∀ v ∉ S, AuxNs919 n d a b (v.valuation K).valuationSubring (aux_sym_407 d F)) →
      ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ ∀ O : ValuationSubring K,
        O.valuation ((t * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K) = 1 → comapDef_7 n d a b O (C (u : K) * aux_sym_6299 g.val F)

end aux_sym_7646
