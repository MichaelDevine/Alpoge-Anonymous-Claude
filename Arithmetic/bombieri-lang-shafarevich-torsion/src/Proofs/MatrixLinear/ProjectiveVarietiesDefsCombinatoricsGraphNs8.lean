import Proofs.ComplexAnalytic.ProjectiveVarietiesMvpolyPolyMvpoly

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces
open Filter hiding map

namespace ProjectiveVarieties

abbrev CombinatoricsGraphNs8 (N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (Fin N) A

abbrev polynomialRingsDef_1168 (N n a : ℕ) (A : Type) [CommRing A] : Type := Fin N → (Fin a → Fin (n + 1) → Fin N) → CombinatoricsGraphNs8 N A

section Defs
variable {N n a : ℕ} {A J : Type} [CommRing A]

def IsAbsExistsPred10 (I : Ideal (CombinatoricsGraphNs8 N A)) : Ideal (CombinatoricsGraphNs8 N A) where
  carrier := {f | IsSaturated I f}
  add_mem' := fun {f g} hf hg l => by
    obtain ⟨u, hu⟩ := hf l
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hg l
    refine ⟨u + v, ?_⟩
    rw [show X l ^ (u + v) * (f + g) = X l ^ v * (X l ^ u * f) + X l ^ u * (X l ^ v * g) by ring]
    exact I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ core_arithmetic_eq_lem_15176)
  zero_mem' := fun _ => ⟨0, by simp⟩
  smul_mem' := fun c f hf l => by
    obtain ⟨u, hu⟩ := hf l
    refine ⟨u, ?_⟩
    rw [show X l ^ u * c • f = c * (X l ^ u * f) by rw [smul_eq_mul]; ring]
    exact I.mul_mem_left _ hu

def gen (G : J → CombinatoricsGraphNs8 N A) : Ideal (CombinatoricsGraphNs8 N A) := Ideal.span (Set.range G)

def complexAnalyticDef_134 {B : Type} [CommRing B] (φ : A →+* B) (G : J → CombinatoricsGraphNs8 N A) : J → CombinatoricsGraphNs8 N B := fun j => map φ (G j)

def ArtinGaloisNs2186 (I : Ideal (CombinatoricsGraphNs8 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) : Prop :=
  x ≠ 0 ∧ ∀ f ∈ I, eval₂ φ x f = 0

def IsFrame (I : Ideal (CombinatoricsGraphNs8 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k) :
    Prop := LinearIndependent k w ∧ (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent_2 I φ x

def Val (e : ℕ) (γ : polynomialRingsDef_1168 N n a A) {k : Type} [CommRing k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k)
    (c : k) : Prop := ∀ l S, eval₂ φ x (γ l S) = c * x l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det

def ConvexMeasureNs60 (c : ℕ) (G : J → CombinatoricsGraphNs8 N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), ArtinGaloisNs2186 (gen G) φ x →
  ∃ (ι : Fin c → J) (κ : Fin c → Fin N), eval₂ φ x (mvpolyPolyMvpolyDef G ι κ) ≠ 0

def IdealStruct78 (c : ℕ) (G : J → CombinatoricsGraphNs8 N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
  ArtinGaloisNs2186 (gen G) φ x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N) (h : CombinatoricsGraphNs8 N A), (∀ j, h * G j ∈ gen (G ∘ ι)) ∧
    eval₂ φ x (h * mvpolyPolyMvpolyDef G ι κ) ≠ 0

def CoreArithmeticNs2844 (I : Ideal (CombinatoricsGraphNs8 N A)) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k) (l : Fin N → k),
  (∀ x, ArtinGaloisNs2186 I φ x → ∑ i, l i * x i = 0) → l = 0

def IsMatrixLinearExistsPred82 (n d a b : ℕ) (G : J → CombinatoricsGraphNs8 N A) : Prop := (∀ j, (G j).IsHomogeneous d) ∧ IdealStruct78 (N - (n + 1)) G ∧
  ∃ e γ, WittSubspaceNs614 n a b e (gen G) γ

def IsSubmoduleMemPred2 (n d a b : ℕ) (G : J → CombinatoricsGraphNs8 N A) : Prop := IsMatrixLinearExistsPred82 n d a b G ∧ CoreArithmeticNs2844 (gen G) ∧ IsMvpolyPolyIdealExistsPred192 (IsAbsExistsPred10 (gen G)) ∧
  ∀ f ∈ IsAbsExistsPred10 (gen G), f.IsHomogeneous d → f ∈ Submodule.span A (Set.range G)

def sum_eq_lem_1670 {c : ℕ} (G : Fin c → CombinatoricsGraphNs8 N A) (κ : Fin c → Fin N) (j : Fin N) (f : CombinatoricsGraphNs8 N A) : CombinatoricsGraphNs8 N A :=
  mvpolyPolyMvpolyDef (Fin.cons f G : Fin (c + 1) → CombinatoricsGraphNs8 N A) id (Fin.cons j κ)

def rel {c : ℕ} (e : ℕ) (γ : polynomialRingsDef_1168 N n a A) (G : Fin c → CombinatoricsGraphNs8 N A) (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N)
    (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) : CombinatoricsGraphNs8 N A :=
  X l' ^ e * (∏ t, (Matrix.of fun i j => sum_eq_lem_1670 G κ (μ i) (X (S' t j))).det) * γ l S -
    X l ^ e * (∏ t, (Matrix.of fun i j => sum_eq_lem_1670 G κ (μ i) (X (S t j))).det) * γ l' S'

def ConvexMeasureNs16 (G ξ : J → CombinatoricsGraphNs8 N A) : Prop := ∃ (e : ℕ) (g : Fin N → Fin N → CombinatoricsGraphNs8 N A), (∀ i l, (g i l).IsHomogeneous (e + 1)) ∧
  (∀ i l l', IsSaturated (gen G) (X l' ^ e * g i l - X l ^ e * g i l')) ∧
    ∀ j l, IsSaturated (gen G) (∑ i, pderiv i (G j) * g i l - X l ^ e * ξ j)

def IsIdealExistsPred84 (A : Type) [CommRing A] (P : ∀ (L : Type) [Field L], (A →+* L) → Prop) : Prop :=
  ∃ u : A, u ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → P L φ

def finrankSubmoduleIdealDef {L : Type} [Field L] (I : Ideal (CombinatoricsGraphNs8 N L)) (k : ℕ) : ℕ :=
  Module.finrank L ↥(I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k)

end Defs

def IsIdealIffPred12 : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (CombinatoricsGraphNs8 N A)), I ≤ IsAbsExistsPred10 I ∧ IsAbsExistsPred10 (IsAbsExistsPred10 I) = IsAbsExistsPred10 I ∧
  (∀ I', I ≤ I' → IsAbsExistsPred10 I ≤ IsAbsExistsPred10 I') ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (ArtinGaloisNs2186 (IsAbsExistsPred10 I) φ x ↔ ArtinGaloisNs2186 I φ x) ∧ (ArtinGaloisNs2186 I φ x → tangent_2 (IsAbsExistsPred10 I) φ x = tangent_2 I φ x)) ∧
  (∀ f, (∀ (k : Type) [Field k] (φ : A →+* k) x, ArtinGaloisNs2186 I φ x → eval₂ φ x f = 0) → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ I) ∧
  (∀ n a b e γ, WittSubspaceNs614 n a b e (IsAbsExistsPred10 I) γ ↔ WittSubspaceNs614 n a b e I γ) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (IsAbsExistsPred10 I).map (map ψ) ≤ IsAbsExistsPred10 (I.map (map ψ)) ∧
    (∀ (k : Type) [Field k] (φ : B →+* k) x, (ArtinGaloisNs2186 (I.map (map ψ)) φ x ↔ ArtinGaloisNs2186 I (φ.comp ψ) x) ∧
      (ArtinGaloisNs2186 I (φ.comp ψ) x → tangent_2 (I.map (map ψ)) φ x = tangent_2 I (φ.comp ψ) x)) ∧
    (∀ n a b e γ, WittSubspaceNs614 n a b e I γ → WittSubspaceNs614 n a b e (I.map (map ψ)) fun l S => map ψ (γ l S)) ∧
    (CoreArithmeticNs2844 I → CoreArithmeticNs2844 (I.map (map ψ))) ∧ ∀ n d a b, IsModel n d a b I → IsModel n d a b (IsAbsExistsPred10 (I.map (map ψ))))

def IsDerivSumIffPred : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → CombinatoricsGraphNs8 N A),
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (ArtinGaloisNs2186 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0) ∧ (ArtinGaloisNs2186 (gen G) φ x →
    (∀ w, w ∈ tangent_2 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0) ∧
    ∀ (n : ℕ) (w : Fin (n + 1) → Fin N → k), IsFrame (gen G) φ x w → n + 1 ≤ N ∧
      (∃ (ι : Fin (N - (n + 1)) → J) (κ : _), eval₂ φ x (mvpolyPolyMvpolyDef G ι κ) ≠ 0) ∧
      ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (mvpolyPolyMvpolyDef G ι κ) = 0)) ∧
  (∀ d : J → ℕ, (∀ j, (G j).IsHomogeneous (d j)) → (∀ f ∈ gen G, ∀ k, homogeneousComponent k f ∈ gen G) ∧
    (∀ f ∈ IsAbsExistsPred10 (gen G), ∀ k, homogeneousComponent k f ∈ IsAbsExistsPred10 (gen G)) ∧ ∀ f ∈ gen G, ∀ k, f.IsHomogeneous k →
      ∃ q : J → CombinatoricsGraphNs8 N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ f = ∑ j, q j * G j) ∧
  (∀ d c, (∀ j, (G j).IsHomogeneous d) → ∀ (ι : Fin c → J) κ, (mvpolyPolyMvpolyDef G ι κ).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B), gen (complexAnalyticDef_134 ψ G) = (gen G).map (map ψ) ∧
    (∀ c (ι : Fin c → J) κ, mvpolyPolyMvpolyDef (complexAnalyticDef_134 ψ G) ι κ = map ψ (mvpolyPolyMvpolyDef G ι κ)) ∧
    (∀ c, (ConvexMeasureNs60 c G → ConvexMeasureNs60 c (complexAnalyticDef_134 ψ G)) ∧ (IdealStruct78 c G → IdealStruct78 c (complexAnalyticDef_134 ψ G))) ∧
    ∀ n d a b, IsMatrixLinearExistsPred82 n d a b G → IsMatrixLinearExistsPred82 n d a b (complexAnalyticDef_134 ψ G)

def IsIdealCoeffSumExistsPred : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (I : Ideal (CombinatoricsGraphNs8 N K)),
  (I.map (map (algebraMap K L))).comap (map (algebraMap K L)) = I ∧
  IsAbsExistsPred10 (I.map (map (algebraMap K L))) = (IsAbsExistsPred10 I).map (map (algebraMap K L)) ∧
  ∀ (ι κ : Type) [Fintype ι] (M : κ → ι → CombinatoricsGraphNs8 N K) (g : ι → CombinatoricsGraphNs8 N L) (π : L →ₗ[K] K),
    (∀ j, ∑ i, map (algebraMap K L) (M j i) * g i ∈ I.map (map (algebraMap K L))) →
      ∃ g' : ι → CombinatoricsGraphNs8 N K, (∀ i α, (g' i).coeff α = π ((g i).coeff α)) ∧ ∀ j, ∑ i, M j i * g' i ∈ I

def IsIdealMatrixIffPred : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (CombinatoricsGraphNs8 N A)) (g : GL (Fin N) A), move 1 I = I ∧
  (∀ f, subst g.val f ∈ move g I ↔ f ∈ I) ∧ (∀ h, move h (move g I) = move (g * h) I) ∧
  IsAbsExistsPred10 (move g I) = move g (IsAbsExistsPred10 I) ∧ (∀ (J : Type) (G : J → CombinatoricsGraphNs8 N A), gen (fun j => subst g.val (G j)) = move g (gen G)) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ))) ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (ArtinGaloisNs2186 (move g I) φ x ↔ ArtinGaloisNs2186 I φ ((g.val.map φ).mulVec x)) ∧
    ∀ w, w ∈ tangent_2 (move g I) φ x ↔ (g.val.map φ).mulVec w ∈ tangent_2 I φ ((g.val.map φ).mulVec x)) ∧
  (CoreArithmeticNs2844 I → CoreArithmeticNs2844 (move g I)) ∧ (IsAbsExistsPred10 I = I → IsMvpolyPolyIdealExistsPred192 I → IsMvpolyPolyIdealExistsPred192 (move g I))

def IsIdealExistsPred30 : Prop := ∀ (N n a b : ℕ) (A : Type) [CommRing A] (I : Ideal (CombinatoricsGraphNs8 N A)) (g : GL (Fin N) A),
  (∀ e γ, WittSubspaceNs614 n a b e I γ → ∃ e' γ', WittSubspaceNs614 n a b e' (move g I) γ' ∧
    ∀ (k : Type) [Field k] (φ : A →+* k) x (w : Fin (n + 1) → Fin N → k) c,
      Val e γ φ ((g.val.map φ).mulVec x) (fun i => (g.val.map φ).mulVec (w i)) c → Val e' γ' φ x w c) ∧
  ∀ d, IsModel n d a b I → IsModel n d a b (move g I)

def IsMatrixLinearEqPred2030 : Prop := ∀ (N c : ℕ) (A J J' : Type) [CommRing A] [Fintype J] [Fintype J'] (G : J → CombinatoricsGraphNs8 N A)
  (G' : J' → CombinatoricsGraphNs8 N A) (g : GL (Fin N) A), gen G' = move g (gen G) →
    (ConvexMeasureNs60 c G → ConvexMeasureNs60 c G') ∧ (IdealStruct78 c G → IdealStruct78 c G')

def MatrixLinearNs724 : Prop := ∀ (N c : ℕ) (A : Type) [CommRing A] (G : Fin c → CombinatoricsGraphNs8 N A) (κ : Fin c → Fin N) (j : Fin N),
  (∀ f, sum_eq_lem_1670 G κ j f = ∑ i, pderiv i f * sum_eq_lem_1670 G κ j (X i)) ∧ (∀ i, sum_eq_lem_1670 G κ j (G i) = 0) ∧
  (∀ i, i ∉ Set.range κ → sum_eq_lem_1670 G κ j (X i) = if i = j then mvpolyPolyMvpolyDef G id κ else 0) ∧
  (∀ d, (∀ i, (G i).IsHomogeneous d) → ∀ i, (sum_eq_lem_1670 G κ j (X i)).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B) f, sum_eq_lem_1670 (complexAnalyticDef_134 ψ G) κ j (map ψ f) = map ψ (sum_eq_lem_1670 G κ j f)

def ConvexMeasureNs280 : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → CombinatoricsGraphNs8 N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (mvpolyPolyMvpolyDef G id κ) ≠ 0 →
  (∀ (f : CombinatoricsGraphNs8 N k) (r : ℕ), ∃ q : CombinatoricsGraphNs8 N k, (∀ α ∈ q.support, α.degree < r ∧ ∀ i, α (κ i) = 0) ∧
    f - aeval (fun i => X i - C (x i)) q ∈ gen G ⊔ RingHom.ker (eval x) ^ r) ∧
  ∀ (I : Ideal (CombinatoricsGraphNs8 N k)) f, (∀ r : ℕ, f ∈ I ⊔ RingHom.ker (eval x) ^ r) → ∃ h, eval x h ≠ 0 ∧ h * f ∈ I

def IsIdealPrimeIffPred2 : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → CombinatoricsGraphNs8 N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (mvpolyPolyMvpolyDef G id κ) ≠ 0 →
    ∃ P : Ideal (CombinatoricsGraphNs8 N k), P.IsPrime ∧ ∀ f, f ∈ P ↔ ∃ h, eval x h ≠ 0 ∧ h * f ∈ gen G

def PolynomialRingsDerivativeNs : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [Fintype J] (G : J → CombinatoricsGraphNs8 N k), IdealStruct78 c G → ∀ f,
  (∀ (K : Type) [Field K] [IsAlgClosed K] (φ : k →+* K), (∀ x, ArtinGaloisNs2186 (gen G) φ x → eval₂ φ x f = 0) → IsSaturated (gen G) f)

def CoreArithmeticNs18 : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → CombinatoricsGraphNs8 N k), ConvexMeasureNs60 c G →
  (∀ (ι : Fin (c + 1) → J) κ, IsSaturated (gen G) (mvpolyPolyMvpolyDef G ι κ)) → IdealStruct78 c G

def IsMatrixLinearIffPred112 : Prop := ∀ (N n a b e : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → CombinatoricsGraphNs8 N A) (γ : polynomialRingsDef_1168 N n a A),
  IdealStruct78 (N - (n + 1)) G → n + 1 ≤ N → (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) →
    (WittSubspaceNs614 n a b e (gen G) γ ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, ArtinGaloisNs2186 (gen G) φ x →
      (∃ l S, eval₂ φ x (γ l S) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1)) → J) κ μ l l' S S', eval₂ φ x (rel e γ (G ∘ ι) κ μ l l' S S') = 0)

def IsMvpolyPolyIdealExistsPred64 : Prop := ∀ (N : ℕ) (A J L : Type) [CommRing A] [Fintype J] [Field L] (G : J → CombinatoricsGraphNs8 N A) (d : J → ℕ)
  (φ : A →+* L), (∀ j, (G j).IsHomogeneous (d j)) → (∀ (k : Type) [Field k] (ψ : L →+* k) x, ¬ ArtinGaloisNs2186 (gen G) (ψ.comp φ) x) →
    ∃ (u : A) (e : ℕ), φ u ≠ 0 ∧ ∀ l : Fin N, (C u : CombinatoricsGraphNs8 N A) * (X l : CombinatoricsGraphNs8 N A) ^ e ∈ gen G

def IsSumExistsPred86 : Prop := ∀ (N : ℕ) (A J ι κ : Type) [CommRing A] [IsDomain A] [Fintype J] [Fintype ι] [Fintype κ]
  (G : J → CombinatoricsGraphNs8 N A) (d : J → ℕ) (M : κ → ι → CombinatoricsGraphNs8 N A) (r : ι → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
  ∃ (q : ℕ) (z : Fin q → ι → CombinatoricsGraphNs8 N A), (∀ t, (∀ i, (z t i).IsHomogeneous (r i)) ∧ ∀ j, ∑ i, M j i * z t i ∈ gen G) ∧
    IsIdealExistsPred84 A fun L _ φ => ∀ g : ι → CombinatoricsGraphNs8 N L, (∀ i, (g i).IsHomogeneous (r i)) →
      (∀ j, ∑ i, map φ (M j i) * g i ∈ gen (complexAnalyticDef_134 φ G)) → ∃ c : Fin q → L, ∀ i, g i = ∑ t, C (c t) * map φ (z t i)

def WittSubspaceNs64 : Prop := ∀ (N : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
  [Fintype J] (G : J → CombinatoricsGraphNs8 N A) (d : J → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
    IsIdealExistsPred84 A fun _ _ φ => ∀ k, finrankSubmoduleIdealDef (gen (complexAnalyticDef_134 φ G)) k = finrankSubmoduleIdealDef (gen (complexAnalyticDef_134 (algebraMap A E) G)) k

def WittSubspaceNs266 : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → CombinatoricsGraphNs8 N E) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ (l : Fin N → ℤ) (e : ℕ), ∀ k ≥ e, ∀ f : CombinatoricsGraphNs8 N E, f.IsHomogeneous k →
    (∑ i, C (l i : E) * X i) * f ∈ gen G → f ∈ gen G

def IsIdealExistsPred80 {N : ℕ} {L : Type} [Field L] (e₀ : ℕ) (I : Ideal (CombinatoricsGraphNs8 N L)) : Prop := ∀ k ≥ e₀,
  (∀ f : CombinatoricsGraphNs8 N L, f.IsHomogeneous k → IsSaturated I f → f ∈ I) ∧ ∀ (e : ℕ) (g : Fin N → CombinatoricsGraphNs8 N L),
    (∀ l, (g l).IsHomogeneous (e + k)) → (∀ l l', IsSaturated I (X l' ^ e * g l - X l ^ e * g l')) →
      ∃ f : CombinatoricsGraphNs8 N L, f.IsHomogeneous k ∧ ∀ l, IsSaturated I (g l - X l ^ e * f)

def IsIdealMemPred : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (I : Ideal (CombinatoricsGraphNs8 N L)) (l l' : CombinatoricsGraphNs8 N L), l.IsHomogeneous 1 →
  l'.IsHomogeneous 1 → (∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) →
  (∀ k ≥ e, ∀ f : CombinatoricsGraphNs8 N L, f.IsHomogeneous k → (l * f ∈ I → f ∈ I) ∧
    (l' * f ∈ I ⊔ Ideal.span {l} → f ∈ I ⊔ Ideal.span {l})) → IsIdealExistsPred80 e I

def MatrixLinearNs2330 : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [IsDomain A] [CharZero A] [Fintype J] (G : J → CombinatoricsGraphNs8 N A) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ e₀, IsIdealExistsPred84 A fun _ _ φ => IsIdealExistsPred80 e₀ (gen (complexAnalyticDef_134 φ G))

def IsMatrixLinearEqPred1886 : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → CombinatoricsGraphNs8 N A), (∀ j, (G j).IsHomogeneous d) →
    IsIdealExistsPred84 A fun _ _ φ => IsMatrixLinearExistsPred82 n d a b (complexAnalyticDef_134 φ G) → IsMatrixLinearExistsPred82 n d a b (complexAnalyticDef_134 (algebraMap A E) G)

def IsMatrixLinearEqPred784 : Prop := ∀ (N c d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → CombinatoricsGraphNs8 N A), (∀ j, (G j).IsHomogeneous d) →
    IsIdealExistsPred84 A fun _ _ φ => IdealStruct78 c (complexAnalyticDef_134 φ G) → IdealStruct78 c (complexAnalyticDef_134 (algebraMap A E) G)

def IsMatrixLinearEqPred1126 : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → CombinatoricsGraphNs8 N A), (∀ j, (G j).IsHomogeneous d) →
    IsIdealExistsPred84 A fun _ _ φ => IsSubmoduleMemPred2 n d a b (complexAnalyticDef_134 φ G) → IsSubmoduleMemPred2 n d a b (complexAnalyticDef_134 (algebraMap A E) G)

def IsSubmoduleEqPred2 : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → CombinatoricsGraphNs8 N K), IsSubmoduleMemPred2 n d a b G →
  (∀ (L : Type) [Field L] (φ : K →+* L), IsSubmoduleMemPred2 n d a b (complexAnalyticDef_134 φ G)) ∧ ∀ (G' : J → CombinatoricsGraphNs8 N K) (g : GL (Fin N) K),
    Submodule.span K (Set.range G') = Submodule.span K (Set.range fun j => subst g.val (G j)) → IsSubmoduleMemPred2 n d a b G'

def IsInjExistsPred12 : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → CombinatoricsGraphNs8 N E), IsMatrixLinearExistsPred82 n d a b G₀ →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → CombinatoricsGraphNs8 N A), Function.Injective ι →
    T ⊆ Set.range ι → complexAnalyticDef_134 ι G = G₀ → IsMatrixLinearExistsPred82 n d a b G

def IsInjExistsPred6 : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → CombinatoricsGraphNs8 N E), CoreArithmeticNs2844 (gen G₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → CombinatoricsGraphNs8 N A), Function.Injective ι →
    T ⊆ Set.range ι → complexAnalyticDef_134 ι G = G₀ → CoreArithmeticNs2844 (gen G)

def CombinatoricsGraphNs724 : Prop := ∀ (N d p : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G₀ : J → CombinatoricsGraphNs8 N E)
  (h_poly_hyp_58 : Fin p → J → CombinatoricsGraphNs8 N E), (∀ j, (G₀ j).IsHomogeneous d ∧ ∀ i, (h_poly_hyp_58 i j).IsHomogeneous d) →
  (∀ v : Fin p → E, ConvexMeasureNs16 G₀ (∑ i, v i • h_poly_hyp_58 i) → v = 0) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → CombinatoricsGraphNs8 N A) (ξ : Fin p → J → CombinatoricsGraphNs8 N A),
    Function.Injective ι → T ⊆ Set.range ι → complexAnalyticDef_134 ι G = G₀ → (∀ i, complexAnalyticDef_134 ι (ξ i) = h_poly_hyp_58 i) →
      ∀ (L : Type) [Field L] (φ : A →+* L) (v : Fin p → L), ConvexMeasureNs16 (complexAnalyticDef_134 φ G) (∑ i, v i • complexAnalyticDef_134 φ (ξ i)) → v = 0

def IsIdealSubmoduleIffPred : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (I : Ideal (CombinatoricsGraphNs8 N K))
  (G : J → CombinatoricsGraphNs8 N K), IsModel n d a b I → IsMvpolyPolyIdealExistsPred192 I →
  (∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous d) → IsSubmoduleMemPred2 n d a b G ∧ IsAbsExistsPred10 (gen G) = I

def ComplexAnalyticNs64 : Prop := ∀ (N c : ℕ) (G : Fin c → MatrixLinearNs2040 N) (κ : Fin c → Fin N) (x : Fin N → ℂ), (∀ i, eval x (G i) = 0) →
  eval x (mvpolyPolyMvpolyDef G id κ) ≠ 0 → ∃ σ : (Fin N → ℂ) → Fin N → ℂ, AnalyticAt ℂ σ x ∧ ∀ᶠ y in 𝓝 x,
    (∀ i, eval (σ y) (G i) = 0) ∧ (∀ i, i ∉ Set.range κ → σ y i = y i) ∧ ((∀ i, eval y (G i) = 0) → σ y = y)

def IsMvpolyPolyExistsPred82 : Prop := ∀ (N c : ℕ) (G : Fin c → MatrixLinearNs2040 N) (κ : Fin c → Fin N) (x : Fin N → ℂ) (f g : MatrixLinearNs2040 N)
  (y : (Fin N → ℂ) → ℂ), (∀ i, eval x (G i) = 0) → eval x (mvpolyPolyMvpolyDef G id κ) ≠ 0 → AnalyticAt ℂ y x →
  (∀ᶠ z in 𝓝 x, (∀ i, eval z (G i) = 0) → eval z f = eval z g * y z) →
    ∃ u f' : MatrixLinearNs2040 N, eval x u ≠ 0 ∧ u * f - f' * g ∈ gen G

def IsIdealPrimeNormExistsPred : Prop := ∀ (N : ℕ) (P : Ideal (MatrixLinearNs2040 N)) (u : MatrixLinearNs2040 N) (y : (Fin N → ℂ) → ℂ) (B : ℝ) (k : ℕ), P.IsPrime →
  u ∉ P → IsComplexAnalyticEventuallyPred6 {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0} y →
  (∀ x, (∀ f ∈ P, eval x f = 0) → eval x u ≠ 0 → ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) →
    ∃ f g : MatrixLinearNs2040 N, g ∉ P ∧ ∀ x, (∀ f ∈ P, eval x f = 0) → eval x f = eval x g * y x

def IsNormExistsPred20 : Prop := ∀ (N c k : ℕ) (J : Type) [Fintype J] (G : J → MatrixLinearNs2040 N) (y : (Fin N → ℂ) → ℂ) (B : ℝ),
  IdealStruct78 c G → IsComplexAnalyticEventuallyPred6 (cone_2 G) y → (∀ x ∈ cone_2 G, ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) → ∀ x ∈ cone_2 G,
    ∃ u f : MatrixLinearNs2040 N, eval x u ≠ 0 ∧ ∀ z ∈ cone_2 G, eval z f = eval z u * y z

def IsDerivSumNeZeroPred : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J] (G ξ : J → MatrixLinearNs2040 N) (Y : Fin N → (Fin N → ℂ) → ℂ),
  (∀ j, (G j).IsHomogeneous d) → IdealStruct78 c G → (∀ i, IsComplexAnalyticEventuallyPred6 (cone_2 G) (Y i)) →
  (∀ x ∈ cone_2 G, (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
    ∀ j, ∑ i, eval x (pderiv i (G j)) * Y i x = eval x (ξ j)) → ConvexMeasureNs16 G ξ

end ProjectiveVarieties
