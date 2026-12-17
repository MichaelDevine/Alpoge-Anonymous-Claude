import Proofs.Prime.PrimeFinset5

noncomputable section
namespace aux_sym_5167.aux_sym_6426.AuxNs3439
open Classical MvPolynomial aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField NumberField Height Module

section AuxStruct276
def aux_sym_388 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def AuxNs587 (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ aux_sym_388 (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (aux_sym_9553 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)
def polyCoeffDef_47 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * aux_decl_911 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ)
def AuxNs302 (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ Real.exp h
def AuxNs434 {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0
def numberFieldFinrankDef_93 (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ Real.log |(discr F : ℝ)| ≤ J
def AuxNs5824 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)),
  Fintype.card σ ≤ g → 0 ≤ h → (∀ f ∈ I, AuxNs302 g h f) → (∃ u : σ → AlgebraicClosure ℚ, AuxNs434 I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), numberFieldFinrankDef_93 (G g) (G g * (1 + h)) F ∧ AuxNs434 I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)
end AuxStruct276

def aux_decl_426 (s : Fin 4 → ℤ) : ℕ :=
  ((∏ i, s i).natAbs.primeFactors.filter fun l : ℕ => ∃ i, (l : ℤ) ∣ s i ∧ ¬ (l : ℤ) ^ 7 ∣ s i).prod id
def aux_decl_113 (n : ℕ) : ℕ := 84 * (n ^ 2 + n + 1)
def aux_sym_4206 (n : ℕ) : ℕ := (9 * n) ^ 7
def aux_sym_1700 (n : ℕ) : ℕ := 2 ^ (5 * n + 5) ^ 2
def aux_sym_8643 (G : ℕ → ℕ) (n : ℕ) : ℕ := G (aux_sym_4206 n ^ 4) * (1 + aux_sym_4206 n ^ 4)
def bound (k n : ℕ) (G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  (k + 2 + (Finset.range (6 * n ^ 2 + 1)).sup fun d => ρ d (aux_sym_1700 n) (2 * aux_decl_113 n)) ^ (4 * aux_decl_113 n) * 2 ^ (aux_sym_8643 G n + aux_sym_4206 n) ^ 7
def AuxNs239 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, auxDef_210 s → Finset.univ.gcd s = 1 →
  Odd (aux_decl_426 s) → ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * aux_decl_426 s ^ (2 * aux_decl_113 ((e 3 + 3) ^ 3))

def finsetProdDef_19 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ), (∀ i, Odd (c i)) →
  (∀ i, 7 ≤ k i) → auxDef_210 (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * aux_decl_113 ((e 3 + 3) ^ 3) + 1)
def auxDef_7788 : Prop := ∀ e K G ρ, AuxNs239 e K G ρ → finsetProdDef_19 e K G ρ

variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
def aux_sym_378 {R : Type} [CommRing R] (z x y : R) (i : Fin 4) : R := c i 0 * z + c i 1 * x + c i 2 * y
def top : Polynomial ℚ := aeval ![1, Polynomial.X] (homogeneousComponent Ψ.totalDegree Ψ)
structure Frame (s : Fin 4 → ℤ) (a b d : ℤ) : Prop where
  size : aux_sym_388 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  aux_sym_4779 : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (aux_sym_378 c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  aux_sym_1139 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = aux_sym_378 c z x y
  point : auxDef_210 s ∧ Finset.univ.gcd s = 1 ∧ s = aux_sym_378 c b a d ∧ b ≠ 0 ∧ aeval ![(a / b : ℚ), d / b] Ψ = 0
def AuxNs295 : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ (∀ i, |f.coeff i| ≤ aux_sym_1700 n) ∧
  ∀ x y : AlgebraicClosure ℚ, aeval ![x, y] Ψ = 0 → (aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, aux_sym_378 c 1 x y i = 0) →
    Polynomial.aeval x f = 0
def aux_sym_126 (a b d : ℤ) (L : Type) [Field L] [Algebra ℚ L] (x y : L) : Prop := AuxNs699 ℚ L ∧ Transcendental ℚ x ∧
  ℚ⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Ψ = 0 ∧ ∃ O ∈ aux_decl_252 ℚ L, ∃ E : Derivation ℚ L L, E x = 1 ∧ (∀ g ∈ O, E g ∈ O) ∧
    O.valuation (x - algebraMap ℚ L (a / b)) < 1 ∧ O.valuation (y - algebraMap ℚ L (d / b)) < 1
def aux_sym_199 (a : Fin 7) : ℕ := if a = 0 then 1 else (6 + (a : ℕ)) / a
def AuxNs1384 {L : Type} [Field L] [Algebra ℚ L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ)) (dg : _ → ℕ)
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ aux_sym_9762 ℚ v ∧ (∃ t, aux_sym_9748 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, ((cl v).2 = 0 ∨ aux_sym_9748 (v (aux_sym_378 c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin (dg v + 1) → L, (∀ j, v (g j) ≤ 1) →
    ∃ q : Fin (dg v + 1) → ℚ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) ∧
  ∑ v ∈ T, dg v * (84 / aux_sym_199 (cl v).2) + 168 * Ψ.totalDegree < 84 * Ψ.totalDegree * f.natDegree

section
variable (k : Type) [Field k] (Q : k → Prop)
def up : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
def AuxNs149 (P : MvPolynomial (Fin 2) k) : Prop := P.totalDegree ≤ aux_sym_4206 n ∧ ∀ m, Q (P.coeff m)
def auxDef_1902 (P : MvPolynomial (Fin 2) k) : Prop := AuxNs149 n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, AuxNs149 n k Q (Polynomial.aeval (X 0) (r j))) ∧ map (Int.castRingHom k) Ψ ∣
    P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def AuxNs306 : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => map (Int.castRingHom k) Ψ ∣ P
  (∀ P ∈ [π, g, h], auxDef_1902 n Ψ f k Q P) ∧ (∀ i a j, auxDef_1902 n Ψ f k Q (E i a j)) ∧ AuxNs149 n k Q A ∧ AuxNs149 n k Q U ∧
  A.totalDegree + 2 * aux_decl_113 n < aux_decl_113 n * f.natDegree ∧ r.Monic ∧ AuxNs149 n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * aux_sym_378 c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (aux_sym_378 c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ aux_decl_113 n * E i a 6) * φ ^ (aux_decl_113 n / aux_sym_199 a) - π ^ (aux_decl_113 n / aux_sym_199 a) * E i a 5)
end

def AuxNs972 : Prop := ∀ m k (H : MvPolynomial (Fin 3) ℤ) (s : Fin 4 → ℤ), H ≠ 0 → H.IsHomogeneous k → aux_sym_388 m H →
  eval (Fin.init s) H = 0 → auxDef_210 s → Finset.univ.gcd s = 1 →
  ∃ Ψ c a b d, Frame ((m + 3) ^ 3) Ψ c s a b d
def AuxNs364 : Prop := ∀ n Ψ c s a b d, Frame n Ψ c s a b d → ∃ f, AuxNs295 n Ψ c f
def auxDef_101 : Prop := ∀ n Ψ c f s a b d, Frame n Ψ c s a b d → AuxNs295 n Ψ c f → aux_decl_911 f a b ≠ 0 →
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (x y : L), aux_sym_126 Ψ a b d L x y
def polyDef_177 : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → Odd (aux_decl_426 s) → aux_sym_126 Ψ a b d L x y → Squarefree p → p.natDegree = 3 → AuxNs284 p t z →
  ¬ AuxNs381 (aux_sym_378 c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def AuxNs20 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  Odd (aux_decl_426 s) → AuxNs295 n Ψ c f → aux_sym_126 Ψ a b d L x y → AuxNs1384 Ψ c f x y
def AuxNs5669 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  AuxNs295 n Ψ c f → aux_sym_126 Ψ a b d L x y → AuxNs1384 Ψ c f x y → AuxNs306 n Ψ c f ℚ fun _ => True
def auxDef_134 : Prop := ∀ G n Ψ c f s a b d, AuxNs5824 G → Frame n Ψ c s a b d → AuxNs295 n Ψ c f →
  (AuxNs306 n Ψ c f ℚ fun _ => True) → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    numberFieldFinrankDef_93 (aux_sym_8643 G n) (aux_sym_8643 G n) F ∧ AuxNs306 n Ψ c f F fun q => logHeight₁ q ≤ aux_sym_8643 G n
def AuxNs5498 : Prop := ∀ n (J : ℕ) Ψ c f s a b d (F : Type) [Field F] [NumberField F] (g a' b' : ℤ),
  Frame n Ψ c s a b d → AuxNs295 n Ψ c f → numberFieldFinrankDef_93 J J F → (AuxNs306 n Ψ c f F fun q => logHeight₁ q ≤ J) →
  a = g * a' → b = g * b' → IsCoprime a' b' → aux_decl_911 f a' b' ≠ 0 →
  max a'.natAbs b'.natAbs ≤ 2 ^ (J + aux_sym_4206 n) ^ 3 ∨
    aux_sym_9553 (aux_decl_911 f a' b').natAbs ^ aux_decl_113 n * max a'.natAbs b'.natAbs ^ (2 * aux_decl_113 n + 1) ≤
      aux_decl_426 s ^ aux_decl_113 n * 2 ^ (J + aux_sym_4206 n) ^ 6 * max a'.natAbs b'.natAbs ^ (aux_decl_113 n * f.natDegree)
def AuxNs303 : Prop := ∀ n Ψ c s a b d (g a' b' : ℤ), Frame n Ψ c s a b d → a = g * a' → b = g * b' →
  ∀ i, (s i).natAbs ≤ 2 ^ (3 * n + 2) * max a'.natAbs b'.natAbs

def auxDef_5252 : Prop := auxDef_9509 → auxDef_1294 → auxDef_10977 → polyDef_177
def auxDef_9069 : Prop := auxDef_3405 → auxDef_860 → polyDef_177 → AuxNs20
def auxDef_12817 : Prop := ∀ e K G ρ, AuxNs587 e K → polyCoeffDef_47 ρ → AuxNs5824 G → AuxNs972 → AuxNs364 → auxDef_101 →
  AuxNs20 → AuxNs5669 → auxDef_134 → AuxNs5498 → AuxNs303 → AuxNs239 e K G ρ

end aux_sym_5167.aux_sym_6426.AuxNs3439
