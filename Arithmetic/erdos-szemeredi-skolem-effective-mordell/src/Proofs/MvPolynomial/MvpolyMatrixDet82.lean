module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype Matrix
open scoped Nat

def AuxNs3572 {k σ μ ι : Type} [Field k] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ k)) (β : ℕ) : Prop :=
  (∀ x, A *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}) ∧
    ∀ (x : ι → MvPolynomial σ k) (e : ℕ), (∀ m, ((A *ᵥ x) m).totalDegree ≤ e) →
      ∃ x', A *ᵥ x' = A *ᵥ x ∧ ∀ i, (x' i).totalDegree ≤ e + β

def mvpolyMatrixCardDef_10 (n : ℕ) (β : ℕ → ℕ) : Prop := ∀ (g : ℕ) (k μ ι : Type) [Field k] [Infinite k] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial (Fin n) k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) → AuxNs3572 A (β g)

def auxDef_8252 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, g => auxDef_8252 n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def auxDef_5079 : Prop := ∀ (k : Type) [Field k] [Infinite k] (n : ℕ) (P : MvPolynomial (Fin (n + 1)) k), P ≠ 0 →
  ∃ ψ : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k, (∀ Q, (ψ Q).totalDegree = Q.totalDegree) ∧
    (ψ P).coeff (Finsupp.single 0 P.totalDegree) ≠ 0

def AuxNs6186 : Prop := ∀ (k : Type) [Field k] (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) k),
  P.coeff (Finsupp.single 0 P.totalDegree) ≠ 0 → ∃ q r, Q = P * q + r ∧ q.totalDegree ≤ Q.totalDegree ∧
    r.totalDegree ≤ Q.totalDegree ∧ (r = 0 ∨ r.degreeOf 0 < P.totalDegree)

def mvpolyMatrixFinsetDef_2 : Prop := ∀ (k σ μ ι : Type) [Field k] [Fintype μ] [Fintype ι] [DecidableEq ι] (g : ℕ)
  (A : Matrix μ ι (MvPolynomial σ k)), card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
  ∃ (T : Finset ι) (Δ : MvPolynomial σ k) (a : Matrix T μ (MvPolynomial σ k)), Δ ≠ 0 ∧ Δ.totalDegree ≤ g ^ 2 ∧
    (∀ i m, (a i m).totalDegree ≤ g ^ 2) ∧ (∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2) ∧
    (∀ i j : T, (a * A) i j = if i = j then Δ else 0) ∧ ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0

def auxDef_11281 : Prop := ∀ n β, mvpolyMatrixCardDef_10 n β → mvpolyMatrixCardDef_10 (n + 1) fun g => β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def mvpolyMatrixCardDef_8 : Prop := ∀ (g : ℕ) (k σ μ ι : Type) [Field k] [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
    AuxNs3572 A (auxDef_8252 (card σ) g)

def aux_sym_270 (g : ℕ) {σ μ ι : Type} [Fintype σ] [Fintype μ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)) : Prop :=
  card σ + card μ + card ι ≤ g ∧ ∀ m i, aux_sym_388 g (A m i)

abbrev aux_sym_1546 (Λ : Type) [CommRing Λ] {σ : Type} : MvPolynomial σ ℤ →+* MvPolynomial σ Λ := map (Int.castRingHom Λ)

abbrev mvpolyIdealDef_4 (Λ : Type) [CommRing Λ] {σ κ : Type} (f : κ → MvPolynomial σ ℤ) : Ideal (MvPolynomial σ Λ) :=
  Ideal.span (Set.range fun j => aux_sym_1546 Λ (f j))

variable (G : ℕ → ℕ)

def AuxNs291 : Prop := ∀ n g, n ≤ g → auxDef_8252 n g ≤ G g

def mvpolyMatrixDef_15 (P : ∀ (Λ : Type) [CommRing Λ], Prop) : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ]
  [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)), aux_sym_270 g A → ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)),
    aux_sym_270 (G g) B ∧ A * B = 0 ∧ ∀ (Λ : Type) [CommRing Λ], P Λ → IsUnit ((G g)! : Λ) →
      ∀ x, A.map (aux_sym_1546 Λ) *ᵥ x = 0 → ∃ z, B.map (aux_sym_1546 Λ) *ᵥ z = x

def auxDef_2331 : Prop := mvpolyMatrixDef_15 G fun _ _ => True

def mvpolyMatrixDef : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)), aux_sym_270 g A → ∀ (n : ℕ) (b : μ → MvPolynomial σ ℤ), n ≠ 0 →
    (∃ x, A *ᵥ x = n • b) → ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = (G g)! ^ a • b

def auxDef_46 : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (b : μ → MvPolynomial σ ℤ), aux_sym_270 g A → (∀ m, aux_sym_388 g (b m)) →
  (∃ x, A.map (aux_sym_1546 ℚ) *ᵥ x = aux_sym_1546 ℚ ∘ b) →
    ∃ (N : ℕ) (x : ι → MvPolynomial σ ℤ), 0 < N ∧ N ≤ G g ∧ (∀ i, aux_sym_388 (G g) (x i)) ∧ A *ᵥ x = N • b

def auxDef_4815 : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ),
  card σ + card κ ≤ g → (∀ j, aux_sym_388 g (f j)) → (∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) →
    (((G g)! : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f)

def auxDef_95 : Prop := ∀ (g : ℕ) (k σ κ : Type) [Field k] [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ k)
  (h F : MvPolynomial σ k), card σ + card κ ≤ g → (∀ j, (f j).totalDegree ≤ g) → h.totalDegree ≤ g →
  (∃ a, h ^ a * F ∈ Ideal.span (Set.range f)) → ∃ a ≤ F.totalDegree + G g, ∃ c : κ → MvPolynomial σ k,
    h ^ a * F = ∑ j, c j * f j ∧ ∀ j, (c j).totalDegree ≤ G g * (F.totalDegree + 1)

def mvpolyMatrixIdealDef : Prop := ∀ (g : ℕ) (σ μ ι κ : Type) [Fintype σ] [Fintype μ] [Fintype ι] [Fintype κ]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ), aux_sym_270 g A → card κ ≤ g → (∀ j, aux_sym_388 g (f j)) →
  ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)), aux_sym_270 (G g) B ∧
    (∀ i j, (A * B) i j ∈ Ideal.span (Set.range f)) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) →
      ∀ x, (∀ i, (A.map (aux_sym_1546 Λ) *ᵥ x) i ∈ mvpolyIdealDef_4 Λ f) → ∃ z, B.map (aux_sym_1546 Λ) *ᵥ z = x

def AuxNs315 : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (h : MvPolynomial σ ℤ), card σ + card κ ≤ g → (∀ j, aux_sym_388 g (f j)) → aux_sym_388 g h →
  (∀ x, aux_sym_1546 ℚ h * x ∈ mvpolyIdealDef_4 ℚ f → x ∈ mvpolyIdealDef_4 ℚ f) →
    ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) → ∀ x, aux_sym_1546 Λ h * x ∈ mvpolyIdealDef_4 Λ f → x ∈ mvpolyIdealDef_4 Λ f

def mvpolyIdealCardDef : Prop := ∀ (g : ℕ) (σ κ ν : Type) [Fintype σ] [Fintype κ] [Fintype ν]
  (f : κ → MvPolynomial σ ℚ) (h : ν → MvPolynomial σ ℚ) (n : ν → ℤ), card σ + card κ + card ν ≤ g →
  (∀ j, (f j).totalDegree ≤ g) → (∀ i, (h i).totalDegree ≤ g) →
  (∀ x, (∑ i, n i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)) → ∃ n' : ν → ℤ,
    (∀ i, (n' i).natAbs ≤ G g) ∧ ∀ x, (∑ i, n' i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)

def auxDef_8023 {σ : Type} [DecidableEq σ] (I : Ideal (MvPolynomial σ ℤ)) (T : Finset σ) (e : T → MvPolynomial σ ℤ)
    (h : MvPolynomial σ ℤ) (x : σ → ℂ) : Prop := (∀ i, e i ∈ I) ∧ (∀ F ∈ I, h * F ∈ Ideal.span (Set.range e)) ∧
  aeval x (h * (Matrix.of fun i j : T => pderiv (j : σ) (e i)).det) ≠ 0

def AuxNs6103 : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [DecidableEq σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (T : Finset σ) (x : σ → ℂ), card σ + card κ ≤ g → (∀ j, aux_sym_388 g (f j)) → (∀ j, aeval x (f j) = 0) →
  (∃ e h, auxDef_8023 (Ideal.span (Set.range f)) T e h x) →
    ∃ (s : T → κ) (h : MvPolynomial σ ℤ), aux_sym_388 (G g) h ∧ auxDef_8023 (Ideal.span (Set.range f)) T (f ∘ s) h x

def AuxNs403 : Prop := auxDef_2331 G ∧ mvpolyMatrixDef G ∧ auxDef_46 G ∧ auxDef_4815 G ∧ auxDef_95 G ∧ mvpolyMatrixIdealDef G ∧
  AuxNs315 G ∧ mvpolyIdealCardDef G ∧ AuxNs6103 G

def auxDef_5347 : Prop := auxDef_5079 → AuxNs6186 → mvpolyMatrixFinsetDef_2 → auxDef_11281
def auxDef_10242 : Prop := auxDef_11281 → mvpolyMatrixCardDef_8
def auxDef_8477 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs291 G'
def auxDef_5267 : Prop := mvpolyMatrixCardDef_8 → ∀ G G', Lift G G' → AuxNs291 G → mvpolyMatrixDef_15 G' fun Λ _ => IsField Λ
def auxDef_14065 : Prop := ∀ G G', Lift G G' → mvpolyMatrixDef_15 G (fun Λ _ => IsField Λ) → mvpolyMatrixDef G'
def auxDef_5205 : Prop := ∀ G G', Lift G G' → mvpolyMatrixDef_15 G (fun Λ _ => IsField Λ) → mvpolyMatrixDef G → auxDef_2331 G'
def auxDef_12706 : Prop := mvpolyMatrixCardDef_8 → ∀ G G', Lift G G' → AuxNs291 G → auxDef_46 G'
def auxDef_9364 : Prop := ∀ G G', Lift G G' → auxDef_46 G → auxDef_4815 G'
def AuxNs3488 : Prop := mvpolyMatrixCardDef_8 → ∀ G G', Lift G G' → AuxNs291 G → auxDef_95 G'
def auxDef_14104 : Prop := ∀ G G', Lift G G' → auxDef_2331 G → mvpolyMatrixIdealDef G'
def auxDef_4578 : Prop := ∀ G G', Lift G G' → mvpolyMatrixIdealDef G → auxDef_46 G → AuxNs315 G'
def auxDef_2611 : Prop := mvpolyMatrixCardDef_8 → ∀ G G', Lift G G' → AuxNs291 G → mvpolyIdealCardDef G'
def auxDef_11532 : Prop := ∀ G G', Lift G G' → mvpolyMatrixIdealDef G → AuxNs6103 G'

end aux_sym_5167.AuxNs2876
