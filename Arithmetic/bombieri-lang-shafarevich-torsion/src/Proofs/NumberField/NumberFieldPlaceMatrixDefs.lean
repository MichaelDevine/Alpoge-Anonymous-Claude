module
public import Proofs.NumberField.NumberFieldPlaceFinrank11

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure aux_sym_10109 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

def aux_sym_10109.AuxNs315 (A : aux_sym_10109 K n) : Prop :=
  (∀ w, (A.inf w).det ≠ 0) ∧ ∀ v ∈ A.T, (A.fin v).det ≠ 0

def aux_sym_10109.placeMatrixFinsetDef_3 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) : aux_sym_10109 K n where
  T := T
  inf w := Matrix.of fun i j => L (h_step_14247 w i) j
  fin v := Matrix.of fun i j => L (aux_sym_5389 v i) j

def expDef_13 {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁

def numberFieldLogDef_7 (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|

def placeIdealDef_2 (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def aux_sym_5846 (A : aux_sym_10109 K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ placeIdealDef_2 v ^ (-(a v i : ℤ))}

def placeExpISupDef (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)

def placeLogSumDef (A : aux_sym_10109 K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (placeIdealDef_2 v)

def aux_sym_140 (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

def AuxNs1993 (A : aux_sym_10109 K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ aux_sym_5846 A a ∧ lam k = placeExpISupDef A b (x k) ∧
    ∀ z ∈ aux_sym_5846 A a, z ∉ aux_sym_140 x k.val → lam k ≤ placeExpISupDef A b z

def auxDef_3289 (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)

abbrev finsetCardDef_28 (n s : ℕ) := {I : Finset (Fin n) // I.card = s}

def auxDef_9226 (n s : ℕ) : finsetCardDef_28 n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

def aux_decl_1017 (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((auxDef_9226 n s).symm I).1.orderEmbOfFin ((auxDef_9226 n s).symm I).2

def matrixDetDef_40 {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (aux_decl_1017 n s I) (aux_decl_1017 n s J)).det

def aux_sym_245 {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (aux_decl_1017 n s I a)).det

def auxDef_4436 (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)

def submoduleDef_2 (U : Submodule K (Fin n → K)) : ℝ := aux_decl_372 (aux_sym_245 (auxDef_4436 U))

def auxDef_4515 {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  aux_sym_245 fun a => L (J a)

def submoduleDef_34 {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) where
  carrier := {aux_sym_5885 | ∀ J : Fin k → Fin R, auxDef_4515 L J ⬝ᵥ om = 0 → auxDef_4515 L J ⬝ᵥ aux_sym_5885 = 0}
  add_mem' := by
    intro p q hp hq J aux_sym_5952
    simp [dotProduct_add, hp J aux_sym_5952, hq J aux_sym_5952]
  zero_mem' := by
    intro J _
    simp
  smul_mem' := by
    intro t p hp J aux_sym_5952
    simp [dotProduct_smul, hp J aux_sym_5952]

def auxDef_12003 {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ submoduleDef_34 L (aux_sym_245 (auxDef_4436 T)) = Submodule.span K {aux_sym_245 (auxDef_4436 T)}

end aux_sym_5167.AuxNs191.AuxNs380
