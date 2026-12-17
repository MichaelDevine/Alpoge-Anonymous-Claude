module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6103
open aux_sym_4157 NumberField Height Real Module MvPolynomial

def aux_decl_909 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure aux_sym_280 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  aux_sym_5798 : ℕ
  aux_sym_10853 : ℕ
  aux_sym_7565 : Fin aux_sym_5798 → Fin (P.M + 1)
  s : Fin aux_sym_5798 → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin aux_sym_5798 → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with aux_sym_7565 t = b, aux_decl_909 P b (r t * s t) = den
  c : Fin aux_sym_5798 → Fin N → Fin aux_sym_10853 → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin aux_sym_5798 → Fin aux_sym_10853 → Fin m → Fin P.n → P.K
  expand : ∀ t i, aux_decl_909 P (aux_sym_7565 t) (s t) * (f i / P.x (aux_sym_7565 t) ^ k) =
    ∑ a, aux_decl_909 P (aux_sym_7565 t) (c t i a) * ∏ l, P.aux_sym_10671 (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    aux_decl_909 P (aux_sym_7565 t) (s t * P.g j ^ n) * u t a l i = aux_decl_909 P (aux_sym_7565 t) p ∧
    aux_decl_909 P (aux_sym_7565 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = aux_decl_909 P (aux_sym_7565 t) p'

def aux_sym_4393 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def numberFieldPlaceAevalDef_2 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure NumberFieldPlaceISupStruct {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ} (k R : ℕ) (y : κ → F) (x : μ → F)
    (J : B → F) (U : B → ι → F) (aux_sym_8494 : FinitePlace F → Prop) (aux_sym_7233 : Fin m → InfinitePlace F → B)
    (h_step_19602 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i, w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (aux_sym_7233 l w))
  finite : ∀ (w : FinitePlace F) i, w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (h_step_19602 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ aux_sym_8494 w → ∀ l i, w (U (h_step_19602 l w) i) = 1

def mvpolyAevalDef_25 (P : Pair) {F : Type} [Field F] [CharZero F] (y : Fin (P.M + 1) → F) : Prop :=
  ∀ (e : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), p.IsHomogeneous e → aeval P.x p = 0 → aeval y p = 0

def AuxNs1857 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K),
  (∀ i, P.prodDef_20 m k (f i)) → Nonempty (aux_sym_280 P m k f)

def numberFieldPlaceFinsetDef_6 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), f ≠ 0 → aux_sym_280 P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (G : Finset P.K), 0 < R ∧ (∀ a i, u a i ≠ 0) ∧
    (∀ a, P.aux_sym_10671 (u a) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), (∀ g ∈ G, g ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.aux_sym_10671 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (aux_sym_7233 : Fin m → InfinitePlace F → Fin n) (h_step_19602 : Fin m → FinitePlace F → Fin n),
        NumberFieldPlaceISupStruct k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.aux_sym_10671 (u a)))
          (fun a i => z.val (u a i)) (numberFieldPlaceAevalDef_2 P fun b => z.val (P.x b)) aux_sym_7233 h_step_19602

def AuxNs5265 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B] [Fintype ι] [Fintype κ]
  [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (aux_sym_8494 : FinitePlace F → Prop)
  (aux_sym_7233 : Fin m → InfinitePlace F → B) (h_step_19602 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 →
  (∀ a, J a ≠ 0) → (∀ a i, U a i ≠ 0) → {w | aux_sym_8494 w}.Finite → NumberFieldPlaceISupStruct k R y x J U aux_sym_8494 aux_sym_7233 h_step_19602 →
  logHeight y ≤ k * logHeight x + ∑ l, aux_sym_5267 J U (aux_sym_7233 l) (h_step_19602 l) + m * (∑ᶠ (w) (_ : aux_sym_8494 w), aux_sym_4393 w) +
    (m + 2) * finrank ℚ F * log R

def numberFieldFinrankAevalDef_3 : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
  P.logSumDef_13 y = (∑ᶠ (w) (_ : numberFieldPlaceAevalDef_2 P y w), aux_sym_4393 w) / finrank ℚ F ∧ 0 ≤ P.logSumDef_13 y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | numberFieldPlaceAevalDef_2 P y w}.Finite)

def auxDef_345 : Prop := ∀ (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ), numberFieldFinrankFinsetDef_17 𝒟 err →
  ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.prodDef_20 m k (f i)) → f ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ U : P.AuxNs5284 f, ∀ d ∈ 𝒟, ∃ C C' : ℝ, P.numberFieldFinrankAlgHomDef_32 m k U d ε fun L => m * (err C L / d) + C'

def auxDef_7078 : Prop := AuxNs1857 → numberFieldPlaceFinsetDef_6 → AuxNs5265 → numberFieldFinrankAevalDef_3 → auxDef_345

def auxDef_13034 : Prop := numberFieldFinrankAevalDef_3 → auxDef_345 → auxDef_11532 ∧ auxDef_10996

def numberFieldFinrankLogDef_82 : Prop := ∃ (P : Pair) (f : Fin 2 → P.K), (∀ i, P.prodDef_20 1 0 (f i)) ∧ ∀ U : P.AuxNs5284 f, ∃ B : ℝ,
  ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.numberFieldFinrankAlgHomDef_32 1 0 U d ε err →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ B ∨ (1 - ε) * ht x ≤ finrankIdealLogDef_6 x + err (log |(discr F : ℝ)|)

def auxDef_10512 : Prop := numberFieldFinrankLogDef_82 → AuxNs3396

def mvpolyAlgHomSubalgebraDef : Prop := ∀ (P : Pair) (A : Subalgebra ℚ P.K) (hx : ∀ b, P.x b ∈ A), A.FG →
  ∃ (e : ℕ) (G : MvPolynomial (Fin (P.M + 1)) ℤ), G.IsHomogeneous e ∧ aeval P.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] (y : Fin (P.M + 1) → F), y 0 = 1 → mvpolyAevalDef_25 P y → aeval y G ≠ 0 →
      ∃ φ : A →ₐ[ℚ] F, ∀ b, φ ⟨P.x b, hx b⟩ = y b

def numberFieldMvpolyPrimeDef_4 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → 0 < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) → Prime F

structure AuxNs400 {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aux_sym_3256 : e 0 = 0
  aux_sym_8284 : ∀ b, P.x b = ι (γ b) * z (e b)
  aux_sym_1139 : ∀ i, ∃ b, e b = i
  aux_sym_5914 : ∀ b c, ι c ∈ P.aux_sym_7565 b
  empty : ∀ j, P.g j = 1
  aux_sym_7162 : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d → (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.aux_sym_1508 j (z i.succ.castSucc) = if i = j then 1 else 0

def numberFieldMvpolyPrimeDef_3 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin (n + 2)) K),
  2 ≤ N → F.IsHomogeneous N → Prime F → pderiv (Fin.last _) F ≠ 0 →
  ∃ (P : Pair) (h : n = P.n), Nonempty (AuxNs400 P (rename (Fin.cast (congrArg (· + 2) h)) F))

def numberFieldMvpolyAevalDef_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair) (N : ℕ)
  (F : MvPolynomial (Fin (P.n + 2)) K) (X : AuxNs400 P F), P.n + 2 < N → F.IsHomogeneous N →
  (∀ x : Fin (P.n + 2) → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∀ i, P.prodDef_20 1 0 (X.z i / eval₂ X.ι X.z (pderiv (Fin.last _) F))

def auxDef_10326 : Prop := mvpolyAlgHomSubalgebraDef → numberFieldMvpolyPrimeDef_4 → numberFieldMvpolyPrimeDef_3 → numberFieldMvpolyAevalDef_2 → auxDef_833

theorem of_sum_lem_22 (cover : AuxNs1857) (aux_sym_5639 : numberFieldPlaceFinsetDef_6) (sum : AuxNs5265) (count : numberFieldFinrankAevalDef_3)
    (aux_sym_4531 : auxDef_7078) (aux_sym_5805 : auxDef_13034) : auxDef_11532 ∧ auxDef_10996 :=
  aux_sym_5805 count (aux_sym_4531 cover aux_sym_5639 sum count)

theorem aux_lem_4911 (pair : numberFieldFinrankLogDef_82) (glue : auxDef_10512) : AuxNs3396 := glue pair

theorem aux_lem_19584 (points : mvpolyAlgHomSubalgebraDef) (prime : numberFieldMvpolyPrimeDef_4) (model : numberFieldMvpolyPrimeDef_3)
    (residue : numberFieldMvpolyAevalDef_2) (glue : auxDef_10326) : auxDef_833 := glue points prime model residue

end aux_sym_5167.V.AuxNs6103
