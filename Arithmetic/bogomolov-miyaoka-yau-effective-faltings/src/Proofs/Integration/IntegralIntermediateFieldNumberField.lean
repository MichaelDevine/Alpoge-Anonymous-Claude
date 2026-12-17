import Proofs.General.AuxDefs26
import Proofs.NumberField.NumberFieldFinrankIdealDefs
import Proofs.NumberField.NumberFieldPlaceMvpoly92
import Proofs.Scheme.SchemeDefs2
import Proofs.NumberField.NumberFieldPlaceMatrix18
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly71
import Proofs.NumberField.NumberFieldPlaceMatrix21
import Proofs.Scheme.SchemeNumberFieldPlace6

noncomputable section

set_option linter.unusedVariables false

namespace aux_sym_5167.AuxNs6225

open aux_sym_7037

section
open Module NumberField MvPolynomial

def numberFieldPlaceMvpolyDef_34 : Prop := ∃ c : ℕ × ℕ × ℕ × AuxNs4607 → ℕ, AuxNs5212 c ∧
  ∀ (ι : Type) [Fintype ι] (A : Finset (MvPolynomial ι ℤ)) (d : ℕ) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, aux_sym_5460 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, aux_sym_5460 p ≤ c (Fintype.card ι, d, a, aux_decl_401 ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (x : ι → E),
    finrank ℚ E ≤ d → (∀ l, x l ≠ 0) → ∃ (s : ℕ) (u : Fin s → ι → E),
      (∀ a, ∀ p ∈ A, aeval x p = 0 → ∑ l, u a l * aeval x (pderiv l p) = 0) ∧
      (∀ n ≤ d, ∀ T : Fin n → ι, (∃ p ∈ Z n, aeval (x ∘ T) p = 0) ∨ LinearIndependent E fun t a => u a (T t)) ∧
      (∀ (φ : E →+* E) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l') ∧
      (∀ (v : InfinitePlace E) a l, v (u a l / x l) ≤ Real.exp (ε * ∑ l, Height.logHeight₁ (x l))) ∧
      ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace E,
        w ((q : ℕ) : E) < 1 → ∀ l, ∃ c : E, w c ≤ 1 ∧ (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

end

section
open Module NumberField AuxNs2369

def numberFieldMvpolyFinrankDef_83 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c' : ℕ × ℕ → ℝ), AuxNs5212 c ∧ AuxNs5212 c' ∧ ∀ g d : ℕ, 2 ≤ g → ∃ (n : ℕ) (A : ℝ),
  n = c (g, d) ∧ A = c' (g, d) ∧ ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) S, finrank ℚ F ≤ d →
    C.aux_sym_2928 = g → C.finsetDef_191 S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
      AuxNs3650 n z G ∧ numberFieldMvpolyCoeffDef G ≤ bound S A A A

end

namespace AuxNs9
section
open Module NumberField AuxNs5946 MvPolynomial
open scoped Classical

def numberFieldPlaceFinrankDef_5 : Prop := ∃ c : ℕ → ℝ, AuxNs5212 c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (aux_decl_142 F + 1))

def numberFieldPlaceFinrankDef_92 : Prop := ∃ c : ℕ → ℝ, AuxNs5212 c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (aux_decl_142 F + 1))

def placeFinrankExpDef : Prop := ∃ c : ℕ → ℝ, AuxNs5212 c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ 0 ≤ C ∧ numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + aux_sym_225 l) + aux_decl_142 F + 1)

def numberFieldFinrankRingHomDef_32 : Prop := ∃ c : ℕ × ℕ → ℕ, AuxNs5212 c ∧
  ∀ d s : ℕ, ∃ D : ℕ, D = c (d, s) ∧ numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → aux_sym_7787, AuxNs395 F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E aux_sym_7787), finrank ℚ E ≤ D ∧ AuxStruct101 F ≤ AuxStruct101 E ∧
    (∀ i, AuxStruct101 E (b i)) ∧ ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)

def mvpolyFinsetAevalDef_9 : Prop := ∃ c : ℕ → ℕ, AuxNs5212 c ∧
  ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  (∀ q' ∈ Y, aux_sym_5460 q' ≤ c (aux_sym_5460 q)) ∧
  ∀ b : Fin n → aux_sym_7787, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ aux_sym_5438 b q' ≠ 0

def placeFinrankFinsetDef_3 : Prop := ∃ c : ℕ × ℕ → ℝ, AuxNs5212 c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → aux_sym_7787,
  AuxNs395 F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, aux_sym_225 l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, AuxNs4698 v l → auxDef_1205 v b

def finrankDef_63 : Prop := ∃ c : ℕ × ℕ → ℝ, AuxNs5212 c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → aux_sym_7787) (r : ℕ) (u : Fin r → Fin s → aux_sym_7787) (η : ℝ), 0 ≤ η → AuxNs395 F b → AuxNs6129 F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + aux_decl_142 F + 1)

def numberFieldPlaceMvpolyDef_23 : Prop := ∃ c : ℕ × ℕ × ℕ × AuxNs4607 → ℕ, AuxNs5212 c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, aux_sym_5460 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, aux_sym_5460 p ≤ c (d, s, a, aux_decl_401 ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), aux_sym_4585 b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, AuxNs296 v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → AuxNs38 w b u p

def mvpolyFinrankFinsetDef_4 : Prop := ∃ c : ℕ × ℕ × ℕ × AuxNs4607 → ℕ, AuxNs5212 c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, aux_sym_5460 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, aux_sym_5460 p ≤ c (d, s, a, aux_decl_401 ε)) ∧ numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → aux_sym_7787, AuxNs395 F b → ∃ (r : ℕ) (u : Fin r → Fin s → aux_sym_7787), aux_sym_4585 b u A Z ∧
      AuxNs6129 F b u (ε * (ht b + 1))

def mvpolyFinrankFinsetDef_2 : Prop := ∃ c : ℕ × ℕ × AuxNs4607 → ℕ, AuxNs5212 c ∧
  ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  (∀ p ∈ P, ∀ j, aux_sym_5460 (p.2 j) ≤ c (d, s, aux_decl_401 ε)) ∧
  numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → aux_sym_7787, AuxNs395 F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → aux_sym_7787), AuxNs4866 p.2 b u ∧ AuxNs6129 F b u (ε * (ht b + 1))

end

section
open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

def integralPolyComplexDef_2 : Prop := ∃ c' : ℕ × ℝ → AuxNs4607, AuxNs5212 c' ∧
  ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), A = (c' (N, α)).val ∧ ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)

def ringHomComplexNormDef_8 : Prop := ∃ c : ℕ × ℕ → ℝ, AuxNs5212 c ∧
  ∀ N m : ℕ, 0 < m → ∃ A : ℝ, A = c (N, m) ∧ 0 ≤ A ∧ numberFieldDef_40 fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame aux_sym_7787 K)
  (s : ℕ) (b : Fin s → aux_sym_7787) (σ : aux_sym_7787 →+* ℂ), AuxStruct207 C Y b N → ∀ φ ∈ X.R m 0, integralPolyTraceDef C X σ m φ →
    ∀ Q : aux_sym_9762 aux_sym_7787 K, Q.aux_decl_218 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A

def placeMatrixFinrankDef_6 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, AuxNs5212 c ∧
  ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, A = c (N₀, m, N) ∧ numberFieldDef_40 fun _ K _ _ _ _ _ _ C => numberFieldDef_25 fun E _ _ _ =>
  numberFieldDef_25 fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  AuxStruct101 E ≤ AuxStruct101 E' → AuxStruct207 C Y b N₀ → (∀ j, f j ∈ X.R m 0) → norm_aux C X m f γ γ' → ∃ l : AbsoluteValue aux_sym_7787 ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → aux_sym_9762 aux_sym_7787 K, (∀ j, (Q j).aux_decl_218 0 Y.x) →
      Real.exp (l v) * det_aux v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (aux_sym_10069 γ γ' / finrank ℚ E - A) ≤ T.aux_sym_134 l

def placeMatrixFinrankDef_8 : Prop := ∃ c' : ℕ × ℕ → ℝ, AuxNs5212 c' ∧
  ∀ d J : ℕ, ∃ A : ℝ, A = c' (d, J) ∧ 0 ≤ A ∧ numberFieldDef_40 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : AuxNs72 F) (X : Frame aux_sym_7787 K) (s r N g n₀ n₁ : ℕ) (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → AuxNs75 g J), AuxStruct207 C X b N →
  AuxNs6129 F b u η → aux_sym_2928 aux_sym_7787 K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.AuxNs243 F (e w j)) →
  AuxNs458 F X b (aux_decl_303 n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ auxDef_4647 C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    AuxNs1833 g n₀ n₁ c q (A * (B + ∑ l ∈ S, aux_sym_225 l + aux_decl_142 F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, AuxNs4698 v l → ∀ k,
      AuxNs306 v X b n₀ n₁ (aux_sym_192 e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        AuxNs5263 v X n₀ n₁ (aux_sym_192 e (c k)) (up q) (κ l).ν (κ l).m 0

def placeMatrixFinrankDef_7 : Prop := ∃ c' : ℕ × ℕ × ℕ → ℝ, AuxNs5212 c' ∧
  ∀ d N₀ J : ℕ, ∃ A : ℝ, A = c' (d, N₀, J) ∧ 0 ≤ A ∧ numberFieldDef_40 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : AuxNs72 F) (X : Frame aux_sym_7787 K) (s r g n₀ n₁ : ℕ) (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), AuxStruct207 C X b N₀ → AuxNs6129 F b u η → aux_sym_2928 aux_sym_7787 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.AuxNs243 F (e w j)) →
  AuxNs458 F X b (aux_decl_303 n₀ n₁) e N₀ B → (∀ l, AuxNs1701 C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    AuxNs1833 g n₀ n₁ c q (A * (B + ht b + aux_decl_142 F + 1)) ∧ ∀ (v : AbsoluteValue aux_sym_7787 ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * aux_sym_308 v b u r ≤ t * (R l * aux_sym_225 l + (2 * g - 2) * (P.aux_sym_5212 l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : aux_sym_7787) = 1 ∧ ∃ k, auxDef_643 v X b n₀ n₁ (aux_sym_192 e (c k)) (up q) J u
          (t * (R l * aux_sym_225 l + (2 * g - 2) * (P.aux_sym_5212 l - Real.log (l N₀.factorial))))

def placeMatrixFinrankDef_9 : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ), AuxNs5212 c ∧ AuxNs5212 c' ∧
  ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, A = c (g, d, N₀, J) ∧ 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, A' = c' (g, d, N₀, J, m) ∧
   numberFieldDef_40 fun F K _ _ _ _ _ _ C =>
  numberFieldDef_25 fun E _ _ _ => ∀ (Y : Frame aux_sym_7787 K) (n₀ n₁ s r : ℕ) (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), AuxStruct101 F ≤ AuxStruct101 E → finrank ℚ F ≤ d →
  aux_sym_2928 aux_sym_7787 K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → aux_sym_270 C g n₀ n₁ N₀ Y b e A₀ →
  AuxNs6129 F b u η → numberFieldMatrixDetDef_28 g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, AuxNs1701 C Y g l J (R l)) →
  Submodule.span aux_sym_7787 (.range f) = Y.R m 0 → norm_aux C Y m f γ γ' → aux_sym_10069 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * aux_sym_225 l) + (2 * g - 2) * aux_decl_142 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + aux_decl_142 F + 1))

end
end AuxNs9

section
open Module AuxNs6291 NumberField AuxNs5946 AuxNs9 IsDedekindDomain
open scoped Classical

def numberFieldMvpolyDef_14 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × AuxNs4607 → ℝ), AuxNs5212 c ∧ AuxNs5212 c₀ ∧ AuxNs5212 c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (C : AuxNs1909 F K n), aux_sym_2928 aux_sym_7787 K = g →
    ∃ (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      aux_sym_270 C g n₀ n₁ N₀ X b e A₀ ∧ aux_sym_3661 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' a : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (u : Fin r → Fin s → aux_sym_7787), (∀ j, aux_sym_5460 (p j) ≤ a) →
        AuxNs4866 p b u → ∀ ε > 0,
        numberFieldMatrixDetDef_28 g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + c' (g, n, J, m, a, aux_decl_401 ε))

def numberFieldPlaceMatrixDef_21 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × AuxNs4607 → ℝ), AuxNs5212 c ∧ AuxNs5212 c₀ ∧ AuxNs5212 c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → 
  ∃ A : ℝ, A = c' (g, n, J, d, m, aux_decl_401 ε) ∧
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K]
    (C : AuxNs1909 F K n), finrank ℚ F ≤ d → aux_sym_2928 aux_sym_7787 K = g → ∃ (Y : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (V : ℝ),
      AuxStruct207 C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ aux_sym_3661 Y b g ((N₀ + 1) ^ 2) V ∧ numberFieldDef_25 fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          AuxStruct101 F ≤ AuxStruct101 E → (∀ l, AuxNs1701 C Y g l J (R l)) →
          LinearIndependent aux_sym_7787 f → Submodule.span aux_sym_7787 (.range f) = Y.R m 0 → norm_aux C Y m f γ γ' →
            aux_sym_10069 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * aux_sym_225 l) + (2 * g - 2 + ε) * aux_decl_142 F) / finrank ℚ F + ε * C.H) + A)

def numberFieldFinrankIdealDef_30 : Prop := ∃ c : ℕ × ℕ × ℕ × AuxNs4607 → ℝ, AuxNs5212 c ∧
  ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, A = c (g, d, m, aux_decl_401 ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : AuxNs2369 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.aux_sym_2928 = g → C.finsetDef_191 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, schemeLocalRingFinsetDef C (l.valuation F).valuationSubring s ∧ aux_sym_2102 g s ≤ r l) →
    aux_sym_327 C m - aux_sym_327 C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

def numberFieldFinrankIdealDef_39 (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], AuxNs2369 F → ℝ → ℝ → Prop) : Prop :=
  ∃ c : ℕ × ℕ × AuxNs4607 → ℝ, AuxNs5212 c ∧ ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, A = c (g, d, aux_decl_401 ε) ∧
    ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.aux_sym_2928 = g → C.finsetDef_191 S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def AuxNs1758 : Prop := numberFieldFinrankIdealDef_39 fun g _ _ _ C _ e =>
  numberFieldFinrankIdealDef_12 C ((2 * g + 1) / (g - 1) * (aux_sym_327 C 2 - aux_sym_327 C 1) + e) ∧
    4 * (g - 1) * aux_sym_327 C 1 ≤ g * (aux_sym_327 C 2 - aux_sym_327 C 1) + e

def auxDef_9586 : Prop := ∃ c : ℕ → ℕ, AuxNs5212 c ∧ ∀ g, AuxStruct29.aux_sym_4585.linearMapDef_91 g 7 17 (c g)

end

namespace aux_sym_3661
open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

def auxDef_3447 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, AuxNs5212 c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ auxDef_10050 N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue aux_sym_7787 ℝ), ∀ φ ∈ X.R w 0,
  aux_sym_3628 v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → AuxNs165 v b (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → AuxNs165 v b (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ i)) (w * i) 1 A)

def ringHomAlgHomComplexDef_20 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, AuxNs5212 c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ auxDef_10050 N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  aux_sym_3628 (fun a => ‖χ (algebraMap aux_sym_7787 K a)‖) X b N w φ → AuxNs2807 (fun a => ‖χ (algebraMap aux_sym_7787 K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap aux_sym_7787 K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def integralComplexNormDef_5 : Prop := ∃ c' : AuxNs4607 → ℝ, AuxNs5212 c' ∧
  ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c' (aux_decl_401 δ) ∧ ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def ringHomComplexNormDef_12 : Prop := ∃ c : ℕ × ℕ × ℕ × AuxNs4607 → ℝ, AuxNs5212 c ∧
  ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c (N₀, N, w, aux_decl_401 δ) ∧ auxDef_10050 N₀ N w fun K _ _ X _ b => ∀ (σ : aux_sym_7787 →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, aux_sym_3628 (fun a => ‖σ a‖) X b N w φ → AuxNs2807 (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → integralRingHomComplexDef σ w ((q : aux_sym_7787) • φ) X.x ≤ 1

def placeFinrankLogDef_3 : Prop := ∃ c : ℕ → ℝ, AuxNs5212 c ∧
  ∀ N₀ : ℕ, ∃ A : ℝ, A = c N₀ ∧ numberFieldDef_25 fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ AuxNs2807 v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def placeMatrixFinrankDef : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × AuxNs4607 → ℝ, AuxNs5212 c ∧
  ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ, A = c (N₀, N, w, r, aux_decl_401 ε) ∧
  numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (f : Fin r → K),
  AuxStruct207 C X b N₀ → LinearIndependent aux_sym_7787 f → Submodule.span aux_sym_7787 (.range f) = X.R w 0 → ∃ Z : Finset aux_sym_7787,
    numberFieldDef_25 fun E _ _ _ => AuxStruct101 F ≤ AuxStruct101 E → (∀ a ∈ Z, AuxStruct101 E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), PlaceMatrixDetStruct {y | C.AuxNs243 E y} X w f γ γ' ∧
        T.aux_sym_134 (fun v => -Real.log (iSupDef_4 v X b N w f)) ≤ aux_sym_10069 γ γ' + finrank ℚ E * (ε * ht b + A)

def finrankDef_58 : Prop := ∃ c : ℕ × ℕ × AuxNs4607 → ℝ, AuxNs5212 c ∧
  ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c (N₀, g, aux_decl_401 ε) ∧ ringHomDef_95 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : AuxNs1909 F K n)
  (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (V : ℝ), (∀ y, P.AuxNs243 F y ↔ y ∈ Set.range j) → AuxStruct207 P X b N₀ →
    AuxNs6225.aux_sym_3661 X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ aux_sym_5639 C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end aux_sym_3661

namespace AuxNs1402
open Module AuxNs6291 NumberField AuxNs5946 AuxNs9

def AuxNs1238 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × AuxNs4607 → ℝ), AuxNs5212 c ∧ AuxNs5212 c₀ ∧ AuxNs5212 c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c' (g, n, aux_decl_401 ε) ∧
   ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (C : AuxNs1909 F K n), aux_sym_2928 aux_sym_7787 K = g →
  ∃ (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (V₁ V₂ : ℝ) (Z : Finset aux_sym_7787), AuxStruct207 C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ aux_sym_6503 X b (33 * N₀ ^ 2) 1 V₁ ∧ aux_sym_6503 X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ numberFieldDef_25 fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, AuxStruct101 E a) → (∀ v ∈ S, AuxNs397 g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def logDef_86 : Prop := ∃ c : ℕ × ℕ → ℕ, AuxNs5212 c ∧
  ∀ g N₀ : ℕ, ∃ M : ℕ, M = c (g, N₀) ∧ M ≠ 0 ∧ numberFieldDef_40 fun _ K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (s : ℕ)
  (b : Fin s → aux_sym_7787) (v : AbsoluteValue aux_sym_7787 ℝ) (y : ℝ), AuxStruct207 C X b N₀ → IsNonarchimedean v → matrixDetExpDef_2 g v X y →
    AuxNs397 g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def finrankDef_68 : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × AuxNs4607 → ℝ, AuxNs5212 c ∧
  ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ, A = c (N₀, N, w, g, aux_decl_401 ε) ∧
  aux_sym_3661.ringHomDef_95 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : AuxNs1909 F K n) (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787)
    (V : ℝ), aux_sym_2928 aux_sym_7787 K = g → (∀ y, P.AuxNs243 F y ↔ y ∈ Set.range j) → AuxStruct207 P X b N₀ → aux_sym_6503 X b N w V →
      finrank ℚ F * (V + A) ∈ aux_sym_5639 C w ∧ ∀ h ∈ aux_sym_5639 C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end AuxNs1402

namespace AuxStruct29
open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

def AuxNs1044 : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ × ℕ × ℕ → ℝ), AuxNs5212 c ∧ AuxNs5212 c₀ ∧
  ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), N = c (g, n, n₀, n₁) ∧ A = c₀ (g, n, n₀, n₁) ∧ 0 ≤ A ∧
  numberFieldDef_40 n fun F K _ _ _ _ _ C => aux_sym_2928 aux_sym_7787 K = g → ∃ (L : ℕ) (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787)
    (e : ∀ w, Fin (dim g w) → K), AuxNs177 g n₀ n₁ N L C.z X b e ∧ aux_sym_270 C g n₀ n₁ N X b e A

namespace aux_sym_4585

def AuxNs5350 : Prop := ∃ c : ℕ × ℝ × AuxNs4607 → ℝ, AuxNs5212 c ∧
  ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  linearMapDef_91 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∀ a : ℕ, (∀ j, aux_sym_5460 (p j) ≤ a) →
  ∃ A₂ : ℝ, A₂ = c (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, aux_decl_401 ε) ∧ numberFieldDef_40 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame aux_sym_7787 K)
    (b : Fin s → aux_sym_7787) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → aux_sym_7787) (f₁ : Fin g → K) Z V,
      AuxNs177 g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → finrankLogFinsetDef X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → AuxNs4866 p b u →
        numberFieldMatrixDetDef_28 g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end aux_sym_4585
end AuxStruct29

end aux_sym_5167.AuxNs6225

namespace aux_sym_5167.aux_sym_7037
open AuxNs6225 AuxNs9 AuxNs6291

def AuxNs6397 : Prop := AuxNs1230 → placeFinrankExpDef
def auxDef_5375 : Prop := AuxNs1230 → numberFieldFinrankRingHomDef_32
def AuxNs2042 : Prop := mvpolyFinsetAevalDef_9
def auxDef_9948 : Prop := AuxNs1230 → numberFieldFinrankRingHomDef_32 → placeFinrankFinsetDef_3
def auxDef_1492 : Prop := AuxNs1230 → AuxStruct317 → placeFinrankFinsetDef_3 → finrankDef_63
def computableDef_43 : Prop := ∀ G : ℕ → ℕ, Computable G → AuxStruct276.auxDef_232 G → numberFieldPlaceMvpolyDef_34
def auxDef_5073 : Prop := numberFieldPlaceMvpolyDef_34 → numberFieldPlaceMvpolyDef_23
def auxDef_10988 : Prop := AuxNs1230 → numberFieldFinrankRingHomDef_32 → numberFieldPlaceMvpolyDef_23 → mvpolyFinrankFinsetDef_4
def AuxNs1478 : Prop := mvpolyFinrankFinsetDef_4 → mvpolyFinsetAevalDef_9 → AuxNs9.AuxNs985 → mvpolyFinrankFinsetDef_2
def AuxNs884 : Prop := Val.AuxNs263 → AuxNs9.aux_decl_748 → finsetEvalSumDef_2 → ringHomComplexNormDef_8
def auxDef_3987 : Prop := AuxNs1230 → AuxStruct260 → matrixDetSumDef_15 → ringHomComplexNormDef_8 → placeMatrixFinrankDef_6
def auxDef_12704 : Prop := AuxNs1230 → Val.AuxNs263 → AuxNs9.aux_decl_748 → placeValuationLogDef → placeFinsetDef_3 → placeMatrixDetDef_3 → placeFinrankExpDef → placeMatrixFinrankDef_8
def auxDef_5768 : Prop := AuxNs1230 → AuxStruct317 → placeFinrankFinsetDef_3 → placeMatrixFinrankDef_8 → placeMatrixFinrankDef_7
def auxDef_2159 : Prop := AuxNs1230 → AuxStruct317 → AuxNs9.aux_decl_748 → finrankDef_26 → placeFinrankLogDef → finrankDef_63 → placeMatrixFinrankDef_6 →
  placeMatrixFinrankDef_7 → placeMatrixFinrankDef_9
def auxDef_7202 : Prop := AuxNs1230 → AuxNs9.aux_decl_748 → mvpolyFinrankFinsetDef_2 → placeMatrixFinrankDef_9 → numberFieldMvpolyDef_14 → numberFieldPlaceMatrixDef_21
def auxDef_2143 : Prop := aux_sym_3661.AuxStruct184 → aux_sym_3661.ringHomComplexNormDef_12
def auxDef_10926 : Prop := aux_sym_3661.AuxStruct184 → aux_sym_3661.ringHomComplexNormDef_12 → aux_sym_3661.placeMatrixFinrankDef
def auxDef_8508 : Prop := aux_sym_3661.AuxStruct184 → aux_sym_3661.placeMatrixFinrankDef → aux_sym_3661.finrankDef_58
def auxDef_13366 : Prop := aux_sym_3661.AuxStruct184 → aux_sym_3661.placeFinsetSumDef → numberFieldDef_165 → aux_sym_3661.finrankDef_58 → numberFieldMvpolyFinrankDef_83 →
  numberFieldPlaceMatrixDef_21 → numberFieldFinrankIdealDef_30
def auxDef_10467 : Prop := aux_sym_3661.AuxStruct184 → AuxNs1402.logDef_86
def auxDef_943 : Prop := aux_sym_3661.AuxStruct184 → AuxNs96.AuxNs263 → ringHomComplexNormDef_8 → aux_sym_3661.placeMatrixFinrankDef → AuxNs1402.finrankDef_68
def auxDef_3792 : Prop := aux_sym_3661.AuxStruct184 → numberFieldDef_165 → AuxNs1402.placeLogDef → numberFieldMvpolyFinrankDef_83 → AuxNs1402.AuxNs1238 → AuxNs1402.logDef_86 → AuxNs1402.finrankDef_68 →
  AuxNs1758
def auxDef_11528 : Prop := Loc.AuxNs210 → auxDef_9586
def auxDef_8691 : Prop := auxDef_9586 → AuxStruct29.AuxNs345 → AuxStruct29.AuxNs1044 → AuxStruct29.aux_sym_4585.AuxNs5350 → numberFieldMvpolyDef_14
def auxDef_3506 : Prop := numberFieldDef_9 → numberFieldDef_220 → numberFieldFinrankIdealDef_30 → AuxNs1758 → AuxNs2938 ∧ numberFieldFinrankIdealDef_11 ∧ numberFieldFinrankIdealDef_44

end aux_sym_5167.aux_sym_7037
