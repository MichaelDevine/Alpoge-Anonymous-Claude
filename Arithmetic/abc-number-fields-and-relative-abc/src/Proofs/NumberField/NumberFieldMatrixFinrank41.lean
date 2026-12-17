import Proofs.NumberField.NumberFieldPlaceMatrix56
import Proofs.NumberField.NumberFieldFinrankZmod2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

def AuxNs4581 (A : AuxStruct6) : Prop := MatrixStruct3 A.B ∧ matrixFinrankLogDef A.dg

def auxDef_9464 (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) {ι : Type} [Fintype ι]
    (S : A.M.Sub ι) : ℝ :=
  A.dg.deg S + Real.log q * A.B.aux_sym_7820 q S n

def numberFieldFinrankLogDef_81 (F : Type) [Field F] [NumberField F] (m r : ℕ) : ℝ :=
  r * numberFieldFinrankLogDef_17 F + 2 * (aux_sym_9945 m + m * (1 + Real.log (Module.finrank ℚ F)))

def auxDef_10032 {R : Type} [CommRing R] (ℓ : ℕ) (a b : R) : Prop :=
  ∃ (x y : R) (m : ℕ), ¬ ℓ ∣ m ∧ x * a + y * b = m

def auxDef_10585 {R : Type} [CommRing R] (ℓ : ℕ) (a u : R) : Prop := ∃ m : ℕ, ¬ ℓ ∣ m ∧ a ∣ m * u

def matrixDef_96 : Prop := ∀ (R : Type) [CommRing R] (s Q : R), IsCoprime s Q →
  ∃ t t' : ∀ e : ℕ, Matrix (Fin e) (Fin e) R, ∀ e, t' e * t e = 1 ∧ aux_sym_10033.aux_sym_8762 (s, Q) e =
      aux_sym_10033.aux_sym_8762 ((0 : R), (1 : R)) e * t e ∧
    t (e + 1) * aux_sym_10033.auxDef_4167 Q (-s) e = aux_sym_10033.auxDef_4167 (1 : R) 0 e * t e

def AuxNs3661 : Prop := ∀ (R : Type) [CommRing R] (s Q : R) (e : ℕ), ∃ r :
    Matrix (Fin e) (Fin (e + 1)) R,
  r * aux_sym_10033.auxDef_4167 Q (-s) e = Q ^ e • (1 : Matrix (Fin e) (Fin e) R) ∧ ∀ i j, r i j = 0 ∨ ∃ a < e,
      r i j = s ^ a * Q ^ (e - 1 - a)

def AuxNs4141 : Prop := ∀ (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R : ℕ),
    (A.aux_sym_68 q).aux_sym_10069 n = 0 → A.AuxNs1526 y →
  aux_sym_10033.AuxNs2652 y R → A.logDef_120 q n y = -∑ j ∈ Finset.range (2 * R),
      auxDef_9464 A q n (y.step ((R : ℝ) - j))

def AuxNs1331 : Prop := ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (q : Nat.Primes) (n : A.X q),
    (A.aux_sym_68 q).aux_sym_10069 n = 0 →
  ∑ v, -A.logDef_120 q n (E.z v) - 720 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤
      auxDef_9464 A q n (E.aux_decl_973 (2 * E.aux_sym_5734))

def logDef_104 : Prop := ∀ (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) (s : A.AuxStruct4) (Q e : ℕ)
    (S : A.M.Sub (Fin e)), AuxNs4581 A →
  A.B.aux_decl_355 q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q → A.B.toAuxStruct53.AuxNs457 S →
  auxDef_9464 A q n (S.map (aux_sym_137 (aux_sym_10033.auxDef_4167 (Q : A.AuxStruct4) (-s) e)) : A.M.Sub (Fin (e + 1))) ≤
    auxDef_9464 A q n S - aux_sym_3844.aux_sym_6360 S * Real.log Q + numberFieldFinrankLogDef_81 A.F (2 * e + 1) e

def logFinsetSumDef_14 : Prop := ∀ (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) (s : A.AuxStruct4) (Q j : ℕ)
    (S : A.M.Sub (Fin (j + 1)))
  (𝔓 : Finset Nat.Primes), AuxNs4581 A → A.B.aux_decl_355 q n → 0 < Q → IsCoprime s Q →
      house (s : A.F) ≤ Q →
  A.B.toAuxStruct53.AuxNs457 S → q ∉ 𝔓 → let t := aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)
  auxDef_9464 A q n S - auxDef_9464 A q n (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 t) (⊥ : A.M.Sub Unit)) -
      auxDef_9464 A q n (S.map (aux_sym_137 t) : A.M.Sub Unit) + ∑ ℓ ∈ 𝔓,
          Real.log ℓ * (A.B.matrixEnnrealNnrealDef_3 ℓ t S).toReal ≤
    j * Real.log Q * aux_sym_3844.aux_sym_6360 (S.map (aux_sym_137 t) : A.M.Sub Unit) + numberFieldFinrankLogDef_81 A.F (j + 2) 1

def matrixFinsetDef_7 (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit :=
  ((Finset.range r).sup fun i => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.B.aux_sym_2528 ℓ (Z i))) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.aux_sym_68 ℓ).T.o

def normEnnrealFinsetDef : Prop := ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (Z : ℕ → A.M.Sub Unit) (r : ℕ)
    (U : A.M.Sub Unit), a ≠ 0 →
  Monotone Z → ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim *
    ∑ i ∈ Finset.range r, max (aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 (Z i)) 0) ≤
        (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (matrixFinsetDef_7 A ℓ a Z r)

def matrixSumDef_8 : Prop := ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (k : ℕ) (a : Fin k → A.AuxStruct4)
    (Y : Fin k → (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit)
  (X : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit) (U : A.M.Sub Unit), (Pairwise fun v w => auxDef_10032 ℓ (a v) (a w)) →
  (∀ v, A.B.op ℓ (Matrix.of fun _ _ : Unit => a v) (A.aux_sym_68 ℓ).T.o ≤ Y v ∧ X ≤ Y v) →
  ∑ v, (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (Y v) ≤ (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) X

def auxDef_1266 : Prop := ∀ (A : AuxStruct6) {k R H N z} (C : A.AuxStruct209 k R H N z) (ℓ : Nat.Primes)
    (s a : A.AuxStruct4) (Q e : ℕ) (v : Fin k),
  auxDef_10585 ℓ a (s - N v * Q) → A.B.op ℓ (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) e) (A.B.aux_sym_2528 ℓ (C.E.aux_decl_973 e)) ≤
    matrixFinsetDef_7 A ℓ a (fun i => (z v).step ((R : ℝ) - i)) (2 * R)

def numberFieldFinrankIdealDef_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (u : Fin k → 𝓞 F) (X : ℝ),
    (∀ v, u v ≠ 0) → 0 ≤ X →
  (Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧
      (D : 𝓞 F) ∈ Ideal.span {u v, u w}) →
  ∃ (𝔓 : Finset Nat.Primes) (a : Nat.Primes → Fin k → 𝓞 F),
      (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (u v)) ∧
    (∀ ℓ v, a ℓ v ≠ 0 ∧ auxDef_10585 ℓ (a ℓ v) (u v)) ∧
        (∀ ℓ : Nat.Primes, Pairwise fun v w => auxDef_10032 ℓ (a ℓ v) (a ℓ w)) ∧
    ∀ v, let x := ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ
               (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ F)
      aux_sym_4393 (u v) - k * X ≤ x ∧ x ≤ aux_sym_4393 (u v)

def AuxNs2781 : Prop := ∀ (A : AuxStruct6) (y z : A.M.F) (R' R : ℕ), aux_sym_10033.AuxNs2652 y R' →
    aux_sym_10033.AuxNs2652 z R →
  (R' + y.aux_sym_181) * (R - z.aux_sym_181) - aux_sym_2804 y.aux_sym_2728 * aux_sym_2804 z.aux_sym_2728 ≤ ∑ j ∈ Finset.range (2 * R'),
      ∑ i ∈ Finset.range (2 * R),
    max (aux_sym_3844.aux_sym_6360 (y.step ((R' : ℝ) - j)) - aux_sym_3844.aux_sym_6360 (z.step ((R : ℝ) - i))) 0

def AuxNs4268 : Prop := ∀ (A : AuxStruct6) {k R H N z} (C : A.AuxStruct209 k R H N z) (s : A.AuxStruct4) (Q : ℕ),
    (∀ v, s ≠ N v * Q) → 0 < Q →
  A.AuxNs1526 (aux_decl_476 C s Q) ∧ aux_sym_10033.AuxNs2652 (aux_decl_476 C s Q) (k * R) ∧ (aux_decl_476 C s Q).aux_sym_181 = ∑ v, (z v).aux_sym_181 ∧
  (∀ j : ℕ, C.E.aux_decl_973 (j + 1) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)))
      (⊥ : A.M.Sub Unit) =
      (C.E.aux_decl_973 j).map (aux_sym_137 (aux_sym_10033.auxDef_4167 (Q : A.AuxStruct4) (-s) j)) ∧
    (C.E.aux_decl_973 (j + 1)).map (aux_sym_137 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1))) =
        (aux_decl_476 C s Q).step ((k * R : ℕ) - (j : ℝ))) ∧
  ∑ j ∈ Finset.range (2 * (k * R)), (aux_sym_3844.aux_sym_6360 (C.E.aux_decl_973 j) - j * aux_sym_3844.aux_sym_6360
      ((aux_decl_476 C s Q).step ((k * R : ℕ) - (j : ℝ)))) =
    aux_sym_2804 (aux_decl_476 C s Q) ^ 2 - (k * R : ℝ) ^ 2

def normLogFinsetDef : Prop := ∀ (A : AuxStruct6) {k R H N z} (C : A.AuxStruct209 k R H N z) (s : A.AuxStruct4) (Q : ℕ),
    AuxNs4581 A → (∀ v, s ≠ N v * Q) →
  0 < Q → IsCoprime s Q → ∃ (𝔓 : Finset Nat.Primes) (x : Fin k → ℝ),
    (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (s - N v * Q)) ∧
    (∀ v, aux_sym_4393 (s - (N v : A.AuxStruct4) * (Q : A.AuxStruct4)) - k * Real.log (2 * H) ≤ x v ∧ x v ≤
        aux_sym_4393 (s - (N v : A.AuxStruct4) * (Q : A.AuxStruct4))) ∧
    ∑ v, x v * ((k * R + (aux_decl_476 C s Q).aux_sym_181) * (R - (z v).aux_sym_181) - aux_sym_2804 (aux_decl_476 C s Q).aux_sym_2728 * aux_sym_2804
        (z v).aux_sym_2728) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.matrixEnnrealNnrealDef_3 ℓ (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)) (C.E.aux_decl_973 (j + 1))).toReal

def AuxNs2838 : Prop := ∀ (A : AuxStruct6) {k R H N z} (C : A.AuxStruct209 k R H N z),
    ∃ (f : A.aux_sym_7730 → ℝ) (g : Nat.Primes → ℝ),
  A.AuxNs1162 f g ∧ aux_sym_2669 g (2 * (k * R) * (∑ v, A.D (z v) + aux_sym_10964 2000 k R H)) ∧
  ∀ (P : A.aux_sym_7730) (s : A.AuxStruct4) (Q : ℕ) (σ : AuxNs265 P.1), 2 * H < (P.1 : ℕ) → IsUnit (Q : AuxNs265 P.1) →
      Q * σ = P.2 s →
    (∀ v, IsUnit (σ - (N v : AuxNs265 P.1))) → dist (A.auxDef_6224 P (aux_decl_476 C s Q))
      (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => A.auxDef_6224 P (z v)) (auxDef_5373 σ)) ^ 2 ≤
               4 * (k * R) * f P

def AuxNs1336 : Prop := matrixDef_96 → AuxNs3661 → logDef_104
def AuxNs5535 : Prop := matrixDef_96 → logFinsetSumDef_14
def AuxNs5642 : Prop := normEnnrealFinsetDef → matrixSumDef_8 → auxDef_1266 → numberFieldFinrankIdealDef_10 →
    AuxNs2781 → AuxNs4268 →
  normLogFinsetDef
def AuxNs3078 : Prop := AuxNs4141 → AuxNs1331 → logDef_104 → logFinsetSumDef_14 →
    AuxNs4268 →
  normLogFinsetDef → AuxNs2838 → ∀ A : AuxStruct6, AuxNs4581 A → ZmodDistLogStruct3 A 2000

theorem aux_lem_26479 (h : numberFieldDef_189) (aux_sym_8186 : ∀ A : AuxStruct6, AuxNs4581 A → ZmodDistLogStruct3 A 2000) :
    numberFieldDef_224 :=
  fun A₀ d₀ F _ _ frob =>
    let ⟨B, dg, h₁, h₂⟩ := h A₀ d₀ F frob
    ⟨B, dg, aux_sym_8186 _ ⟨h₁, h₂⟩⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
