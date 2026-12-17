import Proofs.NumberField.NumberFieldMvpolyPrime4
import Proofs.NumberField.NumberFieldPlaceMvpoly54

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

def mvpolyRingHomDef_8 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (i : Fin 5),
    map f (mvpolyDef_215 r K G s₀ n₀ M i) = mvpolyDef_215 r K (map f G) (f s₀) (f n₀) (f M) i

def AuxNs3627 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, aux_sym_2211 (G.coeff c) ≤ o) → r * aux_sym_2211 s₀ ≤ o → aux_sym_2211 n₀ ≤ o → aux_sym_2211 M ≤ o →
    ∀ i, (mvpolyDef_215 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, aux_sym_2211 ((mvpolyDef_215 r K G s₀ n₀ M i).coeff c) ≤ 2 * o

def AuxNs2119 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y ∧ aux_sym_4393 x ≤ aux_sym_2211 x

def AuxNs4888 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → AuxNs265 p) (a : ι) (E : ℕ), 0 < n → IsUnit (z a) →
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z (aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) (X a ^ E)) ≠ 0

def numberFieldMvpolyPolyDef_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q → G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (mvpolyAevalDef_6 j G) ≠ 0 → 0 ≤ B →
    (∀ i, aux_sym_2211 ((mvpolyAevalDef_6 j G).coeff i) ≤ B) →
    ∃ (h_step_54303 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_step_54303 ≠ 0 ∧
      u * mvpolyPolyAevalDef_5 (mvpolyAevalDef_6 j G) + w * Polynomial.derivative (mvpolyPolyAevalDef_5 (mvpolyAevalDef_6 j G)) = Polynomial.C h_step_54303 ∧
      aux_sym_2211 h_step_54303 ≤ 8 * q ^ 2 * (B + 1)

def AuxNs3971 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* AuxNs265 p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (h_step_54303 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q → G.IsHomogeneous q →
    u * mvpolyPolyAevalDef_5 G + w * Polynomial.derivative (mvpolyPolyAevalDef_5 G) = Polynomial.C h_step_54303 → IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ h_step_54303) → ∃ θ : Fin q → AuxNs265 p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = auxDef_4955 (σ (eval ![0, 1] G)) θ

def auxDef_2130 (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  auxDef_2581 s (aux_sym_2417 (auxDef_3824 s q n)) (kf (auxDef_3824 s q n)) 1 q n

def auxDef_3758 (B : ℕ → ℕ) (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + auxDef_4097 q n) ^ 5 * (3 * auxDef_10147 q s (auxDef_3824 s q n) (aux_sym_2417 (auxDef_3824 s q n)) + 9 + B (auxDef_2130 s aux_sym_2417 kf q n)) +
    B (auxDef_2130 s aux_sym_2417 kf q n)

def auxDef_625 : Prop :=
  numberFieldMvpolyExpDef → primeCoeffDef_5 → numberFieldFinrankLogDef_28 → ∀ (B : ℕ → ℕ) (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) (q n : ℕ), 3 ≤ q →
    auxDef_4770 q s aux_sym_2417 kf → auxDef_14062 B → numberFieldMvpolyAlgHomDef_2 q (1 / (n + 1)) (auxDef_3758 B s aux_sym_2417 kf q n)

def auxDef_7867 : Prop :=
  mvpolyRingHomDef_8 → AuxNs3627 → AuxNs2119 → AuxNs4888 → numberFieldMvpolyPolyDef_9 → AuxNs3971 → auxDef_625

end aux_sym_5167.aux_sym_10058.AuxNs781
