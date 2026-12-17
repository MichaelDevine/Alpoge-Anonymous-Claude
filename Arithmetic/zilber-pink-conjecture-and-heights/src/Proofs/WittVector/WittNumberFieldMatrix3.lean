import Proofs.Topology.ZmodPrimeFilter5
import Proofs.ZMod.ZmodPrimeList
import Proofs.Topology.FilterLogNnrealLe3
import Proofs.WittVector.WittMatrixLinIndep2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_5167.E aux_sym_5167.E.AuxNs3967
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

section Values
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} (ξ : matrixZmodNnrealDef_2 W n) (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : G.AuxStruct196 dep → A → AuxNs265 p) (σ : ℝ)
def auxDef_2123 (x : G.AuxNs470 dep (ι → AuxNs265 p)) : W.M.Sub Unit :=
  (ξ Z (Matrix.of (G.aux_sym_53 dep x.y w)) (G.wt dep x.s x.t)).step (x.β * σ)
def evalDef_33 (s : AuxStruct286) {V : Type} (y : V → ι → AuxNs265 p) (x : aux_sym_7815 (AuxNs4792 ι V)) : W.M.Sub Unit :=
  (x.aux_decl_5 fun a => G.AuxStruct286.S dep s (G.auxDef_14061 y a)).eval (auxDef_2123 ξ Z w σ)
def evalDef_17 (s : AuxStruct286) : ℝ :=
  AuxStruct315.rel ((G.AuxStruct286.M dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ Z w σ))
    ((G.AuxStruct286.AuxStruct4 dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ Z w σ))
end Values

def wittMatrixZmodDef_2 (D : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : AuxStruct286, s.A ≤ D k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ D k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : G.AuxStruct196 dep → A → AuxNs265 p) {V : Type}
      (y : V → ι → AuxNs265 p), AuxNs4129 ζ ξ (σ ^ 2) l → AuxNs2909 (fun ω α => Z α ω) → AuxNs564 (Matrix.of w) → D k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ D k * evalDef_17 ξ Z w σ s ∧ ∀ x x' : aux_sym_7815 (AuxNs4792 ι V), x.AuxNs366 (AuxNs4792.AuxNs149 k) → x'.AuxNs366 (AuxNs4792.AuxNs149 k) →
        aux_decl_877 x + aux_decl_877 x' ≤ k →
        |AuxStruct315.rel (evalDef_33 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (evalDef_33 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          evalDef_17 ξ Z w σ s * auxDef_13695 p dep (s.N * σ) y x x'| ≤ 1 / k * evalDef_17 ξ Z w σ s

def zmodPrimeDef_13 (F : Type) [Field F] [NumberField F] (T : AuxNs4834) (s : AuxStruct286) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → aux_sym_4393 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, LogStruct6 T Q J q M y e →
    ∃ L : AuxNs1724 T s m (fun v l => aux_sym_4393 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs5297 W T.n) (ξ : matrixZmodNnrealDef_2 W T.n) (σ : ℝ)
        (l : ℝ≥0) (τ : 𝓞 F →+* AuxNs265 p) (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Z : A → aux_sym_1797 → ZMod (p ^ T.n))
        (w : G.AuxStruct196 T.dep → A → AuxNs265 p), p ≠ q ∧ IsUnit (τ M) ∧ AuxNs4129 ζ ξ (σ ^ 2) l ∧ AuxNs2909 (fun ω α => Z α ω) ∧
        AuxNs564 (Matrix.of w) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y' : T.V → T.ι → AuxNs265 p, (∀ v l, (q : AuxNs265 p) ^ e v l * y' v l = τ (y v l)) →
          ∀ x ∈ aux_sym_4681 T s, |AuxStruct315.val (x.eval L.val) -
            AuxStruct315.val ((x.map (G.AuxNs470.map fun v : aux_sym_3628 T => y' v.1)).eval (auxDef_2123 ξ Z w σ))| ≤
              aux_decl_877 x * (1 / (1200 * (m : ℝ) ^ 6))

def auxDef_4164 (P : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : AuxNs4834) (s : AuxStruct286) (m : ℕ) (J : ℝ), AuxNs327 T s m → auxDef_2936 T →
    auxDef_26 (P m) F ≤ J → zmodPrimeDef_13 F T s m (P m) J

def auxDef_12365 : Prop := ∀ D P : ℕ → ℕ, wittMatrixZmodDef_2 D → auxDef_4164 P → auxDef_6090 (aux_decl_915 D P)

open Classical in
def primeFinsetDef_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_1256.aux_sym_231 η l ≤ aux_sym_1256.lo η l') → 7 ≤ p →
    ∃ 𝒥 : aux_sym_1256.AuxNs1114 W n η Λ, (𝒥.zmodDistNnrealDef_4 ∧ zmodDistNnrealDef_5 𝒥) ∧ ∀ l : Λ, ∃ S : aux_sym_1256.AuxNs2966 W n l η,
      E.AuxNs6906.auxDef_12567 S ∧ ∀ (j : Fin n) E, AuxNs2909 E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.aux_decl_62 (S.T.G (j + 1) E)

def logFinsetCardDef_16 : Prop :=
  ∀ {A : aux_sym_279} (d : AuxNs273 A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.AuxNs6720.auxDef_154 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : AuxNs1460 d n, aux_sym_25 S (E.AuxNs6720.auxDef_154 n) J t ∧ aux_sym_6058 n (E.AuxNs6720.auxDef_154 n) (E.AuxNs6720.auxDef_154 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, matrixZmodNnrealDef_2 (p := P) (A.res P) n, ∀ P ∈ S.W, AuxNs4129 (S.ζ' P) (ξ P) S.κ' S.lam

def auxDef_545 : Prop := primeFinsetDef_16 → logFinsetCardDef_16

end aux_sym_5167.aux_sym_10058
