import Proofs.WittVector.WittMvpolySubmodule86
import Proofs.WittVector.WittNumberFieldPlaceDefs5

noncomputable section

namespace aux_sym_4781.AuxNs6637
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def auxDef_4822 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (c : γ →
    S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  IsUnit (aux_sym_416 c T 𝓜.dl) ∧ mvpolyPolyEvalDef_8 c T Θ 𝓜.W = 0 ∧
    ∀ f, aux_sym_416 c T 𝓜.dl * v f = mvpolyPolyEvalDef_8 c T Θ (𝓜.el f)

def wittMvpolyPrimeDef_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
    (Φ : aux_sym_6310.aux_sym_6440 S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
    (∀ i a, aux_sym_6310.aux_sym_3264 Φ c m ((N i).coeff a)) →
    (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
      ∃ η : aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
        (η i).coeff j ∈ submoduleDef_52 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
        (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (aux_sym_8248 p J k : ℤ))) ∧
        (η i - eval₂ (WittVector.map C) (Sum.elim η (aux_sym_3790 p _ S)) (N i)).coeff j ∈ submoduleDef_52 p _ S 1 t

def wittPolyPrimeDef_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
    (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → aux_sym_8528.wittCoeffDef_15 n (g.eval θ) 0
        →
    IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ aux_sym_8528.wittCoeffDef_15 n
        θ' θ

def wittPrimeCoeffDef_10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
    (R : aux_sym_8528.auxDef_4972 K n ζ), 0 < n → R ∈ submoduleDef_45 p _ K 1 k → ∃ R' : aux_sym_8528.auxDef_4972 K
        n (Option ζ),
      R' ∈ submoduleDef_85 p _ K 1 (n * k : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : aux_sym_3628 p ζ S),
        ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def wittMvpolyIdealDef_3 : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    mvpolyPolyIdealDef_13 𝓜 I → mvpolyPolyIdealDef_10 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type)
        [Field K]
      [CharP K p] (n t : ℕ) (c : γ → WittVector p K), 0 < n → mvpolyIdealAevalDef_2 I c →
      ∃ ρ : aux_sym_3628 p Φ (AuxStruct4 (aux_sym_8528.auxDef_4972 K n Φ) fun _ : Fin s => n),
        (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
          ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDef_45 p _ K 1 (N * aux_sym_377 p 1 J)) ∧
        ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : aux_sym_3628 p (Fin s) A) (Θ : WittVector p A)
          (v : aux_sym_3628 p Φ A),
          auxDef_4822 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
          (∀ J : aux_sym_87 fun _ : Fin s => n, t ≤ aux_sym_377 p 1 J → ev K _ ε (monomial J 1) = 0) →
          ∃ (aux_sym_2771 : WittVector p A) (v' : aux_sym_3628 p Φ A),
            auxDef_4822 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) aux_sym_2771 v' ∧
            ∀ f, aux_sym_8528.wittCoeffDef_15 n (v' f) (v f *
              (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2)
                (ρ f)))

def auxDef_2253 : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    mvpolyPolyIdealDef_13 𝓜 I → mvpolyPolyIdealDef_10 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p), mvpolyIdealAevalDef_2 I c →
      ∀ Q₀ : aux_sym_8528.auxDef_4972 (aux_sym_1256.aux_sym_7932 p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ submoduleDef_45 p _ _ 1 k →
        ∃ (m : ℕ) (Q A : Fin m → aux_sym_8528.auxDef_4972 (aux_sym_1256.aux_sym_7932 p) n (Fin s))
          (h : MvPolynomial (Fin s) (aux_sym_1256.aux_sym_7932 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          aux_sym_2528 p _ _ h = ∑ i, A i * Q i ∧
          ∀ i, A i ∈ submoduleDef_45 p _ _ 1 e ∧ ∀ (κ : aux_sym_5681.AuxNs2085 Φ B s) (l E : ℕ) R₀, R₀ ∈ submoduleDef_45 p _ _ 1 k
              →
            κ.AuxNs781 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ submoduleDef_45 p _ _ 1 e ∧
              aux_sym_5681.AuxNs2085.AuxNs781 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

end aux_sym_4781.AuxNs6637
