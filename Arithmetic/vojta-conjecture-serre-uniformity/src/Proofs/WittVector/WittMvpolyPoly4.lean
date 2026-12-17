module
public import Proofs.WittVector.WittNumberFieldPlaceDefs2
public import Proofs.WittVector.WittMvpolySubmodule61

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs272
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_286
open aux_sym_5167.aux_sym_10678.Core (AuxNs400 AuxNs4661)
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 AuxNs210)

def aux_decl_954 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : AuxNs400 γ s Φ B) (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S) :
    Prop := IsUnit (aux_sym_636 c T 𝓜.dl) ∧ mvpolyPolyEvalDef_14 c T Θ 𝓜.W = 0 ∧ ∀ f, aux_sym_636 c T 𝓜.dl * v f = mvpolyPolyEvalDef_14 c T Θ (𝓜.el f)

def AuxNs229 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
  (Φ : aux_sym_6310.aux_sym_6440 S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, aux_sym_6310.aux_sym_3264 Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ submoduleDef_52 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (aux_sym_8248 p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (aux_sym_3790 p _ S)) (N i)).coeff j ∈ submoduleDef_52 p _ S 1 t

def AuxNs4139 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → AuxNs4661 n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ AuxNs4661 n θ' θ

def wittPrimeCoeffDef_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
  (R : AuxNs536 K n ζ), 0 < n → R ∈ submoduleDef_45 p _ K 1 k → ∃ R' : AuxNs536 K n (Option ζ), R' ∈ submoduleDef_85 p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : aux_sym_3628 p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def wittMvpolyIdealDef_11 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → AuxNs1139 I c → ∃ ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxNs536 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDef_45 p _ K 1 (N * aux_sym_377 p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : aux_sym_3628 p (Fin s) A) (Θ : WittVector p A) (v : aux_sym_3628 p Φ A),
        aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : aux_sym_87 fun _ : Fin s => n, t ≤ aux_sym_377 p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (aux_sym_2771 : WittVector p A) (v' : aux_sym_3628 p Φ A),
          aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) aux_sym_2771 v' ∧ ∀ f, AuxNs4661 n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def AuxNs827 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → ∀ n t : ℕ, 0 < n → ∃ D' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)), AuxNs1139 I c → ∀ (κ : aux_sym_371 Φ B s) (l E k : ℕ) Q R,
    R ∈ submoduleDef_45 p _ _ 1 k → κ.AuxNs781 𝓜 l E p n c Q R → ∀ J, aux_sym_377 p 1 J ≤ t →
      ∃ R', R' ∈ submoduleDef_45 p _ _ 1 (k + D' : ℕ) ∧ κ.AuxNs781 𝓜 l (E + D') p n c (D p _ J Q) R'

def mvpolyPrimeSumDef_3 : Prop := ∀ s n k : ℕ, 0 < n → ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : AuxNs536 K n (Fin s)), Q ≠ 0 → Q ∈ submoduleDef_45 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → aux_sym_87 fun _ : Fin s => n) (A : Fin m → AuxNs536 K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ aux_sym_2528 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, aux_sym_377 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ submoduleDef_45 p _ K 1 e

def wittMvpolyIdealDef_6 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p), AuxNs1139 I c → ∀ Q₀ : AuxNs536 (aux_sym_1256.aux_sym_7932 p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ submoduleDef_45 p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → AuxNs536 (aux_sym_1256.aux_sym_7932 p) n (Fin s))
      (h : MvPolynomial (Fin s) (aux_sym_1256.aux_sym_7932 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ aux_sym_2528 p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ submoduleDef_45 p _ _ 1 e ∧ ∀ (κ : aux_sym_371 Φ B s) (l E : ℕ) R₀, R₀ ∈ submoduleDef_45 p _ _ 1 k → κ.AuxNs781 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ submoduleDef_45 p _ _ 1 e ∧ aux_sym_371.AuxNs781 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def auxDef_950 : Prop := AuxNs210 → wittPrimeCoeffDef_6
def auxDef_8667 : Prop := AuxNs229 → AuxNs4139 → wittMvpolyIdealDef_11
def auxDef_1626 : Prop := wittMvpolyIdealDef_11 → wittPrimeCoeffDef_6 → AuxNs827
def auxDef_13367 : Prop := wittPrimeCoeffDef_6 → mvpolyPrimeSumDef_3
def auxDef_11868 : Prop := AuxNs827 → mvpolyPrimeSumDef_3 → wittMvpolyIdealDef_6

theorem aux_lem_10458 (aux_sym_6476 : AuxNs210) (fixed : AuxNs229) (lift : AuxNs4139) (clear : auxDef_950)
    (aux_sym_5997 : auxDef_8667) (taylor : auxDef_1626) (aux_sym_723 : auxDef_13367) (family : auxDef_11868) :
    wittMvpolyIdealDef_6 := family (taylor (aux_sym_5997 fixed lift) (clear aux_sym_6476)) (aux_sym_723 (clear aux_sym_6476))

end aux_sym_5167.V.AuxNs272
