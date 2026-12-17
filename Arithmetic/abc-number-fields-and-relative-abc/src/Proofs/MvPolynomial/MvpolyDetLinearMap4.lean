import Proofs.MvPolynomial.MvpolyPolyFinrank22
import Proofs.MvPolynomial.MvpolyPrimeFinset14

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

def AuxNs311 {r n : ℕ} (S : Set (aux_sym_384 (auxDef_2553 r n))) : Prop :=
  ∀ v ∈ S, ∀ u : aux_sym_384 (auxDef_2553 r n), u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S

def AuxNs3584 {K : Type} [Field K] {r n : ℕ} (J : Ideal (AuxStruct4 K (auxDef_2553 r n)))
    (S : Set (aux_sym_384 (auxDef_2553 r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S

def idealPrimeDef_5 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}
    (q : Ideal (AuxStruct4 K (auxDef_2553 r n))) (θ : ℝ)
    (F : AuxStruct4 K (auxDef_2553 r n)) : Prop := ∀ I, aux_sym_377 p 1 I ≤ θ → D p K I F ∈ q

def primeDef_154 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (aux_sym_384 (auxDef_2553 r n))), AuxNs311 S →
    ∀ I, ∀ F ∈ supported K S, D p K I F ∈ supported K S

def mvpolyAlgHomPrimeDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (aux_sym_384 (auxDef_2553 r n))), AuxNs311 S →
    ∃ τ : AuxStruct4 K (auxDef_2553 r n) →ₐ[K] MvPolynomial {v // v ∉ S} (AuxStruct4 K (auxDef_2553 r n)),
      aux_decl_715 (fun v => p ^ v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = D p K (β.mapDomain Subtype.val) Q

def primeDef_64 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ)
      (S : Set (aux_sym_384 (auxDef_2553 r (m + 1))))
    (Q : AuxStruct4 K (auxDef_2553 r (m + 1))) (c : ℝ) (γ δ e : ℕ), AuxNs311 S → Q ∈ submoduleDef_45 p _ K 1 γ → 0 < δ → δ ≤ γ →
        γ + 1 ≤ e * δ →
    AuxNs3584 (aux_sym_7393 p c Q) S → ∃ (ρ : ℕ) (R : AuxStruct4 K (auxDef_2553 r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ aux_sym_7393 p (c + δ) Q ^ ρ ∧ R ∈ submoduleDef_45 p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

def idealPrimeDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (AuxStruct4 K (auxDef_2553 r n)))
      (Q R : AuxStruct4 K (auxDef_2553 r n))
    (c δ : ℝ) (ρ : ℕ), 0 < ρ → aux_sym_7393 p (c + δ) Q ≤ q → R ∈ aux_sym_7393 p c Q ^ ρ → idealPrimeDef_5 p q (ρ * δ) R

def mvpolyDef_54 : Prop :=
  ∀ (σ A : Type) [CommRing A] [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A), ∀ a ∈ F.support,
      ∀ b ∈ G.support,
    (∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b) ∧
      ∃ c ∈ (F * G).support, weight w a + weight w b ≤ weight w c

def idealPrimeDef_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (AuxStruct4 K (auxDef_2553 r n)))
      (R : AuxStruct4 K (auxDef_2553 r n)) (θ : ℝ),
    q.IsPrime → R ≠ 0 → R ∈ submoduleDef_45 p _ K 1 (p * θ) → idealPrimeDef_5 p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, idealPrimeDef_5 p q (aux_sym_377 p 1 a / p) F

def primeDef_47 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r n : ℕ)
      (F : AuxStruct4 K (auxDef_2553 r n)),
    Irreducible F → ∃ v : aux_sym_384 (auxDef_2553 r n), v.1.2 = 0 ∧ D p K (single v 1) F ≠ 0

def primeDef_93 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
    (S : Set (aux_sym_384 (auxDef_2553 r (m + 1)))) (y : aux_sym_384 (auxDef_2553 r (m + 1))) (Q : AuxStruct4 K (auxDef_2553 r (m + 1))) (c : ℝ)
    (γ δ e : ℕ),
    AuxNs311 S → y.1.2 ≠ 0 → Q ∈ submoduleDef_45 p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p → AuxNs3584 (aux_sym_7393 p c Q) S →
        AuxNs3584 (aux_sym_7393 p (c + 2 * δ) Q) (S \ {y})

def auxDef_6928 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
      (Q : AuxStruct4 K (auxDef_2553 r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ submoduleDef_45 p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
        (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : AuxStruct4 K (auxDef_2553 r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ aux_sym_7393 p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧
          R ∈ submoduleDef_45 p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

def mvpolyDef_202 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ) (G : AuxStruct4 K (auxDef_2553 r (m + 1)))
      (γ : ℝ), G ≠ 0 →
    G ∈ supported K {v | v.1.2 = 0} → G ∈ submoduleDef_85 p _ K 1 γ →
    ∃ (I : aux_sym_87 (auxDef_2553 r (m + 1))) (h : MvPolynomial (Fin r) K) (δ : ℕ), aux_sym_377 p 1 I ≤ r ∧ h ≠ 0 ∧
        h.IsHomogeneous δ ∧
      (δ : ℝ) ≤ γ ∧ aux_sym_2528 p _ K h = D p K I G

def primeDef_78 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m B : ℕ) (θ : ℝ)
      (R : AuxStruct4 K (auxDef_2553 1 (m + 1))), B < p →
    0 ≤ θ → R ∈ supported K {v | v.1.2 = 0} → R ∈ submoduleDef_45 p _ K 1 (B * θ) →
    (∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → R ∈ submoduleComapDef _ K (wittDef_21 p K ω) 1 θ) → R = 0

def aux_sym_6013 {d n : ℕ} (l : Fin d) (v : aux_sym_384 (auxDef_2553 1 n)) : aux_sym_384 (auxDef_2553 d n) := ⟨(l, v.1.2), v.2⟩

def linearMapPrimeCoeffDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d n : ℕ) (l : Fin d) (b : aux_sym_87 (auxDef_2553 d n)),
    (∀ v ∈ b.support, v.1.1 ≠ l) → ∃ c : AuxStruct4 K (auxDef_2553 d n) →ₗ[K] AuxStruct4 K (auxDef_2553 1 n),
      (∀ Q I, (c Q).coeff I = Q.coeff (b + Finsupp.mapDomain (aux_sym_6013 l) I)) ∧
      ∀ (Q : AuxStruct4 K (auxDef_2553 d n)) (z : ℤ), c (aux_sym_79 _ K (wittDef_21 p K (Pi.single l z)) Q) =
          aux_sym_79 _ K (wittDef_21 p K fun _ => z) (c Q)

def primeDef_103 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    mvpolyPrimeDef_5 p K

def auxDef_1003 : Prop := mvpolyProdDef → mvpolyAlgHomPrimeDef → primeDef_64
def auxDef_6645 : Prop := mvpolyDef_54 → idealPrimeDef_7
def auxDef_3135 : Prop := primeDef_154 → mvpolyDef_85 → mvpolyIdealDef_41 → mvpolyDef_54 →
    primeDef_64 →
  idealPrimeDef_3 → idealPrimeDef_7 → primeDef_47 → primeDef_93
def auxDef_2245 : Prop := primeDef_64 → primeDef_93 → auxDef_6928
def auxDef_2860 : Prop := auxDef_6928 → idealPrimeDef_3 → primeDef_78 → primeDef_144 1
def auxDef_4284 : Prop := linearMapPrimeCoeffDef → primeDef_144 1 → ∀ d, primeDef_144 d
def auxDef_8127 : Prop := (∀ d, primeDef_144 d) → auxDef_2544 aux_sym_9927
def auxDef_12985 : Prop := auxDef_6928 → mvpolyIdealPrimeDef_11 → mvpolyDef_202 → primeDef_103
def auxDef_11722 : Prop := primeDef_103 → AuxNs5078
def auxDef_13185 : Prop := AuxNs5078 → AuxNs6107
def auxDef_13142 : Prop := AuxNs6107 → auxDef_8966 E.AuxNs306.aux_decl_149 E.AuxNs306.auxDef_1065 auxDef_9187

theorem aux_lem_9756 (dep : mvpolyPolyCardDef_7) (aux_sym_9307 : AuxNs990) (rem : mvpolyIdealDef_38)
    (wt : mvpolyPolyIdealDef_19)
    (dvd : mvpolyDef_85) (two : mvpolyIdealDef_41) (mon : auxDef_2874) (det : auxDef_3495)
    (red : AuxNs5061)
    (aux_sym_484 : auxDef_13150) (aux_sym_1508 : primeDef_154) (h_step_36753 : mvpolyAlgHomPrimeDef) (pow : auxDef_1003)
    (h_step_55448 : idealPrimeDef_3)
    (ext : mvpolyDef_54) (h_step_48314 : auxDef_6645) (aux_sym_2375 : primeDef_47) (h_step_15070 : auxDef_3135)
    (aux_sym_1389 : auxDef_2245)
    (low : mvpolyDef_202) (aux_sym_7392 : primeDef_78) (aux_sym_6077 : linearMapPrimeCoeffDef) (g₁ : auxDef_2860) (aux_sym_1573 : auxDef_4284)
    (aux_sym_4051 : auxDef_8127)
    (aux_sym_4538 : auxDef_12985) (el : auxDef_11722) (cc : auxDef_13185) (aux_sym_4323 : auxDef_13142) :
    auxDef_2544 aux_sym_9927 ∧ AuxNs5078 ∧ AuxNs6107 ∧ auxDef_8966 E.AuxNs306.aux_decl_149 E.AuxNs306.auxDef_1065 auxDef_9187 ∧ ∀ d,
        primeDef_144 d :=
  have hp := pow (det rem wt dvd (mon dep aux_sym_9307)) h_step_36753
  have hz := aux_sym_1389 hp (h_step_15070 aux_sym_1508 dvd two ext hp h_step_55448 (h_step_48314 ext) aux_sym_2375)
  have he := el (aux_sym_4538 hz (aux_sym_484 (red dep aux_sym_9307)) low)
  ⟨aux_sym_4051 (aux_sym_1573 aux_sym_6077 (g₁ hz h_step_55448 aux_sym_7392)), he, cc he, aux_sym_4323 (cc he), aux_sym_1573 aux_sym_6077 (g₁ hz h_step_55448 aux_sym_7392)⟩

end aux_sym_5167.aux_sym_9444
