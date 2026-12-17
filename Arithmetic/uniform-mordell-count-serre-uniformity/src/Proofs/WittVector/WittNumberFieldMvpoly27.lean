module
public import Proofs.WittVector.WittNumberFieldMvpoly4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

def wittRingHomAlgHomDef_4 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) :
    AuxStruct4 K (fun _ : ι × Fin d => n) →ₐ[K] AuxStruct4 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* AuxStruct4 K (fun _ : ι × Fin d => n)) (c q.2 a) * aux_sym_3790 p (fun _ : ι × Fin d => n) K (q.1, a))

def wittPrimeDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (ω : ι → ℝ) (a : aux_sym_87 (fun _ : ι × Fin d => n)),
    wittRingHomAlgHomDef_4 p K ι d n c (monomial a 1) ∈ submoduleDef_85 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (aux_sym_377 p (fun q => ω q.1) a)

def wittAlgHomPrimeDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (S : Type) [CommRing S] [Algebra K S] (z : aux_sym_3628 p (ι × Fin d) S),
    (ev K (fun _ : ι × Fin d => n) z).comp (wittRingHomAlgHomDef_4 p K ι d n c) =
      ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a))

def wittPrimeCoeffDef_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d),
    wittRingHomAlgHomDef_4 p K ι d n c (aux_sym_2528 p (fun _ : ι × Fin d => n) K (X q)) =
      aux_sym_2528 p (fun _ : ι × Fin d => n) K (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a))

def submoduleAlgHomPrimeDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : AuxStruct4 K (fun _ : ν => n) →ₐ[K] AuxStruct4 K (fun _ : ν => n)) (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ν => n))
    (r' : aux_sym_3628 p κ' (AuxStruct4 K fun _ : ν => n)) (τ τ' : ν → ℝ) (γ γ' : ℕ → ℝ) (U U' : ℕ → φ → AuxStruct4 K fun _ : ν => n),
    (submoduleDef_45 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ submoduleDef_45 p (fun _ : ν => n) K 1 k' →
    (∀ j < s, (submoduleDef_45 p (fun _ : ν => n) K 1 k ⊓ submoduleDef_45 p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      submoduleDef_45 p (fun _ : ν => n) K 1 k' ⊓ submoduleDef_45 p (fun _ : ν => n) K τ' (γ' j)) →
    (aux_sym_8787 p K n k r).map ψ.toLinearMap ≤ aux_sym_8787 p K n k' r' →
    (∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def primeDef_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ) (τ : ν → ℝ) (δ γ : ℝ), 0 ≤ δ →
    submoduleDef_45 p (fun _ : ν => n) K 1 k ⊓ submoduleDef_45 p (fun _ : ν => n) K τ γ ≤
      submoduleDef_45 p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k)

def wittRingHomAlgHomDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ : Type) (d n k : ℕ)
    (ψ : AuxStruct4 K (fun _ : ν => n) →ₐ[K] AuxStruct4 K (fun _ : ν => n)) (e : Fin d → Fin d → WittVector p K)
    (r r' : aux_sym_3628 p (κ × Fin d) (AuxStruct4 K fun _ : ν => n)),
    (∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* AuxStruct4 K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) →
    (aux_sym_8787 p K n k r).map ψ.toLinearMap ≤ aux_sym_8787 p K n k r'

def wittNumberFieldMvpolyDef_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) (n k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (ρ : κ → MvPolynomial ι (𝓞 F))
    (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))),
    NumberFieldPolyFinrankStruct2 F d θ f Δ co → ¬ (p : ℤ) ∣ Δ → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (aux_sym_5556 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ∀ i q, ∀ j < n,
      (WittVector.map (wittRingHomAlgHomDef_4 p (aux_sym_1256.aux_sym_7932 p) ι d n
          (fun q a => Ring.inverse (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p)) * σ q (θ ^ (a : ℕ)))).toRingHom
        (eval₂ ((WittVector.map C).comp (σ q))
          (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q)) (ρ i))).coeff j =
      (∑ b : Fin d, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n))
          (Ring.inverse (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p)) (ρ' (i, b))).coeff j

def wittNumberFieldMvpolyDef_22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))),
    NumberFieldPolyFinrankStruct2 F d θ f Δ co → (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) →
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf

def auxDef_4378 : Prop :=
  wittPrimeDef_3 → wittAlgHomPrimeDef_3 → wittPrimeCoeffDef_25 → submoduleAlgHomPrimeDef → primeDef_9 → wittRingHomAlgHomDef_2 → wittNumberFieldMvpolyDef_5 → wittNumberFieldMvpolyDef_22 → wittNumberFieldMvpolyDef_6

def wittPolyPrimeDef_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : aux_sym_1256.aux_sym_7932 p), f.Monic → Polynomial.aeval a f = 0 →
    Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
    ∃ α : WittVector p (aux_sym_1256.aux_sym_7932 p), Polynomial.aeval α f = 0 ∧ α.coeff 0 = a

def auxDef_12440 : Prop := wittPolyPrimeDef_11 → wittNumberFieldPolyDef

end aux_sym_5167
