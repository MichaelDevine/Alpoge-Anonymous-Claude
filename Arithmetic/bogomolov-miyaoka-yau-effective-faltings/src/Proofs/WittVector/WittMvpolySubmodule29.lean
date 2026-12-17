import Proofs.NumberField.NumberFieldPlaceMvpoly50

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def submoduleAlgHomPrimeDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : AuxStruct4 K (fun _ : ν => n) →ₐ[K] AuxStruct4 K (fun _ : ν' => n)) (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ν => n))
    (r' : aux_sym_3628 p κ' (AuxStruct4 K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → AuxStruct4 K fun _ : ν => n) (U' : ℕ → φ → AuxStruct4 K fun _ : ν' => n),
    (submoduleDef_45 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ submoduleDef_45 p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (submoduleDef_45 p (fun _ : ν => n) K 1 k ⊓ submoduleDef_45 p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      submoduleDef_45 p (fun _ : ν' => n) K 1 k' ⊓ submoduleDef_45 p (fun _ : ν' => n) K τ' (γ' j)) →
    (aux_sym_8787 p K n k r).map ψ.toLinearMap ≤ aux_sym_8787 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (submoduleDef_45 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ aux_sym_8787 p K n k' r') * submoduleDef_45 p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def primeDef_31 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (submoduleDef_45 p (fun _ : ι => n) K ω γ).map (algHomDef_104 K n f).toLinearMap ≤ submoduleDef_45 p (fun _ : ι' => n) K ω' (c * γ) ∧
    (submoduleDef_52 p (fun _ : ι => n) K ω γ).map (algHomDef_104 K n f).toLinearMap ≤ submoduleDef_52 p (fun _ : ι' => n) K ω' (c * γ)

def primeDef_164 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : aux_sym_3628 p ι' S) (G : AuxStruct4 K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (algHomDef_104 K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def primeDef_48 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    algHomDef_104 K n f (aux_sym_2528 p (fun _ : ι => n) K (X l)) = aux_sym_2528 p (fun _ : ι' => n) K (X (f l))

def wittMvpolyPrimeDef_28 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (AuxNs265 p)),
    eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι' => n) (aux_sym_1256.aux_sym_7932 p)) (rename f P) =
      WittVector.map (algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n f).toRingHom
        (eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) P)

def AuxNs5944 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι') (e : κ → κ')
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (r' : aux_sym_3628 p κ' (AuxStruct4 K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (algHomDef_104 K n f).toRingHom (r i)) →
    (aux_sym_8787 p K n k r).map (algHomDef_104 K n f).toLinearMap ≤ aux_sym_8787 p K n k' r'

def AuxNs3678 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ) (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ν => n)) (i : κ)
    (m : AuxNs265 p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p)) (C m * X a - X b * X c) →
    Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p) (X a) ^ g} *
        submoduleDef_45 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p) 1 k ≤
      (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p) (X b) ^ g} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k' r) * submoduleDef_45 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p) 1 k'

def mvpolyPrimeDef_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → AuxNs265 p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    mvpolyPrimeDef_17 p n s k' (auxDef_10818 z U V) (mvpolyDef_63 ρ u m) (auxDef_12958 u s) g (auxDef_6204 τ) (fun j => γ j / 2) →
    mvpolyPrimeDef_17 p n s k z ρ u g τ γ

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
