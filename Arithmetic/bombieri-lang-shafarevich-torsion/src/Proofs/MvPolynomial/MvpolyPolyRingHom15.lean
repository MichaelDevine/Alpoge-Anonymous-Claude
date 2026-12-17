module
public import Proofs.NumberField.NumberFieldMvpolyPoly39
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4388
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype

def mvpolyRingHomAlgHomDef_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (σ S : Type) [CommRing S] [CharP S p]
  (P : StandardEtalePair (MvPolynomial σ ℤ)) (x : P.Ring →+* S) (ξ : σ → S),
    ∃ δ, AuxNs60.AuxNs1965 p x 1 δ ∧ ∀ j, δ (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)) = ξ j

def mvpolyPrimeCoeffDef_8 : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Δ f : MvPolynomial (Fin (n + 1)) k)
  (g : MvPolynomial (Fin n) k), Δ.IsHomogeneous Δ.totalDegree → Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 →
    g ≠ 0 → Prime f → f ∣ Δ → ¬ f ∣ rename Fin.succ g

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Field K] [CharZero K]

def aux_sym_2772 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : AuxNs318 s ρ w θ u v n)
    {S : Type} [Field S] (t : Fin (n + 2) → S) (y : S) (o : Option ι) : S :=
  (aeval t π.Δ)⁻¹ * (π.num o).eval₂ (aeval t).toRingHom y

def auxDef_4411 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : AuxNs318 s ρ w θ u v n)
    {k S : Type} [Field k] [Field S] [Algebra k S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) k) : Prop :=
  Function.Injective (aeval (R := k) t) ∧ Prime f ∧ f ∣ map (Int.castRingHom k) π.Δ ∧
    (∀ a, aeval t a ∈ O ∧ (O.valuation (aeval t a) < 1 ↔ f ∣ a)) ∧ π.F.eval₂ (aeval t).toRingHom y = 0

def AuxNs6076 : Prop := mvpolyRingHomPrimeDef_3 → mvpolyRingHomAlgHomDef_12 → mvpolyPrimeCoeffDef_8 →
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ b n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : AuxNs318 s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  (∃ a, w (θ a) = 1) → ∀ c : MvPolynomial ι (aux_sym_4249.aux_sym_1256.aux_sym_7932 p),
  (∀ (S : Type) [Field S] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S] (O : ValuationSubring S) (x : ι → S) δ a,
    AuxNs3351 w x → mvpolyIdealAlgHomDef_11 p (AuxNs2876.aux_decl_31 w) x δ → auxDef_11997 p O (x ∘ θ) (fun b => δ (X (θ b))) a →
      ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))) →
  ∀ (S : Type) [Field S] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)), auxDef_4411 π O t y f → ∀ i j a,
    aeval (aux_sym_2772 π t y ∘ some) c * (aux_sym_2772 π t y (some (v j)) * aux_sym_2772 π t y (some (θ a))) ^ p *
      aux_sym_2772 π t y (some (u i)) ^ b * aux_sym_2772 π t y none ^ (p + b) ∈ O

def AuxNs352 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : AuxNs318 s ρ w θ u v n)
    {k : Type} [Field k] (G : MvPolynomial (Option ι) k) (P : MvPolynomial (Option (Fin (n + 2))) k) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra k S] (t : Fin (n + 2) → S) (y : S) (D : Sˣ), aeval t π.Δ = D →
    π.F.eval₂ (aeval t).toRingHom y = 0 →
    aeval (fun o : Option _ => o.elim y t) P = π.F.derivative.eval₂ (aeval t).toRingHom y *
      aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G

def mvpolyPrimeOptionDef_5 : Prop := AuxNs5451 →
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : AuxNs318 s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  ∀ G : MvPolynomial (Option ι) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p),
  (∀ (S : Type) [Field S] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)), auxDef_4411 π O t y f → aeval (aux_sym_2772 π t y) G ∈ O) →
    ∃ P, AuxNs352 π G P

def mvpolyPolyPrimeDef_4 : Prop :=
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : AuxNs318 s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  ∀ (G : MvPolynomial (Option ι) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (e : ℕ) P,
    G.IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) e → AuxNs352 π G P →
    ∃ P', P'.IsWeightedHomogeneous (fun o => o.elim π.wt fun _ => 1) (e + (π.F.natDegree - 1) * π.wt) ∧
      AuxNs352 π G P'

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4388
