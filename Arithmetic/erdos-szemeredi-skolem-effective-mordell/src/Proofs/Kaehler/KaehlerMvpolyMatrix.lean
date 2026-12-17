module
public import Proofs.MvPolynomial.MvpolyLinearMapIdeal2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct AuxNs60

def matrixDetAlgHomDef_2 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : AuxNs1344 B ν g y), Function.Injective (algebraMap B K) →
    (∀ E E' j f, algebraMap B K (P.minor E) * P.field E' j f =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) * P.field E i f) ∧
    (∀ E E' j e, P.minor E * P.minor (Function.update E' j e) =
      ∑ i, P.minor (Function.update E' j (E i)) * P.minor (Function.update E i e)) ∧
    (∀ E i j, P.minor (Function.update E j (E i)) = if i = j then P.minor E else 0) ∧
    ∀ E E', (Matrix.of fun b i => P.minor (Function.update E' b (E i))).det * P.minor E' =
      P.minor E' ^ g * P.minor E

def auxDef_13773 : Prop :=
  ∀ (B K ι : Type) [CommRing B] [Field K] [Algebra B K] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι),
    (∀ c (v : aux_sym_2624 B y), v ∈ subalgebraDef_21 B (auxDef_6989 B hy o) c ↔ (v : K) ∈ aux_sym_7565 B y c) ∧
    Algebra.adjoin B (Set.range (fun a => (auxDef_6989 B hy o a : aux_sym_2624 B y)) ∪
      Set.range fun a => (((auxDef_6989 B hy o a)⁻¹ : (aux_sym_2624 B y)ˣ) : aux_sym_2624 B y)) = ⊤ ∧
    ∀ c, Algebra.Smooth B (aux_sym_7565 B y c) →
      Algebra.FormallySmooth B (subalgebraDef_21 B (auxDef_6989 B hy o) c)

def kaehlerDerivSumDef_2 {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}
    (P : AuxNs1344 B ν g y) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → aux_sym_2624 B y), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (aux_sym_2624 B y) (v i) = 0

def auxDef_10788 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : AuxNs1344 B ν g y) (c : ι), (∀ a, y a ≠ 0) → P.kaehlerDerivSumDef c → kaehlerDerivSumDef_2 P

def kaehlerAlgHomSumDef_3 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] [Nonempty ι] (g : ℕ) (y : ι → K)
    (P : AuxNs1344 B ν g y) (E : Fin g → ν), (∀ a, y a ≠ 0) → IsUnit (P.minor E) →
    kaehlerDerivSumDef_2 P → ∃ e : Module.Basis (Fin g) (aux_sym_2624 B y) Ω[aux_sym_2624 B y⁄B],
      (∀ (v : aux_sym_2624 B y) i, algebraMap B K (auxDef_9852 (P.minor E) i) *
        (e.repr (KaehlerDifferential.D B (aux_sym_2624 B y) v) i : K) = P.field E i v) ∧
      ∀ c a, ∃ (m : ℕ) (u v : Fin m → aux_sym_2624 B y),
        (∀ i, (u i : K) ∈ aux_sym_7565 B y c ∧ (v i : K) ∈ aux_sym_7565 B y c) ∧
          e a = ∑ i, u i • KaehlerDifferential.D B (aux_sym_2624 B y) (v i)

def AuxNs3 : Prop :=
  ∀ (A K : Type) [CommRing A] [Field K] [CharZero K] (i : A →+* K) (σ : K →+* K),
    Function.Injective i →
    AddSubgroup.closure (⋃ d : ℤ, {v : A | σ (i v) = 2 ^ d * i v}) = ⊤ →
    ∀ (V : Type) [CommRing V] (ξ : A →+* V) (τ : Vˣ), ∃ aux_sym_444 : A →+* V,
      ∀ (d : ℤ) (v : A), σ (i v) = 2 ^ d * i v → aux_sym_444 v = (τ ^ d : Vˣ) * ξ v

def submoduleRingHomAlgHomDef_2 : Prop :=
  ∀ (k A L : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Field L] [Algebra A L]
    [IsFractionRing A L] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (t : kˣ),
    ∃ (s : A →ₐ[k] A) (σ : L →+* L), (∀ d, ∀ a ∈ 𝒜 d, s a = (t : k) ^ d • a) ∧
      ∀ a, σ (algebraMap A L a) = algebraMap A L (s a)

def ringHomAlgHomDef_38 : Prop :=
  ∀ (B T S V : Type) [CommRing B] [CommRing T] [CommRing S] [CommRing V] [Algebra B T]
    [Algebra B S] (α : T →+* V) (γ : S →+* V),
    (∀ b, α (algebraMap B T b) = γ (algebraMap B S b)) →
      ∃ ψ : T ⊗[B] S →+* V, ∀ t s, ψ (t ⊗ₜ s) = α t * γ s

theorem aux_lem_31252 : ringHomAlgHomDef_38 := fun B T S V _ _ _ _ _ _ α γ h => by
  let := (α.comp (algebraMap B T)).toAlgebra
  exact ⟨(Algebra.TensorProduct.lift (R := B) (S := B) ⟨α, fun _ => rfl⟩ ⟨γ, fun b => (h b).symm⟩
    fun _ _ => .all _ _).toRingHom, fun _ _ => rfl⟩

end aux_sym_5167.aux_sym_6953.AuxNs1443
