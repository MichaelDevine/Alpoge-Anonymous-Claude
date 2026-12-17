module
public import Proofs.MvPolynomial.MvpolyLinearMapIdeal2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct AuxNs60

def mvpolyIdealAlgHomDef_3 : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] [Algebra B T] [LinearOrder ι]
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    AuxNs41.AuxNs5088 (AuxNs41.mvpolyLinearMapIdealDef 𝔞 (Unit →₀ T)) (AuxNs41.mvpolySubmoduleLinearMapDef 𝔞 (Unit →₀ T)) q m →
      mvpolyLinearMapIdealDef_2 (𝔞.map (MvPolynomial.map (algebraMap B T))) q m

def algHomDef_231 : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] (y : ι → K) (j : T →ₐ[B] L), Function.Injective j →
    (∀ c, Module.Flat B (aux_sym_7565 B y c)) → auxDef_12144 B L y → auxDef_12144 B T y

def auxDef_13272 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K),
    (∀ a, y a ≠ 0) → auxDef_12144 B T y → algHomDef_107 B T y

def auxDef_2388 : Prop :=
  ∀ (B K ι T A : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing A] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι) (x : T →+* A) (e : aux_sym_7565 B y o →+* A),
    algHomDef_107 B T y → (∀ b, e (algebraMap B _ b) = x (algebraMap B T b)) →
      ∃ e' : subalgebraDef_21 T (auxDef_4159 B T hy o) o →+* A, ∀ w, e' (algebraMap T _ w) = x w

def idealRingHomAevalDef : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (c : ι), (∀ a, y a ≠ 0) → mvpolyAevalDef_39 B y →
    RingHom.ker (aeval (R := T) fun a =>
      (1 : T) ⊗ₜ[B] (⟨_, aux_mem_lem_2352 y a c⟩ : aux_sym_7565 B y c)) =
        mvpolyIdealAlgHomDef_19 B T y ⊔ Ideal.span {X c - 1}

def aux_sym_8613 : Prop :=
  ∀ (T ι : Type) [CommRing T] (𝔟 : Ideal (MvPolynomial ι T)) (c : ι) (d : ℕ)
    (G : MvPolynomial ι T), (∀ H ∈ 𝔟, ∀ m, homogeneousComponent m H ∈ 𝔟) → G.IsHomogeneous d →
    G ∈ 𝔟 ⊔ Ideal.span {X c - 1} → ∃ N : ℕ, X c ^ N * G ∈ 𝔟

def mvpolyIdealRingHomDef_33 : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] (φ : B →+* T) (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ H ∈ 𝔞, ∀ m, homogeneousComponent m H ∈ 𝔞) →
      ∀ H ∈ 𝔞.map (MvPolynomial.map φ), ∀ m, homogeneousComponent m H ∈ 𝔞.map (MvPolynomial.map φ)

def auxDef_1985 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι), mvpolyAevalDef_39 B y → algHomDef_107 B T y →
      aux_decl_704 (mvpolyIdealAlgHomDef_19 B T y) (auxDef_4159 B T hy o)

def auxDef_8601 : Prop :=
  idealRingHomAevalDef → aux_sym_8613 → mvpolyIdealRingHomDef_33 → auxDef_1985

def mvpolyAevalDef_107 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ), mvpolyAevalDef_39 B y →
    (∀ G : MvPolynomial ι T, G.IsHomogeneous m →
      aeval (fun a => (auxDef_4159 B T hy o a : T ⊗[B] aux_sym_2624 B y)) G = 0 →
        G ∈ mvpolyIdealAlgHomDef_19 B T y) →
      Function.Injective ((linearMapDef_50 B y o m).baseChange T)

def mvpolyLinearMapAevalDef_2 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ) (z : T ⊗[B] aux_sym_2624 B y),
    (z ∈ LinearMap.range ((linearMapDef_50 B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (auxDef_4159 B T hy o a : T ⊗[B] aux_sym_2624 B y)) G = z) ∧
    (z ∈ LinearMap.range ((linearMapDef_50 B y o m).baseChange T) → ∀ c,
      (((auxDef_4159 B T hy o c)⁻¹ : (T ⊗[B] aux_sym_2624 B y)ˣ) : T ⊗[B] aux_sym_2624 B y) ^ m * z ∈
        subalgebraDef_21 T (auxDef_4159 B T hy o) c)

def ringHomAlgHomDef_60 : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] [Fintype ι] [LinearOrder ι] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι)
    (n : ℕ) (j : T →ₐ[B] L) (e : aux_sym_7565 B y o →+* L), Function.Injective j →
    (∀ b, e (algebraMap B _ b) = algebraMap B L b) → mvpolyAevalDef_39 B y →
    (∀ c, Module.Flat B (aux_sym_7565 B y c)) → auxDef_12144 B L y →
    (∀ q m, n ≤ m → mvpolyLinearMapIdealDef_2 (mvpolyIdealAlgHomDef_19 B T y) q m) → AuxNs168 B T hy o n

theorem aux_lem_767 (h₁ : algHomDef_231) (h₂ : auxDef_13272) (h₃ : auxDef_2388)
    (h₄ : auxDef_1985) (h₅ : mvpolyAevalDef_107) (h₆ : mvpolyLinearMapAevalDef_2) (h₇ : mvpolyIdealAevalDef_3)
    (h₈ : mvpolyIdealAevalDef_17) : ringHomAlgHomDef_60 := by
  intro B K ι T L _ _ _ _ _ _ _ _ _ y hy o n j e hj he hg hf hr aux_sym_6589
  have : Nonempty ι := ⟨o⟩
  have hc := h₂ B K ι T y hy (h₁ B K ι T L y j hj hf hr)
  have hx := h₄ B K ι T y hy o hg hc
  refine ⟨fun a b hab => ?_, hc, hx, aux_sym_6589, fun m hm =>
    ⟨h₅ B K ι T y hy o m hg (h₈ _ _ _ _ _ m hx (aux_sym_6589 0 m hm)), fun z =>
      ⟨fun hz => (h₆ B K ι T y hy o m z).1.2 (h₇ _ _ _ _ _ m hx (aux_sym_6589 1 m hm) z hz),
        (h₆ B K ι T y hy o m z).2⟩⟩⟩
  obtain ⟨e', aux_sym_7719⟩ := h₃ B K ι T L y hy o j e hc fun b => by simp [he]
  refine hj ((aux_sym_7719 a).symm.trans (Eq.trans ?_ (aux_sym_7719 b)))
  exact congrArg e' (Subtype.ext hab)

end aux_sym_5167.aux_sym_6953.AuxNs1443
