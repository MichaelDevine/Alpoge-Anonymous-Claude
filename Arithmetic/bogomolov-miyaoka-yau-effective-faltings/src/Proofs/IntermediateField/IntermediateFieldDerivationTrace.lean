import Proofs.Submodule.SubmoduleLocalRingAlgHom

namespace aux_sym_5167.AuxNs6291

open scoped Classical

noncomputable def auxDef_12060 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    AuxNs84 k F :=
  AuxNs84.auxDef_165 fun P : aux_sym_9762 k F => max 0 (-(P.aux_sym_61 x))

noncomputable def submoduleDef_28 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (aux_sym_9762 k F → F) :=
  Submodule.span k {α | {P : aux_sym_9762 k F | ¬ P.aux_decl_218 0 (α P)}.Finite}

noncomputable def submoduleDef_21 {k F : Type} [Field k] [Field F] [Algebra k F] (E : AuxNs84 k F) :
    Submodule k (aux_sym_9762 k F → F) :=
  Submodule.span k {α | ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(E P)) (α P)}

noncomputable def aux_decl_431 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (aux_sym_9762 k F → F) :=
  LinearMap.range (LinearMap.pi fun _ : aux_sym_9762 k F => (LinearMap.id : F →ₗ[k] F))

abbrev aux_sym_4464 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : AuxNs84 k F) : Type :=
  ↥(submoduleDef_28 k F) ⧸ Submodule.comap (submoduleDef_28 k F).subtype (submoduleDef_21 E ⊔ aux_decl_431 k F)

noncomputable def finrankDef_20 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : AuxNs84 k F) : ℕ :=
  Module.finrank k (aux_sym_4464 k E)

def linearMapDef_57 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : Prop :=
  ∃ n : ℕ, FiniteDimensional k (LinearMap.range (φ ^ n))

noncomputable def traceLinearMapDef_3 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : k :=
  if h : linearMapDef_57 φ then
    LinearMap.trace k _ (φ.restrict (p := LinearMap.range (φ ^ Nat.find h))
      (q := LinearMap.range (φ ^ Nat.find h)) (fun x hx => by
        obtain ⟨y, rfl⟩ := hx
        exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩))
  else 0

noncomputable def linearMapDef_20 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (π f g : V →ₗ[k] V) : k :=
  traceLinearMapDef_3 (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f)

def intermediateFieldAlgHomDef_10 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) →
    Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

def auxDef_7063 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (P : aux_sym_9762 k F),
  IsDiscreteValuationRing P.R

def algHomDef_190 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ P : aux_sym_9762 k F, 0 < P.aux_sym_61 x

def auxDef_2960 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (P Q : aux_sym_9762 k F),
  P ≠ Q → ∃ z : F, z ≠ 0 ∧ 0 < P.aux_sym_61 z ∧ Q.aux_sym_61 z ≤ 0

def finsetDef_314 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (S : Finset (aux_sym_9762 k F)) (P : aux_sym_9762 k F), P ∈ S →
    ∃ u : F, u ≠ 0 ∧ 0 < P.aux_sym_61 u ∧ ∀ Q ∈ S, Q ≠ P → Q.aux_sym_61 u < 0

def intermediateFieldFinrankAlgHomDef_7 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (x : F)
  (S : Finset (aux_sym_9762 k F)), (∀ c : k, x ≠ algebraMap k F c) →
    ∑ P ∈ S, max 0 (P.aux_sym_61 x) ≤ (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def finrankDef_33 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (A B : AuxNs84 k F), A ≤ B →
    (Module.finrank k (aux_sym_2217 k B) : ℤ) ≤ Module.finrank k (aux_sym_2217 k A) + (B - A).aux_sym_377

def intermediateFieldFinrankAlgHomDef_8 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ c : ℤ, ∀ r : ℕ,
    (r : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F - c ≤
      Module.finrank k (aux_sym_2217 k ((r : ℤ) • auxDef_12060 k x))

def finrankDef_69 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F],
  ∃ γ : ℤ, ∀ E : AuxNs84 k F, E.aux_sym_377 + 1 - γ ≤ Module.finrank k (aux_sym_2217 k E)

def finrankDef_16 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (A B : AuxNs84 k F), A ≤ B → FiniteDimensional k (aux_sym_4464 k A) →
    FiniteDimensional k (aux_sym_4464 k B) ∧ (finrankDef_20 k A : ℤ) - finrankDef_20 k B =
      (B - A).aux_sym_377 - ((Module.finrank k (aux_sym_2217 k B) : ℤ) - Module.finrank k (aux_sym_2217 k A))

def finrankDef_9 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F],
  ∃ γ : ℤ, ∀ E : AuxNs84 k F, FiniteDimensional k (aux_sym_4464 k E) ∧
    (Module.finrank k (aux_sym_2217 k E) : ℤ) - finrankDef_20 k E = E.aux_sym_377 + 1 - γ

def linearMapDef_10 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (lam mu : (aux_sym_9762 k F → F) →ₗ[k] k) (E E' : AuxNs84 k F),
    (∀ α ∈ submoduleDef_21 E ⊔ aux_decl_431 k F, lam α = 0) → (∀ α ∈ submoduleDef_21 E' ⊔ aux_decl_431 k F, mu α = 0) →
    (∃ α ∈ submoduleDef_28 k F, lam α ≠ 0) → ∃ f : F, ∀ α ∈ submoduleDef_28 k F, mu α = lam (fun P => f * α P)

def linearMapFinsetSumDef_5 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (Φ : Frame k F),
  ∃ lam : (aux_sym_9762 k F → F) →ₗ[k] k,
    (∀ α ∈ submoduleDef_28 k F, ∀ S : Finset (aux_sym_9762 k F), (∀ P ∉ S, P.aux_decl_218 (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.aux_sym_81 P (α P)) ∧ ∀ α ∈ aux_decl_431 k F, lam α = 0

def finrankDef_45 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (E : AuxNs84 k F), finrankDef_20 k E = Module.finrank k (aux_sym_2217 k (Φ.K - E))

def finrankDef_19 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F), Module.finrank k (kaehlerSubmoduleDef k F) = Module.finrank k (aux_sym_2217 k Φ.K)

def auxDef_4293 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (Φ : Frame k F),
  (Function.support fun P : aux_sym_9762 k F => -(P.aux_sym_61 (Φ.D P.aux_sym_350))).Finite

def derivationAlgHomDef_9 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (P : aux_sym_9762 k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ∃ c : ℤ, ∀ f : F, P.aux_decl_218 0 f → P.aux_decl_218 (-c) (a f)

def auxDef_9116 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], AuxNs699 k (RatFunc k)

def traceSubmoduleLinearMapDef : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V)
  (W : Submodule k V) (n : ℕ) (h : ∀ v ∈ W, φ v ∈ W), FiniteDimensional k W →
    (∀ v, (φ ^ n) v ∈ W) → linearMapDef_57 φ ∧ traceLinearMapDef_3 φ = LinearMap.trace k W (φ.restrict h)

def submoduleLinearMapDef_13 : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
  (A B : Submodule k V) (π f g : V →ₗ[k] V), (∀ v, π v ∈ A) → (∀ v ∈ A, π v = v) →
    FiniteDimensional k ↥(A ⊓ B) → FiniteDimensional k (V ⧸ (A ⊔ B)) →
    (∀ v ∈ B, f v ∈ B) → (∀ v ∈ B, g v ∈ B) → f ∘ₗ g = g ∘ₗ f →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, f a ∈ A ⊔ W) →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, g a ∈ A ⊔ W) →
    linearMapDef_57 (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f) ∧ linearMapDef_20 π f g = 0

def linearMapDef_104 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (Φ : Frame k F) (P : aux_sym_9762 k F) (f g : F) (π : F →ₗ[k] F), (∀ v, π v ∈ P.R) → (∀ v ∈ P.R, π v = v) →
    linearMapDef_57 (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) ∧
    linearMapDef_20 π (LinearMap.mulLeft k f) (LinearMap.mulLeft k g) = Φ.aux_sym_81 P (f * Φ.D g)

def auxDef_9570 : Prop := intermediateFieldAlgHomDef_10

def auxDef_4319 : Prop := derivationAlgHomDef_3

def auxDef_13370 : Prop := intermediateFieldDerivationAlgHomDef_7

def auxDef_12368 : Prop := auxDef_9116

def auxDef_13637 : Prop := intermediateFieldAlgHomDef_10 → auxDef_7063

def auxDef_11953 : Prop := auxDef_7063 → auxDef_6758 ∧ auxDef_4433 ∧ algHomDef_173 ∧ auxDef_6227 ∧ auxDef_7035

def auxDef_7958 : Prop := auxDef_7063 → intermediateFieldAlgHomDef_10 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → algHomDef_121

def auxDef_3611 : Prop := auxDef_7063 → intermediateFieldAlgHomDef_10 → auxDef_6758 → auxDef_6227 → algHomDef_190

def auxDef_9906 : Prop := algHomDef_190 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_6208

def auxDef_9815 : Prop := auxDef_7063 → auxDef_6758 → auxDef_6227 → auxDef_2960

def auxDef_11074 : Prop := auxDef_2960 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → finsetDef_314

def auxDef_2894 : Prop := finsetDef_314 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 → finsetDef_17

def auxDef_12865 : Prop := finsetDef_17 → intermediateFieldAlgHomDef_10 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 → algHomDef_121 →
  intermediateFieldFinrankAlgHomDef_7

def auxDef_2965 : Prop := intermediateFieldFinrankAlgHomDef_7 → auxDef_6758 → algHomDef_173 → auxDef_9554

def auxDef_9732 : Prop := algHomDef_190 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → algHomDef_188

def auxDef_9776 : Prop := auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_4706

def auxDef_7506 : Prop := auxDef_4706 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 → algHomDef_121 → algHomDef_188 →
  auxDef_3804 ∧ finrankDef_33

def auxDef_10834 : Prop := intermediateFieldAlgHomDef_10 → auxDef_4706 → auxDef_3804 → finrankDef_33 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_9554 →
  finsetDef_17 → intermediateFieldFinrankAlgHomDef_8

def auxDef_1811 : Prop := intermediateFieldFinrankAlgHomDef_8 → intermediateFieldFinrankAlgHomDef_7 → auxDef_3804 → finrankDef_33 → intermediateFieldAlgHomDef_10 → auxDef_9554 → auxDef_6758 → intermediateFieldFinrankAlgHomDef_3

def auxDef_12991 : Prop := intermediateFieldFinrankAlgHomDef_3 → auxDef_9554 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_6839

def auxDef_3435 : Prop := intermediateFieldFinrankAlgHomDef_8 → intermediateFieldFinrankAlgHomDef_3 → auxDef_6839 → auxDef_3804 → finrankDef_33 → auxDef_4706 → auxDef_9554 → auxDef_6758 → auxDef_4433 →
  algHomDef_173 → auxDef_6227 → finsetDef_17 → finrankDef_69

def auxDef_11611 : Prop := finsetDef_17 → auxDef_3804 → finrankDef_33 → auxDef_4706 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 →
  auxDef_7035 → algHomDef_121 → finrankDef_16

def auxDef_11871 : Prop := finrankDef_16 → finrankDef_69 → auxDef_3804 → finrankDef_33 → auxDef_6839 → auxDef_4706 → finsetDef_17 → auxDef_6758 → auxDef_4433 →
  algHomDef_173 → auxDef_6227 → algHomDef_121 → auxDef_7035 → finrankDef_9

def auxDef_9835 : Prop := finrankDef_9 → auxDef_3804 → finrankDef_33 → auxDef_4706 → auxDef_6839 → auxDef_9554 → auxDef_6758 → auxDef_4433 → algHomDef_173 →
  auxDef_6227 → linearMapDef_10

def auxDef_5390 : Prop := auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → algHomDef_121 → auxDef_7035 → auxDef_5980 ∧ algHomFinsetSumDef_5

def auxDef_12960 : Prop := auxDef_5980 → algHomFinsetSumDef_5 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → algHomDef_121 → laurentAlgHomDef_11

def auxDef_11913 : Prop := auxDef_7063 → auxDef_2960 → algHomDef_190 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → intermediateFieldAlgHomDef_10 → algHomDef_171

def auxDef_12159 : Prop := intermediateFieldAlgHomDef_10 → derivationAlgHomDef_3 → intermediateFieldDerivationAlgHomDef_7 → auxDef_7911

def auxDef_13329 : Prop := intermediateFieldAlgHomDef_10 → derivationAlgHomDef_3 → derivationDef_38

def auxDef_2925 : Prop := algHomDef_171 → intermediateFieldAlgHomDef_10 → auxDef_7911 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → algHomDef_121 →
  auxDef_2960 → derivationAlgHomDef_9

def auxDef_3988 : Prop := derivationAlgHomDef_9 → auxDef_5980 → algHomFinsetSumDef_5 → laurentAlgHomDef_11 → auxDef_7911 → derivationDef_38 → auxDef_6758 →
  auxDef_4433 → algHomDef_173 → auxDef_6227 → algHomDef_121 → derivationAlgHomFinsetDef

def auxDef_13525 : Prop := auxDef_9554 → intermediateFieldFinrankAlgHomDef_3 → derivationAlgHomFinsetDef → laurentAlgHomDef_11 → derivationDef_38 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 →
  auxDef_7035 → auxDef_4293

def auxDef_2844 : Prop := derivationAlgHomFinsetDef → laurentAlgHomDef_11 → derivationDef_38 → auxDef_6758 → auxDef_7035 → auxDef_4293 → auxDef_7911 → auxDef_4433 →
  algHomDef_173 → auxDef_6227 → auxDef_10702

def auxDef_7738 : Prop := laurentAlgHomDef_11 → algHomFinsetSumDef_5 → auxDef_5980 → derivationAlgHomFinsetDef → derivationDef_38 → auxDef_7911 → auxDef_6758 →
  auxDef_4433 → algHomDef_173 → auxDef_6227 → algHomDef_121 → auxDef_1102

def auxDef_11005 : Prop := derivationDef_38 → auxDef_6746

def auxDef_12625 : Prop := laurentAlgHomDef_11 → auxDef_5980 → algHomFinsetSumDef_5 → auxDef_1102 → auxDef_10702 → auxDef_6758 → auxDef_4433 → algHomDef_173 →
  auxDef_6227 → algHomDef_121 → auxDef_7035 → algHomDef_197 ∧ auxDef_8813 ∧ auxDef_2947

def auxDef_14222 : Prop := laurentAlgHomDef_11 → auxDef_5980 → derivationAlgHomFinsetDef → auxDef_1102 → derivationDef_38 → auxDef_6758 → auxDef_7035 → auxDef_4433 →
  algHomDef_173 → auxDef_6227 → auxDef_7927

def auxDef_804 : Prop := traceSubmoduleLinearMapDef

def auxDef_7486 : Prop := traceSubmoduleLinearMapDef → submoduleLinearMapDef_13

def auxDef_5573 : Prop := traceSubmoduleLinearMapDef → laurentAlgHomDef_11 → auxDef_5980 → algHomFinsetSumDef_5 → derivationAlgHomFinsetDef → derivationDef_38 → auxDef_6758 →
  auxDef_4433 → algHomDef_173 → auxDef_6227 → algHomDef_121 → auxDef_7035 → linearMapDef_104

def auxDef_8080 : Prop := submoduleLinearMapDef_13 → linearMapDef_104 → traceSubmoduleLinearMapDef → finrankDef_9 → algHomDef_188 → auxDef_4706 → auxDef_3804 → auxDef_6758 →
  auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 → finsetDef_17 → auxDef_6746 → finsetSumDef_14

def auxDef_8505 : Prop := finsetSumDef_14 → algHomDef_197 → auxDef_8813 → auxDef_4293 → auxDef_10702 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 →
  linearMapFinsetSumDef_5

def auxDef_8438 : Prop := linearMapDef_10 → linearMapFinsetSumDef_5 → finrankDef_9 → algHomDef_197 → auxDef_8813 → auxDef_2947 → auxDef_10702 → auxDef_4706 →
  finsetDef_17 → auxDef_5980 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 → algHomDef_121 → AuxNs266

def auxDef_1723 : Prop := AuxNs266 → finrankDef_9 → linearMapFinsetSumDef_5 → auxDef_4706 → auxDef_3804 → algHomDef_197 → auxDef_8813 → auxDef_2947 → auxDef_10702 →
  finsetDef_17 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 → finrankDef_45

def auxDef_4597 : Prop := auxDef_7911 → derivationDef_38 → auxDef_10702 → auxDef_4706 → auxDef_4293 → derivationAlgHomFinsetDef → auxDef_6758 → auxDef_4433 →
  algHomDef_173 → auxDef_6227 → auxDef_7035 → finrankDef_19

def auxDef_10618 : Prop := finrankDef_9 → finrankDef_45 → finrankDef_19 → algHomDef_188 → auxDef_4706 → auxDef_3804 → algHomDef_173 →
  auxDef_12509

def auxDef_8426 : Prop := auxDef_12509 → algHomDef_188 → auxDef_4706 → auxDef_3804 → algHomDef_173 → auxDef_6064

def auxDef_2856 : Prop := auxDef_6839 → auxDef_9554 → auxDef_4706 → auxDef_6758 → auxDef_12901

def auxDef_7330 : Prop := auxDef_12509 → auxDef_6064 → auxDef_12901 → auxDef_3804 → finrankDef_33 → auxDef_4706 → auxDef_6839 → auxDef_9554 → auxDef_6758 →
  auxDef_7911 → auxDef_6208 → finrankDef_48 ∧ finrankFinsuppDef ∧ finrankDef_60

def auxDef_11134 : Prop := auxDef_12509 → finrankDef_48 → finsetDef_17 → auxDef_4706 → auxDef_12901 → auxDef_6758 → auxDef_4433 → algHomDef_173 →
  auxDef_6227 → auxDef_7911 → finsetDef_38

def auxDef_12728 : Prop := auxDef_12509 → auxDef_6064 → finrankDef_48 → intermediateFieldFinrankAlgHomDef_3 → auxDef_4706 → auxDef_6839 → auxDef_9554 → auxDef_6758 → auxDef_7911 →
  auxDef_4433 → algHomDef_173 → auxDef_6227 → intermediateFieldDef_28

def auxDef_6986 : Prop := auxDef_4706 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → aux_decl_755

def auxDef_13774 : Prop := aux_decl_755 → auxDef_12509 → finrankDef_48 → auxDef_12901 → auxDef_4706 → auxDef_3804 → auxDef_6758 → auxDef_7911 →
  auxDef_2102

def auxDef_7649 : Prop := auxDef_9116 → auxDef_7063 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → algHomDef_201

def auxDef_2010 : Prop := auxDef_9116 → algHomDef_201 → auxDef_6064 → auxDef_10702 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 →
  auxDef_7911 → auxDef_7198

def auxDef_11703 : Prop := intermediateFieldAlgHomDef_10 → auxDef_4813

def auxDef_4897 : Prop := intermediateFieldAlgHomDef_10 → intermediateFieldDef_82

def auxDef_2906 : Prop := auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 → algHomDef_252

def auxDef_11456 : Prop := algHomDef_252 → intermediateFieldFinrankAlgHomDef_3 → finsetDef_38 → auxDef_9554 → algHomDef_188 → algHomDef_190 → auxDef_6758 → auxDef_4433 →
  algHomDef_173 → auxDef_6227 → finrankFinsetSumDef

def auxDef_3773 : Prop := algHomDef_252 → finrankFinsetSumDef → auxDef_4706 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 → algHomDef_229

def auxDef_11282 : Prop := finrankFinsetSumDef → algHomDef_252 → algHomDef_171 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 → algHomDef_121 →
  finsetDef_17 → normFinsetSumDef

def auxDef_11320 : Prop := finrankFinsetSumDef → algHomDef_252 → normFinsetSumDef → algHomDef_171 → algHomDef_121 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 →
  finsetDef_17 → polyLinearMapFinsetDef

def auxDef_10283 : Prop := finrankFinsetSumDef → algHomDef_252 → auxDef_6064 → auxDef_10702 → auxDef_7911 → derivationAlgHomDef_3 → auxDef_4293 → derivationAlgHomFinsetDef →
  laurentAlgHomDef_11 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 → auxDef_9554 → auxDef_13867

def auxDef_2340 : Prop := finrankFinsetSumDef → algHomDef_252 → finsetDef_17 → auxDef_5780 → normFinsetSumDef → auxDef_6758 → auxDef_4433 → algHomDef_173 →
  auxDef_6227 → galoisAlgHomDef

def auxDef_12004 : Prop := galoisAlgHomDef → finrankFinsetSumDef → algHomDef_252 → auxDef_5780 → laurentAlgHomDef_11 → algHomFinsetSumDef_5 → auxDef_5980 →
  auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → algHomDef_121 → algHomDef_12

def auxDef_3208 : Prop := auxDef_12509 → auxDef_6064 → finrankDef_48 → finrankFinsuppDef → intermediateFieldDef_82 → finrankFinsetSumDef → algHomDef_252 → auxDef_13867 →
  intermediateFieldFinrankAlgHomDef_3 → auxDef_4706 → auxDef_9554 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → intermediateFieldDef_39

def auxDef_4225 : Prop := intermediateFieldAlgHomDef_10 → AuxNs6409

def auxDef_11419 : Prop := intermediateFieldAlgHomDef_10 → auxDef_7317

def auxDef_13223 : Prop := auxDef_7063 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_7035 → algHomDef_171 → algHomDef_190 →
  algHomDef_252 → algHomComapDef_5

def auxDef_3361 : Prop := derivationAlgHomDef_3 → intermediateFieldDerivationAlgHomDef_7 → derivationAlgHomDef_36

def auxDef_7893 : Prop := algHomComapDef_5 → auxDef_4706 → auxDef_3804 → auxDef_12509 → auxDef_6064 → finrankDef_48 → finrankDef_33 →
  auxDef_7911 → finrankAlgHomComapDef

def auxDef_10173 : Prop := finrankAlgHomComapDef → derivationAlgHomDef_36 → algHomComapDef_5 → auxDef_10702 → auxDef_12509 → auxDef_4293 →
  auxDef_7911 → auxDef_9614

def auxDef_951 : Prop := auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_6227 → auxDef_5780

def auxDef_4505 : Prop := auxDef_5780 → intermediateFieldAlgHomDef_10 → auxDef_11835

end aux_sym_5167.AuxNs6291
