module
public import Proofs.Derivation.DerivationMvpolyPolyDefs2
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open AuxNs60 Matrix

variable {k E Θ : Type} [Field k] {𝒮 : AuxNs1802 k}

abbrev AuxNs214 (𝒮 : AuxNs1802 k) : Type := (Fin 𝒮.rank → 𝒮.Func) × (Option (Fin 𝒮.rank) → 𝒮.AuxNs781)

section Model
variable {T : Type} [CommRing T] [Algebra k T] (M : AuxNs400 𝒮 T)

def aux_sym_2944 (l : AuxNs214 𝒮) (ω : M.aux_sym_3970.aux_sym_4531) : T := (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
  M.aux_sym_9223.form (l.2 i) (j.elim ω fun b => M.aux_sym_3970.linearMapDef_2 (M.aux_sym_9223.func (l.1 b)))).det

def sumDef_46 (p : ℕ) (l : AuxNs214 𝒮) (η : Fin 𝒮.dim → M.fld_850) (ϖ : Fin 𝒮.dim → M.aux_sym_3970.aux_sym_4531) : T :=
  ∑ a, M.aux_sym_3970.base (η a) ^ p * aux_sym_2944 M l (ϖ a)

def auxDef_1034 (p : ℕ) (η : E → Fin 𝒮.dim → M.fld_850) (P₀ : AuxNs214 𝒮 → 𝒮.Frame → E → T)
    (P : AuxNs214 𝒮 → 𝒮.Frame → E → 𝒮.Coord → T) : Prop :=
  ∃ (δ : M.fld_850 → T) (h_step_16134 : 𝒮.Frame → Fin 𝒮.dim → M.aux_sym_3970.aux_sym_4531)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.aux_sym_3970.aux_sym_4531), AuxNs1965 p M.aux_sym_3970.base 1 δ ∧
    (∀ f, M.aux_sym_3970.auxDef_13043 p (M.aux_sym_9004 f) δ (h_step_16134 f) (ϖ f)) ∧
    ∀ l f e, P₀ l f e = sumDef_46 M p l (η e) (h_step_16134 f) ∧ ∀ i, P l f e i = sumDef_46 M p l (η e) (ϖ f i)
end Model

def algHomPrimeSumDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E T T' : Type) [Field k] [CharP k p] [CommRing T]
  [Algebra k T] [CommRing T'] [Nontrivial T'] [Algebra k T'] (𝒮 : AuxNs1802 k) (M : AuxNs400 𝒮 T) (M' : AuxNs400 𝒮 T')
  (φ : M.aux_sym_3970.AuxStruct202 M'.aux_sym_3970) (η : E → _) (η' : E → Fin 𝒮.dim → M'.fld_850) (u v s : T') P₀ P δ' h_step_43885,
  auxDef_1034 M p η P₀ P → M.aux_sym_9223.AuxNs178 M'.aux_sym_9223 φ u v →
  (∀ e, φ.matrix *ᵥ (fun i => φ.aux_sym_9295 (M.aux_sym_3970.base (η e i))) = fun i => s * M'.aux_sym_3970.base (η' e i)) →
  AuxNs1965 p (φ.aux_sym_9295.comp M.aux_sym_3970.base) 1 δ' → φ.AuxNs664 p 1 δ' h_step_43885 → ∀ l f e,
    φ.aux_sym_9295 (P₀ l f e) + ∑ i, φ.aux_sym_9295 (P l f e i) * δ' (algebraMap _ _ (𝒮.frame f i)) =
      u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * s ^ p * φ.aux_sym_9295 (M.coord (𝒮.red (𝒮.jacobian f))) ^ p * sumDef_46 M' p l (η' e) h_step_43885

def derivationMatrixAlgHomDef_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : aux_sym_2482 g n n' ι B S R K) (ℓ : Fin g → ι → S),
  (∀ b c c', 𝒟.red (ℓ b c) - 𝒟.red (ℓ b c') ∈ 𝒟.overlap c c') → ∃ χ : Fin g → 𝒟.aux_sym_4531,
    ∀ (D : Derivation ℤ B B) (v : Matrix (Fin g) (Fin g) B) (d : ι → Derivation ℤ S S),
      (∀ c b, d c (algebraMap B S b) = algebraMap B S (D b)) → (∀ c, ∀ z ∈ 𝒟.aux_sym_4269 c, d c z ∈ 𝒟.aux_sym_4269 c) →
      (∀ c z, d c z = d 𝒟.origin z - ∑ a, ∑ b, v a b • (ℓ b c * 𝒟.derivation_fld a z)) →
        𝒟.AuxNs664 p 0 (fun b => 𝒟.base (D b) ^ p) fun a => ∑ b, 𝒟.base (v a b) ^ p • χ b

variable [Fintype Θ] {𝒜 : AuxStruct20 𝒮} {Λ : AuxNs4832 𝒮.Base E Θ 𝒮.dim}

def auxDef_1948 (η : AuxStruct270 𝒜 Λ) (p : ℕ) (P₀ : AuxNs214 𝒮 → 𝒮.Frame → E → 𝒮.Red)
    (P : AuxNs214 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red) : Prop :=
  auxDef_1034 𝒜.gen p η.gen.η (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) ∧
    ∀ a, auxDef_1034 (𝒜.loc a) p (η.loc a).η (fun l f e => (𝒜.loc a).coord (P₀ l f e))
      fun l f e i => (𝒜.loc a).coord (P l f e i)

def primeDef_124 (Q : ∀ (_ : ℕ) {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : AuxNs1802 k}
    {𝒜 : AuxStruct20 𝒮} {Λ : AuxNs4832 𝒮.Base E Θ 𝒮.dim}, AuxStruct270 𝒜 Λ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E] [DecidableEq E] [Fintype Θ]
    (𝒮 : AuxNs1802 k) (𝒜 : AuxStruct20 𝒮) (Λ : AuxNs4832 𝒮.Base E Θ 𝒮.dim) (η : AuxStruct270 𝒜 Λ), p ≠ 2 → Q p η

def auxDef_8507 : Prop := primeDef_124 fun p _ _ _ _ _ _ _ _ _ _ η => ∃ P₀ P, auxDef_1948 η p P₀ P
def auxDef_2954 : Prop := primeDef_124 fun p _ _ _ _ _ _ _ 𝒮 _ _ η => ∀ P₀ P, auxDef_1948 η p P₀ P → ∀ b : ℕ,
  𝒮.rank * 𝒮.fld_139 + (𝒮.rank + 1) * 𝒮.aux_sym_4039 = b → AuxNs6381 p b P₀ P
def AuxNs1383 : Prop := primeDef_124 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, auxDef_1948 η p P₀ P →
  sumDef_180 Λ p P₀ P ∧ ringHomSumDef_3 𝒜 p P₀ P
def auxDef_6984 : Prop := primeDef_124 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, auxDef_1948 η p P₀ P → auxDef_11231 𝒜 Λ p P
def AuxNs3265 : Prop := primeDef_124 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, auxDef_1948 η p P₀ P → auxDef_408 𝒜 Λ P₀ P

def AuxNs5733 : Prop := algHomPrimeSumDef → auxDef_8507
def AuxNs2442 : Prop := algHomPrimeSumDef → auxDef_2954
def auxDef_11227 : Prop := derivationMatrixAlgHomDef_6 → auxDef_6984

theorem aux_lem_24300 (h₁ : auxDef_8507) (h₂ : auxDef_2954) (h₃ : AuxNs1383) (h₄ : auxDef_6984)
    (h₅ : AuxNs3265) : primeDef_123 := fun p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ b hp η hb =>
  have ⟨P₀, P, h⟩ := h₁ p k E Θ 𝒮 𝒜 Λ η hp
  ⟨_, P₀, P, h₂ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h b hb, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).1, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).2,
    h₄ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h, h₅ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656
