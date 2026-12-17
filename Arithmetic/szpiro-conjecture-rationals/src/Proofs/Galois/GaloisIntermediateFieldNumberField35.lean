module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core MvPolynomial IntermediateField

def AuxNs2569 {K S : Type} [CommRing K] [CommRing S] (Γ : Subring (K × S)) : Prop := ∀ c, ((0 : K), c) ∈ Γ → c = 0

abbrev auxDef_13582 {s : ℕ} (Θ : auxDef_9537 s) : intermediateFieldDef_17 s := (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯
open Classical in
def auxDef_12804 {K : Type} [Field K] (a : K) : K := if a = 0 then 1 else a
section
variable {s : ℕ} {K : intermediateFieldDef_17 s}
def optionDef_98 {aux_sym_4990 : Type} (v : aux_sym_4990 → K) (β : Fin s → Option aux_sym_4990) (j : Fin s) : Option (Fin s) → K := fun o => o.elim (mvpolyAlgHomDef_19 K j) (optionDef_16 v β)
structure AuxNs2436 {aux_sym_4990 : Type} [DecidableEq aux_sym_4990] (𝒟 : AuxNs2465 K) (v : aux_sym_4990 → K) (X b : ℕ) (S : Finset (Fin s → Option aux_sym_4990)) where
  root : S
  par : S → S
  pos : S → Fin s
  P : S → MvPolynomial (Option (Fin s)) ℤ
  aux_sym_9206 : root.1 = fun _ => none
  aux_sym_8781 : ∀ β : S, 𝒟.det (optionDef_16 v β) ≠ 0 ∧ aux_sym_270 X b (P β)
  edge : ∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧ aeval (optionDef_98 v β (pos β)) (P β) = 0 ∧
    aeval (optionDef_98 v β (pos β)) (pderiv none (P β)) ≠ 0 ∧ aeval (optionDef_98 v β (pos β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
    𝒟.det (optionDef_16 v (par β)) * aeval (optionDef_98 v β (pos β)) (pderiv none (P β)) =
      -(aeval (optionDef_98 v β (pos β)) (pderiv (some (pos β)) (P β)) * 𝒟.det (optionDef_16 v β))
  full : ∀ H : Fin s → aux_sym_4990, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S
variable {d : ℕ} {S : Finset (Frame d s)}
def auxDef_5146 (ζ : K) (x : Fin d → K) (b : AuxNs323 d) : K := auxDef_12804 (b.val ζ x)
def auxDef_2871 (β : S) (i : Fin s) : finsetDef_344 d s S := (false, (β.1 i).elim (.inl i) fun b => .inr (.inl b))
def auxDef_2158 (i : Fin d) : finsetDef_344 d s S := (false, .inr (.inr (.inr (.inl (i, false)))))
def auxDef_5339 : finsetDef_344 d s S := (false, .inr (.inr (.inr (.inr (.inr (.inl ()))))))
def auxDef_11337 (β : S) (k : Fin 3) : finsetDef_344 d s S := (false, .inr (.inr (.inr (.inr (.inr (.inr (β, k)))))))
def AuxNs2436.aux_sym_104 {𝒟 : AuxNs2465 K} {ζ : K} {x : Fin d → K} {X b : ℕ} (𝒯 : AuxNs2436 𝒟 (auxDef_5146 ζ x) X b S) (φ : finsetDef_344 d s S) : K :=
  let a : K := φ.2.elim (mvpolyAlgHomDef_19 K) <| Sum.elim (auxDef_5146 ζ x) <| Sum.elim (fun c => auxDef_12804 (c.aux_sym_363 ζ x)) <|
    Sum.elim (fun p => if p.2 then 1 - x p.1 else x p.1) <| Sum.elim (fun p => auxDef_12804 (𝒟.D p.2 (x p.1))) <| Sum.elim (fun _ => ζ) fun p =>
      ![auxDef_12804 (aeval (optionDef_98 (auxDef_5146 ζ x) p.1 (𝒯.pos p.1)) (pderiv none (𝒯.P p.1)))⁻¹,
        auxDef_12804 (aeval (optionDef_98 (auxDef_5146 ζ x) p.1 (𝒯.pos p.1)) (pderiv (some (𝒯.pos p.1)) (𝒯.P p.1)))⁻¹,
        (∏ i, optionDef_16 (auxDef_5146 ζ x) p.1 i) / 𝒟.det (optionDef_16 (auxDef_5146 ζ x) p.1)] p.2
  if φ.1 then a⁻¹ else a
end
def AuxNs4659.conj {X b s d t c} (𝔽 : AuxNs4659 X b s d t c) (i : Fin d) : auxDef_13582 𝔽.Θ := ⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : auxDef_13582 𝔽.Θ)
def AuxNs4659.aux_sym_6651 {X b s d t c} (𝔽 : AuxNs4659 X b s d t c) : auxDef_13582 𝔽.Θ := ⟨𝔽.ζ, 𝔽.hζ.1⟩
def complexDef_369 (G : ℕ → ℕ) : Prop := ∀ (X b₀ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : AuxNs4659 X b₀ s d t c), 2 ≤ X → b₀ ≤ b → s ≤ b → d ≤ b →
  ∀ a : AuxNs323 d, aux_sym_907 X (G b) (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj a) ∧ aux_sym_907 X (G b) (auxDef_12804 (a.aux_sym_363 𝔽.aux_sym_6651 𝔽.conj))
def complexFinsetDef_11 (G : ℕ → ℕ) : Prop := ∀ (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : AuxNs4659 X b₀ s d t c) (𝒟 : AuxNs2465 (auxDef_13582 𝔽.Θ))
  (S : Finset (Frame d s)) (𝒯 : AuxNs2436 𝒟 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) X b₁ S), 2 ≤ X → b₀ ≤ b → b₁ ≤ b → s ≤ b → d ≤ b →
  (∀ i, c i ≠ 0 ∧ c i ≠ 1) → ∀ φ, 𝒯.aux_sym_104 φ ≠ 0 ∧ aux_sym_907 X (G b) (𝒯.aux_sym_104 φ)
structure AuxNs5676 {X b s d : ℕ} {S : Finset (Frame d s)} {Θ : auxDef_9537 s} {f : finsetDef_344 d s S → auxDef_13582 Θ} (R : PolyRingHomComplexStruct X b Θ f)
    (𝓜 : AuxNs400 Empty s (finsetDef_344 d s S) S) : Prop where
  dl : 𝓜.dl = rename .inr R.dl
  W : 𝓜.W = (minpoly (mvpolyDef_89 s) Θ).map (rename .inr).toRingHom
  el : ∀ φ, 𝓜.el φ = (R.el φ).map (rename .inr).toRingHom
  mp : ∀ φ, 𝓜.mp φ = (minpoly (mvpolyDef_89 s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
  index : 𝓜.fr = auxDef_2871 ∧ 𝓜.aux_sym_4184 = fun β => auxDef_11337 β 2
def finsetDef_411 : Prop := ∀ (X b₁ b₂ n s d : ℕ) (Θ : auxDef_9537 s) (𝒟 : AuxNs2465 (auxDef_13582 Θ)) (ζ : auxDef_13582 Θ) (x : Fin d → auxDef_13582 Θ) (S : Finset (Frame d s))
  (𝒯 : AuxNs2436 𝒟 (auxDef_5146 ζ x) X b₁ S) (R : PolyRingHomComplexStruct X b₂ Θ 𝒯.aux_sym_104), 2 ≤ X → b₁ ≤ n → b₂ ≤ n → (∀ φ, 𝒯.aux_sym_104 φ ≠ 0) →
  ∃ 𝓜 : AuxNs400 Empty s (finsetDef_344 d s S) S, auxDef_2551 X n 𝓜 ∧ 𝓜.AuxNs1608 Empty.elim ∧ AuxNs5676 R 𝓜
def AuxNs1008 : Prop := ∀ (X b₀ b n s d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (t : Fin s → ℚ)
  (𝔽 : AuxNs4659 X b₀ s d t fun i => σ i x₀) (S : Finset (Frame d s)) (f : finsetDef_344 d s S → auxDef_13582 𝔽.Θ) (R : PolyRingHomComplexStruct X b 𝔽.Θ f)
  (𝓜 : AuxNs400 Empty s (finsetDef_344 d s S) S), Module.finrank ℚ F = d → (b₀ + d).factorial ≤ n → AuxNs5676 R 𝓜 → 𝓜.AuxNs1608 Empty.elim →
  aeval t R.δ ≠ 0 → (∀ i, f (auxDef_2158 i) = 𝔽.conj i) → f auxDef_5339 = 𝔽.aux_sym_6651 →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ' : Fin d ≃ (F →ₐ[ℚ] L)) (ϑ : L) (Γ : Subring (auxDef_13582 𝔽.Θ × L)),
    NumberFieldAlgHomCardStruct 𝓜 n t L ϑ ∧ AuxNs2569 Γ ∧ (∀ φ, (f φ, 𝓜.val Empty.elim t ϑ φ) ∈ Γ) ∧
    (∀ i, 𝓜.val Empty.elim t ϑ (auxDef_2158 i) = σ' i x₀) ∧ IsPrimitiveRoot (𝓜.val Empty.elim t ϑ auxDef_5339) d.factorial
def mvpolyMatrixDetDef_13 : Prop := ∀ (X b s d : ℕ) (K : intermediateFieldDef_17 s) (𝒟 : AuxNs2465 K) (ζ : K) (x : Fin d → K) (S : Finset (Frame d s))
  (𝒯 : AuxNs2436 𝒟 (auxDef_5146 ζ x) X b S) (L : Type) [Field L] (Γ : Subring (K × L)) (w : finsetDef_344 d s S → L),
  AuxNs2569 Γ → (∀ φ, 𝒯.aux_sym_104 φ ≠ 0 ∧ (𝒯.aux_sym_104 φ, w φ) ∈ Γ) → ζ ^ d.factorial = 1 → IsPrimitiveRoot (w auxDef_5339) d.factorial →
  (∀ j, ∃ P : MvPolynomial (Fin d) ℤ, aeval x P = mvpolyAlgHomDef_19 K j) →
  ∃ (g : Fin d → Fin s → L) (A : Fin s → Fin d), AuxNs4317 (w auxDef_5339) (fun i => w (auxDef_2158 i)) g ∧ (Matrix.of fun a => g (A a)).det ≠ 0 ∧
    ∀ H : Fin s → AuxNs323 d, aux_sym_343 (w auxDef_5339) (fun i => w (auxDef_2158 i)) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
      (∀ a, w (auxDef_2871 β a) = (H (π a)).val (w auxDef_5339) fun i => w (auxDef_2158 i)) ∧
      (w (auxDef_11337 β 2) * aux_sym_343 (w auxDef_5339) (fun i => w (auxDef_2158 i)) g H) ^ 2 = 1
def auxDef_6379 : Prop := ∀ G : ℕ → ℕ, Monotone G → auxDef_4380 → mvpolyAevalDef_75 → numberFieldFinrankDef_95 G → auxDef_5310 → AuxNs4274 G → polyCardDef_4 G →
  complexDef_369 G → complexFinsetDef_11 G → finsetDef_411 → AuxNs1008 → mvpolyMatrixDetDef_13 → AuxNs6582 galoisNumberFieldMatrixDef

def auxDef_10861 : Prop :=
  auxDef_4380 → auxDef_5310 → AuxNs6582 AuxNs6562 → AuxNs6582 mvpolyOptionAevalDef_2 → AuxNs6582 complexDef_369

def auxDef_3602 : Prop :=
  mvpolyAevalDef_75 → auxDef_4380 → AuxNs6582 AuxNs6562 → AuxNs6582 complexDef_369 → AuxNs6582 complexFinsetDef_11

def auxDef_2441 : Prop := galoisIntermediateFieldNumberFieldDef → AuxNs1008

def auxDef_10886 : Prop := AuxNs159 → subringDef_22 → derivationMatrixDetDef_5 → matrixDetSumDef_6 → mvpolyMatrixDetDef_13

end aux_sym_5167.aux_sym_10678.AuxNs6472
