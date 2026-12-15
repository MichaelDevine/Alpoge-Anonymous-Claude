module
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisNs2150

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core MvPolynomial IntermediateField

def CoreArithmeticNs1480 {K S : Type} [CommRing K] [CommRing S] (Γ : Subring (K × S)) : Prop := ∀ c, ((0 : K), c) ∈ Γ → c = 0

abbrev artinGaloisDef_1560 {s : ℕ} (Θ : artinGaloisDef_1112 s) : artinGaloisDef_462 s := (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯
open Classical in
def artinGaloisDef_1476 {K : Type} [Field K] (a : K) : K := if a = 0 then 1 else a
section
variable {s : ℕ} {K : artinGaloisDef_462 s}
def artinGaloisDef_1082 {MatrixLinearNs1282 : Type} (v : MatrixLinearNs1282 → K) (β : Fin s → Option MatrixLinearNs1282) (j : Fin s) : Option (Fin s) → K := fun o => o.elim (mvpolyPolyDef_882 K j) (artinGaloisDef_262 v β)
structure ArtinGaloisNs1068 {MatrixLinearNs1282 : Type} [DecidableEq MatrixLinearNs1282] (𝒟 : ArtinGaloisNs1078 K) (v : MatrixLinearNs1282 → K) (X b : ℕ) (S : Finset (Fin s → Option MatrixLinearNs1282)) where
  root : S
  par : S → S
  pos : S → Fin s
  P : S → MvPolynomial (Option (Fin s)) ℤ
  abelian_heights_eq_zero_lem_208 : root.1 = fun _ => none
  lin_indep_det_exists_of_matrix_lem : ∀ β : S, 𝒟.det (artinGaloisDef_262 v β) ≠ 0 ∧ ConvexMeasurePermNs X b (P β)
  edge : ∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧ aeval (artinGaloisDef_1082 v β (pos β)) (P β) = 0 ∧
    aeval (artinGaloisDef_1082 v β (pos β)) (pderiv none (P β)) ≠ 0 ∧ aeval (artinGaloisDef_1082 v β (pos β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
    𝒟.det (artinGaloisDef_262 v (par β)) * aeval (artinGaloisDef_1082 v β (pos β)) (pderiv none (P β)) =
      -(aeval (artinGaloisDef_1082 v β (pos β)) (pderiv (some (pos β)) (P β)) * 𝒟.det (artinGaloisDef_262 v β))
  full : ∀ H : Fin s → MatrixLinearNs1282, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S
variable {d : ℕ} {S : Finset (Frame d s)}
def artinGaloisDef_596 (ζ : K) (x : Fin d → K) (b : LinearRecurrenceSymbolsNs d) : K := artinGaloisDef_1476 (b.val ζ x)
def polynomialRingsDef_274 (β : S) (i : Fin s) : LinearRecurrenceStruct22 d s S := (false, (β.1 i).elim (.inl i) fun b => .inr (.inl b))
def artinGaloisDef_294 (i : Fin d) : LinearRecurrenceStruct22 d s S := (false, .inr (.inr (.inr (.inl (i, false)))))
def artinGaloisDef_622 : LinearRecurrenceStruct22 d s S := (false, .inr (.inr (.inr (.inr (.inr (.inl ()))))))
def artinGaloisDef_1288 (β : S) (k : Fin 3) : LinearRecurrenceStruct22 d s S := (false, .inr (.inr (.inr (.inr (.inr (.inr (β, k)))))))
def ArtinGaloisNs1068.mvpolyPolyAbsDef {𝒟 : ArtinGaloisNs1078 K} {ζ : K} {x : Fin d → K} {X b : ℕ} (𝒯 : ArtinGaloisNs1068 𝒟 (artinGaloisDef_596 ζ x) X b S) (φ : LinearRecurrenceStruct22 d s S) : K :=
  let a : K := φ.2.elim (mvpolyPolyDef_882 K) <| Sum.elim (artinGaloisDef_596 ζ x) <| Sum.elim (fun c => artinGaloisDef_1476 (c.ArtinGaloisStruct12 ζ x)) <|
    Sum.elim (fun p => if p.2 then 1 - x p.1 else x p.1) <| Sum.elim (fun p => artinGaloisDef_1476 (𝒟.D p.2 (x p.1))) <| Sum.elim (fun _ => ζ) fun p =>
      ![artinGaloisDef_1476 (aeval (artinGaloisDef_1082 (artinGaloisDef_596 ζ x) p.1 (𝒯.pos p.1)) (pderiv none (𝒯.P p.1)))⁻¹,
        artinGaloisDef_1476 (aeval (artinGaloisDef_1082 (artinGaloisDef_596 ζ x) p.1 (𝒯.pos p.1)) (pderiv (some (𝒯.pos p.1)) (𝒯.P p.1)))⁻¹,
        (∏ i, artinGaloisDef_262 (artinGaloisDef_596 ζ x) p.1 i) / 𝒟.det (artinGaloisDef_262 (artinGaloisDef_596 ζ x) p.1)] p.2
  if φ.1 then a⁻¹ else a
end
def ArtinGaloisNs2150.conj {X b s d t c} (𝔽 : ArtinGaloisNs2150 X b s d t c) (i : Fin d) : artinGaloisDef_1560 𝔽.Θ := ⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : artinGaloisDef_1560 𝔽.Θ)
def ArtinGaloisNs2150.core_arithmetic_eq_lem_15304 {X b s d t c} (𝔽 : ArtinGaloisNs2150 X b s d t c) : artinGaloisDef_1560 𝔽.Θ := ⟨𝔽.ζ, 𝔽.hζ.1⟩
def IsArtinGaloisLePred96 (G : ℕ → ℕ) : Prop := ∀ (X b₀ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : ArtinGaloisNs2150 X b₀ s d t c), 2 ≤ X → b₀ ≤ b → s ≤ b → d ≤ b →
  ∀ a : LinearRecurrenceSymbolsNs d, ArtinGaloisClosureNs X (G b) (artinGaloisDef_596 𝔽.core_arithmetic_eq_lem_15304 𝔽.conj a) ∧ ArtinGaloisClosureNs X (G b) (artinGaloisDef_1476 (a.ArtinGaloisStruct12 𝔽.core_arithmetic_eq_lem_15304 𝔽.conj))
def IsArtinGaloisNeZeroPred32 (G : ℕ → ℕ) : Prop := ∀ (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : ArtinGaloisNs2150 X b₀ s d t c) (𝒟 : ArtinGaloisNs1078 (artinGaloisDef_1560 𝔽.Θ))
  (S : Finset (Frame d s)) (𝒯 : ArtinGaloisNs1068 𝒟 (artinGaloisDef_596 𝔽.core_arithmetic_eq_lem_15304 𝔽.conj) X b₁ S), 2 ≤ X → b₀ ≤ b → b₁ ≤ b → s ≤ b → d ≤ b →
  (∀ i, c i ≠ 0 ∧ c i ≠ 1) → ∀ φ, 𝒯.mvpolyPolyAbsDef φ ≠ 0 ∧ ArtinGaloisClosureNs X (G b) (𝒯.mvpolyPolyAbsDef φ)
structure CoreArithmeticNs3336 {X b s d : ℕ} {S : Finset (Frame d s)} {Θ : artinGaloisDef_1112 s} {f : LinearRecurrenceStruct22 d s S → artinGaloisDef_1560 Θ} (R : PolyStruct X b Θ f)
    (𝓜 : ArtinGaloisNs80 Empty s (LinearRecurrenceStruct22 d s S) S) : Prop where
  dl : 𝓜.dl = rename .inr R.dl
  W : 𝓜.W = (minpoly (mvpolyPolyDef_380 s) Θ).map (rename .inr).toRingHom
  el : ∀ φ, 𝓜.el φ = (R.el φ).map (rename .inr).toRingHom
  mp : ∀ φ, 𝓜.mp φ = (minpoly (mvpolyPolyDef_380 s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
  index : 𝓜.fr = polynomialRingsDef_274 ∧ 𝓜.absDef_232 = fun β => artinGaloisDef_1288 β 2
def IsArtinGaloisExistsPred510 : Prop := ∀ (X b₁ b₂ n s d : ℕ) (Θ : artinGaloisDef_1112 s) (𝒟 : ArtinGaloisNs1078 (artinGaloisDef_1560 Θ)) (ζ : artinGaloisDef_1560 Θ) (x : Fin d → artinGaloisDef_1560 Θ) (S : Finset (Frame d s))
  (𝒯 : ArtinGaloisNs1068 𝒟 (artinGaloisDef_596 ζ x) X b₁ S) (R : PolyStruct X b₂ Θ 𝒯.mvpolyPolyAbsDef), 2 ≤ X → b₁ ≤ n → b₂ ≤ n → (∀ φ, 𝒯.mvpolyPolyAbsDef φ ≠ 0) →
  ∃ 𝓜 : ArtinGaloisNs80 Empty s (LinearRecurrenceStruct22 d s S) S, IsLinearRecurrenceEqPred38 X n 𝓜 ∧ 𝓜.MatrixLinearNs622 Empty.elim ∧ CoreArithmeticNs3336 R 𝓜
def SchemesCurvesNs124 : Prop := ∀ (X b₀ b n s d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (t : Fin s → ℚ)
  (𝔽 : ArtinGaloisNs2150 X b₀ s d t fun i => σ i x₀) (S : Finset (Frame d s)) (f : LinearRecurrenceStruct22 d s S → artinGaloisDef_1560 𝔽.Θ) (R : PolyStruct X b 𝔽.Θ f)
  (𝓜 : ArtinGaloisNs80 Empty s (LinearRecurrenceStruct22 d s S) S), Module.finrank ℚ F = d → (b₀ + d).factorial ≤ n → CoreArithmeticNs3336 R 𝓜 → 𝓜.MatrixLinearNs622 Empty.elim →
  aeval t R.δ ≠ 0 → (∀ i, f (artinGaloisDef_294 i) = 𝔽.conj i) → f artinGaloisDef_622 = 𝔽.core_arithmetic_eq_lem_15304 →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ' : Fin d ≃ (F →ₐ[ℚ] L)) (ϑ : L) (Γ : Subring (artinGaloisDef_1560 𝔽.Θ × L)),
    LinearRecurrenceStruct2 𝓜 n t L ϑ ∧ CoreArithmeticNs1480 Γ ∧ (∀ φ, (f φ, 𝓜.val Empty.elim t ϑ φ) ∈ Γ) ∧
    (∀ i, 𝓜.val Empty.elim t ϑ (artinGaloisDef_294 i) = σ' i x₀) ∧ IsPrimitiveRoot (𝓜.val Empty.elim t ϑ artinGaloisDef_622) d.factorial
def IsMvpolyPolyMatrixExistsPred64 : Prop := ∀ (X b s d : ℕ) (K : artinGaloisDef_462 s) (𝒟 : ArtinGaloisNs1078 K) (ζ : K) (x : Fin d → K) (S : Finset (Frame d s))
  (𝒯 : ArtinGaloisNs1068 𝒟 (artinGaloisDef_596 ζ x) X b S) (L : Type) [Field L] (Γ : Subring (K × L)) (w : LinearRecurrenceStruct22 d s S → L),
  CoreArithmeticNs1480 Γ → (∀ φ, 𝒯.mvpolyPolyAbsDef φ ≠ 0 ∧ (𝒯.mvpolyPolyAbsDef φ, w φ) ∈ Γ) → ζ ^ d.factorial = 1 → IsPrimitiveRoot (w artinGaloisDef_622) d.factorial →
  (∀ j, ∃ P : MvPolynomial (Fin d) ℤ, aeval x P = mvpolyPolyDef_882 K j) →
  ∃ (g : Fin d → Fin s → L) (A : Fin s → Fin d), ArtinGaloisNs1996 (w artinGaloisDef_622) (fun i => w (artinGaloisDef_294 i)) g ∧ (Matrix.of fun a => g (A a)).det ≠ 0 ∧
    ∀ H : Fin s → LinearRecurrenceSymbolsNs d, matrixDetDerivDef (w artinGaloisDef_622) (fun i => w (artinGaloisDef_294 i)) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
      (∀ a, w (polynomialRingsDef_274 β a) = (H (π a)).val (w artinGaloisDef_622) fun i => w (artinGaloisDef_294 i)) ∧
      (w (artinGaloisDef_1288 β 2) * matrixDetDerivDef (w artinGaloisDef_622) (fun i => w (artinGaloisDef_294 i)) g H) ^ 2 = 1
def IsCoreArithmeticEqPred1354 : Prop := ∀ G : ℕ → ℕ, Monotone G → IsMvpolyPolyLePred26 → MvpolyPolyDerivStruct30 → IsFinrankLePred54 G → IsArtinGaloisEqPred860 → WittSubspaceNs724 G → IsCardNatDegLePred2 G →
  IsArtinGaloisLePred96 G → IsArtinGaloisNeZeroPred32 G → IsArtinGaloisExistsPred510 → SchemesCurvesNs124 → IsMvpolyPolyMatrixExistsPred64 → WittSubspaceNs1156 IsGaloisFinrankExistsPred

def IsArtinGaloisEqPred1690 : Prop :=
  IsMvpolyPolyLePred26 → IsArtinGaloisEqPred860 → WittSubspaceNs1156 ArtinGaloisHouseNs → WittSubspaceNs1156 IsMvpolyPolyExistsPred12 → WittSubspaceNs1156 IsArtinGaloisLePred96

def IsArtinGaloisEqPred588 : Prop :=
  MvpolyPolyDerivStruct30 → IsMvpolyPolyLePred26 → WittSubspaceNs1156 ArtinGaloisHouseNs → WittSubspaceNs1156 IsArtinGaloisLePred96 → WittSubspaceNs1156 IsArtinGaloisNeZeroPred32

def IsCoreArithmeticEqPred502 : Prop := PolyGaloisFinrankStruct → SchemesCurvesNs124

def IsArtinGaloisEqPred1698 : Prop := CoreArithmeticRingNs → ArtinGaloisStruct344 → MatrixDetProdStruct → MatrixDetSumStruct8 → IsMvpolyPolyMatrixExistsPred64

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
