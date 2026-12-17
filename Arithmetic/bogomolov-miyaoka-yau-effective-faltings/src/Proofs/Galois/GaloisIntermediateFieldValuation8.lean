import Proofs.IntermediateField.IntermediateFieldValuationFinrank6

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module Set
open scoped NNReal

def auxDef_10038 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), AuxNs1014 F v →
  (∀ (ι : Type) (f : ι → M), (∀ i, f i ≠ 0) → Function.Injective (fun i => v (f i)) → LinearIndependent F f) ∧
    ∀ z, z ≠ 0 → IsAlgebraic F z → v z = 1

def AuxNs166 : Prop := ∀ (M σ : Type) [Field M] (v : Valuation M ℝ≥0) (q : σ → ℝ≥0), (∀ i, q i ≠ 0) →
  ∃ w : Valuation (MvPolynomial σ M) ℝ≥0, ∀ P, w P = P.support.sup fun α => v (P.coeff α) * α.prod fun i n => q i ^ n

def nnrealDef_79 : Prop := ∀ (F M σ : Type) [Field F] [Field M] [Algebra F M] (x : σ → M) (q : σ → ℝ≥0),
  AlgebraicIndependent F x → (∀ i, q i ≠ 0) → ∃ v, AuxNs1014 F v ∧ ∀ i, v (x i) = q i

def AuxNs392 : Prop := ∀ (M : Type) [Field M] (A B : Finset M), ∃ S, A ⊆ S ∧ B ⊆ S ∧ aux_decl_224 id S = aux_decl_224 id A + aux_decl_224 id B

def AuxNs188 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (A B : Finset M), AuxNs6264 F A →
  ∃ c : ℕ, c • aux_decl_224 id A - aux_decl_224 id B ∈ aux_sym_7037 F

def finsetDef_302 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (η : Finset M → ℝ), ringHomAlgHomFinsetDef_3 F η →
  (∀ A B S, aux_decl_224 id S = aux_decl_224 id A + aux_decl_224 id B → η S = η A + η B) ∧ ∀ A B, aux_decl_224 id B - aux_decl_224 id A ∈ aux_sym_7037 F → η A ≤ η B

def AuxNs5498 : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E),
  AlgebraicIndependent M w → ∀ φ (r : ℕ) (f : Fin r → M) (c : Fin r → MvPolynomial (Option ι) F),
    (∀ l, f l ∈ aux_sym_10526 F φ) → ∑ l, MvPolynomial.aeval
      (fun o : Option ι => o.elim (∑ i ∈ s, w i * algebraMap M E (a i)) w) (c l) * algebraMap M E (f l) = 0 →
      ∃ Q : MvPolynomial (Option ι) M, (∀ α, Q.coeff α ∈ aux_sym_10526 F (φ - aux_decl_224 a s)) ∧
        ∑ l, MvPolynomial.map (algebraMap F M) (c l) * .C (f l) = (.X none - ∑ i ∈ s, .X (some i) * .C (a i)) * Q

def AuxNs57 : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E) (y : E),
  y = ∑ i ∈ s, w i * algebraMap M E (a i) → AlgebraicIndependent M w →
  AlgebraicIndependent F (fun o : Option ι => o.elim y w) → ∀ φ d e, AuxNs6677 F (aux_sym_10526 F (φ - aux_decl_224 a s)) d →
    AuxNs6677 (adjoin F (insert y (range w))) (algebraMap M E '' aux_sym_10526 F φ) e → AuxNs6677 F (aux_sym_10526 F φ) (d + e)

def finsetDef_276 (m : ℕ) : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι)
  (W : Fin m × ι → E), AlgebraicIndependent M W → AuxStruct297 F (aux_sym_283 W a fun _ => s) → ∀ n : ℕ,
    AuxNs6677 F (aux_sym_10526 F (n • aux_decl_224 a s)) (aux_sym_377 F (aux_sym_283 W a fun _ => s) * (n + m).choose m)

def finsetDef_432 (m : ℕ) : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s₀ s : Finset ι)
  (W : Fin (m + 1) × ι → E), AlgebraicIndependent M W → AuxStruct297 F (aux_sym_283 W a (Fin.cons s₀ fun _ => s)) →
    ∀ (n : ℕ) φ d, φ ≤ n • aux_decl_224 a s → AuxNs6677 F (aux_sym_10526 F (φ - aux_decl_224 a s₀)) d →
      AuxNs6677 F (aux_sym_10526 F φ) (d + aux_sym_377 F (aux_sym_283 W a (Fin.cons s₀ fun _ => s)) * (n + m).choose m)

def auxDef_12210 : Prop := ∀ m, finsetDef_276 m → finsetDef_432 m

def auxDef_5227 : Prop := finsetDef_276 0 ∧ ∀ m, finsetDef_432 m → finsetDef_276 (m + 1)

def Lift : Prop := ∀ (M σ : Type) [Field M], (∃ (E : Type) (_ : Field E) (_ : Algebra M E) (W : σ → E), AuxStruct27 M W) ∧
  ∀ (E : Type) [Field E] [Algebra M E] (W W' : σ → E), AuxStruct27 M W → AuxStruct27 M W' → ∃ τ : E ≃ₐ[M] E, ∀ p, τ (W p) = W' p

def AuxNs5180 : Prop := ∀ (F M σ τ : Type) [Field F] [Field M] [Algebra F M] [Fintype σ] [Fintype τ] (z : σ → M)
  (y : τ → M), AlgebraicIndependent F z → (∀ i, IsAlgebraic (adjoin F (range y)) (z i)) →
    Fintype.card σ ≤ Fintype.card τ

def AuxNs1824 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M],
  ((⊤ : IntermediateField F M).FG → ∃ (m : ℕ) (x : Fin m → M), AuxStruct297 F x) ∧
    ∀ (m : ℕ) (x y : Fin m → M), AuxStruct297 F x → AlgebraicIndependent F y → AuxStruct297 F y

def AuxNs4592 : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (σ τ : Type) (x : σ → M) (W : τ → E), AuxStruct297 F x → AuxStruct27 M W →
  AuxStruct297 (adjoin F (range W)) fun i => algebraMap M E (x i)

def AuxNs466 : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (j : Fin m), AuxStruct27 M W → IsAlgebraic (adjoin F (aux_sym_283 W a A '' {.inr j}ᶜ)) (aux_sym_283 W a A (.inr j)) →
    ∀ i ∈ A j, IsAlgebraic (adjoin F (aux_sym_283 W a A '' {.inr j}ᶜ)) (algebraMap M E (a i))

def aux_sym_311 : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), AuxStruct297 F x → AuxStruct27 M W → (∀ j, AuxNs6264 F (A j)) →
    AlgebraicIndependent (adjoin F (range W)) fun j => aux_sym_283 W id A (.inr j)

def Indep : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), AuxStruct297 F x → AuxStruct27 M W → (∀ j, AuxNs6264 F (A j)) → AuxStruct297 F (aux_sym_283 W id A)

def auxDef_180 : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (σ : Equiv.Perm (Fin m)), AuxStruct27 M W → aux_sym_377 F (aux_sym_283 W a (A ∘ σ)) = aux_sym_377 F (aux_sym_283 W a A)

def AuxNs2684 : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (N : IntermediateField F E),
  (∀ S : Set E, S ⊆ N → adjoin M S = ⊤ → FiniteDimensional N E → AuxNs346 N (range (algebraMap M E)) (finrank N E)) ∧
    ∀ (S : Set M) (d : ℕ), AuxNs346 N (Submodule.span N (algebraMap M E '' S) : Set E) d → AuxNs346 F S d

def sumDef_166 : Prop := ∀ m n : ℕ, ∃ α : Fin ((n + m).choose m) → Fin m →₀ ℕ, Function.Injective α ∧ ∀ i, ∑ j, α i j ≤ n

def AuxNs1402 : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (W : Fin m × M → E) (A : Finset M), AuxStruct27 M W →
  AuxNs6264 F A → AuxStruct297 F (aux_sym_283 W id fun _ => A) → ∃ c : ℕ, ∀ n : ℕ,
    AuxNs346 F (aux_sym_10526 F ((n + c) • aux_decl_224 id A)) (aux_sym_377 F (aux_sym_283 W id fun _ => A) * (n + m).choose m)

def AuxNs1889 : Prop := ∀ (F E ι : Type) [Field F] [Field E] [Algebra F E] (a w : ι → E) (s : Finset ι)
  (v : Valuation E ℝ≥0), AlgebraicIndependent F w → (∀ i j, Transcendental F (a i) → IsAlgebraic F⟮a i⟯ (a j)) →
    AuxNs1014 (adjoin F (range w)) v → 1 ⊔ v (∑ i ∈ s, w i * a i) = size (fun i => v (a i)) s

def algHomDef_9 : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (S : Set E) (z : Fin r → E),
  AuxStruct297 F x → AlgebraicIndependent (adjoin F S) z → (∀ j, z j ∈ adjoin M S) → ∀ u u' : M,
    Transcendental (adjoin F (S ∪ range z)) (algebraMap M E u) →
      IsAlgebraic (adjoin F (S ∪ range z))⟮algebraMap M E u⟯ (algebraMap M E u')

def valuationAlgHomNnrealDef_13 : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (W : Fin (r + 1) × M → E)
  (A : Fin (r + 1) → Finset M) (v : Valuation E ℝ≥0), AuxStruct297 F x → AlgebraicIndependent F (aux_sym_283 W id A) →
    AuxNs1014 (adjoin F (aux_sym_283 W id A '' {.inr 0}ᶜ)) v →
      1 ⊔ v (aux_sym_283 W id A (.inr 0)) = size (fun a => v (algebraMap M E a)) (A 0)

def finrankLogNnrealDef : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ (N : AuxNs345 L t),
  ∀ y ∈ N.1, Transcendental L y → finrank L⟮t⟯ N.1 * aux_sym_181 (fun b : aux_sym_3292 L t => Real.log (1 ⊔ b.1 y : ℝ≥0)) =
    L⟮y⟯.relfinrank (N.1.restrictScalars L)

def galoisIntermediateFieldDef : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosed Ω]
  (A B : IntermediateField F Ω), A ≤ B → Algebra.IsAlgebraic A Ω →
    A.relfinrank B = B.fixingSubgroup.relIndex A.fixingSubgroup

def subgroupDef_59 : Prop := ∀ (G Γ : Type) [Group G] [Group Γ] (ρ : G →* Γ) (H S : Subgroup G), H ≤ S → S.map ρ = ⊤ →
  H.relIndex S = (H.map ρ).index * (H ⊓ ρ.ker).relIndex (S ⊓ ρ.ker)

def AuxNs3403 : Prop := auxDef_5000 fun F L Ω _ _ _ _ _ _ _ => IsAlgClosed Ω → ∀ y : Ω, Transcendental L y →
  Algebra.IsAlgebraic L⟮y⟯ Ω → ∀ σ : L ≃ₐ[F] L, ∃ τ : Ω ≃ₐ[F] Ω, τ y = y ∧
    ∀ l, τ (algebraMap L Ω l) = algebraMap L Ω (σ l)

def AuxNs73 : Prop := auxDef_5000 fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∃ c : ℕ, ∀ y : E, Transcendental F y → Algebra.IsAlgebraic F⟮y⟯ E → finrank F⟮y⟯ E =
    c * (algebraicClosure F Ω)⟮algebraMap E Ω y⟯.relfinrank (adjoin (algebraicClosure F Ω) (range (algebraMap E Ω)))

def auxDef_5211 : Prop := auxDef_5000 fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∀ t : E, Transcendental F t → FiniteDimensional F⟮t⟯ E → AuxNs311 (algebraicClosure F Ω) (algebraMap E Ω t) ∧
    ∀ y : E, Transcendental F y → FiniteDimensional F⟮y⟯ E → (finrank F⟮y⟯ E : ℝ) = finrank F⟮t⟯ E *
      aux_sym_181 fun b : aux_sym_3292 (algebraicClosure F Ω) (algebraMap E Ω t) => Real.log (1 ⊔ b.1 (algebraMap E Ω y) : ℝ≥0)

def aux_decl_852 : Prop := auxDef_5000 fun F M E _ _ _ _ _ _ _ => CharZero F → ∀ (r : ℕ) (x : Fin (r + 1) → M)
  (W : Fin (r + 1) × M → E) (A : Fin r → Finset M), AuxStruct297 F x → AuxStruct27 M W → (∀ j, AuxNs6264 F (A j)) →
    ∃ (η : Finset M → ℝ) (γ : ℝ), ringHomAlgHomFinsetDef_3 F η ∧ 0 < γ ∧ ∀ B, AuxNs6264 F B → (aux_sym_377 F (aux_sym_283 W id (Fin.cons B A)) : ℝ) = γ * η B

def AuxNs273 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] (r : ℕ) (x : Fin (r + 1) → M),
  AuxStruct297 F x → ∃ I : (Fin (r + 1) → Finset M) → ℕ, aux_decl_817 F I

end aux_sym_5167.AuxNs727.AuxNs266
