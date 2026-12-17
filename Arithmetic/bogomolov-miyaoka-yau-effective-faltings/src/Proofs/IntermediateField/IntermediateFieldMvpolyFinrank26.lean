import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def auxDef_4675 (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → Prop) : Prop :=
  auxDef_6339 fun L Ω K _ _ _ _ _ t _ => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [AuxNs699 Ω F], p L Ω K F t

def AuxNs781 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ t x B => B (aux_sym_347 K t) (aux_sym_347 K t) = 0 ∧
  (∀ D, ∃ q : ℚ, B (aux_sym_347 K t) D = q) ∧ B (aux_sym_347 K t) (aux_decl_224 K ({1, x} : Finset K)) = 1 ∧ aux_sym_7037 L Ω (aux_sym_347 K t) ∧
  ∀ D, aux_sym_7037 L Ω D → 0 ≤ B (aux_sym_347 K t) D

def auxDef_5149 : Prop := auxDef_4675 fun L Ω K F _ _ _ _ _ _ _ _ t => ∀ (P : aux_sym_9762 Ω F) (b : aux_sym_3292 L t),
  ∃ V : ValuationSubring K, AuxNs6750 b.1 V ∧ ∀ a : F, algebraMap F K a ∈ V ↔ P.aux_decl_218 0 a ∧ b.1 (P.val a) ≤ 1

def aux_sym_141 : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B =>
  ∃ (E : AuxNs190 K → AuxNs84 Ω F) (l : AuxNs190 K → aux_sym_9762 Ω F → aux_sym_3292 L t → ℝ≥0), Loc y B E l

def aux_sym_9184 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (E : AuxNs84 Ω F)
  (Z : Finset (aux_sym_9762 Ω F)), ∃ ev : F →ₗ[Ω] Z → Ω, (∀ a ∈ aux_sym_2217 Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.aux_sym_350 ^ E P)) ∧
    aux_sym_2217 Ω E ⊓ LinearMap.ker ev = aux_sym_2217 Ω (E - ∑ P ∈ Z, Finsupp.single P 1) ∧
    (2 * (aux_sym_2928 Ω F : ℤ) + Z.card ≤ E.aux_sym_377 → (aux_sym_2217 Ω E).map ev = ⊤) ∧
    (E - ∑ P ∈ Z, Finsupp.single P 1 : AuxNs84 Ω F).aux_sym_377 = E.aux_sym_377 - Z.card

def AuxNs3908 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F],
  (∀ S : Finset F, aux_sym_6166 S → (∀ s ∈ S, s ∈ aux_sym_2217 Ω (aux_sym_3308 Ω S)) ∧ 0 ≤ (aux_sym_3308 Ω S).aux_sym_377 ∧ ∀ P : aux_sym_9762 Ω F,
    aux_sym_3308 Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.aux_sym_61 s = -aux_sym_3308 Ω S P) ∧
  (∀ (a : F) (E : AuxNs84 Ω F), a ≠ 0 → ∀ φ, a * φ ∈ aux_sym_2217 Ω (E - aux_decl_448 Ω a) ↔ φ ∈ aux_sym_2217 Ω E) ∧
  ∀ u : F, AuxNs2755 Ω [u] → {c : Ω | ∃ P : aux_sym_9762 Ω F, 2 ≤ P.aux_sym_61 (u - algebraMap Ω F c)}.Finite ∧
    0 < (aux_sym_3308 Ω {1, u}).aux_sym_377

def aux_sym_8606 : Prop := auxDef_4675 fun L Ω _ F _ _ _ _ _ _ _ _ t => ∀ S : Finset F, aux_sym_6166 S → 0 < (aux_sym_3308 Ω S).aux_sym_377 →
  ∀ Q : Finset (S → L), 0 ∉ Q → ∃ (l : S → L) (a : F) (Z : Finset (aux_sym_9762 Ω F)), (∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
    a = ∑ s : S, aux_sym_2745 Ω (l s) * (s : F) ∧ AuxNs200 L S a Z ∧ ∀ b : aux_sym_3292 L t, ∃ P : aux_sym_9762 Ω F,
      b.1 (P.val (a * P.aux_sym_350 ^ aux_sym_3308 Ω S P)) = aux_decl_367 (fun s : S => (s : F)) P b.1

def AuxNs112 : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : AuxNs190 K → aux_sym_9762 Ω F → aux_sym_3292 L t → ℝ≥0),
  Loc y B E l → ∀ S : Finset F, aux_sym_6166 S → 0 < (aux_sym_3308 Ω S).aux_sym_377 → ∀ (J : Type) [Fintype J] (R : J → Finset F),
    (∀ j, aux_sym_6166 (R j)) → ∃ a Z, AuxNs200 L S a Z ∧ ∀ α : J →₀ ℕ, aux_decl_262 Ω y B (mono (fun j => aux_decl_224 K (R j)) α) (aux_decl_224 K S) =
      -∑ P ∈ Z, aux_sym_181 fun b => aux_sym_6360 (l (aux_decl_224 K (∏ j, R j ^ α j)) P b)

def auxDef_5037 : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : AuxNs190 K → aux_sym_9762 Ω F → aux_sym_3292 L t → ℝ≥0),
  Loc y B E l → ∀ N (u : F), AuxNs11 L t y B N → AuxNs2755 Ω [u] → {c : L | ¬∃ Z : Finset (aux_sym_9762 Ω F),
    AuxNs200 L {1, u} (u - aux_sym_2745 Ω c) Z ∧ (∀ P ∈ Z, P.aux_sym_61 (u - aux_sym_2745 Ω c) = 1 ∧ aux_sym_3308 Ω {1, u} P = 0 ∧
      ∀ b, l (aux_decl_224 K {1, u}) P b = 1) ∧ -∑ P ∈ Z, aux_sym_181 (fun b => aux_sym_6360 (l N P b)) ≤ aux_decl_262 Ω y B N (aux_decl_224 K {1, u})}.Finite

def AuxNs6677 : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : AuxNs190 K → aux_sym_9762 Ω F → aux_sym_3292 L t → ℝ≥0),
  Loc y B E l → ∀ N, AuxNs11 L t y B N → (finrank Ω (aux_sym_2217 Ω (E N)) : ℝ) = aux_sym_74 t y B N ∧
    ∀ (ν : aux_sym_3292 L t → F → ℝ≥0) U, AuxNs29 (aux_sym_215 F N) ν U → U ≤ aux_sym_2217 Ω (E N) ∧
      ∀ b, ∀ a ∈ U, ∀ P : aux_sym_9762 Ω F, b.1 (P.val (a * P.aux_sym_350 ^ E N P)) ≤ l N P b * ν b a

def AuxNs215 : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ N (u : F), AuxNs11 L t y B N → AuxNs2755 Ω [u] → ∃ C : ℝ,
  ∀ (j : ℕ) (ν : aux_sym_3292 L t → F → ℝ≥0) U, AuxNs29 (aux_sym_215 F (N + (j : ℚ) • aux_decl_224 K {1, u})) ν U →
    (finrank Ω U : ℝ) = aux_sym_74 t y B (N + (j : ℚ) • aux_decl_224 K {1, u}) → aux_sym_2348 ν U ≤ j * aux_decl_262 Ω y B N (aux_decl_224 K {1, u}) + C

def finrankNnrealFinsetDef_2 : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : AuxNs190 K → aux_sym_9762 Ω F → aux_sym_3292 L t → ℝ≥0),
  Loc y B E l → ∀ (S₀ S : Finset F) a Z, aux_sym_4585 Ω S₀ S → AuxNs200 L S a Z → ∃ C : ℝ, ∀ (R : Finset F) N N', aux_sym_6166 R →
    AuxNs11 L t y B N → aux_sym_7859 L Ω N' (N + aux_decl_224 K S) → aux_sym_7859 L Ω N' (aux_decl_224 K S₀ + aux_decl_224 K R) →
    ∀ (ν ν' : aux_sym_3292 L t → F → ℝ≥0) U U', AuxNs29 (aux_sym_215 F N) ν U → (finrank Ω U : ℝ) = aux_sym_74 t y B N →
      AuxNs29 (aux_sym_215 F N') ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      AuxNs1608 ν' U' (S₀ * R : Finset F) → (finrank Ω U' : ℝ) = aux_sym_74 t y B N' ∧
        aux_sym_2348 ν U - ∑ P ∈ Z, aux_sym_181 (fun b => aux_sym_6360 (l (aux_decl_224 K R) P b)) - C ≤ aux_sym_2348 ν' U'

def AuxNs1036 : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] (S₀ : Finset F) (S : J → Finset F),
  (∀ j, aux_sym_4585 Ω S₀ (S j)) → ∃ C : ℝ, ∀ j, ∃ (l : S j → L) (a : F), a = ∑ s : S j, aux_sym_2745 Ω (l s) * (s : F) ∧
    ∀ α β : J →₀ ℕ, β = α + Finsupp.single j 1 → ∀ (ν ν' : aux_sym_3292 L t → F → ℝ≥0) U U',
      AuxNs29 (aux_sym_215 F (aux_sym_5807 K S₀ S α)) ν U → (finrank Ω U : ℝ) = aux_sym_74 t y B (aux_sym_5807 K S₀ S α) →
      AuxNs29 (aux_sym_215 F (aux_sym_5807 K S₀ S β)) ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      AuxNs1608 ν' U' (aux_decl_144 S₀ S β) → (finrank Ω U' : ℝ) = aux_sym_74 t y B (aux_sym_5807 K S₀ S β) ∧
        aux_sym_2348 ν U - aux_decl_262 Ω y B (aux_sym_5807 K S₀ S α) (aux_sym_5807 K S₀ S α) / 2 - C ≤
          aux_sym_2348 ν' U' - aux_decl_262 Ω y B (aux_sym_5807 K S₀ S β) (aux_sym_5807 K S₀ S β) / 2

def finrankNnrealFinsetDef : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S : J → Finset F), (∀ j, aux_sym_4585 Ω S₀ (S j)) → ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : aux_sym_3292 L t → F → ℝ≥0) U,
    AuxNs29 (aux_sym_215 F (aux_sym_5807 K S₀ S α)) ν U → AuxNs1608 ν U (aux_decl_144 S₀ S α) → (finrank Ω U : ℝ) = aux_sym_74 t y B (aux_sym_5807 K S₀ S α) ∧
      aux_decl_262 Ω y B (aux_sym_5807 K S₀ S α) (aux_sym_5807 K S₀ S α) / 2 - C * (∑ j, (α j : ℝ) + 1) ≤ aux_sym_2348 ν U

def auxDef_9499 : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y] [Module Ω Y] [Fintype ι]
  [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) N (ν : aux_sym_3292 L t → Y → ℝ≥0) U,
  AuxNs427 L Λ p N → AuxNs29 Λ ν U → ∃ (ν' : ι → aux_sym_3292 L t → F → ℝ≥0) (U' : ι → Submodule Ω F),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ aux_sym_2348 ν U = ∑ i, aux_sym_2348 (ν' i) (U' i) ∧
    (∀ i, AuxNs29 (aux_sym_215 F (N i)) (ν' i) (U' i) ∧
      ∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ((∀ i, AuxNs11 L t y B (N i)) → (finrank Ω U : ℝ) ≤ ∑ i, aux_sym_74 t y B (N i) ∧
      ((finrank Ω U : ℝ) = ∑ i, aux_sym_74 t y B (N i) → ∀ i, (finrank Ω (U' i) : ℝ) = aux_sym_74 t y B (N i)))

def listDef_61 (q : ℕ → Prop) : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y]
  [Module Ω Y] [Module F Y] [IsScalarTower Ω F Y] [Fintype ι] (Λ : AuxNs190 K → ValuationSubring K → Set Y)
  (N : ι → AuxNs190 K), AuxNs3 L Ω F Λ N → ∀ (l : List F) D (a : ℝ), q l.length → AuxNs2755 Ω l →
    (∀ i, AuxNs11 L t y B (N i + D)) → AuxNs346 L t y B (Λ (D + listSumDef_10 K l)) (fun i => N i + (D + listSumDef_10 K l)) a →
      AuxNs346 L t y B (Λ D) (fun i => N i + D) (a + l.length)

def AuxNs450 : Prop := listDef_61 (· = 1)

def auxDef_12076 : Prop := listDef_61 fun _ => True

def finrankNnrealFinsetDef_3 : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S R : J → Finset F), (∀ j, aux_sym_4585 Ω S₀ (S j) ∧ aux_sym_4585 Ω S₀ (R j) ∧
    ∃ l : List F, AuxNs2755 Ω l ∧ aux_sym_7859 L Ω (listSumDef_10 K l) (aux_decl_224 K (S j) + aux_decl_224 K (R j))) →
  ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : aux_sym_3292 L t → F → ℝ≥0) U, AuxNs29 (aux_sym_215 F (aux_sym_5807 K S₀ S α)) ν U →
    (finrank Ω U : ℝ) = aux_sym_74 t y B (aux_sym_5807 K S₀ S α) →
      aux_sym_2348 ν U ≤ aux_decl_262 Ω y B (aux_sym_5807 K S₀ S α) (aux_sym_5807 K S₀ S α) / 2 + C * (∑ j, (α j : ℝ) + 1)

def finsetDef_416 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (J : Type) [Fintype J]
  (S : J → Finset F), (∀ j, aux_sym_6166 (S j) ∧ 0 < (aux_sym_3308 Ω (S j)).aux_sym_377) → ∃ S₀, ∀ j, aux_sym_4585 Ω S₀ (S j)

def auxDef_3237 : Prop := auxDef_4675 fun L Ω K F _ _ _ _ _ _ _ _ _ => finsetDef_120 L Ω K fun _ _ _ _ _ o G e M =>
  ∀ m I, AuxNs3 L Ω F (aux_decl_349 F G e m I) (fun α : I => mono M α) ∧ ∀ D, aux_sym_223 Ω (aux_decl_349 F G e m I D) ∧ letI := finsetDef_410 o I
    AuxNs427 L (aux_decl_349 F G e m I D) (fun α : I => (lcoeff F α.1).restrictScalars Ω) fun α => mono M α + D

def auxDef_166 : Prop := auxDef_4675 fun L Ω K F _ _ _ _ _ _ _ _ _ => finsetDef_120 L Ω K fun _ σ _ _ _ o G e M =>
  ∀ E (H : σ → Finset (σ →₀ F)), AuxNs4599 L Ω o G e M E H → ∀ S₀ : Finset F, aux_sym_6166 S₀ → ∀ m I, auxDef_11444 o m I → ∀ α ∈ I,
    ∀ s ∈ aux_decl_144 S₀ (fun i => (H i).image (· i)) α, ∃ φ : MvPolynomial σ F,
      (∀ V, Over L Ω V → φ ∈ aux_decl_349 F G e m I (aux_decl_224 K S₀ + (m : ℚ) • E) V) ∧ (∀ β, α ≺[o] β → φ.coeff β = 0) ∧ φ.coeff α = s

def Top : Prop := aux_sym_9420 fun L Ω K F _ _ _ _ _ _ _ _ t y B => finsetDef_120 L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ E (H : σ → Finset (σ →₀ F)), AuxNs4599 L Ω o G e M E H → ∀ S₀, (∀ i, aux_sym_4585 Ω S₀ ((H i).image (· i))) → ∃ C : ℝ,
    ∀ m I, auxDef_11444 o m I → AuxNs346 L t y B (aux_decl_349 F G e m I (aux_decl_224 K S₀ + (m : ℚ) • E))
      (fun α : I => mono M α + (aux_decl_224 K S₀ + (m : ℚ) • E)) (C * (m + 1) * I.card)

def Lift : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ t _ B => finsetDef_120 L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  AuxNs423 L Ω o' G e M' → ∀ X, ∃ (l : List K) (H H' : σ → Finset (σ →₀ K)), AuxNs2755 Ω l ∧
    AuxNs4599 L Ω o G e M (X + listSumDef_10 K l) H ∧ AuxNs4599 L Ω o' G e M' (X + listSumDef_10 K l) H' ∧
    ∀ i, 0 < B (aux_sym_347 K t) (M i + (X + listSumDef_10 K l)) ∧ 0 < B (aux_sym_347 K t) (M' i + (X + listSumDef_10 K l))

def algHomFinsetListDef : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ _ x _ => finsetDef_120 L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  AuxNs423 L Ω o' G e M' → ∀ X, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
    (_ : AuxNs699 Ω F) (y : F) (l : List F) (H H' : σ → Finset (σ →₀ F)), algebraMap F K y = x ∧
    AuxNs2755 Ω l ∧ AuxNs4599 L Ω o G e M (X + listSumDef_10 K l) H ∧ AuxNs4599 L Ω o' G e M' (X + listSumDef_10 K l) H' ∧
    ∀ i, 0 < (aux_sym_3308 Ω ((H i).image (· i))).aux_sym_377 ∧ 0 < (aux_sym_3308 Ω ((H' i).image (· i))).aux_sym_377

def auxDef_208 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ t _ B => finsetDef_120 L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ X, ∃ C : ℝ, ∀ m I, auxDef_11444 o m I → (∀ α ∈ I, C ≤ B (aux_sym_347 K t) (mono (fun i => M i + X) α)) →
    C * (m + 1) * I.card < ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) →
      ∃ φ, φ ≠ 0 ∧ ∀ V, Over L Ω V → auxDef_200 G e m ((m : ℚ) • X) V φ

def AuxNs303 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ _ _ B => finsetDef_120 L Ω K fun _ σ _ _ _ _ G e M => Nonempty σ →
  ∀ o' M', AuxNs423 L Ω o' G e M' → ∃ (E D : AuxNs190 K) (C : ℝ), ∀ (m : ℕ) (I : Finset (σ →₀ ℕ)),
    (∀ α, α ∈ I ↔ ∑ i, α i = m) → ∑ α ∈ I, B (mono (fun i => M i + E) α + D) (mono (fun i => M i + E) α + D) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α + D) (mono (fun i => M' i + E) α + D) + C * (m + 1) * I.card

def auxDef_251 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ _ _ B => finsetDef_120 L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  AuxNs423 L Ω o' G e M' → ∑ i, B (M i) (M i) ≤ ∑ i, B (M' i) (M' i)

def auxDef_9797 : Prop := Base → aux_sym_280 → AuxNs3908 → AuxNs781
def auxDef_4618 : Prop := Base → auxDef_5149
def auxDef_789 : Prop := Base → algHomDef_178 → AuxNs3908 → auxDef_5149 → aux_sym_141
def auxDef_3349 : Prop := Base → aux_sym_9184
def auxDef_8997 : Prop := Base → AuxNs3908
def auxDef_12546 : Prop := Base → auxDef_8943 → AuxNs3908 → aux_sym_8606
def auxDef_14124 : Prop := Base → AuxNs3908 → auxDef_5149 → aux_sym_8606 → AuxNs112
def auxDef_2391 : Prop := Base → AuxNs3908 → auxDef_5037
def auxDef_11395 : Prop := Base → algHomDef_178 → AuxNs6677
def AuxNs4973 : Prop := Base → AuxNs2911 → aux_sym_9184 → AuxNs3908 → aux_sym_141 → auxDef_5037 → AuxNs6677 → AuxNs215
def auxDef_12452 : Prop := Base → AuxNs2911 → aux_sym_9184 → AuxNs3908 → AuxNs6677 → finrankNnrealFinsetDef_2
def AuxNs4116 : Prop := Base → AuxNs3908 → aux_sym_141 → AuxNs112 → finrankNnrealFinsetDef_2 → AuxNs1036
def auxDef_8220 : Prop := Base → AuxStruct2 → AuxNs3908 → aux_sym_141 → AuxNs6677 → AuxNs1036 → finrankNnrealFinsetDef
def auxDef_10217 : Prop := Base → algHomDef_178 → finrankSubmoduleLinearMapDef → aux_sym_141 → AuxNs6677 → auxDef_9499
def auxDef_4372 : Prop := AuxNs781 → finrankSubmoduleLinearMapDef_7 → auxDef_9499 → AuxNs215 → AuxNs450
def auxDef_6695 : Prop := AuxNs781 → AuxNs450 → auxDef_12076
def auxDef_3557 : Prop := Base → AuxNs404 → AuxNs3908 → aux_sym_141 → AuxNs1036 → auxDef_12076 → AuxNs215 → finrankNnrealFinsetDef_3
def auxDef_14004 : Prop := Base → AuxNs3908 → finsetDef_416
def auxDef_7504 : Prop := AuxNs6717 → auxDef_3237
def auxDef_3751 : Prop := auxDef_166
def auxDef_6473 : Prop := Base → AuxStruct2 → auxDef_3237 → auxDef_166 → auxDef_9499 → finrankNnrealFinsetDef → Top
def AuxNs3760 : Prop := AuxNs781 → auxDef_5332 → AuxStruct11 → Sub → Lift
def auxDef_10376 : Prop := Base → aux_sym_280 → Lift → algHomFinsetListDef
def auxDef_2929 : Prop := Base → submoduleNnrealDef → auxDef_5332 → algHomFinsetListDef → finsetDef_416 → auxDef_3237 → Top → auxDef_12076 → auxDef_208
def auxDef_10767 : Prop :=
  Base → auxDef_5332 → AuxNs3908 → aux_sym_141 → algHomFinsetListDef → finsetDef_416 → auxDef_3237 → Top → auxDef_9499 → finrankNnrealFinsetDef_3 → AuxNs303
def auxDef_11878 : Prop := AuxNs5165 → finsetCardSumDef → AuxNs303 → auxDef_251

end aux_sym_5167.AuxNs6225.AuxNs4727
