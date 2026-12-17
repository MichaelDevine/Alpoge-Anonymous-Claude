import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section aux_sym_8238

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ]

def AuxNs295 (Φ : Finset F) (s : ι → F) : Prop := s ≠ 0 ∧ ∀ i j, s i / s j ∈ Φ

def auxDef_1682 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (s : ι → F) (β : S.aux_sym_10325) : F :=
  Classical.epsilon fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.AuxStruct4 β

variable (Ω) in
def aux_sym_1389 (s : ι → F) (σ : F) : AuxNs84 Ω F := aux_decl_448 Ω σ + aux_sym_6598 Ω s

variable (L) in
def aux_sym_8606 (t : Ω) (Φ : Finset F) (s : ι → F) (σ : F) : Prop := σ ≠ 0 ∧ σ ∈ aux_sym_2217 Ω (aux_sym_6598 Ω s) ∧ ∀ b : aux_sym_3292 L t,
  ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S) (r : ℝ≥0), AuxNs4937 b.1 M ∧ AuxNs1035 M Φ ∧
    ∀ i, M.v i σ = r * Finset.univ.sup fun e => M.v i (s e)

variable (L) in
def aux_sym_373 (t : Ω) (s' : κ → F) (s : ι → F) (σ : F) : ℝ := (aux_sym_1389 Ω s σ).sum (fun P k => k * aux_decl_372 L s' t P) +
  aux_sym_6081 (fun b : aux_sym_3292 L t => aux_sym_2135 s 1 b.1) σ * (aux_sym_6598 Ω s').aux_sym_377

variable (Ω) in
def aux_decl_730 (s : ι → F) (l : ι → L) : F := ∑ i, aux_sym_2745 Ω (l i) * s i

section
variable {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (b : Valuation Ω ℝ≥0)

def aux_decl_871 (β : S.aux_sym_10325) (f f' : F) : ℝ := (∑ᶠ (x) (_ : M.Over x β), x.aux_sym_61 f * aux_sym_6360 (b (x.val f'))) -
  aux_sym_6360 (M.v β.1 f') * M.aux_sym_120 Ω β f - if β ∈ S.aux_decl_114 then aux_sym_6360 (M.v (S.aux_sym_2786 β).1 f') * M.aux_sym_120 Ω (S.aux_sym_2786 β) f else 0

def aux_sym_243 (G G' : S.aux_sym_10325 → F) (σ σ' : F) : ℝ :=
  (aux_decl_448 Ω σ + aux_sym_2075 M G).sum (fun x k => k * aux_sym_6360 (b (x.val (σ' / G' (M.sp x))))) +
    ∑ i, aux_sym_6360 (M.v i σ / nnrealISupDef M G i) * auxDef_3817 M G' i

end

structure Sub (Ω : Type) {K : Type} [Field Ω] [Field K] [Algebra Ω K] (x : K) where
  F : Type
  [field : Field F]
  [alg : Algebra Ω F]
  [aux_sym_971 : Algebra F K]
  [aux_sym_8097 : IsScalarTower Ω F K]
  [aux_sym_5632 : AuxNs699 Ω F]
  y : F
  hy : algebraMap F K y = x

attribute [instance] Sub.field Sub.alg Sub.aux_sym_971 Sub.aux_sym_8097 Sub.aux_sym_5632

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
def finrankAlgHomFinsetDef_2 (t : Ω) (x : K) (T' T : Finset K) (r : ℝ) : Prop := ∀ (C : Sub Ω x) (ι κ : Type) [Fintype ι] [Fintype κ]
  (s : ι → C.F) (s' : κ → C.F) (Φ : Finset C.F) (σ : C.F), Finset.univ.image (algebraMap C.F K ∘ s) = T →
  Finset.univ.image (algebraMap C.F K ∘ s') = T' → AuxNs295 Φ s → AuxNs295 Φ s' → aux_sym_8606 L t Φ s σ →
    finrank Ω⟮C.y⟯ C.F * r = aux_sym_373 L t s' s σ

variable (L) in
def AuxNs2025 (t : Ω) (x : K) (B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) : Prop :=
  ∀ T' T : aux_sym_10109 K, finrankAlgHomFinsetDef_2 L t x T'.1 T.1 (B (Finsupp.single T' 1) (Finsupp.single T 1))

end aux_sym_8238

def auxDef_6278 (p : ∀ (L Ω F ι : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι],
    Ω → (ι → F) → Prop) : Prop :=
  auxDef_5384 fun L Ω F _ _ _ _ _ t => ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → p L Ω F ι t s

def AuxStruct302 : Prop := auxDef_6278 fun L Ω F ι _ _ _ _ _ _ t s => (∀ P : aux_sym_9762 Ω F, aux_sym_6598 Ω s P = -low s P ∧
    (∀ i, P.aux_decl_218 (low s P) (s i)) ∧ (∃ i, s i ≠ 0 ∧ P.aux_sym_61 (s i) = low s P) ∧ (∀ b : aux_sym_3292 L t, aux_decl_367 s P b.1 ≠ 0) ∧
    AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_decl_367 s P b.1)) ∧ 0 ≤ aux_decl_372 L s t P) ∧ 0 ≤ (aux_sym_6598 Ω s).aux_sym_377 ∧
  (∀ l : ι → L, aux_decl_730 Ω s l ∈ aux_sym_2217 Ω (aux_sym_6598 Ω s)) ∧
  (∀ σ, σ ≠ 0 → (aux_sym_1389 Ω s σ).aux_sym_377 = (aux_sym_6598 Ω s).aux_sym_377 ∧ (σ ∈ aux_sym_2217 Ω (aux_sym_6598 Ω s) ↔ 0 ≤ aux_sym_1389 Ω s σ)) ∧
  ∀ (κ : Type) [Fintype κ] (s' : κ → F), Set.range s' = Set.range s → aux_sym_6598 Ω s' = aux_sym_6598 Ω s ∧
    aux_decl_372 L s' t = aux_decl_372 L s t ∧ (∀ n (b : Valuation Ω ℝ≥0), aux_sym_2135 s' n b = aux_sym_2135 s n b) ∧
    ∀ Φ, (AuxNs295 Φ s → AuxNs295 Φ s') ∧ ∀ σ, aux_sym_8606 L t Φ s σ → aux_sym_8606 L t Φ s' σ

def finsetDef_434 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  AuxNs295 Φ s → AuxNs1035 M Φ → AuxStruct59 M (auxDef_1682 M s) ∧ aux_sym_2075 M (auxDef_1682 M s) = aux_sym_6598 Ω s ∧
    (∀ β, auxDef_1682 M s β ∈ Set.range s ∧ ∀ j, s j / auxDef_1682 M s β ∈ M.AuxStruct4 β) ∧
    (∀ i, 0 ≤ auxDef_3817 M (auxDef_1682 M s) i ∧ nnrealISupDef M (auxDef_1682 M s) i = Finset.univ.sup fun e => M.v i (s e)) ∧
    ∀ x, aux_decl_367 s x b = b (x.val (auxDef_1682 M s (M.sp x) / x.aux_sym_350 ^ low s x))

def auxDef_4656 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  AuxNs295 Φ s → AuxNs1035 M Φ → ∀ n : ℕ, ∀ φ ∈ aux_sym_2217 Ω (n • aux_sym_6598 Ω s), aux_sym_2135 s n b φ = aux_sym_10002 M (auxDef_1682 M s ^ (n : ℤ)) φ ∧
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b c = aux_sym_2135 s n b φ ∧ ∀ V, AuxNs1608 b V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n))

def auxDef_12124 : Prop := auxDef_6278 fun L Ω F ι _ _ _ _ _ _ t s => ∀ b : aux_sym_3292 L t,
  (∀ l : ι → L, aux_sym_2135 s 1 b.1 (aux_decl_730 Ω s l) ≤ 1) ∧ ∀ n : ℕ, AuxNs420 b.1 (aux_sym_2135 s n b.1) (aux_sym_2217 Ω (n • aux_sym_6598 Ω s)) ∧
    ∀ φ ∈ aux_sym_2217 Ω (n • aux_sym_6598 Ω s),
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b.1 c = aux_sym_2135 s n b.1 φ ∧ ∀ V, AuxNs1608 b.1 V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)) ∧
    (∀ x : aux_sym_9762 Ω F, b.1 (x.val (φ / x.aux_sym_350 ^ (n * low s x))) ≤ aux_sym_2135 s n b.1 φ * aux_decl_367 s x b.1 ^ n) ∧
    ∀ Φ σ, AuxNs295 Φ s → aux_sym_8606 L t Φ s σ → aux_sym_2135 s (n + 1) b.1 (σ * φ) = aux_sym_2135 s 1 b.1 σ * aux_sym_2135 s n b.1 φ

def aux_sym_183 : Prop := auxDef_6278 fun L Ω F ι _ _ _ _ _ _ t s => ∀ n : ℕ,
  AuxNs1126 (fun b : aux_sym_3292 L t => aux_sym_2135 s n b.1) (aux_sym_2217 Ω (n • aux_sym_6598 Ω s))

def AuxNs323 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β f f', f ≠ 0 → f' ≠ 0 →
  (∀ x, M.Over x β → x.aux_sym_61 f = 0 ∨ x.aux_sym_61 f' = 0) → aux_decl_871 M b β f f' = aux_decl_871 M b β f' f

def AuxNs3766 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G G' σ σ', AuxStruct59 M G → AuxStruct59 M G' → σ ≠ 0 → σ' ≠ 0 →
  (∀ x, (aux_decl_448 Ω σ + aux_sym_2075 M G) x = 0 ∨ (aux_decl_448 Ω σ' + aux_sym_2075 M G') x = 0) → aux_sym_243 M b G G' σ σ' = aux_sym_243 M b G' G σ' σ

def finsetSumProdDef_4 (p : ∀ (L Ω F ι J : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype J]
    (κ : J → Type) [∀ j, Fintype (κ j)] (t : Ω) (s : ι → F) (σ : F) (s' : ∀ j, κ j → F) (m : J → ℤ) (φ : F)
    (E : AuxNs84 Ω F) (c : aux_sym_3292 L t → Ω), Prop) : Prop :=
  auxDef_6278 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (J : Type) [Fintype J] (κ : J → Type) [∀ j, Fintype (κ j)]
    (s' : ∀ j, κ j → F) (m : J → ℤ) (φ σ : F) (Φ : Finset F) (E : AuxNs84 Ω F) (c : aux_sym_3292 L t → Ω),
    AuxNs295 Φ s → (∀ j, AuxNs295 Φ (s' j)) → aux_sym_8606 L t Φ s σ → φ ≠ 0 → E = aux_decl_448 Ω φ + ∑ j, m j • aux_sym_6598 Ω (s' j) →
    (∀ x, E x = 0 ∨ aux_sym_1389 Ω s σ x = 0) → (∀ b, c b ≠ 0 ∧ ∀ V, AuxNs1608 b.1 V → ∀ a : ∀ j, κ j,
      (∀ j, s' j (a j) ≠ 0 ∧ ∀ e, s' j e / s' j (a j) ∈ V) → (c b)⁻¹ • φ / ∏ j, s' j (a j) ^ m j ∈ V) →
      p L Ω F ι J κ t s σ s' m φ E c

def AuxNs5641 : Prop := finsetSumProdDef_4 fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => 0 ≤ E ∧ ∀ b : aux_sym_3292 L t,
  E.sum (fun x k => k * (aux_sym_6360 (b.1 (x.val (σ / x.aux_sym_350 ^ x.aux_sym_61 σ))) - aux_sym_6360 (aux_decl_367 s x b.1))) +
      aux_sym_6360 (b.1 (c b)) * (aux_sym_6598 Ω s).aux_sym_377 ≤
    (aux_sym_1389 Ω s σ).sum (fun x k => k * (aux_sym_6360 (b.1 (x.val (φ / x.aux_sym_350 ^ x.aux_sym_61 φ))) - ∑ j, m j * aux_sym_6360 (aux_decl_367 (s' j) x b.1))) +
      aux_sym_6360 (aux_sym_2135 s 1 b.1 σ) * ∑ j, m j * (aux_sym_6598 Ω (s' j)).aux_sym_377

def AuxNs305 : Prop := finsetSumProdDef_4 fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => AuxNs46 (fun b => aux_sym_6360 (b.1 (c b))) →
  0 ≤ E ∧ E.sum (fun x k => k * aux_decl_372 L s t x) + aux_sym_181 (fun b => aux_sym_6360 (b.1 (c b))) * (aux_sym_6598 Ω s).aux_sym_377 ≤
    ∑ j, m j * aux_sym_373 L t (s' j) s σ

def AuxNs1492 : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (Z : Finset (ι → L)), 0 ∉ Z →
  ∃ l : ι → L, ∀ z ∈ Z, l ⬝ᵥ z ≠ 0

def AuxNs1889 : Prop := auxDef_6278 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (Φ : Finset F) (Y : Finset (aux_sym_9762 Ω F)), AuxNs295 Φ s →
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → aux_sym_8606 L t Φ s (aux_decl_730 Ω s l) ∧
    ∀ y ∈ Y, aux_sym_1389 Ω s (aux_decl_730 Ω s l) y = 0

def AuxNs143 : Prop := auxDef_6278 fun L Ω F ι _ _ _ _ _ _ t s => ∀ Z : Finset (ι → L), 0 ∉ Z →
  ∃ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) ∧ aux_decl_730 Ω s l ≠ 0 ∧ ∀ y, aux_sym_1389 Ω s (aux_decl_730 Ω s l) y ≤ 1

def Indep : Prop := auxDef_6278 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (κ : Type) [Fintype κ] (s' : κ → F) Φ Φ' σ σ',
  AuxNs295 Φ s → AuxNs295 Φ s' → AuxNs295 Φ' s → AuxNs295 Φ' s' → aux_sym_8606 L t Φ s σ →
    (aux_sym_8606 L t Φ' s' σ' → aux_sym_373 L t s' s σ = aux_sym_373 L t s s' σ') ∧ (aux_sym_8606 L t Φ' s σ' → aux_sym_373 L t s' s σ = aux_sym_373 L t s' s σ')

def finsetFinsuppSumDef_2 : Prop := auxDef_6278 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (n : ℕ) (Y : Finset (aux_sym_9762 Ω F)),
  aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_2135 s n b.1) (aux_sym_2217 Ω (n • aux_sym_6598 Ω s)) ≤ n * ∑ y ∈ Y, aux_decl_372 L s t y +
    aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_2135 s n b.1) (aux_sym_2217 Ω (n • aux_sym_6598 Ω s - ∑ y ∈ Y, Finsupp.single y 1))

def aux_sym_116 : Prop := auxDef_6278 fun L Ω F ι _ _ _ _ _ _ t s => ∀ Φ σ, AuxNs295 Φ s → aux_sym_8606 L t Φ s σ → 0 < (aux_sym_6598 Ω s).aux_sym_377 →
  ∃ c : ℝ, ∀ n : ℕ, aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_2135 s n b.1) (aux_sym_2217 Ω (n • aux_sym_6598 Ω s)) ≤
    n ^ 2 / 2 * aux_sym_373 L t s s σ + c * (n + 1)

def ringHomDef_119 : Prop := ∀ (F K : Type) [Field F] [Field K] (j : F →+* K) (V : ValuationSubring F),
  ∃ V' : ValuationSubring K, ∀ a, j a ∈ V' ↔ a ∈ V

def AuxNs289 : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [AuxNs699 Ω F']
  (j : F →ₐ[Ω] F') (y : F), Transcendental Ω y → ∃ d : ℕ, 0 < d ∧ finrank Ω⟮j y⟯ F' = d * finrank Ω⟮y⟯ F ∧
    ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → (∀ Q, ∃ P, aux_decl_372 L (j ∘ s) t Q = aux_decl_372 L s t P) ∧
      ∀ (κ : Type) [Fintype κ] (s' : κ → F) σ, s' ≠ 0 → σ ≠ 0 →
        aux_sym_373 L t (j ∘ s') (j ∘ s) (j σ) = d * aux_sym_373 L t s' s σ

def AuxNs404 : Prop := ∀ (Ω K : Type) [Field Ω] [Field K] [Algebra Ω K] (x : K), AuxNs311 Ω x → Nonempty (Sub Ω x) ∧
  (∀ C : Sub Ω x, Transcendental Ω C.y ∧ 0 < finrank Ω⟮C.y⟯ C.F) ∧ ∀ (C₁ C₂ : Sub Ω x) (T : Finset K),
    ∃ (C : Sub Ω x) (j₁ : C₁.F →ₐ[Ω] C.F) (j₂ : C₂.F →ₐ[Ω] C.F), (∀ a ∈ T, ∃ a', algebraMap C.F K a' = a) ∧
      (∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) ∧ ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a

def AuxNs9 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ T' T : aux_sym_10109 K, ∃ r, finrankAlgHomFinsetDef_2 L t x T'.1 T.1 r

def prodDef_35 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ D : AuxNs190 K, aux_sym_7037 L Ω D → ∃ (n : ℕ) (m : aux_sym_10109 K → ℤ) (φ : K),
  0 < n ∧ (∀ T, (m T : ℚ) = n * D T) ∧ φ ≠ 0 ∧ ∀ V, Over L Ω V → ∀ a : D.support → K,
    (∀ T, a T ∈ T.1.1 ∧ a T ≠ 0 ∧ ∀ e ∈ T.1.1, e / a T ∈ V) → φ / ∏ T, a T ^ m T ∈ V

def linearMapDef_71 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
    (AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ B, AuxNs2025 L t x B → p L Ω K t x B

def auxDef_9018 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ t x B => ∀ D D', B D D' = B D' D

def finrankAlgHomDef_6 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → finrank Ω⟮C.y⟯ C.F * B (aux_sym_347 K t) (aux_sym_205 (algebraMap C.F K ∘ s)) = (aux_sym_6598 Ω s).aux_sym_377

def algHomDef_99 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → ∀ a : ℝ, (∀ P, a ≤ aux_decl_372 L s t P) → ∀ D, aux_sym_7037 L Ω D → a * B (aux_sym_347 K t) D ≤ B (aux_sym_205 (algebraMap C.F K ∘ s)) D

def AuxNs5183 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ t x B => AlgHomFinsuppStruct L t x B

def auxDef_14060 : Prop := AuxStruct41 → AuxStruct302
def auxDef_8582 : Prop := AuxStruct41 → AuxStruct222 → AuxStruct302 → finsetDef_434
def auxDef_1464 : Prop := AuxStruct41 → AuxStruct222 → finsetDef_434 → auxDef_4656
def auxDef_6575 : Prop := AuxStruct41 → AuxStruct222 → AuxStruct302 → finsetDef_434 → auxDef_4656 → auxDef_12124
def auxDef_4520 : Prop := AuxStruct41 → AuxStruct222 → finsetDef_434 → auxDef_4656 → auxDef_12124 → aux_sym_183
def auxDef_5064 : Prop := AuxStruct41 → AuxNs323
def auxDef_2478 : Prop := AuxStruct41 → AuxStruct222 → AuxNs323 → AuxNs3766
def auxDef_3180 : Prop := AuxStruct41 → AuxStruct222 → AuxStruct302 → finsetDef_434 → auxDef_4656 → AuxNs3766 → AuxNs5641
def auxDef_3454 : Prop := AuxStruct41 → AuxStruct302 → aux_sym_183 → AuxNs5641 → AuxNs305
def auxDef_4407 : Prop := AuxNs1492
def auxDef_4669 : Prop := AuxStruct41 → AuxStruct222 → AuxStruct302 → finsetDef_434 → AuxNs1889
def auxDef_5194 : Prop := AuxStruct41 → AuxStruct302 → AuxNs1492 → AuxNs1889 → AuxNs143
def auxDef_11919 : Prop := AuxStruct41 → AuxStruct302 → auxDef_12124 → aux_sym_183 → AuxNs305 → AuxNs1492 → AuxNs1889 → Indep
def auxDef_733 : Prop := AuxStruct41 → AuxStruct302 → auxDef_12124 → aux_sym_183 → finsetFinsuppSumDef_2
def auxDef_13507 : Prop := AuxStruct41 → AuxStruct302 → auxDef_12124 → aux_sym_183 → AuxNs1889 → AuxNs143 → Indep → finsetFinsuppSumDef_2 → aux_sym_116
def auxDef_9646 : Prop := ringHomDef_119
def auxDef_9046 : Prop := AuxStruct41 → AuxStruct302 → ringHomDef_119 → AuxNs289
def auxDef_2368 : Prop := AuxStruct41 → AuxNs404
def auxDef_10374 : Prop := AuxStruct302 → AuxNs1492 → AuxNs1889 → Indep → AuxNs289 → AuxNs404 → AuxNs9
def auxDef_13560 : Prop := prodDef_35
def auxDef_4385 : Prop := AuxNs1492 → AuxNs1889 → Indep → AuxNs404 → auxDef_9018
def auxDef_871 : Prop := AuxStruct41 → AuxStruct222 → AuxStruct302 → AuxNs1492 → AuxNs1889 → finrankAlgHomDef_6
def auxDef_891 : Prop := AuxStruct41 → AuxStruct222 → AuxStruct302 → AuxNs305 → AuxNs1492 → AuxNs1889 → ringHomDef_119 → AuxNs289 → AuxNs404 → prodDef_35 → auxDef_9018 →
  finrankAlgHomDef_6 → algHomDef_99
def auxDef_2450 : Prop := AuxStruct41 → AuxStruct302 → aux_sym_183 → AuxNs1492 → AuxNs1889 → aux_sym_116 → AuxNs404 → auxDef_9018 → finrankAlgHomDef_6 → algHomDef_99 → AuxNs5183

end aux_sym_5167.AuxNs6225.Inter
