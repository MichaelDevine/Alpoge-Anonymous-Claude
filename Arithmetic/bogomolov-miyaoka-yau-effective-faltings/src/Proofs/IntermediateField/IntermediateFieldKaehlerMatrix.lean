import Proofs.Valuation.ValuationDerivationMatrix3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def submoduleNnrealDef_2 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (r : ℕ),
    (aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0) → Prop) : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (r : ℕ)
  (ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0), AuxNs1126 ν (⊤ : Submodule Ω (Fin r → Ω)) → p L Ω t r ν

def AuxNs6834 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (F : Type) (ρ : ℕ) (d : Finset (AuxNs5020 Ω F ρ)),
  (∃ i ∈ d, i.c ≠ 0) → Submodule.span Ω (aux_sym_4847 d : Set (Fin ρ → Ω)) = ⊤ → ∃ ν : aux_sym_3292 L t → (Fin ρ → Ω) → ℝ≥0,
    AuxNs1126 ν (⊤ : Submodule Ω (Fin ρ → Ω)) ∧ ∀ b v, ν b v ≤ 1 ↔ v ∈ aux_decl_65 b.1 d

def AuxNs5430 : Prop := submoduleNnrealDef_2 fun L Ω _ _ _ t r ν => ∀ κ : Fin r → Ω,
  (∀ b, ∃ c : L, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) → algHomFinsetDef_4 ν κ

def AuxNs6155 : Prop := submoduleNnrealDef_2 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  AuxNs1126 (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω)) ∧
  AuxNs46 (aux_sym_7170 ν Ξ) ∧ ∀ b (m m' : Matrix (Fin r) (Fin r) Ω),
    (∀ v, ν b v ≤ 1 → v ∈ Submodule.span b.1.integer (Set.range m)) →
    (∀ j, ν b (m' j) ≤ 1 ∧ ∀ a, b.1 ((Ξ *ᵥ m' j) a) ≤ 1) → m'.det ≠ 0 →
      aux_sym_7170 ν Ξ b ≤ aux_sym_6360 (b.1 m'.det) - aux_sym_6360 (b.1 m.det)

def AuxNs5155 : Prop := submoduleNnrealDef_2 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  ∀ U ≤ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin, aux_sym_2348 (fun b => aux_decl_310 (ν b) Ξ.mulVecLin ⊤) U ≤ aux_sym_181 (aux_sym_7170 ν Ξ)

def AuxNs6894 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V) (k ε : ℝ), AuxNs1126 ν W → (∀ U ≤ W, aux_sym_2348 ν U ≤ k) → 0 < ε →
    ∃ (n : ℕ) (e : Fin n → V), LinearIndependent Ω e ∧ Submodule.span Ω (Set.range e) = W ∧
      ∑ i, max 0 (aux_sym_302 (Ω := Ω) ν e i) ≤ k + ε

def AuxNs2090 : Prop := submoduleNnrealDef_2 fun L Ω _ _ _ t r ν => ∀ ε : Matrix (Fin r) (Fin r) Ω, ε.det ≠ 0 →
  (∃ m, AuxNs2322 ν ε m) ∧ ∑ i, aux_sym_302 (Ω := Ω) ν ε i = aux_sym_2348 ν (⊤ : Submodule Ω (Fin r → Ω)) ∧ ∀ m, AuxNs2322 ν ε m → ∀ i,
    (∀ b, m b i i ≠ 0) ∧ AuxNs46 (fun b => -aux_sym_6360 (b.1 (m b i i))) ∧
      aux_sym_181 (fun b => -aux_sym_6360 (b.1 (m b i i))) = aux_sym_302 (Ω := Ω) ν ε i

def AuxNs4592 : Prop := submoduleNnrealDef_2 fun L Ω _ _ _ t r ν => ∀ (κ : Fin r → Ω) (ε : ℝ), algHomFinsetDef_4 ν κ → 0 < ε →
  ∃ ν' : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0, AuxNs1126 ν' (⊤ : Submodule Ω (Fin r → Ω)) ∧ ν' ≤ ν ∧ algHomFinsetDef_4 ν' κ ∧
    (∀ i, 0 ≤ aux_sym_302 (Ω := Ω) ν' (1 : Matrix (Fin r) (Fin r) Ω) i) ∧
    aux_sym_2348 ν' (⊤ : Submodule Ω (Fin r → Ω)) ≤ ∑ i, max 0 (aux_sym_302 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε

def AuxNs4757 : Prop := submoduleNnrealDef_2 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω) (κ : Fin r → Ω) (ε : ℝ),
  (∀ v, Ξ *ᵥ v = 0 → κ ⬝ᵥ v = 0) → algHomFinsetDef_4 ν κ → 0 < ε → ∃ (n : ℕ) (π : Matrix (Fin (n + 1)) (Fin r) Ω)
    (κ' : Fin (n + 1) → Ω) (ν' : aux_sym_3292 L t → (Fin (n + 1) → Ω) → ℝ≥0), AuxNs1126 ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ∧
      (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) ∧ κ' ᵥ* π = κ ∧ algHomFinsetDef_4 ν' κ' ∧
      (∀ i, 0 ≤ aux_sym_302 (Ω := Ω) ν' (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i) ∧
      aux_sym_2348 ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ≤ aux_sym_181 (aux_sym_7170 ν Ξ) + ε

def AuxNs3500 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (r : ℕ) (ν : aux_sym_3292 L t → (Fin (r + 1) → Ω) → ℝ≥0)
  (P : Finset (Fin (r + 1) → Ω)) (a : Ω), AuxNs1126 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) → a ≠ 0 →
    ∃ ε, ε.det ≠ 0 ∧ AuxNs1889 ν P a ε

def auxDef_10629 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (V : ValuationSubring K), (∀ D, ∃ u, AuxStruct27 D V u) ∧
  (∀ D u, AuxStruct27 D V u → u ≠ 0 ∧ AuxStruct27 (-D) V u⁻¹ ∧ (∀ u', AuxStruct27 D V u' ↔ V.valuation u' = V.valuation u) ∧
    ∀ D' u', AuxStruct27 D' V u' → AuxStruct27 (D + D') V (u * u') ∧ AuxStruct27 (D - D') V (u / u')) ∧
  (∀ D u (n : ℕ), (AuxStruct27 D V u → AuxStruct27 ((n : ℚ) • D) V (u ^ n)) ∧ (0 < n → AuxStruct27 ((n : ℚ) • D) V (u ^ n) → AuxStruct27 D V u)) ∧
  ∀ (ι : Type) [Fintype ι] (s : ι → K) u, s ≠ 0 →
    (AuxStruct27 (aux_sym_205 s) V u ↔ V.valuation u = Finset.univ.sup fun i => V.valuation (s i))

def AuxNs3953 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ (B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) (H N : AuxNs190 K)
  (c : aux_sym_3292 L t → Ω), linearMapDef_14 L Ω B H → (∀ b, c b ≠ 0) → AuxNs46 (fun b => -aux_sym_6360 (b.1 (c b))) →
  (∀ b V, AuxNs1608 b.1 V → ∀ u, AuxStruct27 N V u → algebraMap Ω K (c b) / u ∈ V) →
    aux_sym_181 (fun b => -aux_sym_6360 (b.1 (c b))) * B H (aux_sym_347 K t) ≤ B H N

def AuxNs5710 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ B, AlgHomFinsuppStruct L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (r : ℕ) (G : Finset W) (e : Basis (Fin (r + 2)) K W) (M : Fin (r + 2) → AuxNs190 K), AuxNs1675 L Ω G e M →
    linearMapDef_14 L Ω B (M (.last _)) ∧ linearMapDef_14 L Ω B (M (.last _) + M (Fin.last r).castSucc)

def AuxNs2243 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t x : K),
  Algebra.IsAlgebraic k⟮t, x⟯ K → Submodule.span K {KaehlerDifferential.D k K t, KaehlerDifferential.D k K x} = ⊤

def AuxNs5648 : Prop := ∀ (K₀ K : Type) [Field K₀] [Field K] [Algebra K₀ K] (V₀ : ValuationSubring K₀),
  ∃ V : ValuationSubring K, V.comap (algebraMap K₀ K) = V₀ ∧ ∀ (Ψ : Finset (K₀ × K₀)) (ω : K₀ × K₀) (c : K),
    ω ≠ 0 → c ≠ 0 → c⁻¹ • Prod.map (algebraMap K₀ K) (algebraMap K₀ K) ω ∈
      Submodule.span V (Prod.map (algebraMap K₀ K) (algebraMap K₀ K) '' Ψ) →
        ∃ c₀ : K₀, c₀ ≠ 0 ∧ algebraMap K₀ K c₀ / c ∈ V ∧ c₀⁻¹ • ω ∈ Submodule.span V₀ (Ψ : Set (K₀ × K₀))

def AuxNs6419 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationAlgHomStruct L t x A A' → ∀ (Ψ : Finset K) (ω : K × K)
  (m : ℕ) (s : K), ω ≠ 0 → 0 < m → s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c : K, c ≠ 0 ∧
    c⁻¹ • ω ∈ Submodule.span V (aux_decl_102 A A' '' Ψ) ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

def nnrealFinsetDef_8 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (_ : K) (r : ℕ),
    (aux_sym_3292 L t → (Fin (r + 1) → Ω) → ℝ≥0) → Finset (Fin (r + 1) → Ω) → Finset (aux_sym_5458 K (r + 1)) → AuxNs190 K → AuxNs190 K → AuxNs190 K →
      Prop) : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationAlgHomStruct L t x A A' → ∀ r κ ν P G D aux_sym_9593 aux_sym_4950,
  AuxStruct242 A A' κ ν P G D aux_sym_9593 aux_sym_4950 → p L Ω K t x r ν P G D aux_sym_9593 aux_sym_4950

def AuxNs4457 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationAlgHomStruct L t x A A' → ∀ (r n : ℕ) κ
  (ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0) P G (ι : Type) [Fintype ι] (s : ι → K) aux_sym_9593 aux_sym_4950, s ≠ 0 →
  AuxStruct242 A A' κ ν P G (aux_sym_205 s) aux_sym_9593 aux_sym_4950 → ∀ (π : Matrix (Fin n) (Fin r) Ω) κ' (ν' : aux_sym_3292 L t → (Fin n → Ω) → ℝ≥0),
  AuxNs1126 ν' (⊤ : Submodule Ω (Fin n → Ω)) → (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) → κ' ᵥ* π = κ → algHomFinsetDef_4 ν' κ' →
    ∃ (P' : _) (G' : _) (k : ℕ), AuxStruct242 A A' κ' ν' P' G' (aux_sym_205 s + (k : ℚ) • aux_sym_347 K t) aux_sym_9593 aux_sym_4950

def AuxNs4436 : Prop := nnrealFinsetDef_8 fun L Ω K _ _ _ _ _ t x r ν P G D aux_sym_9593 aux_sym_4950 => AuxNs397 L t x G D

def AuxNs1487 : Prop := nnrealFinsetDef_8 fun L Ω K _ _ _ _ _ t x r ν P G D aux_sym_9593 aux_sym_4950 =>
  Submodule.span K (G : Set (aux_sym_5458 K (r + 1))) = ⊤ ∧ ∀ ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, ε.det ≠ 0 →
    ∃ e : Basis (Fin (r + 2)) K (aux_sym_5458 K (r + 1)), matrixDef_333 ε e

def AuxNs2071 : Prop := nnrealFinsetDef_8 fun L Ω K _ _ _ _ _ t x r ν P G D aux_sym_9593 aux_sym_4950 => ∀ ε e m M, matrixDef_333 ε e → AuxNs2322 ν ε m →
  AuxNs1675 L Ω G e M → ∀ b V, AuxNs1608 b.1 V → (∀ u, AuxStruct27 (M (.last _) - D) V u ↔ AuxStruct27 (aux_sym_9593 - aux_sym_4950) V u) ∧
    (∀ (i : Fin (r + 1)) u, (AuxStruct27 (M i.castSucc - D) V u → algebraMap Ω K (m b i i) / u ∈ V) ∧
      (AuxStruct27 (aux_sym_4950 - (M i.castSucc - D)) V u → algebraMap Ω K (m b i i)⁻¹ / u ∈ V)) ∧
    ∀ a, AuxNs1889 ν P a ε → (b.1 a = 1 → AuxStruct27 aux_sym_4950 V 1) → ∀ i : Fin r,
      AuxStruct27 (M i.castSucc.castSucc - D) V (algebraMap Ω K (m b i.castSucc i.castSucc))

def AuxNs3808 : Prop := nnrealFinsetDef_8 fun L Ω K _ _ _ _ _ t x r ν P G D aux_sym_9593 aux_sym_4950 => ∀ B z, AlgHomFinsuppStruct L t x B → AuxNs2514 L t B D aux_sym_9593 aux_sym_4950 z →
  ∀ ε e M, ε.det ≠ 0 → matrixDef_333 ε e → AuxNs1675 L Ω G e M →
    B aux_sym_9593 (M (.last _) - D) = B aux_sym_9593 aux_sym_9593 ∧ B (aux_sym_347 K t) (M (.last _) - D) = B (aux_sym_347 K t) aux_sym_9593 ∧
    (∀ i : Fin (r + 1), B aux_sym_9593 (M i.castSucc - D) = aux_sym_302 (Ω := Ω) ν ε i * B (aux_sym_347 K t) aux_sym_9593 ∧
      B (aux_sym_347 K t) (M i.castSucc - D) = 0) ∧
    ∀ a, AuxNs1889 ν P a ε → (∀ b : aux_sym_3292 L t, b.1 a = 1 → ∀ V, AuxNs1608 b.1 V → AuxStruct27 aux_sym_4950 V 1) →
      B aux_sym_9593 aux_sym_9593 - 2 * z ≤ ∑ i, B (M i - D) (M i - D)

def AuxNs3990 : Prop := nnrealFinsetDef_8 fun L Ω K _ _ _ _ _ t x r ν P G D aux_sym_9593 aux_sym_4950 => ∀ B z, AlgHomFinsuppStruct L t x B → AuxNs2514 L t B D aux_sym_9593 aux_sym_4950 z →
  (∀ i, 0 ≤ aux_sym_302 (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B aux_sym_9593 aux_sym_9593 ≤ aux_sym_2348 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (aux_sym_347 K t) aux_sym_9593 + 3 * z

def auxDef_12325 : Prop := AuxStruct41 → AuxNs6834
def auxDef_10870 : Prop := AuxStruct41 → AuxNs5430
def auxDef_2862 : Prop := AuxStruct41 → AuxNs6155
def auxDef_9997 : Prop := AuxStruct41 → AuxNs6155 → AuxNs5155
def auxDef_11048 : Prop := AuxStruct41 → AuxNs6894
def auxDef_3241 : Prop := AuxStruct41 → AuxNs2090
def auxDef_10226 : Prop := AuxStruct41 → AuxStruct222 → AuxNs2090 → AuxNs4592
def auxDef_5536 : Prop := AuxStruct41 → AuxNs5155 → AuxNs6894 → AuxNs4592 → AuxNs4757
def auxDef_3625 : Prop := AuxStruct41 → AuxStruct222 → AuxNs3500
def auxDef_13268 : Prop := auxDef_10629
def auxDef_11309 : Prop := AuxStruct41 → AuxStruct222 → auxDef_10629 → AuxNs3953
def auxDef_12879 : Prop := AuxStruct41 → AuxStruct222 → auxDef_10629 → AuxNs5710
def auxDef_7803 : Prop := AuxNs2243
def auxDef_6368 : Prop := AuxNs5648
def auxDef_5899 : Prop := AuxNs3358.intermediateFieldLinIndepAlgHomDef → AuxNs2243 → AuxNs5648 → AuxNs6419
def auxDef_6881 : Prop := AuxStruct41 → AuxStruct222 → auxDef_10629 → AuxNs4457
def auxDef_5377 : Prop := AuxStruct41 → AuxStruct222 → auxDef_10629 → AuxNs6419 → AuxNs4436
def auxDef_13336 : Prop := AuxStruct41 → AuxStruct222 → auxDef_10629 → AuxNs1487
def auxDef_9337 : Prop := AuxStruct41 → AuxStruct222 → auxDef_10629 → AuxNs2071
def auxDef_6822 : Prop := AuxStruct41 → AuxStruct222 → auxDef_10629 → AuxNs2090 → AuxNs3953 → AuxNs5710 → AuxNs2071 → AuxNs3808
def AuxNs6505 : Prop := AuxStruct41 → AuxStruct222 → auxDef_10629 → submoduleFinsetDef_5 → finsetSumDef_145 → AuxNs2090 → AuxNs3500 → AuxNs4436 → AuxNs1487 →
  AuxNs3808 → AuxNs3990

end aux_sym_5167.AuxNs6225.AuxNs18
