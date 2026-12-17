import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.IntermediateField.IntermediateFieldValuationPoly13
import Proofs.Valuation.ValuationFinrankSubmodule4
import Proofs.Finsupp.FinsuppMod
import Proofs.Submodule.FinrankSubmoduleLinearMapDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical

structure AuxStruct41 : Prop where
  aux_sym_5632 : AuxNs2638
  fld_761 : ValuationNormNnrealStruct
  model : AuxNs5595
  form : aux_decl_748
  aux_sym_3533 : valuationDerivationSubmoduleDef
  fld_2937 : AuxNs6813.auxDef_8169
  tree : AuxNs6813.algHomFinsetDef_10
  conn : auxDef_107
  nodal : auxDef_4424
  aux_sym_940 : auxDef_483
  insert : AuxNs2339.finsetDef_5
  refined : AuxNs2339.cardDef_80
  family : auxDef_6194
  aux_sym_6983 : submoduleLinIndepDef_2
  pairing : auxDef_126
  fld_83 : auxDef_10442
  fld_1714 : AuxNs6662
  fld_1364 : auxDef_13941
  positivity : AuxNs80
  height : Height.auxDef_2482
  sign : Height.auxDef_221
  loc : AuxNs3464
  connect : AuxNs6813.auxDef_30
  approx : AuxNs6813.aux_sym_49
  fld_2115 : AuxNs6813.algHomDef_105
  fld_1635 : AuxNs6813.finsetDef_229
  fld_649 : AuxNs6813.algHomDef_154
  fld_2705 : AuxNs6813.auxDef_10701
  fld_1090 : AuxNs6813.valuationAlgHomNnrealDef_16
  fld_369 : AuxNs6813.valuationNnrealDef_16
  fld_169 : AuxNs6813.valuationSubmoduleNnrealDef_5
  aux_sym_5036 : AuxNs6813.valuationNnrealDef_22
  aux_sym_7010 : AuxNs6143.AuxNs1902
  fld_1582 : AuxNs6143.linIndepDef_2
  fld_262 : AuxNs6143.auxDef_3211
  fld_260 : Height.auxDef_10499
  fld_841 : Height.finrankSubmoduleNnrealDef
  aux_sym_5774 : Height.auxDef_13193
  fld_1918 : AuxNs253.algHomDef_52
  aux_sym_8589 : AuxNs253.auxDef_2777
  fld_130 : auxDef_8276
  fld_2724 : AuxNs6813.sumDef_56
  fld_405 : AuxNs6813.valuationAlgHomNnrealDef_20

def aux_sym_10109 (K : Type) [Field K] : Type := {S : Finset K // ∃ s ∈ S, s ≠ 0}

abbrev AuxNs190 (K : Type) [Field K] : Type := aux_sym_10109 K →₀ ℚ

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]

def aux_sym_205 {ι : Type} [Fintype ι] (s : ι → K) : AuxNs190 K :=
  if h : ∃ a ∈ Finset.univ.image s, a ≠ 0 then Finsupp.single ⟨_, h⟩ 1 else 0

def AuxStruct27 (D : AuxNs190 K) (V : ValuationSubring K) (u : K) : Prop := ∃ (n : ℕ) (m : aux_sym_10109 K →₀ ℤ), 0 < n ∧
  (∀ S, (m S : ℚ) = n * D S) ∧ V.valuation u ^ n = m.prod fun S k => S.1.sup V.valuation ^ k

variable (L Ω) in
def Over (V : ValuationSubring K) : Prop := ∀ c : L, aux_sym_2745 Ω c ∈ V

variable (L Ω) in
def aux_sym_7037 (D : AuxNs190 K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → ∀ u, AuxStruct27 D V u → s / u ∈ V

variable (K) in
def aux_sym_347 (t : Ω) : AuxNs190 K := aux_sym_205 ![1, algebraMap Ω K t]

section AuxStruct209

variable {ι : Type} [Fintype ι] (s : ι → F)

def low (P : aux_sym_9762 Ω F) : ℤ := sInf {n | ∃ i, s i ≠ 0 ∧ P.aux_sym_61 (s i) = n}

variable (Ω) in
def aux_sym_6598 : AuxNs84 Ω F := .auxDef_165 fun P => -low s P

def aux_decl_367 (P : aux_sym_9762 Ω F) (b : Valuation Ω ℝ≥0) : ℝ≥0 := Finset.univ.sup fun i => b (P.val (s i / P.aux_sym_350 ^ low s P))

variable (L) in
def aux_decl_372 (t : Ω) (P : aux_sym_9762 Ω F) : ℝ := -aux_sym_181 fun b : aux_sym_3292 L t => aux_sym_6360 (aux_decl_367 s P b.1)

def aux_sym_2135 (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) : ℝ≥0 := sInf {r | ∃ c : Ω, c ≠ 0 ∧ b c = r ∧
  ∀ V : ValuationSubring F, (∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V) → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)}

end AuxStruct209

variable (L) (t : Ω) (x : K) (B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ)

structure aux_decl_852 [Algebra F K] (y : F) {ι : Type} [Fintype ι] (s : ι → F) : Prop where
  fibre : finrank Ω⟮y⟯ F * B (aux_sym_347 K t) (aux_sym_205 (algebraMap F K ∘ s)) = (aux_sym_6598 Ω s).aux_sym_377
  aux_sym_7810 : ∀ (κ : Type) [Fintype κ] (s' : κ → F), s' ≠ 0 → ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L,
    (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → ∀ σ, σ = ∑ i, aux_sym_2745 Ω (l i) * s i → σ ≠ 0 ∧
      AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_sym_2135 s 1 b.1 σ)) ∧
      finrank Ω⟮y⟯ F * B (aux_sym_205 (algebraMap F K ∘ s')) (aux_sym_205 (algebraMap F K ∘ s)) =
        (aux_decl_448 Ω σ + aux_sym_6598 Ω s).sum (fun P k => k * aux_decl_372 L s' t P) +
          aux_sym_6081 (fun b : aux_sym_3292 L t => aux_sym_2135 s 1 b.1) σ * (aux_sym_6598 Ω s').aux_sym_377
  alg_hom_fld_19 : ∀ a : ℝ, (∀ P, a ≤ aux_decl_372 L s t P) → ∀ D, aux_sym_7037 L Ω D → a * B (aux_sym_347 K t) D ≤ B (aux_sym_205 (algebraMap F K ∘ s)) D
  volume : 0 < (aux_sym_6598 Ω s).aux_sym_377 → ∃ c : ℝ, ∀ n : ℕ, AuxNs1126 (fun b : aux_sym_3292 L t => aux_sym_2135 s n b.1) (aux_sym_2217 Ω (n • aux_sym_6598 Ω s)) ∧
    aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_2135 s n b.1) (aux_sym_2217 Ω (n • aux_sym_6598 Ω s)) ≤
      n ^ 2 / 2 * (finrank Ω⟮y⟯ F * B (aux_sym_205 (algebraMap F K ∘ s)) (aux_sym_205 (algebraMap F K ∘ s))) + c * (n + 1)

structure AlgHomFinsuppStruct : Prop where
  symm : ∀ D D', B D D' = B D' D
  aux_sym_3640 : ∀ (S : aux_sym_10109 K) D, aux_sym_7037 L Ω D → 0 ≤ B (Finsupp.single S 1) D
  aux_sym_5632 : ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K] [AuxNs699 Ω F] (y : F),
    algebraMap F K y = x → ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → aux_decl_852 L t B y s

section Bundle

variable {W : Type} [AddCommGroup W] [Module K W] {ρ : ℕ} (G : Finset W) (e : Basis (Fin ρ) K W)

def aux_sym_5846 (V : ValuationSubring K) : Submodule V W := Submodule.span V (G : Set W)

def AuxNs5705 (V : ValuationSubring K) (i : Fin ρ) (u : K) : Prop :=
  ∃ w ∈ aux_sym_5846 G V, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = u

variable (Ω)

def AuxNs4698 (M : Fin ρ → AuxNs190 K) : Prop := ∀ V, Over L Ω V → ∀ i u, AuxStruct27 (M i) V u → AuxNs5705 G e V i u

def AuxNs1675 (M : Fin ρ → AuxNs190 K) : Prop :=
  AuxNs4698 L Ω G e M ∧ ∀ V, Over L Ω V → ∀ i u u', AuxStruct27 (M i) V u → AuxNs5705 G e V i u' → u' / u ∈ V

variable {Ω}

def AuxNs397 (D : AuxNs190 K) : Prop := ∀ w : W, w ≠ 0 → ∀ m : ℕ, 0 < m → ∀ s : K, s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c u : K,
  c ≠ 0 ∧ AuxStruct27 D V u ∧ (u / c) • w ∈ aux_sym_5846 G V ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

end Bundle

def auxDef_6339 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K → Prop) :
    Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
  AuxNs311 L t → AuxNs311 Ω x → p L Ω K t x

def linearMapDef_73 : Prop := auxDef_6339 fun L _ K _ _ _ _ _ t x => ∃ B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ, AlgHomFinsuppStruct L t x B

def submoduleFinsetDef_5 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W), Submodule.span K (G : Set W) = ⊤ → ∃ M, AuxNs1675 L Ω G e M

def finsetSumDef_145 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ B, AlgHomFinsuppStruct L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (ρ : ℕ) (G : Finset W) (e e' : Basis (Fin ρ) K W) (M M' : Fin ρ → AuxNs190 K) (D H : AuxNs190 K),
  AuxNs1675 L Ω G e M → AuxNs4698 L Ω G e' M' → (∀ i, 0 ≤ B H (M' i - D)) → (∀ E, aux_sym_7037 L Ω E → 0 ≤ B H E) → 0 < B H H →
  AuxNs397 L t x G D → 3 * (∑ i, B (M i - D) (M i - D)) * B H H ≤ B H (∑ i, (M i - D)) ^ 2

end aux_sym_5167.AuxNs6225
