module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs212CellsCombinatoricsGraph198
public import Proofs.CoreArithmetic.CoreArithmeticNs214SumEq1696
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214Mono

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : CoreArithmeticNs3622} {D PolynomialRingsNs2078 X Λ R : Type} [Fintype D] [Fintype PolynomialRingsNs2078] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : combinatoricsGraphDef_198 D PolynomialRingsNs2078 → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : combinatoricsGraphDef_198 D PolynomialRingsNs2078 → X → (R → F) → ℕ} {V : (R → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494}

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin z → Bool ⊕ Unit → R) (o : X) (ω : R → F) (g : ArtinGaloisNs636 D PolynomialRingsNs2078)
def core_arithmetic_prop_lem_58 (j : Fin z) : CoreArithmeticNs2402 := fun b => ω (bit ((g, o), j) b)
def core_arithmetic_le_lem_90 : PolynomialRingsNs654 :=
  (combinatoricsGraphDef_286 (n · · ω) o g, fun row => absDef (IsCoreArithmeticLtPred36 row (complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g)) fun j => tensorLiouvilleDef_16 (core_arithmetic_prop_lem_58 bit o ω g j)))
def IsCombinatoricsGraphLePred68 : ℕ := absDef fun j : Fin z => j < complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g) ∧ (tensorLiouvilleDef_16 (core_arithmetic_prop_lem_58 bit o ω g j)).isRight

variable {n} {Γ : CoreArithmeticNs104 (Fin z) z}
lemma combinatorics_graph_prop_lem_808 (hn : ∀ k o, CoreArithmeticNs1426 Γ c (n k o)) :
    CoreArithmeticNs1426 Γ (card (ArtinGaloisNs636 D PolynomialRingsNs2078) * (14 * c + 1400 + 2) + (14 * c + 1400)) (core_arithmetic_le_lem_90 n bit o) := by
  refine CoreArithmeticNs1426.coreArithmeticDef_34 fun g => ?_
  have len : CoreArithmeticNs1426 Γ _ fun ω => combinatoricsGraphDef_286 (n · · ω) o g := (hn (absDef_32 g) o).mvpoly_poly_eq_lem_28 (hn (abelian_heights_eq_lem_14 g) o)
  exact (len.mvpoly_poly_eq_lem_28 (CoreArithmeticNs1426.coreArithmeticDef_34 fun row => len.abs_eq_lem_748 (fun t : Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < complexAnalyticDef_134 s ∧ t.2 < combinatoricsGraphDef_248 row (tensorLiouvilleDef_16 b)) (CoreArithmeticNs3798.fin.sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs3798.IsAbelianHeightsLePred24 _)))).mono (by simp; omega)
end data

def combinatoricsGraphDef_244 (π : D → Equiv.Perm X) (cl : combinatoricsGraphDef_198 D PolynomialRingsNs2078 → Bool → Fin 𝒜.z → Λ) (n : combinatoricsGraphDef_198 D PolynomialRingsNs2078 → X → (R → F) → ℕ)
    (bit : (ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → ConvexMeasureNs1494)
    (ω : R → F) (a : X × MatrixLinearNs380 D PolynomialRingsNs2078 → Λ → 𝒜.W) : ConvexMeasureNs1494 :=
  propIndicator (IsCombinatoricsGraphLtPred14 π cl (n · · ω) a) * ∏ g, ∏ o, coreArithmeticDef_134 (𝓦 := 𝒜.coreArithmeticDef_174) ψ (complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g))
    (combinatoricsGraphDef_290 cl g (combinatoricsGraphDef_286 (n · · ω) o g)) (fun j => tensorLiouvilleDef_16 (core_arithmetic_prop_lem_58 bit o ω g j))
    (∀ j : Fin 𝒜.z, IsSumEqZeroPred4 (j < complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g)) (core_arithmetic_prop_lem_58 bit o ω g j)) fun v => a (injDef_136 π g v o)

abbrev IsCombinatoricsGraphLtPred34 {U : Type} (convexMeasureDef_462 : R → Option (ℕ × Bool)) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim convexMeasureDef_462 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma sum_exists_lem_8 {convexMeasureDef_462 : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → ConvexMeasureNs1494} (ok : 𝒜.ConvexMeasureSitesNs2)
    (hk : 𝒜.k < 𝒜.km) (hψ : ∀ x, CoreArithmeticNs1322 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : CoreArithmeticLawsNs 𝒜.P 𝒜.k 𝒜.f convexMeasureDef_462 V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × MatrixLinearNs380 D PolynomialRingsNs2078) * 𝒜.Γ.matrix_linear_le_lem_4 c ≤ 𝒜.nb) (h3 : card ((ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : AbelianHeightsNs16 𝒜 c N (CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462) V fun ω (a : X × MatrixLinearNs380 D PolynomialRingsNs2078 → Λ → 𝒜.W) => propIndicator (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (combinatorics_graph_eq_lem_5482 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (combinatorics_graph_eq_lem_5482 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', CoreArithmeticLawsNs 𝒜.P (𝒜.k + 1) 𝒜.f (IsCombinatoricsGraphLtPred34 (U := (ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z) convexMeasureDef_462 (𝒜.P.i₀ + 𝒜.k)) V' ∧
      AbelianHeightsNs16 (𝒜.next 1) c N (CoreArithmeticNs3170 𝒜.σ₁ (IsCombinatoricsGraphLtPred34 convexMeasureDef_462 (𝒜.P.i₀ + 𝒜.k))) V'
        (combinatoricsGraphDef_244 (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := AbelianHeightsNs16.matrix_linear_eq_lem_192 (U := (ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => IsCombinatoricsGraphLtPred14 π cl (n · · κ) a) _
    (fun κ a u => coreArithmeticDef_1672 (ψ · (IsCombinatoricsGraphIffPred16 π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => coreArithmeticDef_2134 (ψ · (IsCombinatoricsGraphIffPred16 π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => core_arithmetic_prop_lem_1608 (ok.1 ▸ hψ _)) (fun κ a u => core_arithmetic_eq_of_sum_lem_66) (fun κ a u b => core_arithmetic_eq_zero_lem_324) h1 h2 h3
    (h.congr fun κ a => by rw [prod_eq_lem_438, tensor_liouville_eq_zero_lem_10]; exact (core_arithmetic_eq_lem_7614 (combinatorics_graph_lt_lem_728 (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [combinatoricsGraphDef_244, Fintype.prod_prod_type (α₁ := ArtinGaloisNs636 D PolynomialRingsNs2078 × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (core_arithmetic_lt_of_prod_lem _).symm)

variable {bit : (ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

lemma combinatorics_graph_eq_lem_3882 (A : IsAnalyticCompactExpExistsPred 𝒜.W) (o : X) (hμ : CoreArithmeticNs1426 𝒜.Γ c₁ (core_arithmetic_le_lem_90 n bit o)) (g : ArtinGaloisNs636 D PolynomialRingsNs2078) (v : Fin 4) (j : Option (Fin 𝒜.z)) :
    CoreArithmeticNs1426 𝒜.Γ (19 * c₁ + 6000) fun ω => coreArithmeticDef_1450 (𝓦 := 𝒜.coreArithmeticDef_174) A (!opt (core_arithmetic_le_lem_90 n bit o ω)) (complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g))
      (combinatoricsGraphDef_290 cl g (combinatoricsGraphDef_286 (n · · ω) o g)) (fun j => tensorLiouvilleDef_16 (core_arithmetic_prop_lem_58 bit o ω g j))
      (∀ j : Fin 𝒜.z, IsSumEqZeroPred4 (j < complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g)) (core_arithmetic_prop_lem_58 bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.abs_eq_lem_748 (fun j => bit ((g, o), j)) (fun j s b => ¬ IsSumEqZeroPred4 (j < complexAnalyticDef_134 (s g).1) b) CoreArithmeticNs3798.fin).map
      fun m _ => propIndicator (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have card_le_lem_860 := CoreArithmeticNs1426.coreArithmeticDef_34 fun i : Fin 8 => hμ.abs_eq_lem_748 (fun t : Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < complexAnalyticDef_134 (s g).1 ∧ t.2 < combinatoricsGraphDef_248 (!opt s) (tensorLiouvilleDef_16 b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (CoreArithmeticNs3798.fin.sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs3798.IsAbelianHeightsLePred24 _))
    refine ((((hμ.mvpoly_poly_eq_lem_28 (CoreArithmeticNs1426.core_arithmetic_eq_lem_9788 (bit ((g, o), j)))).mvpoly_poly_eq_lem_28 card_le_lem_860).map fun s => coreArithmeticDef_1584 (𝓦 := 𝒜.coreArithmeticDef_174) A (!opt s.1.1)
      (complexAnalyticDef_134 (s.1.1 g).1) (combinatoricsGraphDef_290 cl g (s.1.1 g).1) v j (tensorLiouvilleDef_16 s.1.2) s.2).mono (by simp; omega)).congr fun ω => ?_
    simp only [coreArithmeticDef_1450, Option.elim, artinGaloisDef_56, ← card_le_lem_1030]; rfl

lemma tensorLiouvilleDef_8 {A : IsAnalyticCompactExpExistsPred 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → ConvexMeasureNs1494} (hA : ∀ row s side, 𝒜.ArtinGaloisNs1958 _ (A row s side))
    (hψ : ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (combinatoricsGraphDef_466 row side p.1) p.2) θ))
    (hμ : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ (core_arithmetic_le_lem_90 n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : AbelianHeightsNs16 𝒜 c N G V (combinatoricsGraphDef_244 π cl n bit ψ)) :
    AbelianHeightsNs16 𝒜 (c + card (ArtinGaloisNs636 D PolynomialRingsNs2078 × Fin 4) + (19 * c₁ + 6000) + 3 + 2) (N + (13 * B + 4 * card (ArtinGaloisNs636 D PolynomialRingsNs2078) * card X)) G V
      fun ω a => propIndicator (IsCombinatoricsGraphLtPred18 π cl (n · · ω) (core_arithmetic_le_lem_90 n bit · ω) (fun o => opt (core_arithmetic_le_lem_90 n bit o ω)) a) := by
  refine (AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_12 (PolynomialRingsNs1332 := fun ω a => propIndicator (IsCombinatoricsGraphLtPred14 π cl (n · · ω) a)) ((CoreArithmeticNs3798.IsAbelianHeightsLePred24 Bool).sum_prod_mem_of_mvpoly_poly_lem CoreArithmeticNs3798.fin) ?_ (injDef_136 π) (inj_eq_lem_338 π)
    (fun g o v u => ?_) (fun g o => combinatorics_graph_eq_lem_3882 A o (hμ o) g)
    (fun g o ω => core_arithmetic_prop_of_sum_prod_lem (𝓦 := 𝒜.coreArithmeticDef_174) (hA _) (hψ _) ?_ _ _ _) (fun ω hω => ?_) h).congr fun ω a => (tensor_liouville_eq_zero_lem_10 ..).symm
  · have := 𝒜.hz.out; simp [CoreArithmeticNs3798]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => IsCoreArithmeticEqZeroPred10 (complexAnalyticDef_134 (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := combinatorics_graph_iff_lem_394 (n := (n · · ω)) o g; have := hn (absDef_32 g) o ω; omega
  · have h1 : ∑ g, ∑ o, n (absDef_32 g) o ω ≤ B := le_trans (by rw [sum_prop_lem_12]; omega) (hB ω hω)
    have h2 : ∑ g, ∑ o, complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g) * 4 ≤ ∑ g, ∑ o, n (absDef_32 g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (combinatorics_graph_iff_lem_394 (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith

lemma combinatorics_graph_eq_lem_2624 {μ : X → (R → F) → ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654} {op : X → (R → F) → Bool} (hn : ∀ k o, CoreArithmeticNs1426 𝒜.Γ c₁ (n k o))
    (hμ : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ (μ o)) (ho : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ (op o)) (q p o) :
    CoreArithmeticNs1426 𝒜.Γ (card (combinatoricsGraphDef_78 D PolynomialRingsNs2078) * (c₁ + 2) + 3 * c₁ + 4) fun ω => IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((CoreArithmeticNs1426.coreArithmeticDef_34 fun k : combinatoricsGraphDef_78 D PolynomialRingsNs2078 => hn k o).mvpoly_poly_eq_lem_28 ((ho o).mvpoly_poly_eq_lem_28 (ho (π k.1.1 o)))).mono (by omega)).map
      fun s => combinatoricsGraphDef_352 cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).mvpoly_poly_eq_lem_28 (ho o)).mono (by omega)).map fun s => combinatoricsGraphDef_678 cl s.1 s.2 g p

lemma combinatorics_graph_lt_lem_326 {μ : X → (R → F) → ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654} {op : X → (R → F) → Bool} (ho : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = combinatoricsGraphDef_286 (n · · ω) o g)
    (h : AbelianHeightsNs16 𝒜 c N G V fun ω a => propIndicator (IsCombinatoricsGraphLtPred18 π cl (n · · ω) (μ · ω) (op · ω) a)) :
    AbelianHeightsNs16 𝒜 (card (MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) + c + 2 * c₁ + 414) N G V fun ω (a : X → MatrixLinearNs730 D PolynomialRingsNs2078 Λ 𝒜.z → 𝒜.W) =>
      propIndicator (∀ q o p (j : Fin 𝒜.z), j < (IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (core_arithmetic_eq_lem_9548 π q (IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (core_arithmetic_eq_lem_9548 π q (IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.norm_iff_lem (fun ω x => combinatoricsGraphDef_16 π (op x.1 ω) x) (fun y => ((submoduleMvpolyPolyDef π y.2.2)⁻¹ y.1, y.2.1)) (fun _ _ => by simp [combinatoricsGraphDef_16])
    fun y => (ho ((submoduleMvpolyPolyDef π y.2.2)⁻¹ y.1)).map fun s => combinatoricsGraphDef_16 π s ((submoduleMvpolyPolyDef π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => core_arithmetic_eq_lem_7614 (combinatorics_graph_iff_lem_108 (hμ · ω) a)

section good
variable {U : Type} [Fintype U] {convexMeasureDef_462 : R → Option (ℕ × Bool)} {i σ : ℕ} {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma combinatorics_graph_le_lem_3194 (h : CoreArithmeticNs3170 σ (IsCombinatoricsGraphLtPred34 convexMeasureDef_462 i) ω) : CoreArithmeticNs3170 σ convexMeasureDef_462 fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
lemma sum_le_lem_554 (h : CoreArithmeticNs3170 σ (IsCombinatoricsGraphLtPred34 convexMeasureDef_462 i) ω) (b : Bool) : absDef (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, b))
end good

lemma sum_le_lem_976 {σ : ℕ} {ω : R → F} (h : ∀ b, absDef (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, IsCombinatoricsGraphLePred68 n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have one : ∀ o g, IsCombinatoricsGraphLePred68 n bit o ω g ≤ ∑ b, absDef fun j => ω (bit ((g, o), j) (.inl b)) = 1 := fun o g => by
    simp only [IsCombinatoricsGraphLePred68, sum_eq_lem_294, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h0 h1 h2 <;> first | omega | exact absurd (core_arithmetic_lt_lem_686 h0.2) (by simp [core_arithmetic_prop_lem_58, *])
  have all : ∑ o, ∑ g, IsCombinatoricsGraphLePred68 n bit o ω g ≤ 2 * σ := calc
    _ ≤ ∑ b, absDef fun u => ω (bit u (.inl b)) = 1 := by
      simp only [sum_eq_lem_1042 (α := ArtinGaloisNs636 D PolynomialRingsNs2078 × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2 * σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * IsCombinatoricsGraphLePred68 n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((inj_sum_prod_exists_lem fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith

lemma sum_le_lem_1052 {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, absDef (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (core_arithmetic_le_lem_90 n bit · ω) (fun o => opt (core_arithmetic_le_lem_90 n bit o ω)) q p o).convexMeasureDef_8 : ℝ)) ^ 2 / sumDef_10 q ≤
      (1 + δ) * (Ψ / 640 + card (ArtinGaloisNs636 D PolynomialRingsNs2078) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have node : ∀ o, ∑ q, (∑ p, ((IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (core_arithmetic_le_lem_90 n bit · ω) (fun o => opt (core_arithmetic_le_lem_90 n bit o ω)) q p o).convexMeasureDef_8 : ℝ)) ^ 2 /
      sumDef_10 q ≤ (1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (ArtinGaloisNs636 D PolynomialRingsNs2078)) +
        (1 + δ⁻¹) * ∑ g, (IsCombinatoricsGraphLePred68 n bit o ω g : ℝ) ^ 2 := fun o => by
    have h1 := sum_le_lem_1522 hδ (core_arithmetic_le_lem_90 n bit o ω) (IsCombinatoricsGraphLePred68 n bit o ω) fun g =>
      core_arithmetic_lt_lem_850 (c := complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g))
        (by have := combinatorics_graph_iff_lem_394 (n := (n · · ω)) o g; have := hn (absDef_32 g) o; omega) _
    have h2 : 0 ≤ δ * ∑ k : combinatoricsGraphDef_78 D PolynomialRingsNs2078, (n k o ω : ℝ) ^ 2 := by positivity
    rw [sum_eq_lem_308, sum_prop_lem_12]
    simp only [core_arithmetic_le_lem_90, combinatoricsGraphDef_286] at h1 ⊢
    linarith
  have abs_sum_le_of_matrix_det_lem : ∑ o, ∑ g, (IsCombinatoricsGraphLePred68 n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast sum_le_lem_976 h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X : ℝ)]
  gcongr

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
