module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs212CellsCombinatoricsGraph198Part2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214SumEq1696
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214MonoPart2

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

private lemma combinatorics_graph_le_lem_2264 {z : ℕ} [Fact (2 ≤ z)] : CoreArithmeticNs3798 z (1 + 8) (Fin z × Fin 8) :=
  CoreArithmeticNs3798.fin.sum_prod_mem_of_mvpoly_poly_lem ((CoreArithmeticNs3798.IsAbelianHeightsLePred24 (Fin 8)).mono (show card (Fin 8) ≤ 8 by simp))

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin z → Bool ⊕ Unit → R) (o : X)
  (ω : R → F) (g : ArtinGaloisNs636 D PolynomialRingsNs2078)
def core_arithmetic_prop_lem_58 (j : Fin z) : CoreArithmeticNs2402 := fun b => ω (bit ((g, o), j) b)
def core_arithmetic_le_lem_90 : PolynomialRingsNs654 :=
  (combinatoricsGraphDef_286 (n · · ω) o g, fun row =>
    absDef (IsCoreArithmeticLtPred36 row (complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g)) fun j => tensorLiouvilleDef_16 (core_arithmetic_prop_lem_58 bit o ω g j)))
def IsCombinatoricsGraphLePred68 : ℕ :=
  absDef fun j : Fin z => j < complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g) ∧ (tensorLiouvilleDef_16 (core_arithmetic_prop_lem_58 bit o ω g j)).isRight

variable {n} {Γ : CoreArithmeticNs104 (Fin z) z}
lemma combinatorics_graph_prop_lem_808 (hn : ∀ k o, CoreArithmeticNs1426 Γ c (n k o)) :
    CoreArithmeticNs1426 Γ (card (ArtinGaloisNs636 D PolynomialRingsNs2078) * (14 * c + 1400 + 2) + (14 * c + 1400)) (core_arithmetic_le_lem_90 n bit o) := by
  refine CoreArithmeticNs1426.coreArithmeticDef_34 fun g => ?_
  have hl := (hn (absDef_32 g) o).mvpoly_poly_eq_lem_28 (hn (abelian_heights_eq_lem_14 g) o)
  refine ((hl.mvpoly_poly_eq_lem_28 (CoreArithmeticNs1426.coreArithmeticDef_34 fun row : Bool => hl.abs_eq_lem_748 (fun t => bit ((g, o), t.1))
    (fun t s b => t.1 < complexAnalyticDef_134 s ∧ t.2 < combinatoricsGraphDef_248 row (tensorLiouvilleDef_16 b))
    combinatorics_graph_le_lem_2264)).mono ?_).congr
    fun ω => rfl
  simp <;> omega
end data

def combinatoricsGraphDef_244 (π : D → Equiv.Perm X) (cl : combinatoricsGraphDef_198 D PolynomialRingsNs2078 → Bool → Fin 𝒜.z → Λ)
    (n : combinatoricsGraphDef_198 D PolynomialRingsNs2078 → X → (R → F) → ℕ) (bit : (ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z → Bool ⊕ Unit → R)
    (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → ConvexMeasureNs1494)
    (ω : R → F) (a : X × MatrixLinearNs380 D PolynomialRingsNs2078 → Λ → 𝒜.W) : ConvexMeasureNs1494 :=
  propIndicator (IsCombinatoricsGraphLtPred14 π cl (n · · ω) a) * ∏ g, ∏ o, coreArithmeticDef_134 (𝓦 := 𝒜.coreArithmeticDef_174) ψ (complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g))
    (combinatoricsGraphDef_290 cl g (combinatoricsGraphDef_286 (n · · ω) o g)) (fun j => tensorLiouvilleDef_16 (core_arithmetic_prop_lem_58 bit o ω g j))
    (∀ j : Fin 𝒜.z, IsSumEqZeroPred4 (j < complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g)) (core_arithmetic_prop_lem_58 bit o ω g j))
    fun v => a (injDef_136 π g v o)

abbrev IsCombinatoricsGraphLtPred34 {U : Type} (convexMeasureDef_462 : R → Option (ℕ × Bool)) (i : ℕ) :
    R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim convexMeasureDef_462 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma sum_exists_lem_8 {convexMeasureDef_462 : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → ConvexMeasureNs1494}
    (ok : 𝒜.ConvexMeasureSitesNs2) (hk : 𝒜.k < 𝒜.km)
    (hψ : ∀ x, CoreArithmeticNs1322 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : CoreArithmeticLawsNs 𝒜.P 𝒜.k 𝒜.f convexMeasureDef_462 V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × MatrixLinearNs380 D PolynomialRingsNs2078) * 𝒜.Γ.matrix_linear_le_lem_4 c ≤ 𝒜.nb) (h3 : card ((ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : AbelianHeightsNs16 𝒜 c N (CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462) V fun ω (a : X × MatrixLinearNs380 D PolynomialRingsNs2078 → Λ → 𝒜.W) =>
      propIndicator (∀ k o (j : Fin 𝒜.z), j < n k o ω →
        a (combinatorics_graph_eq_lem_5482 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
          a (combinatorics_graph_eq_lem_5482 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', CoreArithmeticLawsNs 𝒜.P (𝒜.k + 1) 𝒜.f (IsCombinatoricsGraphLtPred34 (U := (ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z) convexMeasureDef_462 (𝒜.P.i₀ + 𝒜.k)) V' ∧
      AbelianHeightsNs16 (𝒜.next 1) c N (CoreArithmeticNs3170 𝒜.σ₁ (IsCombinatoricsGraphLtPred34 convexMeasureDef_462 (𝒜.P.i₀ + 𝒜.k))) V'
        (combinatoricsGraphDef_244 (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r))
          (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hR', hS⟩ := AbelianHeightsNs16.matrix_linear_eq_lem_192 (U := (ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z) ok hk hR
    (fun κ => IsCombinatoricsGraphLtPred14 π cl (n · · κ)) _
    (fun κ a u => coreArithmeticDef_1672 (fun s => ψ s (IsCombinatoricsGraphIffPred16 π cl (n · · κ) a u.1.1 u.1.2 u.2))
      (u.2 < complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · κ) u.1.2 u.1.1)))
    _
    (fun κ a u => by rw [← ok.1]; exact core_arithmetic_prop_lem_1608 (hψ _)) (fun _ _ _ => core_arithmetic_eq_of_sum_lem_66)
    (fun _ _ _ _ => core_arithmetic_eq_zero_lem_324) h1 h2 h3 (h.congr fun ω a => by
      rw [prod_eq_lem_438, tensor_liouville_eq_zero_lem_10]; exact (core_arithmetic_eq_lem_7614 (combinatorics_graph_lt_lem_728 (hn · · ω) a)).symm)
  refine ⟨V', hR', hS.congr fun ω a => ?_⟩
  rw [combinatoricsGraphDef_244, Fintype.prod_prod_type (α₁ := ArtinGaloisNs636 D PolynomialRingsNs2078 × X),
    Fintype.prod_prod_type (α₁ := ArtinGaloisNs636 D PolynomialRingsNs2078)]
  congr 1
  exact prod_congr rfl fun g _ => prod_congr rfl fun o _ => (core_arithmetic_lt_of_prod_lem (𝓦 := 𝒜.coreArithmeticDef_174) _).symm

variable {bit : (ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

private lemma abelian_heights_eq_lem_2868 {z : ℕ} [Fact (2 ≤ z)] (n bit) (ω : R → F) (o : X) (g : ArtinGaloisNs636 D PolynomialRingsNs2078) :
    complexAnalyticDef_134 (core_arithmetic_le_lem_90 (z := z) n bit o ω g).1 * 4 ≤ n (absDef_32 g) o ω :=
  (combinatorics_graph_iff_lem_394 o g).1

lemma combinatorics_graph_eq_lem_3882 (A : IsAnalyticCompactExpExistsPred 𝒜.W) (o : X) (hμ : CoreArithmeticNs1426 𝒜.Γ c₁ (core_arithmetic_le_lem_90 n bit o)) (g : ArtinGaloisNs636 D PolynomialRingsNs2078) (v : Fin 4)
    (j : Option (Fin 𝒜.z)) :
    CoreArithmeticNs1426 𝒜.Γ (19 * c₁ + 6000) fun ω => coreArithmeticDef_1450 (𝓦 := 𝒜.coreArithmeticDef_174) A (!opt (core_arithmetic_le_lem_90 n bit o ω))
      (complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g)) (combinatoricsGraphDef_290 cl g (combinatoricsGraphDef_286 (n · · ω) o g)) (fun j => tensorLiouvilleDef_16 (core_arithmetic_prop_lem_58 bit o ω g j))
      (∀ j : Fin 𝒜.z, IsSumEqZeroPred4 (j < complexAnalyticDef_134 (combinatoricsGraphDef_286 (n · · ω) o g)) (core_arithmetic_prop_lem_58 bit o ω g j)) v j := by
  rcases j with _ | j
  · refine ((hμ.abs_eq_lem_748 (fun j : Fin 𝒜.z => bit ((g, o), j))
      (fun j μ b => ¬ IsSumEqZeroPred4 (j < complexAnalyticDef_134 (μ g).1) b) CoreArithmeticNs3798.fin).map
        fun m (_ : Λ ⊕ Bool × Fin 𝒜.z → 𝒜.W) => (propIndicator (m = 0) : ConvexMeasureNs1494)).mono ?_ |>.congr
      fun ω => funext fun w => ?_
    · simp <;> omega
    exact core_arithmetic_eq_lem_7614 (by simp [Finset.eq_empty_iff_forall_notMem] <;> rfl)
  refine (((CoreArithmeticNs1426.coreArithmeticDef_34 fun i : Fin 8 => hμ.abs_eq_lem_748 (fun t => bit ((g, o), t.1))
    (fun t μ b => (t.1 < complexAnalyticDef_134 (μ g).1 ∧ t.2 < combinatoricsGraphDef_248 (!opt μ) (tensorLiouvilleDef_16 b)) ∧
      Fintype.equivFin _ t < Fintype.equivFin _ (j, i))
    combinatorics_graph_le_lem_2264).mvpoly_poly_eq_lem_28 hμ).mvpoly_poly_eq_lem_28
    (CoreArithmeticNs1426.core_arithmetic_eq_lem_9788 fun b => bit ((g, o), j) b)).map (fun x =>
      coreArithmeticDef_1584 (𝓦 := 𝒜.coreArithmeticDef_174) A (!opt x.1.2) (complexAnalyticDef_134 (x.1.2 g).1) (combinatoricsGraphDef_290 cl g (x.1.2 g).1) v j (tensorLiouvilleDef_16 x.2)
        x.1.1) |>.mono ?_ |>.congr fun ω => ?_
  · simp <;> omega
  simp only [coreArithmeticDef_1450, Option.elim]
  congr 1
  funext i
  unfold artinGaloisDef_56
  congr 1
  ext
  simp only [Finset.mem_filter]
  rfl

lemma tensorLiouvilleDef_8 {A : IsAnalyticCompactExpExistsPred 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → ConvexMeasureNs1494}
    (hA : ∀ row s side, 𝒜.ArtinGaloisNs1958 _ (A row s side))
    (hψ : ∀ row s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (combinatoricsGraphDef_466 row side p.1) p.2) θ))
    (hμ : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ (core_arithmetic_le_lem_90 n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : AbelianHeightsNs16 𝒜 c N G V (combinatoricsGraphDef_244 π cl n bit ψ)) :
    AbelianHeightsNs16 𝒜 (c + card (ArtinGaloisNs636 D PolynomialRingsNs2078 × Fin 4) + (19 * c₁ + 6000) + 3 + 2)
      (N + (13 * B + 4 * card (ArtinGaloisNs636 D PolynomialRingsNs2078) * card X)) G V
      fun ω a => propIndicator (IsCombinatoricsGraphLtPred18 π cl (n · · ω) (core_arithmetic_le_lem_90 n bit · ω) (fun o => opt (core_arithmetic_le_lem_90 n bit o ω)) a) := by
  have hz : 2 ≤ 𝒜.z := Fact.out
  have hC : CoreArithmeticNs3798 𝒜.z (2 + 1) (Option (Fin 𝒜.z)) := by
    unfold CoreArithmeticNs3798
    rw [show card (Option (Fin 𝒜.z)) = 𝒜.z + 1 by simp,
      show 𝒜.z ^ (2 + 1) = 𝒜.z * 𝒜.z * 𝒜.z by ring]
    exact le_trans (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hz hz) le_rfl)
  refine (AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_12 (((CoreArithmeticNs3798.IsAbelianHeightsLePred24 Bool).mono (show card Bool ≤ 2 by simp)).sum_prod_mem_of_mvpoly_poly_lem CoreArithmeticNs3798.fin) hC (injDef_136 π)
    (inj_eq_lem_338 π) (fun g o v u =>
      ((hμ o).map fun μ => IsCoreArithmeticEqZeroPred10 (complexAnalyticDef_134 (μ g).1) ((μ g).2 (!opt μ)) v u).mono (by omega))
    (fun g o v => combinatorics_graph_eq_lem_3882 A o (hμ o) g v)
    (fun g o ω => core_arithmetic_prop_of_sum_prod_lem (hA _) (hψ _) (by
      show 8 * complexAnalyticDef_134 (core_arithmetic_le_lem_90 n bit o ω g).1 ≤ _; have := abelian_heights_eq_lem_2868 n bit ω o g; have := hn (absDef_32 g) o ω; omega)
      _ _ _)
    (fun ω hω => ?_) h).congr fun ω a => (tensor_liouville_eq_zero_lem_10 _ _).symm
  calc _ ≤ ∑ g : ArtinGaloisNs636 D PolynomialRingsNs2078, ∑ o, (13 * n (absDef_32 g) o ω + 4) :=
        sum_le_sum fun g _ => sum_le_sum fun o _ => by
          have := abelian_heights_eq_lem_2868 n bit ω o g; omega
    _ ≤ _ := by
        have := hB ω hω; rw [sum_prop_lem_12] at this
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]; ring_nf; omega

lemma combinatorics_graph_eq_lem_2624 {μ : X → (R → F) → ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654} {op : X → (R → F) → Bool}
    (hn : ∀ k o, CoreArithmeticNs1426 𝒜.Γ c₁ (n k o)) (hμ : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ (μ o)) (ho : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ (op o))
    (q p o) :
    CoreArithmeticNs1426 𝒜.Γ (card (combinatoricsGraphDef_78 D PolynomialRingsNs2078) * (c₁ + 2) + 3 * c₁ + 4) fun ω =>
      IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · refine ((((CoreArithmeticNs1426.coreArithmeticDef_34 fun k' : combinatoricsGraphDef_78 D PolynomialRingsNs2078 => hn k' o).mvpoly_poly_eq_lem_28 (ho o)).mvpoly_poly_eq_lem_28 (ho (π k.1.1 o))).map
      fun x => combinatoricsGraphDef_352 cl x.1.1 x.1.2 x.2 k p).mono ?_
    omega
  · refine (((hμ o).mvpoly_poly_eq_lem_28 (ho o)).map fun x => combinatoricsGraphDef_678 cl x.1 x.2 g p).mono ?_
    omega

lemma combinatorics_graph_lt_lem_326 {μ : X → (R → F) → ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654} {op : X → (R → F) → Bool} (ho : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = combinatoricsGraphDef_286 (n · · ω) o g)
    (h : AbelianHeightsNs16 𝒜 c N G V fun ω a => propIndicator (IsCombinatoricsGraphLtPred18 π cl (n · · ω) (μ · ω) (op · ω) a)) :
    AbelianHeightsNs16 𝒜 (card (MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) + c + 2 * c₁ + 414) N G V
      fun ω (a : X → MatrixLinearNs730 D PolynomialRingsNs2078 Λ 𝒜.z → 𝒜.W) =>
      propIndicator (∀ q o p (j : Fin 𝒜.z), j < (IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (core_arithmetic_eq_lem_9548 π q (IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (core_arithmetic_eq_lem_9548 π q (IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) := by
  refine (AbelianHeightsNs16.norm_iff_lem h (fun ω x => combinatoricsGraphDef_16 π (op x.1 ω) x) (fun y => ((submoduleMvpolyPolyDef π y.2.2)⁻¹ y.1, y.2.1))
    (fun ω x => by simp [combinatoricsGraphDef_16]) fun y => (ho _).map fun b => combinatoricsGraphDef_16 π b _ = y).congr fun ω a =>
      core_arithmetic_eq_lem_7614 (combinatorics_graph_iff_lem_108 (fun o g => hμ o ω g) a)

section good
variable {U : Type} [Fintype U] {convexMeasureDef_462 : R → Option (ℕ × Bool)} {i σ : ℕ}
  {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma combinatorics_graph_le_lem_3194 (h : CoreArithmeticNs3170 σ (IsCombinatoricsGraphLtPred34 convexMeasureDef_462 i) ω) : CoreArithmeticNs3170 σ convexMeasureDef_462 fun r => ω (.inl r) := CoreArithmeticNs3170.convex_measure_eq_lem_22 h
lemma sum_le_lem_554 (h : CoreArithmeticNs3170 σ (IsCombinatoricsGraphLtPred34 convexMeasureDef_462 i) ω) (b : Bool) :
    absDef (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun u hu => by simpa using hu)
    fun u _ v _ e => by simpa using e) (h (i, b))
end good

lemma sum_le_lem_976 {σ : ℕ} {ω : R → F} (h : ∀ b, absDef (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, IsCombinatoricsGraphLePred68 n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have hf : ∀ b, ∑ o, ∑ g, absDef (fun j => ω (bit ((g, o), j) (.inl b)) = 1) ≤ σ := fun b => by
    have := h b; rwa [sum_eq_lem_1042, Fintype.sum_prod_type (α₁ := ArtinGaloisNs636 D PolynomialRingsNs2078), sum_comm] at this
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * ∑ b, absDef fun j => ω (bit ((g, o), j) (.inl b)) = 1 :=
        sum_le_sum fun o _ => sum_le_sum fun g _ => by
          rw [sq]
          refine Nat.mul_le_mul ((inj_sum_prod_exists_lem (q := fun _ => True) fun _ _ => trivial).trans_eq
            (by simp))
            ((core_arithmetic_le_lem_2048 (q := fun t : Bool × Fin 𝒜.z => ω (bit ((g, o), t.2) (.inl t.1)) = 1)
              Prod.snd fun j hj => ?_).trans_eq (sum_eq_lem_1042 _))
          exact (core_arithmetic_lt_lem_686 hj.2).elim (⟨(false, j), ·, rfl⟩) (⟨(true, j), ·, rfl⟩)
    _ ≤ 2 * (𝒜.z * σ) := by
        simp only [Fintype.sum_bool, mul_add, sum_add_distrib, ← mul_sum]
        nlinarith [hf true, hf false]

lemma sum_le_lem_1052 {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, absDef (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((IsMvpolyPolyCardExistsPred10 π cl (n · · ω) (core_arithmetic_le_lem_90 n bit · ω) (fun o => opt (core_arithmetic_le_lem_90 n bit o ω)) q p o).convexMeasureDef_8 : ℝ))
      ^ 2 / sumDef_10 q ≤
      (1 + δ) * (Ψ / 640 + card (ArtinGaloisNs636 D PolynomialRingsNs2078) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have hH : ∑ o, ∑ g, (IsCombinatoricsGraphLePred68 n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast sum_le_lem_976 h
  rw [sum_comm] at hΨ ⊢
  simp only [sum_eq_lem_308]
  calc _ ≤ ∑ o, ((1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (ArtinGaloisNs636 D PolynomialRingsNs2078)) +
          (1 + δ⁻¹) * ∑ g, (IsCombinatoricsGraphLePred68 n bit o ω g : ℝ) ^ 2) := sum_le_sum fun o _ => by
        have := sum_le_lem_1522 hδ (core_arithmetic_le_lem_90 n bit o ω) (IsCombinatoricsGraphLePred68 n bit o ω) fun g =>
          core_arithmetic_lt_lem_850 (by have := abelian_heights_eq_lem_2868 n bit ω o g; have := hn (absDef_32 g) o; omega) _
        rw [sum_prop_lem_12]
        simp only [core_arithmetic_le_lem_90, combinatoricsGraphDef_286] at this ⊢
        nlinarith [mul_nonneg hδ.le (sum_nonneg fun (k : combinatoricsGraphDef_78 D PolynomialRingsNs2078) (_ : k ∈ univ) =>
          sq_nonneg (n k o ω : ℝ))]
    _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hΨ hδ.le,
          mul_le_mul_of_nonneg_left hH (inv_pos.2 hδ).le]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
