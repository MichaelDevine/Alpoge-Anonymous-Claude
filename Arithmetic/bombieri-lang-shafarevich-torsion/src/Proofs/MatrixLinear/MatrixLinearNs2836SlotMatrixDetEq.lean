module
public import Proofs.CoreArithmetic.MatrixLinearNs2836ModelArtinGaloisNs38
public import Proofs.MatrixLinear.MatrixLinearNs24BijEq20
public import Proofs.CoreArithmetic.MatrixLinearNs24CoreArithmeticNs1776
public import Proofs.PolynomialRings.MatrixLinearNs24PolynomialRingsEqPart2
public import Proofs.CoreArithmetic.MatrixLinearNs24CoreArithmeticEqPart3
public import Proofs.SchemesCurves.MatrixLinearNs24SchemesCurvesEq
public import Proofs.MatrixLinear.MatrixLinearNs24MatrixLinearEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs24CoreArithmeticEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MatrixLinearNs24 Matrix

namespace MatrixLinearSlotNs

section Slot
variable {k : Type} [Field k] {𝒮 : MatrixLinearNs708 k} {T : Type} [CommRing T] [Algebra k T] (M : ArtinGaloisNs80 𝒮 T)

private theorem matrix_det_eq_lem_266 (l : ArtinGaloisNs38 𝒮) (ω : M.schemesCurvesDef_320.forms) : artinGaloisDef_450 M l ω =
    ((Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.schemesCurvesDef_750.form (l.2 i) (j.elim 0 fun b => M.schemesCurvesDef_320.schemesCurvesDef_20 (M.schemesCurvesDef_750.func (l.1 b)))).updateCol none
      fun i => M.schemesCurvesDef_750.form (l.2 i) ω).det := by
  unfold artinGaloisDef_450
  congr 1
  ext i j
  cases j <;> simp [Matrix.updateCol_apply]

private def matrixLinearDef_448 (l : ArtinGaloisNs38 𝒮) : M.schemesCurvesDef_320.forms →ₗ[T] T where
  toFun := artinGaloisDef_450 M l
  map_add' ω ω' := by
    rw [matrix_det_eq_lem_266, matrix_det_eq_lem_266, matrix_det_eq_lem_266, ← Matrix.det_updateCol_add]
    congr 2
    ext i
    simp
  map_smul' t ω := by
    rw [matrix_det_eq_lem_266, matrix_det_eq_lem_266, RingHom.id_apply, smul_eq_mul, ← Matrix.det_updateCol_smul]
    congr 2
    ext i
    simp

private theorem combinatorics_graph_eq_lem_3994 (l : ArtinGaloisNs38 𝒮) (ω ω' : M.schemesCurvesDef_320.forms) : artinGaloisDef_450 M l (ω + ω') = artinGaloisDef_450 M l ω + artinGaloisDef_450 M l ω' :=
  (matrixLinearDef_448 M l).map_add ω ω'

private theorem combinatorics_graph_eq_lem_3922 (l : ArtinGaloisNs38 𝒮) (t : T) (ω : M.schemesCurvesDef_320.forms) : artinGaloisDef_450 M l (t • ω) = t * artinGaloisDef_450 M l ω :=
  (matrixLinearDef_448 M l).map_smul t ω

private theorem sum_mem_lem_1004 (l : ArtinGaloisNs38 𝒮) {κ : Type} (s : Finset κ) (ω : κ → M.schemesCurvesDef_320.forms) :
    artinGaloisDef_450 M l (∑ i ∈ s, ω i) = ∑ i ∈ s, artinGaloisDef_450 M l (ω i) :=
  map_sum (matrixLinearDef_448 M l) ω s

private theorem combinatorics_graph_eq_zero_lem_592 (l : ArtinGaloisNs38 𝒮) (z : M.schemesCurvesDef_320.submoduleDef_2 𝒮.order) :
    artinGaloisDef_450 M l (M.schemesCurvesDef_320.schemesCurvesDef_20 z) = 0 := by
  have h := M.matrix_linear_prop_lem_2332 (fun j => ((finSuccEquiv 𝒮.rank) j).elim z fun b => M.schemesCurvesDef_750.func (l.1 b))
    (fun i => l.2 ((finSuccEquiv 𝒮.rank) i))
  rw [artinGaloisDef_450, ← Matrix.det_submatrix_equiv_self (finSuccEquiv 𝒮.rank).symm.symm]
  convert h using 2
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm]
  cases (finSuccEquiv 𝒮.rank) j <;> rfl

end Slot

private theorem sum_eq_of_matrix_det_lem_2 {B E : Type} [CommRing B] {g : ℕ} (η : E → Fin g → B) (D : (Fin g → E) → B)
    (diff_det_eq_of_matrix_lem_6 : ∀ I, (Matrix.of fun i => η (I i)).det = D I) (I : Fin g → E) (e : E) (a : Fin g) :
    D I * η e a = ∑ j, D (Function.update I j e) * η (I j) a := by
  have h := congrFun (Matrix.mulVec_cramer (Matrix.of fun i => η (I i))ᵀ (η e)) a
  rw [Matrix.det_transpose, diff_det_eq_of_matrix_lem_6] at h
  rw [← smul_eq_mul, ← Pi.smul_apply, ← h, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose, ← diff_det_eq_of_matrix_lem_6]
  refine congrArg₂ (· * ·) (congrArg Matrix.det ?_) rfl
  ext i b
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.updateRow_apply, hij, Function.update_of_ne hij]

private theorem polynomial_rings_eq_of_ideal_lem_12 {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) : u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

section WittSubspaceWeightsNs4
variable {p g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : SchemesCurvesNs262 g n n' ι B S R K}

private theorem matrix_linear_prop_of_prime_lem_30 [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (h_step_hyp_46816 : IsPrimeEqZeroPred2) (hT : IsMatrixLinearExistsPred6) {f' : σ → B} {W' : B}
    (F' : SchemesCurvesNs160 ℤ f' W') {δ : B → R} {h_step_hyp_14386 : Fin g → 𝒟.forms} {h_step_hyp_49572 : σ → Fin g → 𝒟.forms}
    (hδ : CoreArithmeticNs1076 p 𝒟.base 1 δ) (hF' : 𝒟.IsSchemesCurvesPropPred106 p F' δ h_step_hyp_14386 h_step_hyp_49572) {ε : R} {j : B → R}
    {h_step_hyp_28918 : Fin g → 𝒟.forms} (hj : CoreArithmeticNs1076 p 𝒟.base ε j) (h_step_hyp_53338 : 𝒟.SchemesCurvesNs68 p ε j h_step_hyp_28918) (a : Fin g) :
    ∃ z : 𝒟.submoduleDef_2 n, 𝒟.base W' ^ p • h_step_hyp_28918 a =
      ε • h_step_hyp_14386 a + ∑ s, j (f' s) • h_step_hyp_49572 s a + 𝒟.schemesCurvesDef_20 z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, h_exists_hyp_268⟩ := h_step_hyp_46816 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.core_arithmetic_eq_lem_114 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.sumDef_594 p 𝒟.base δ) (F'.schemesCurvesDef_286 p 𝒟.base))
    (Option.elim · h_step_hyp_14386 h_step_hyp_49572) ε j h_step_hyp_28918 (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) h_step_hyp_53338.core_arithmetic_eq_lem_114
    (by simp [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114, Fintype.sum_option] using
        h_exists_hyp_268 R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [SchemesCurvesNs262.SchemesCurvesNs576.matrix_eq_lem_2396] at hz
  simpa [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

end WittSubspaceWeightsNs4

private theorem sum_eq_lem_1876 {A G τ : Type} [CommRing A] [Fintype G] [Fintype τ] (w w' : A) (c : G → A)
    (S₀ S₀' : G → A) (S S' : τ → G → A) (d d' b₀ : τ → A) (b : τ → τ → A)
    (h₀ : ∀ a, w' * S₀ a = w * S₀' a + ∑ s, b₀ s * S' s a)
    (h : ∀ i a, w' * S i a = ∑ s, b i s * S' s a)
    (hd : ∀ s, w * d' s = b₀ s + ∑ i, d i * b i s) :
    w' * (∑ a, c a * S₀ a + ∑ i, (∑ a, c a * S i a) * d i) =
      w * (∑ a, c a * S₀' a + ∑ s, (∑ a, c a * S' s a) * d' s) := by
  have hrw : ∀ (U₀ : G → A) (U : τ → G → A) (e : τ → A),
      ∑ a, c a * U₀ a + ∑ i, (∑ a, c a * U i a) * e i = ∑ a, c a * (U₀ a + ∑ i, e i * U i a) := by
    intro U₀ U e
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hrw, hrw, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, mul_left_comm w]
  congr 1
  have e1 : ∀ i, w' * (d i * S i a) = d i * ∑ s, b i s * S' s a := fun i => by rw [mul_left_comm, h]
  have e2 : ∀ s, w * (d' s * S' s a) = (b₀ s + ∑ i, d i * b i s) * S' s a := fun s => by
    rw [← mul_assoc, hd]
  rw [mul_add, h₀, Finset.mul_sum, mul_add, Finset.mul_sum]
  simp only [e1, e2, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, add_assoc]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [hp : Fact p.Prime] {k E Θ : Type} [Field k] [CharP k p] [Fintype E] [DecidableEq E]
  [Fintype Θ] {𝒮 : MatrixLinearNs708 k}

private theorem sum_eq_lem_2028 {T : Type} [CommRing T] [Nontrivial T] [Algebra k T] (M : ArtinGaloisNs80 𝒮 T)
    {Λ : CoreArithmeticNs2822 𝒮.Base E Θ 𝒮.dim} (η : MatrixMatrixDetStruct M Λ) (l : ArtinGaloisNs38 𝒮) (ϖ : Fin 𝒮.dim → M.schemesCurvesDef_320.forms)
    (I : Fin 𝒮.dim → E) (e : E) :
    M.coord (𝒮.red (Λ.D I)) ^ p * sumDef_138 M p l (η.η e) ϖ =
      ∑ j, M.coord (𝒮.red (Λ.D (Function.update I j e))) ^ p * sumDef_138 M p l (η.η (I j)) ϖ := by
  have : CharP T p := charP_of_injective_algebraMap (algebraMap k T).injective p
  have hc : ∀ a, M.coord (𝒮.red (Λ.D I)) ^ p * M.schemesCurvesDef_320.base (η.η e a) ^ p =
      ∑ j, M.coord (𝒮.red (Λ.D (Function.update I j e))) ^ p * M.schemesCurvesDef_320.base (η.η (I j) a) ^ p := by
    intro a
    have h := congrArg (frobenius T p ∘ M.schemesCurvesDef_320.base)
      (sum_eq_of_matrix_det_lem_2 η.η (fun I => algebraMap _ _ (Λ.D I)) η.det_eq I e a)
    simp only [Function.comp_apply, map_mul, map_sum] at h
    simpa only [frobenius_def, M.prop_fld_1670] using h
  simp only [sumDef_138, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, hc a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {𝒜 : MatrixLinearNs52 𝒮} {Λ : CoreArithmeticNs2822 𝒮.Base E Θ 𝒮.dim} {η : WittSubspaceStruct260 𝒜 Λ}
  {P₀ : ArtinGaloisNs38 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : ArtinGaloisNs38 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}

private theorem matrix_linear_eq_lem_1490 (hD : IsCoreArithmeticPropPred10 η p P₀ P) : IsSumEqPred44 Λ p P₀ P := by
  obtain ⟨δ₀, h_step_hyp_18264, ϖ, -, -, h_eq_hyp_9296⟩ := hD.1
  have e₀ := fun l f e => (h_eq_hyp_9296 l f e).1
  have e₁ := fun l f e => (h_eq_hyp_9296 l f e).2
  intro l f e I
  refine ⟨𝒜.inj_prop_lem_228 ?_, fun i => 𝒜.inj_prop_lem_228 ?_⟩
  · simp only [map_mul, map_pow, map_sum, e₀]
    exact sum_eq_lem_2028 𝒜.gen η.gen l (h_step_hyp_18264 f) I e
  · simp only [map_mul, map_pow, map_sum, e₁]
    exact sum_eq_lem_2028 𝒜.gen η.gen l (ϖ f i) I e

private theorem sum_eq_lem_2170 (hD : IsCoreArithmeticPropPred10 η p P₀ P) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (hδ : CoreArithmeticNs1076 p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c) (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w))
    (l : ArtinGaloisNs38 𝒮) (f f' : 𝒮.Frame) (e : E) :
    algebraMap A (Localization.Away c) (x (𝒮.red (𝒮.jacobian f')) ^ p *
        (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i))) =
      algebraMap A (Localization.Away c) (x (𝒮.red (𝒮.jacobian f)) ^ p *
        (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).schemesCurvesDef_320.injective p
  have := (𝒜.loc a).val_fld_5350
  obtain ⟨δ', prop_fld_1140, schemes_curves_eq_lem_3492⟩ := matrix_linear_eq_lem_10284 (core_arithmetic_eq_lem_15162 polynomial_rings_eq_lem_6794) p 𝒮.Base
    (𝒜.loc a).val_fld_1912 (Localization.Away c) (y.comp (𝒜.loc a).schemesCurvesDef_320.base) 1
    (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).prop_fld_1670, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, h_step_hyp_18264, ϖ, hδ₀, hF, h_eq_hyp_9296⟩ := hD.2 a
  have h_step_hyp_46816 := core_arithmetic_eq_lem_3998 schemes_curves_eq_lem_316
  have hT := matrix_linear_eq_lem_8050 (core_arithmetic_eq_lem_9870 schemes_curves_eq_lem_316)
  obtain ⟨hb, core_arithmetic_le_lem_6836, -, -, -⟩ := h_step_hyp_46816 p _ _ _ _ _ ((𝒜.loc a).schemesCurvesDef_726 f) (𝒜.loc a).schemesCurvesDef_320.base δ₀ hδ₀
  obtain ⟨-, -, -, -, h_exists_hyp_268⟩ := h_step_hyp_46816 p _ _ _ _ _ ((𝒜.loc a).schemesCurvesDef_726 f) (𝒜.loc a).schemesCurvesDef_320.base δ₀ hδ₀
  have h₀ : ∀ b, y ((𝒜.loc a).schemesCurvesDef_320.base (algebraMap _ _ (𝒮.jacobian f'))) ^ p *
      y (artinGaloisDef_450 (𝒜.loc a) l (h_step_hyp_18264 f b)) = y ((𝒜.loc a).schemesCurvesDef_320.base (algebraMap _ _ (𝒮.jacobian f))) ^ p *
      y (artinGaloisDef_450 (𝒜.loc a) l (h_step_hyp_18264 f' b)) + ∑ s, y (((𝒜.loc a).schemesCurvesDef_726 f).sumDef_594 p (𝒜.loc a).schemesCurvesDef_320.base δ₀
        (algebraMap _ _ (𝒮.frame f' s))) * y (artinGaloisDef_450 (𝒜.loc a) l (ϖ f' s b)) := fun b => by
    obtain ⟨z, hz⟩ := matrix_linear_prop_of_prime_lem_30 h_step_hyp_46816 hT ((𝒜.loc a).schemesCurvesDef_726 f') hδ₀ (hF f') hb (hF f).1 b
    have := congrArg (fun ω => y (artinGaloisDef_450 (𝒜.loc a) l ω)) hz
    simpa only [combinatorics_graph_eq_lem_3994, combinatorics_graph_eq_lem_3922, sum_mem_lem_1004, combinatorics_graph_eq_zero_lem_592, add_zero, map_mul, map_pow, map_add,
      map_sum] using this
  have h₁ : ∀ i b, y ((𝒜.loc a).schemesCurvesDef_320.base (algebraMap _ _ (𝒮.jacobian f'))) ^ p *
      y (artinGaloisDef_450 (𝒜.loc a) l (ϖ f i b)) = ∑ s, y (((𝒜.loc a).schemesCurvesDef_726 f).schemesCurvesDef_286 p (𝒜.loc a).schemesCurvesDef_320.base i
        (algebraMap _ _ (𝒮.frame f' s))) * y (artinGaloisDef_450 (𝒜.loc a) l (ϖ f' s b)) := fun i b => by
    obtain ⟨z, hz⟩ := matrix_linear_prop_of_prime_lem_30 h_step_hyp_46816 hT ((𝒜.loc a).schemesCurvesDef_726 f') hδ₀ (hF f') (core_arithmetic_le_lem_6836 i)
      ((hF f).2 i) b
    have := congrArg (fun ω => y (artinGaloisDef_450 (𝒜.loc a) l ω)) hz
    simpa only [combinatorics_graph_eq_lem_3994, combinatorics_graph_eq_lem_3922, sum_mem_lem_1004, combinatorics_graph_eq_zero_lem_592, add_zero, zero_mul, zero_add, map_mul,
      map_pow, map_add, map_sum, map_zero] using this
  have hd : ∀ s, y ((𝒜.loc a).schemesCurvesDef_320.base (algebraMap _ _ (𝒮.jacobian f))) ^ p *
      δ' (algebraMap _ _ (𝒮.frame f' s)) = y (((𝒜.loc a).schemesCurvesDef_726 f).sumDef_594 p (𝒜.loc a).schemesCurvesDef_320.base δ₀
        (algebraMap _ _ (𝒮.frame f' s))) + ∑ i, δ' (algebraMap _ _ (𝒮.frame f i)) *
        y (((𝒜.loc a).schemesCurvesDef_726 f).schemesCurvesDef_286 p (𝒜.loc a).schemesCurvesDef_320.base i (algebraMap _ _ (𝒮.frame f' s))) :=
    fun s => by simpa only [one_mul] using h_exists_hyp_268 _ y 1 δ' prop_fld_1140 (algebraMap _ _ (𝒮.frame f' s))
  have e₀ := fun l f e => (h_eq_hyp_9296 l f e).1
  have e₁ := fun l f e => (h_eq_hyp_9296 l f e).2
  simp only [map_mul, map_pow, map_add, map_sum, ← hy, e₀, e₁, ← (𝒜.loc a).prop_fld_1670, ← schemes_curves_eq_lem_3492, sumDef_138]
  exact sum_eq_lem_1876 _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd

end MatrixLinearSlotNs

open MatrixLinearSlotNs in
public theorem matrix_linear_eq_lem_7266 : MatrixLinearSlotNs := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD
  refine ⟨matrix_linear_eq_lem_1490 hD, fun A _ x δ hx hδ l f f' e => ?_⟩
  obtain ⟨s, hs, hc⟩ := hx
  refine polynomial_rings_eq_of_ideal_lem_12 hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact sum_eq_lem_2170 hD x δ hδ c a y hy l f f' e

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
