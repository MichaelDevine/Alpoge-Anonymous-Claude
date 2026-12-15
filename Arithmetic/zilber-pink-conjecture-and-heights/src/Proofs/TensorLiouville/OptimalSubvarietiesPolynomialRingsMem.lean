import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042)
include G l
theorem polynomial_rings_mem_lem_578 {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) : arithmeticAction γ.1 T ∈ absDef_574 g r := by
  rw [(G.f.val_fld_4024 (g + r)).1]; exact ((l.val_fld_5166 g r T hT).2.2.2 _ ((l.val_fld_346 g r).2.2.1 γ h).1).1
theorem core_arithmetic_eq_lem_24950 {γ δ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) (h' : MatrixLinearNs1276 δ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    arithmeticAction (δ * γ).1 T = arithmeticAction δ.1 (arithmeticAction γ.1 T) := by
  simp only [(G.f.val_fld_4024 (g + r)).1, matrix_eq_lem_772]
  exact ((l.val_fld_5166 g r T hT).2.2.2 _ ((l.val_fld_346 g r).2.2.1 γ h).1).2.2 _ ((l.val_fld_346 g r).2.2.1 δ h').1
omit G in
theorem matrix_linear_eq_lem_10010 {γ δ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) (h' : MatrixLinearNs1276 δ) : MatrixLinearNs1276 (γ * δ) :=
  let ⟨P, hP⟩ := (l.val_fld_346 g r).2.1
  (hP _).1 (P.mul_mem ((hP _).2 h) ((hP _).2 h'))
omit G in
theorem matrix_linear_eq_lem_3084 {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) : MatrixLinearNs1276 γ⁻¹ :=
  let ⟨P, hP⟩ := (l.val_fld_346 g r).2.1
  (hP _).1 (P.inv_mem ((hP _).2 h))
omit G in
theorem tensor_liouville_eq_lem_816 {M : ℕ} {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : γ ∈ artin_galois_eq_lem_4852 g r M) : MatrixLinearNs1276 γ :=
  let ⟨P, hP⟩ := (l.val_fld_346 g r).2.1
  (hP _).1 ((Subgroup.closure_le P).2 (fun _ a => (hP _).2 a.1) h)
theorem matrix_linear_eq_lem_4446 {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) : arithmeticAction γ⁻¹.1 (arithmeticAction γ.1 T) = T := by
  rw [← core_arithmetic_eq_lem_24950 G l h (matrix_linear_eq_lem_3084 l h) hT, inv_mul_cancel, core_arithmetic_eq_lem_248]
omit l in
theorem matrix_linear_exists_lem_996 (γ : IsMultiplicativeSpectrumPoint (g + r)) (𝔩 : Lie (g + r)) : ∃ h_step_hyp_27536, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536 :=
  (G.f.val_fld_6048 (g + r) _ ((G.f.val_fld_4024 (g + r)).2.1 γ).1).1 𝔩
theorem matrix_linear_dvd_lem_14 {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) {𝔩 h_step_hyp_27536 : Lie (g + r)} (c : CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) :
    (∀ N, MatrixLinearNs466 𝔩 N → MatrixLinearNs466 h_step_hyp_27536 N) ∧ (∀ 𝔲, subsetEqualIndicator g 𝔲 ≤ 𝔩 → subsetEqualIndicator g 𝔲 ≤ h_step_hyp_27536) ∧ ∀ T ∈ absDef_574 g r, (ArtinGaloisNs1668 𝔩 T → ArtinGaloisNs1668 h_step_hyp_27536 (arithmeticAction γ.1 T)) ∧
      (ConvexMeasureNs1540 𝔩 T → ConvexMeasureNs1540 h_step_hyp_27536 (arithmeticAction γ.1 T)) ∧ arithmeticAction γ.1 '' submoduleAbsDef 𝔩 T = submoduleAbsDef h_step_hyp_27536 (arithmeticAction γ.1 T) ∧ finrankDef_12 h_step_hyp_27536 (arithmeticAction γ.1 T) = finrankDef_12 𝔩 T := by
  obtain ⟨-, a, -, b⟩ := l.val_fld_1450 g r _ ((l.val_fld_346 g r).2.2.1 γ h).1
  have e : arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) := funext ((G.f.val_fld_4024 (g + r)).1 γ.1)
  rw [e]
  exact ⟨(b _ _ c).1 γ rfl, fun 𝔲 hu A hA => (artin_galois_eq_lem_822 γ c A).2 (hu ((artin_galois_eq_lem_822 γ (a 𝔲) A).1 hA)), (b _ _ c).2.2⟩
theorem tensor_liouville_prop_lem_220 {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) (𝔲 : Sub r) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) (tensorLiouvilleDef_70 𝔲 T) (tensorLiouvilleDef_70 𝔲 (arithmeticAction γ.1 T)) := by
  rw [(G.f.val_fld_4024 (g + r)).1]; exact (l.val_fld_1450 g r _ ((l.val_fld_346 g r).2.2.1 γ h).1).2.2.1 𝔲 T hT
theorem TensorLiouvilleNs16.combinatorics_graph_prop_lem_1018 {M : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : γ ∈ artin_galois_eq_lem_4852 g r M) {T : ArtinGaloisNs1088 (g + r)}
    (hT : T ∈ absDef_574 g r) : ConvexMeasureNs1122 (D.θ T) (D.θ (arithmeticAction γ.1 T)) :=
  (D.sep T hT _ (polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l h) hT)).2 ⟨γ, h, T, matrix_linear_mem_lem_1500 _ hT, rfl⟩
omit G in
theorem ConvexMeasureNs1540.matrix_linear_prop_lem_2132 {𝔥 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (h : ConvexMeasureNs1540 𝔥 T) : ArtinGaloisNs1668 𝔥 T := (((l.val_fld_3830 g r).2.2 T h.1).2.2.1 𝔥 h).1
omit G in
theorem ConvexMeasureNs1540.submodule_mem_lem_382 {𝔥 : Lie (g + r)} {T T' : ArtinGaloisNs1088 (g + r)} (h : ConvexMeasureNs1540 𝔥 T) (h' : ConvexMeasureNs1540 𝔥 T') : finrankDef_12 𝔥 T' = finrankDef_12 𝔥 T :=
  ((l.val_fld_546 g r 𝔥 T (h.matrix_linear_prop_lem_2132 l)).2.1 T' (h.artin_galois_iff_lem_678.2 h')).2.2
omit G in
theorem ConvexMeasureNs1540.matrix_linear_le_lem_1848 {𝔥 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (h : ConvexMeasureNs1540 𝔥 T) : submoduleDef_14 T ≤ 𝔥 := ((l.val_fld_3830 g r).2.2 T h.1).2.1 𝔥 h.2.2
omit G in
theorem ConvexMeasureNs1540.tensor_liouville_le_lem_206 {𝔮 𝔟 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (h : ConvexMeasureNs1540 𝔮 T) (hb : ArtinGaloisNs1668 𝔟 T) : ConvexMeasureNs1540 (𝔮 ⊓ 𝔟.normalizer) T :=
  ((l.val_fld_3830 g r).2.2 T h.1).1.up (le_inf (h.matrix_linear_le_lem_1848 l) ((((l.val_fld_3830 g r).2.2 T h.1).2.2.2.1 𝔟 hb.2.1).1 hb))
    fun A a => h.2.1 A a.1
omit G in
theorem tensor_liouville_le_lem_246 {𝔩 𝔨 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (h : ArtinGaloisNs1668 𝔩 T) (h' : ArtinGaloisNs1668 𝔨 T) (s : submoduleAbsDef 𝔩 T ⊆ submoduleAbsDef 𝔨 T) :
    finrankDef_12 𝔩 T ≤ finrankDef_12 (𝔩 ⊓ 𝔨) T := ((l.val_fld_546 g r 𝔩 T h).2.2.2.1 𝔨 h').2.2.2.1.1 s

theorem artin_galois_eq_lem_3146 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hg : CoreArithmeticNs3170 g M c 𝒯) (coreArithmeticDef_2492 : DetStruct g r M 𝒯)
    {𝔮 : Lie (g + r)} {T₀ : ArtinGaloisNs1088 (g + r)} (h₀ : ConvexMeasureNs1540 𝔮 T₀) (N : ℕ) : ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧
    ∀ p ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔮 T₀), ∀ 𝔫, ArtinGaloisNs1668 𝔫 p → MatrixLinearNs466 𝔫 N → ∃ h_step_hyp_35684 ∈ 𝒩, ∃ γ ∈ artin_galois_eq_lem_4852 g r M, ConvexMeasureNs1540 𝔮 (arithmeticAction γ.1 p) ∧
      ArtinGaloisNs1668 h_step_hyp_35684 (arithmeticAction γ.1 p) ∧ submoduleAbsDef h_step_hyp_35684 (arithmeticAction γ.1 p) = arithmeticAction γ.1 '' submoduleAbsDef 𝔫 p ∧ ∀ 𝔲, subsetEqualIndicator g 𝔲 ≤ 𝔫 → subsetEqualIndicator g 𝔲 ≤ h_step_hyp_35684 := by
  classical
  obtain ⟨N₀, hN₀⟩ := (l.val_fld_1900 g r).1 𝔮
  obtain ⟨𝒩, hf, hN⟩ := (l.val_fld_1900 g r).2.1 c (max N N₀) hg.red.1
  obtain ⟨S, hS⟩ := coreArithmeticDef_2492.fin
  choose val_lt_lem_128 hcj using matrix_linear_exists_lem_996 (g := g) (r := r) G
  let dl : Lie (g + r) × IsMultiplicativeSpectrumPoint (g + r) → IsMultiplicativeSpectrumPoint (g + r) := fun x =>
    if h : ∃ δ, MatrixLinearNs1276 δ ∧ x.2⁻¹ * δ ∈ artin_galois_eq_lem_4852 g r M ∧ CoreArithmeticNs3204 (combinatoricsGraphDef_32 δ.1) 𝔮 x.1 then h.choose else 1
  refine ⟨(fun x : (Lie (g + r) × IsMultiplicativeSpectrumPoint (g + r)) × Lie (g + r) => val_lt_lem_128 (dl x.1)⁻¹ x.2) '' ((𝒩 ×ˢ (S : Set _)) ×ˢ 𝒩),
    ((hf.prod S.finite_toSet).prod hf).image _, ?_⟩
  rintro p ⟨γ₁, h₁, T, hT, rfl⟩ 𝔫 hn hz
  have i₁ := tensor_liouville_eq_lem_816 l h₁
  obtain ⟨δ, hδ, hr⟩ := (l.val_fld_1226 g r).2.2.2.2.2.2 c hg.red.2 T hT.1
  have hε : MatrixLinearNs1276 (δ * γ₁⁻¹) := matrix_linear_eq_lem_10010 l hδ (matrix_linear_eq_lem_3084 l i₁)
  have h_eq_hyp_9224 : arithmeticAction (δ * γ₁⁻¹).1 (arithmeticAction γ₁.1 T) = arithmeticAction δ.1 T := by
    rw [core_arithmetic_eq_lem_24950 G l (matrix_linear_eq_lem_3084 l i₁) hδ hn.1, matrix_linear_eq_lem_4446 G l i₁ hT.1]
  have artin_galois_eq_lem_1714 := matrix_linear_dvd_lem_14 G l hδ (hcj δ 𝔮)
  have artin_galois_le_lem_2152 := (artin_galois_eq_lem_1714.2.2 T hT.1).2.1 (h₀.artin_galois_iff_lem_678.1 hT)
  have mvpolyPolyMvpolyDef_106 := (hN _ _ hr (convex_measure_eventually_lem_94 (artin_galois_eq_lem_1714.1 _ hN₀) (le_max_right _ _))).1 artin_galois_le_lem_2152
  have mkPlacedTensor := matrix_linear_dvd_lem_14 G l hε (hcj _ 𝔫)
  obtain ⟨n1, -, polynomial_rings_not_lem_24, -⟩ := mkPlacedTensor.2.2 _ hn.1
  rw [h_eq_hyp_9224] at n1 polynomial_rings_not_lem_24
  obtain ⟨𝔩, artin_galois_le_lem_818, -, matrixLinearDef_216, wl, ul⟩ := (hN _ _ hr (convex_measure_eventually_lem_94 (mkPlacedTensor.1 _ hz) (le_max_left _ _))).2 (n1 hn)
  obtain ⟨γ', hγ', -, hc⟩ := (hS δ hδ).2
  have ex : ∃ δ', MatrixLinearNs1276 δ' ∧ γ'⁻¹ * δ' ∈ artin_galois_eq_lem_4852 g r M ∧ CoreArithmeticNs3204 (combinatoricsGraphDef_32 δ'.1) 𝔮 (val_lt_lem_128 δ 𝔮) := ⟨δ, hδ, hc, hcj δ 𝔮⟩
  have e0 : dl (val_lt_lem_128 δ 𝔮, γ') = ex.choose := dif_pos ex
  obtain ⟨d1, d2, d3⟩ := ex.choose_spec
  rw [← e0] at d1 d2 d3
  generalize hδ₀ : dl (val_lt_lem_128 δ 𝔮, γ') = δ₀ at d1 d2 d3
  have i0 := matrix_linear_eq_lem_3084 l d1
  have e1 : arithmeticAction (δ₀⁻¹ * (δ * γ₁⁻¹)).1 (arithmeticAction γ₁.1 T) = arithmeticAction δ₀⁻¹.1 (arithmeticAction δ.1 T) := by rw [core_arithmetic_eq_lem_24950 G l hε i0 hn.1, h_eq_hyp_9224]
  have IsMatrixLinearExistsPred212 := matrix_linear_dvd_lem_14 G l i0 (hcj δ₀⁻¹ 𝔩)
  refine ⟨val_lt_lem_128 δ₀⁻¹ 𝔩, ⟨((val_lt_lem_128 δ 𝔮, γ'), 𝔩), ⟨⟨mvpolyPolyMvpolyDef_106, hγ'⟩, artin_galois_le_lem_818⟩, by simp only [hδ₀]⟩, δ₀⁻¹ * (δ * γ₁⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · have : δ₀⁻¹ * (δ * γ₁⁻¹) = (γ'⁻¹ * δ₀)⁻¹ * (γ'⁻¹ * δ) * γ₁⁻¹ := by group
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ d2) hc) (Subgroup.inv_mem _ h₁)
  · rw [e1]; exact ((matrix_linear_dvd_lem_14 G l i0 (artin_galois_eq_lem_822 δ₀ d3)).2.2 _ artin_galois_le_lem_2152.1).2.1 artin_galois_le_lem_2152
  · rw [e1]; exact (IsMatrixLinearExistsPred212.2.2 _ artin_galois_le_lem_2152.1).1 matrixLinearDef_216
  · rw [e1, ← (IsMatrixLinearExistsPred212.2.2 _ artin_galois_le_lem_2152.1).2.2.1, wl, ← polynomial_rings_not_lem_24, Set.image_image]
    exact Set.image_congr fun x hx => (core_arithmetic_eq_lem_24950 G l hε i0 hx.1).symm
  · exact fun 𝔲 hu => IsMatrixLinearExistsPred212.2.1 𝔲 (ul 𝔲 (mkPlacedTensor.2.1 𝔲 hu))
end

namespace TensorLiouvilleNs16
variable {M : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → ArtinGaloisNs1088 (g + r)} {q q' : ArtinGaloisNs1088 (g + r)}
theorem matrix_linear_ne_zero_of_matrix_lem_2 {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : D.θ T ≠ 0 := D.model.ne T h
variable {D}
theorem MatrixLinearNs2860.congr (h : D.MatrixLinearNs2860 K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.core_arithmetic_eq_lem_236 K (p m) ∧ p m ∈ D.core_arithmetic_eq_lem_236 K (a m)) :
    D.MatrixLinearNs2860 K 𝒰 a q := ⟨h.1, fun f hf => (h.2 f hf).trans
  ⟨fun x => (x.and e).mono fun _ y => y.2.1.2 f hf y.1, fun x => (x.and e).mono fun _ y => y.2.2.2 f hf y.1⟩⟩
theorem MatrixLinearNs2860.up (h : D.MatrixLinearNs2860 K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.core_arithmetic_eq_lem_236 K q ∧ p m ∈ D.core_arithmetic_eq_lem_236 K (a m)) :
    D.MatrixLinearNs2860 K 𝒰 a q := ⟨h.1, fun f hf => ⟨fun x => e.mono fun _ y => y.1.2 f hf x,
  fun x => (h.2 f hf).2 ((x.and e).mono fun _ y => y.2.2.2 f hf y.1)⟩⟩
theorem MatrixLinearNs2860.matrix_linear_eq_of_matrix_lem_4 (h : D.MatrixLinearNs2860 K 𝒰 p q) (hq : q' ∈ absDef_574 g r) (e : ConvexMeasureNs1122 (D.θ q) (D.θ q')) : D.MatrixLinearNs2860 K 𝒰 p q' :=
  ⟨hq, fun f hf => (convex_measure_eq_zero_lem_1000 hf e).trans (h.2 f hf)⟩
theorem MatrixLinearNs2860.artin_galois_eq_lem_1960 (h : D.MatrixLinearNs2860 K 𝒰 p q) (h' : D.MatrixLinearNs2860 K 𝒰 p q') : D.core_arithmetic_eq_lem_236 K q' = D.core_arithmetic_eq_lem_236 K q := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [h.2 f hf, h'.2 f hf]
theorem MatrixLinearNs2860.convex_measure_mem_lem_12 (h : D.MatrixLinearNs2860 K 𝒰 p q) {V : Set (ArtinGaloisNs1088 (g + r))} (hV : F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 D.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem MatrixLinearNs2860.ideal_prime_eq_zero_lem (h : D.MatrixLinearNs2860 K 𝒰 p q) {E : Subfield ℂ} (hE : E ≤ K) : D.MatrixLinearNs2860 E 𝒰 p q :=
  ⟨h.1, fun f hf => h.2 f (artin_galois_subset_lem_62 _ hE hf)⟩
abbrev Spec (D : TensorLiouvilleNs16 g r M 𝔲) : Prop := F.Spec (absDef_574 g r) D.θ D.PolynomialRingsNs272 D.coreArithmeticDef_62 D.CoreArithmeticNs2664 (ex (1 / (2 * M ^ 2)))
abbrev matrixLinearDef_510 (D : TensorLiouvilleNs16 g r M 𝔲) (W : Set (ArtinGaloisNs1088 (g + r))) : ℕ := F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 W
def WittSubspaceNs1056 (D : TensorLiouvilleNs16 g r M 𝔲) : Prop := D.Spec ∧ ∀ 𝔥 T, ConvexMeasureNs1540 𝔥 T → subsetEqualIndicator g 𝔲 ≤ 𝔥 →
  F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) + Module.finrank ℚ 𝔲 = finrankDef_12 𝔥 T
theorem artin_galois_eq_of_abs_lem_16 (G : PolynomialRingsStruct232) (hs : D.Spec) (K : Subfield ℂ) [hK : IsAlgClosed K] {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 K T) = D.matrixLinearDef_510 (D.coreArithmeticDef_62 T) - D.matrixLinearDef_510 (D.core_arithmetic_eq_lem_236 K T) :=
  ((G.f.val_fld_6206 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K hK T hT).2 _ (artin_galois_mem_lem_1320 _ _ hT) subset_rfl
theorem finrank_eq_lem_24 (l : coreArithmeticDef_1042) (ha : D.WittSubspaceNs1056) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    D.matrixLinearDef_510 (D.coreArithmeticDef_62 T) + Module.finrank ℚ 𝔲 = finrankDef_12 (tensorLiouvilleDef_70 𝔲 T) T :=
  ha.2 _ T (((l.val_fld_3830 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1 le_sup_right
theorem polynomial_rings_prop_lem_686 (G : PolynomialRingsStruct232) (D : TensorLiouvilleNs16 g r M 𝔲) : F.ArtinGaloisStruct628 (absDef_574 g r) D.polynomial_rings_iff_lem_218 := (G.f.val_fld_4112 _ _ _ D.θ D.𝒯 D.model).1
theorem tensor_liouville_le_lem_152 (G : PolynomialRingsStruct232) (D : TensorLiouvilleNs16 g r M 𝔲) {W W' : Set (ArtinGaloisNs1088 (g + r))} (h : W ⊆ W') : D.matrixLinearDef_510 W ≤ D.matrixLinearDef_510 W' :=
  (G.f.val_fld_2810 _ _ _ (D.polynomial_rings_prop_lem_686 G)).2.2.2.1 W W' h
theorem tensor_liouville_prop_lem_214 (G : PolynomialRingsStruct232) (hs : D.Spec) {S : Set (ArtinGaloisNs1088 (g + r))} (h : D.PolynomialRingsNs272 S) :
    F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 D.θ F.AlgebraicNumbers) S :=
  ((G.f.val_fld_1230 _ _ (absDef_574 g r) D.θ).1 S (hs.sub S h).1.1).2.1 _ (hs.sub S h).2
end TensorLiouvilleNs16

theorem tensor_liouville_subset_lem_6 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.ArtinGaloisStruct628 X (F.polynomial_rings_iff_lem_218 θ)) {K : Set ℂ} {V : Set A}
    (hV : F.Closed2 X (F.IsMvpolyPolyCoeffExistsPred32 θ K) V) (h0 : (0 : ℂ) ∈ K) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ K ∧ F.Closed2 X (F.IsMvpolyPolyCoeffExistsPred32 θ t) V := by
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩
    (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, (hs.trans hT).trans (artin_galois_subset_lem_62 θ (Set.subset_univ _)), rfl⟩)
  have hc : ∀ f : s, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
      f.1 = fun τ => eval (θ τ) P := fun f => hT (hs f.2)
  choose k P h1 h2 h3 using hc
  have := hf.to_subtype
  refine ⟨insert 0 (⋃ f, (fun m => (P f).coeff m) '' ((P f).support : Set _)),
    (Set.finite_iUnion fun f => (Finset.finite_toSet _).image _).insert 0, ?_, s, fun f hf' => ?_, ?_⟩
  · rintro _ (rfl | h)
    · exact h0
    · obtain ⟨f, m, -, rfl⟩ := Set.mem_iUnion.1 h
      exact h2 f m
  · refine ⟨_, P ⟨f, hf'⟩, h1 _, fun m => ?_, h3 ⟨f, hf'⟩⟩
    by_cases h : (P ⟨f, hf'⟩).coeff m = 0
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2 ⟨_, m, mem_support_iff.2 h, rfl⟩)
  · refine Set.Subset.antisymm (fun τ h => ⟨h.1, fun f hf' => h.2 f (hs hf')⟩) fun τ h => ⟨h.1, fun f hf' => ?_⟩
    have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
      fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
    exact (this h).2 f (Or.inl rfl)

theorem tensor_liouville_mem_lem_4 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.ArtinGaloisNs4 X θ σ p p')
    (hp : ∀ c₀ i, θ p i / θ p c₀ ∈ F.AlgebraicNumbers) (c₀ i : κ) : θ p' i / θ p' c₀ ∈ F.AlgebraicNumbers := by
  obtain ⟨s, hs, e⟩ := h.2.2
  have : θ p' i / θ p' c₀ = σ (θ p i / θ p c₀) := by
    simp only [e, Pi.smul_apply, smul_eq_mul, map_div₀, mul_div_mul_left _ _ hs]
  rw [this]; exact artin_galois_exists_lem_114 σ (hp c₀ i)

theorem tensor_liouville_eq_lem_482 {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → κ → ℂ} {y : ℕ → κ' → ℂ} {ξ : κ → ℂ}
    {υ : κ' → ℂ} (h : ArtinGaloisNs3122 K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)) :
    ArtinGaloisNs3122 K 𝒰 (fun m (k : κ × κ') => x m k.1 * y m k.2) fun k => ξ k.1 * υ k.2 := by
  simpa using h.polynomial_rings_eq_lem_4 (fun k : κ × κ' => X (.inl k.1) * X (.inr k.2)) fun k => (mvpoly_poly_mem_lem_214 K _).mul (mvpoly_poly_mem_lem_214 K _)
theorem tensor_liouville_eq_of_mvpoly_poly_lem_4 {κ : Type} {P : MvPolynomial (κ × κ) ℂ} {k : ℕ} (h : P.IsHomogeneous k) (x y : κ → ℂ) (s t : ℂ) :
    eval (fun e => x e.1 / s * (y e.2 / t)) P = (s * t)⁻¹ ^ k * eval (fun e => x e.1 * y e.2) P := by
  rw [← artin_galois_eq_zero_of_mvpoly_poly_lem_26 h]; congr 2; ext e; simp only [Pi.smul_apply, smul_eq_mul]; ring
end OptimalSubvarieties
