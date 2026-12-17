module

public import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureIntegralTendsto7
import Proofs.General.NnrealEq10
import Proofs.Metric.DistNnrealFinsetEq11
import Proofs.Topology.FilterDistNnrealEq2
import Proofs.Measure.MeasureIntegrableIntegralEq74
import Proofs.Measure.MeasureSubmoduleFrequently

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def distNnrealIInfDef (Ξ x y : M.F) : ℝ := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)

def aux_sym_7087 (Ξ x y : M.F) : Prop := distNnrealIInfDef Ξ x y = 0

def measureDef_9 (x y : M.F) : Measure ℝ := (aux_sym_6440.aux_decl_825 x y).map fun q => q.1 - q.2

private lemma eq_of_nnreal_lem_143 (V x : M.F) (s : ℝ≥0) : aux_sym_6129 V (x ⊞₂ s • V) = aux_sym_6129 V x + s * aux_sym_2804 V ^ 2 := by
  have e := congrArg (fun z => aux_sym_2804 z ^ 2) (aux_sym_6440.eq_of_nnreal_lem_367 x V s 1)
  simp only [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, mul_pow] at e
  push_cast at e
  nlinarith [aux_sym_876 V x, aux_sym_876 V (x ⊞₂ s • V)]

private lemma eq_of_nnreal_lem_150 (x x' : M.F) (a c : ℝ≥0) :
    aux_sym_6129 x' (a • x ⊞₂ c • x) = aux_sym_6129 x' (a • x) + aux_sym_6129 x' (c • x) := by
  rw [aux_sym_2792, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359]; push_cast; ring

private lemma dist_eq_lem_63 {Ξ h_step_14826 : M.F} (h_step_53136 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) {N : aux_sym_3844.{0} K} {d : aux_sym_3844.AuxStruct334 M N}
    {V : N.F} (aux_sym_8744 : aux_sym_3844.AuxNs2751 d Ξ V) {y y' : M.F} (hy : aux_sym_6440.AuxNs5301 Ξ h_step_14826 y)
    (hy' : aux_sym_6440.AuxNs5301 Ξ h_step_14826 y') :
    dist (d.aux_sym_4638 y) (d.aux_sym_4638 y') = dist y y' ∧ aux_sym_6129 (d.aux_sym_4638 y) (d.aux_sym_4638 y') = aux_sym_6129 y y' := by
  have hr := aux_sym_8744.aux_sym_6944 (h_step_53136.aux_eq_lem_12972 hy hy')
  refine ⟨hr, ?_⟩
  have h1 := dist_lem (d.aux_sym_4638 y) (d.aux_sym_4638 y')
  have h2 := dist_lem y y'
  rw [d.aux_eq_lem_13179, d.aux_eq_lem_13179, hr] at h1
  linarith

private lemma eq_of_nnreal_lem_227 {V u u' : M.F} (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') (t : ℝ≥0) :
    aux_sym_6129 u (u' ⊞₂ t • V) = aux_sym_6129 u u' + t * aux_sym_6129 u V := by
  have ht : aux_sym_6129 (t • V) (u ⊞₂ u') = aux_sym_6129 (t • V) u + aux_sym_6129 (t • V) u' := by simp [aux_sym_1725, h]; ring
  have hd := AuxNs5888.dist_le_lem_17
    (by rw [AuxNs5888.aux_eq_lem_6364 ht]; exact dist_eq_lem_127 _ _)
    (by rw [dist_comm]; exact dist_eq_lem_127 u' (t • V)) (dist_eq_lem_127 u (t • V))
  rw [dist_lem u u', dist_lem u (u' ⊞₂ t • V), dist_lem u' (u ⊞₂ t • V),
    aux_eq_lem_15214, aux_eq_lem_15214] at hd
  linarith [aux_lem_27896 u u' (t • V), aux_lem_27896 u' u (t • V), aux_sym_876 u' u, eq_of_nnreal_lem_359 t u V]

private lemma eq_of_nnreal_lem_297 {V u u' : M.F} (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') (t : ℝ≥0) :
    (u ⊞₂ u') ⊞₂ t • V = u ⊞₂ (u' ⊞₂ t • V) := by
  have e : aux_sym_6129 u (u' ⊞₂ t • V) = aux_sym_6129 u u' + aux_sym_6129 u (t • V) := by
    rw [eq_of_nnreal_lem_227 h t, eq_of_nnreal_lem_359]
  have hT : aux_sym_6129 (u ⊞₂ u') (t • V) = aux_sym_6129 u (t • V) + aux_sym_6129 u' (t • V) := by
    rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_876 _ V, h, aux_sym_876 V u, aux_sym_876 V u']
    ring
  have n1 := aux_eq_lem_15214 (u ⊞₂ u') (t • V)
  have aux_sym_6544 := aux_eq_lem_15214 u (u' ⊞₂ t • V)
  have hw : aux_sym_2804 ((u ⊞₂ u') ⊞₂ t • V) ^ 2 = aux_sym_2804 (u ⊞₂ (u' ⊞₂ t • V)) ^ 2 := by
    linarith [aux_eq_lem_15214 u u', aux_eq_lem_15214 u' (t • V)]
  refine aux_eq_lem_16131 ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 hw).le ?_
  linarith [aux_lem_27896 u (u ⊞₂ u') (t • V), aux_lem_27896 u u u', aux_lem_27896 (u' ⊞₂ t • V) (u ⊞₂ u') (t • V),
    aux_lem_27896 (u' ⊞₂ t • V) u u', aux_lem_27896 u' u' (t • V), aux_lem_27896 (t • V) u' (t • V), aux_sym_2604 u,
    aux_sym_876 ((u ⊞₂ u') ⊞₂ t • V) u, aux_sym_876 ((u ⊞₂ u') ⊞₂ t • V) (u' ⊞₂ t • V),
    aux_sym_876 (u' ⊞₂ t • V) u, aux_sym_876 (u' ⊞₂ t • V) u', aux_sym_876 (u' ⊞₂ t • V) (t • V),
    aux_sym_876 (t • V) u', aux_sym_2604 u', aux_sym_2604 (t • V), aux_eq_lem_15214 u u', aux_eq_lem_15214 u' (t • V)]

private lemma eq_of_nnreal_lem_69 {V u u' : M.F} (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') (t : ℝ≥0) :
    aux_sym_6129 V (u ⊞₂ (u' ⊞₂ t • V)) = aux_sym_6129 V u + aux_sym_6129 V (u' ⊞₂ t • V) := by
  rw [← eq_of_nnreal_lem_297 h t, eq_of_nnreal_lem_143, eq_of_nnreal_lem_143, h]; ring

private lemma eq_of_nnreal_lem_393 {V u u' : M.F} (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have h' : aux_sym_6129 V (u' ⊞₂ u) = aux_sym_6129 V u' + aux_sym_6129 V u := by rw [aux_sym_7494, h, add_comm]
  have h'' : aux_sym_6129 V ((u ⊞₂ s • V) ⊞₂ u') = aux_sym_6129 V (u ⊞₂ s • V) + aux_sym_6129 V u' := by
    rw [aux_sym_7494, add_comm]; exact eq_of_nnreal_lem_69 h' s
  rw [← eq_of_nnreal_lem_297 h'' t, aux_sym_7494 (u ⊞₂ s • V) u', ← eq_of_nnreal_lem_297 h' s,
    aux_sym_7494 u' u, aux_sym_6440.eq_of_nnreal_lem_367]

private lemma eq_of_nnreal_lem_404 {V u u' : M.F} (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') (s t : ℝ≥0) :
    aux_sym_6129 (u ⊞₂ s • V) (u' ⊞₂ t • V) = aux_sym_6129 u u' + t * aux_sym_6129 u V + s * aux_sym_6129 u' V + s * t * aux_sym_2804 V ^ 2 := by
  have hy : aux_sym_6129 V ((u' ⊞₂ t • V) ⊞₂ u) = aux_sym_6129 V (u' ⊞₂ t • V) + aux_sym_6129 V u := by
    rw [aux_sym_7494, add_comm, eq_of_nnreal_lem_69 h]
  rw [aux_sym_876, eq_of_nnreal_lem_227 hy s, aux_sym_876 _ u, eq_of_nnreal_lem_227 h t,
    aux_sym_876 (u' ⊞₂ t • V) V, eq_of_nnreal_lem_143 V u' t, aux_sym_876 V u']
  ring

private lemma of_nnreal_lem_422 (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [eq_of_nnreal_lem_393 (eq_of_nnreal_lem_150 x x' a c), aux_sym_2792]

private lemma aux_lem_2130 (x x' : M.F) (a b c d : ℝ≥0) : aux_sym_6129 (a • x ⊞₂ b • x') (c • x ⊞₂ d • x') =
    a * c * aux_sym_2804 x ^ 2 + (a * d + b * c) * aux_sym_6129 x x' + b * d * aux_sym_2804 x' ^ 2 := by
  rw [eq_of_nnreal_lem_404 (eq_of_nnreal_lem_150 x x' a c), aux_sym_3973, aux_sym_1725, aux_sym_1725, aux_sym_2604]; ring

theorem aux_sym_6944 (V u u' : M.F) (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := aux_sym_3844.dist_eq_of_nnreal_lem_2 h t

theorem eq_of_nnreal_lem_160 (V u u' : M.F) (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := eq_of_nnreal_lem_393 h s t

theorem aux_eq_lem_11394 (V u u' : M.F) (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') :
    measureDef_9 (u ⊞₂ V) (u' ⊞₂ V) = measureDef_9 u u' := by
  obtain ⟨N, d, V', hg⟩ := aux_sym_3844.aux_exists_lem_313 M V
  have key {x y : M.F} (e : aux_sym_6129 V (x ⊞₂ y) = aux_sym_6129 V x + aux_sym_6129 V y) :
      aux_sym_6440.aux_decl_825 (d.aux_sym_4638 x) (d.aux_sym_4638 y) = aux_sym_6440.aux_decl_825 x y := by
    refine aux_sym_6440.aux_eq_lem_3696 _ _ _ (le_of_eq ?_)
    change aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 y) = aux_sym_6129 x y
    simp only [aux_sym_6129, aux_sym_3844.AuxStruct334.aux_eq_lem_13179, hg.aux_sym_6944 e]
  have e2 : aux_sym_6129 V ((u ⊞₂ (1 : ℝ≥0) • V) ⊞₂ (u' ⊞₂ (1 : ℝ≥0) • V)) =
      aux_sym_6129 V (u ⊞₂ (1 : ℝ≥0) • V) + aux_sym_6129 V (u' ⊞₂ (1 : ℝ≥0) • V) := by
    rw [eq_of_nnreal_lem_393 h, eq_of_nnreal_lem_143, eq_of_nnreal_lem_143,
      eq_of_nnreal_lem_143, h]; push_cast; ring
  unfold measureDef_9
  rw [← one_smul ℝ≥0 V, ← key e2, hg.eq_of_nnreal_lem_201, hg.eq_of_nnreal_lem_201, one_smul,
    AuxNs5888.aux_eq_lem_9501 hg.aux_sym_2786 (hg.aux_sym_10934 u) (hg.aux_sym_10934 u'), key h]

theorem eq_of_nnreal_lem_262 (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  aux_sym_6440.eq_of_nnreal_lem_367 x V s t

theorem dist_eq_lem_35 {𝒦 h_step_50515 : Set M.F} (h_step_11735 : AuxNs5943 𝒦) (h_step_14466 : AuxNs5943 h_step_50515)
    (h : ∀ x ∈ 𝒦, ∀ y ∈ h_step_50515, aux_sym_6129 x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_50515) (hy' : y' ∈ h_step_50515) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨AuxNs5888.dist_eq_lem_25 h_step_11735 h_step_14466 h hx hx' hy hy', AuxNs5888.aux_eq_lem_4281 h_step_11735 h_step_14466 h hx hx' hy hy',
    AuxNs5888.aux_eq_lem_14295 h_step_11735 h_step_14466 h hx hx' hy hy'⟩

theorem nnreal_eq_lem_69 (x x' : M.F) : AuxNs938 {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} := by
  refine ⟨⟨0, 0, by simp [aux_sym_4274]⟩,
    fun c _ ⟨a, b, h⟩ => ⟨c * a, c * b, by rw [h, aux_sym_7451, mul_smul, mul_smul]⟩,
    fun _ ⟨a, b, h⟩ _ ⟨c, d, h'⟩ => ⟨a + c, b + d, by rw [h, h', of_nnreal_lem_422]⟩, ?_⟩
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
  rw [of_nnreal_lem_422, aux_lem_2130, aux_lem_2130, aux_lem_2130]; push_cast; ring

theorem eq_zero_of_nnreal_lem_41 {u x x' : M.F} (h : aux_sym_6129 u x = 0) (h' : aux_sym_6129 u x' = 0)
    (h'' : aux_sym_6129 u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) : aux_sym_6129 u (a • x ⊞₂ b • x') = 0 := by
  have lo (c d : ℝ≥0) : 0 ≤ aux_sym_6129 u (c • x ⊞₂ d • x') :=
    (by simp [eq_of_nnreal_lem_359, h, h'] : (0 : ℝ) = _).trans_le (aux_lem_27896 u _ _)
  have e := of_nnreal_lem_422 x x' a b b a
  rw [add_comm b a, ← aux_sym_7451] at e
  have up := aux_lem_27896 u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [e, eq_of_nnreal_lem_359] at up
  nlinarith [lo a b, lo b a, (a + b).coe_nonneg]

theorem aux_eq_lem_4816 {N : aux_sym_3844.{0} K} {d : aux_sym_3844.AuxStruct334 M N} {Ξ : M.F} {h_step_14826 : N.F}
    (h : aux_sym_3844.AuxNs2751 d Ξ h_step_14826) (x y : M.F) : distNnrealIInfDef Ξ x y = dist (d.aux_sym_4638 x) (d.aux_sym_4638 y) := by
  rw [h.dist_nnreal_eq_lem_3]; rfl

private theorem dist_le_of_nnreal_lem_68 (Ξ x y : M.F) (t : ℝ≥0) :
    distNnrealIInfDef Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem tendsto_nhds_lem_101 (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (distNnrealIInfDef Ξ x y)) :=
  tendsto_atTop_ciInf (dist_nnreal_lem_4 Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

theorem aux_le_lem_8617 (Ξ x y : M.F) : 0 ≤ distNnrealIInfDef Ξ x y := Real.iInf_nonneg fun _ => dist_nonneg

theorem dist_le_lem_277 (Ξ x y : M.F) : distNnrealIInfDef Ξ x y ≤ dist x y := by
  simpa [aux_sym_10020.zero_smul', aux_sym_10020.aux_sym_4274] using dist_le_of_nnreal_lem_68 Ξ x y 0

theorem aux_eq_lem_4090 (Ξ x y : M.F) : distNnrealIInfDef Ξ x y = distNnrealIInfDef Ξ y x := by simp only [distNnrealIInfDef, dist_comm]

theorem aux_le_lem_4739 (Ξ x y z : M.F) : distNnrealIInfDef Ξ x z ≤ distNnrealIInfDef Ξ x y + distNnrealIInfDef Ξ y z := by
  obtain ⟨_, _, _, g⟩ := aux_sym_3844.aux_exists_lem_313 M Ξ
  simpa only [aux_eq_lem_4816 g] using dist_triangle _ _ _

theorem eq_of_nnreal_lem_303 (Ξ x y : M.F) (c : ℝ≥0) : distNnrealIInfDef Ξ (c • x) (c • y) = c * distNnrealIInfDef Ξ x y := by
  obtain ⟨_, d, _, g⟩ := aux_sym_3844.aux_exists_lem_313 M Ξ
  simp only [aux_eq_lem_4816 g, d.eq_of_nnreal_lem_300, aux_sym_10020.aux_sym_9889]

theorem aux_sym_10229 {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : aux_sym_7087 Ξ x y :=
  le_antisymm (by simpa [h] using dist_le_of_nnreal_lem_68 Ξ x y t) (aux_le_lem_8617 Ξ x y)

theorem aux_sym_7087.aux_decl_3 {Ξ x y : M.F} (h : aux_sym_7087 Ξ x y) :
    x.aux_decl_3 = y.aux_decl_3 ∧ aux_sym_2804 x = aux_sym_2804 y ∧ aux_sym_6129 Ξ x = aux_sym_6129 Ξ y := by
  obtain ⟨N, d, h_step_14826, hg⟩ := aux_sym_3844.aux_exists_lem_313 M Ξ
  have h_step_5932 : d.aux_sym_4638 x = d.aux_sym_4638 y := dist_eq_zero.mp ((aux_eq_lem_4816 hg x y).symm.trans h)
  refine ⟨by rw [← d.aux_eq_lem_9047 x, ← d.aux_eq_lem_9047 y, h_step_5932],
    by rw [← d.aux_eq_lem_13179 x, ← d.aux_eq_lem_13179 y, h_step_5932], ?_⟩
  rw [aux_sym_10020.aux_sym_876, ← hg.aux_sym_4277 x, h_step_5932, hg.aux_sym_4277 y, aux_sym_10020.aux_sym_876]

theorem aux_iff_lem_620 {x y : M.F} : aux_sym_7087 0 x y ↔ x = y := by
  simp only [aux_sym_7087, distNnrealIInfDef, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_10020.aux_sym_4274, ciInf_const, dist_eq_zero]

section aux_sym_5188

variable {Ξ h_step_14826 : M.F} (h_step_53136 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826)

include h_step_53136

theorem dist_eq_lem_57 {y y' : M.F} (hy : aux_sym_6440.AuxNs5301 Ξ h_step_14826 y) (hy' : aux_sym_6440.AuxNs5301 Ξ h_step_14826 y') :
    distNnrealIInfDef Ξ y y' = dist y y' := by
  obtain ⟨N, d, V, aux_sym_8744⟩ := aux_sym_3844.aux_exists_lem_313 M Ξ
  exact (aux_eq_lem_4816 aux_sym_8744 y y').trans (dist_eq_lem_63 h_step_53136 aux_sym_8744 hy hy').1

theorem aux_le_lem_7215 {x y u : M.F} (hy : aux_sym_6440.AuxNs5301 Ξ h_step_14826 y) (hu : aux_sym_6440.AuxNs5301 Ξ h_step_14826 u) :
    aux_sym_6129 x u ≤ aux_sym_6129 y u + distNnrealIInfDef Ξ x y * aux_sym_2804 u := by
  obtain ⟨N, d, V, aux_sym_8744⟩ := aux_sym_3844.aux_exists_lem_313 M Ξ
  have h := dist_le_lem_5 (d.aux_sym_4638 u) (d.aux_sym_4638 x) (d.aux_sym_4638 y)
  rw [aux_sym_876 (d.aux_sym_4638 u), aux_sym_876 (d.aux_sym_4638 u), d.aux_eq_lem_13179, ← aux_eq_lem_4816 aux_sym_8744,
    (dist_eq_lem_63 h_step_53136 aux_sym_8744 hy hu).2] at h
  nlinarith [d.aux_le_lem_6218 x u]

theorem aux_le_lem_9550 {x x' y y' : M.F} (hy : aux_sym_6440.AuxNs5301 Ξ h_step_14826 y) (hy' : aux_sym_6440.AuxNs5301 Ξ h_step_14826 y')
    (h : aux_sym_7087 Ξ x y) (h' : aux_sym_7087 Ξ x' y') :
    aux_sym_6129 x x' ≤ aux_sym_6129 y y' ∧ (aux_sym_6129 y y' ≤ aux_sym_6129 x x' → aux_sym_7087 Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V, aux_sym_8744⟩ := aux_sym_3844.aux_exists_lem_313 M Ξ
  have ex := dist_eq_zero.1 ((aux_eq_lem_4816 aux_sym_8744 x y).symm.trans h)
  have ex' := dist_eq_zero.1 ((aux_eq_lem_4816 aux_sym_8744 x' y').symm.trans h')
  have hk := (dist_eq_lem_63 h_step_53136 aux_sym_8744 hy hy').2
  have hp : aux_sym_6129 x x' ≤ aux_sym_6129 y y' := by simpa [ex, ex', hk] using d.aux_le_lem_6218 x x'
  refine ⟨hp, fun aux_sym_1561 => (aux_eq_lem_4816 aux_sym_8744 _ _).trans ?_⟩
  rw [d.aux_eq_lem_15705 (by rw [ex, ex', hk]; exact le_antisymm aux_sym_1561 hp), d.aux_eq_lem_15705 hk, ex, ex', dist_self]

theorem aux_le_lem_8444 {x y : ℕ → M.F} (hy : ∀ i, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (y i))
    (h : ∀ i, aux_sym_7087 Ξ (x i) (y i)) (N : ℕ) :
    aux_sym_2804 (aux_sym_2528 x N) ^ 2 + distNnrealIInfDef Ξ (aux_sym_2528 x N) (aux_sym_2528 y N) ^ 2 ≤ aux_sym_2804 (aux_sym_2528 y N) ^ 2 := by
  obtain ⟨N', d, V', aux_sym_8744⟩ := aux_sym_3844.aux_exists_lem_313 M Ξ
  have e i : d.aux_sym_4638 (x i) = d.aux_sym_4638 (y i) := dist_eq_zero.1 ((aux_eq_lem_4816 aux_sym_8744 _ _).symm.trans (h i))
  have hm : d.aux_sym_4638 (aux_sym_2528 y N) = aux_sym_2528 (fun i => d.aux_sym_4638 (y i)) N :=
    eq_of_dist_lem_5 h_step_53136.aux_lem_22179
      (fun u hu u' hu' => (aux_eq_lem_4816 aux_sym_8744 u u').symm.trans (dist_eq_lem_57 h_step_53136 hu hu')) hy N
  have hN : (0 : ℝ) < N + 1 := by positivity
  have sp := dist_sum_le_lem_30 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.aux_sym_4638 (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.aux_sym_4638 (aux_sym_2528 x N))
  have le : ∑ i ∈ Finset.range (N + 1), dist (d.aux_sym_4638 (aux_sym_2528 x N)) (d.aux_sym_4638 (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (aux_sym_2528 x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← aux_eq_lem_4816 aux_sym_8744]
    exact pow_le_pow_left₀ (aux_le_lem_8617 _ _ _) (dist_le_lem_277 _ _ _) 2
  have aux_sym_10903 := (dist_finset_le_lem_4 x N).2.1
  have aux_sym_4960 := (dist_finset_le_lem_4 (fun i => d.aux_sym_4638 (y i)) N).2.1
  simp only [← e, d.aux_eq_lem_13179] at aux_sym_4960
  simp only [e] at aux_sym_4960
  rw [← aux_sym_2528, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, aux_sym_4960, ← hm,
    ← aux_eq_lem_4816 aux_sym_8744, d.aux_eq_lem_13179] at sp
  linarith [div_le_div_of_nonneg_right le hN.le]

end aux_sym_5188

theorem aux_lem_24499 {Ξ V V₁ V₂ x x' : M.F} (h : aux_sym_7087 Ξ x x') (o₁ : aux_sym_6440.aux_sym_9799 V V₁)
    (o₂ : aux_sym_6440.aux_sym_9799 V V₂) (k₁ : aux_sym_6440.AuxNs5301 V V₁ x) (k₁' : aux_sym_6440.AuxNs5301 V V₁ Ξ) (k₂ : aux_sym_6440.AuxNs5301 V V₂ x')
    (k₂' : aux_sym_6440.AuxNs5301 V V₂ Ξ) : aux_sym_7087 (Ξ ⊞₂ V) x x' := by
  have e : ∀ {W z}, aux_sym_6440.aux_sym_9799 V W → aux_sym_6440.AuxNs5301 V W z → aux_sym_6440.AuxNs5301 V W Ξ → ∀ t : ℝ≥0,
      z ⊞₂ t • (Ξ ⊞₂ V) = (z ⊞₂ t • Ξ) ⊞₂ t • V := fun o hz h_step_53136 t => by
    rw [aux_sym_7451]
    exact ((o.smul t).aux_eq_lem_3409 (o.of_nnreal_lem_149 hz t) (o.of_nnreal_lem_149 (o.aux_sym_5039 h_step_53136 t) t)).symm
  refine le_antisymm ((ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ fun t => ?_).trans_eq
    (h : distNnrealIInfDef Ξ x x' = 0)) (aux_le_lem_8617 _ _ _)
  simpa [e o₁ k₁ k₁', e o₂ k₂ k₂'] using dist_lem_19 (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem i_sup_lem_12 {a b b' : M.F} (h : aux_sym_6440.aux_sym_9799 a b) (h' : aux_sym_6440.aux_sym_9799 a b') {ρ κ κ' : Type}
    [Fintype ρ] [Fintype κ] [Fintype κ'] (x : κ → M.F) (y : κ' → M.F)
    (hx : ∀ i, aux_sym_6440.AuxNs5301 a b (x i) ∧ aux_sym_6440.AuxNs5301 a b' (x i))
    (hy : ∀ k, aux_sym_6440.AuxNs5301 a b (y k) ∧ aux_sym_6440.AuxNs5301 a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    aux_sym_3844.aux_sym_6360 (M := M) ((⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, AuxStruct26.Sub.aux_sym_139 (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    aux_sym_3844.aux_sym_6360 (M := M) ((⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, AuxStruct26.Sub.aux_sym_139 (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  AuxNs5888.i_sup_lem_12 h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end aux_sym_4249.aux_sym_1256
