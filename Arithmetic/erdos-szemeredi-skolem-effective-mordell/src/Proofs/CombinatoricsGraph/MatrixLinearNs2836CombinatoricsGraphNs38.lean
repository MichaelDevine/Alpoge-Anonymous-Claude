import Proofs.AbelianHeights.MatrixLinearNs2836VectorMatrixLinearNs2306
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CardLe518
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open CoreArithmeticNs1168.K Matrix Complex CoreArithmeticNs2522 CombinatoricsGraphNs334 Arithmetic2.V.EffectiveForm

namespace CombinatoricsGraphNs492

variable {g M : ℕ} {δ : Type}

structure CombinatoricsGraphNs38 (g M : ℕ) (δ : Type) where
  sub : CoreArithmeticNs160 g M
  perm : Equiv.Perm δ
  phase : δ → ℂ
  combinatorics_graph_eq_lem_258 : ∀ j, phase j ^ (4 * M ^ 2) = 1

def CombinatoricsGraphNs38.CoreArithmeticNs3616 (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : CombinatoricsGraphNs38 g M δ)
    (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ matrixDef_668 M Ω = c • t.sub.null W ∧
    ∀ j, Φ Ω j ^ 4 = c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4

def CombinatoricsGraphNs38.CoreArithmeticNs44 (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : CombinatoricsGraphNs38 g M δ) : Prop :=
  (∀ Ω, MatrixLinearNs1282 Ω → ∃ W, MatrixLinearNs1282 W ∧ t.CoreArithmeticNs3616 Φ k Ω W) ∧ ∀ W, MatrixLinearNs1282 W → ∃ Ω, MatrixLinearNs1282 Ω ∧ t.CoreArithmeticNs3616 Φ k Ω W

def CombinatoricsGraphNs38.value_2 (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (n : ℕ) (t : CombinatoricsGraphNs38 g M δ)
    (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) : ℂ :=
  (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4

def CombinatoricsGraphNs38.core_arithmetic_eq_lem_114 : CombinatoricsGraphNs38 g M δ :=
  ⟨⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩, Equiv.refl δ, fun _ => 1,
    fun _ => one_pow _⟩

def CombinatoricsGraphNs38.trans (r s : CombinatoricsGraphNs38 g M δ) : CombinatoricsGraphNs38 g M δ :=
  ⟨⟨s.sub.map ∘ r.sub.map, fun b => r.sub.phase b * s.sub.phase (r.sub.map b), s.sub.surjective.comp r.sub.surjective,
    fun b => by rw [mul_pow, r.sub.combinatorics_graph_eq_lem_258, s.sub.combinatorics_graph_eq_lem_258, one_mul], fun χ h => s.sub.IsAbsExistsPred210 _ (r.sub.IsAbsExistsPred210 χ h)⟩,
    r.perm.trans s.perm, fun j => r.phase j * s.phase (r.perm j),
    fun j => by rw [mul_pow, r.combinatorics_graph_eq_lem_258, s.combinatorics_graph_eq_lem_258, one_mul]⟩

variable {Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ} {k : ℕ}

theorem CombinatoricsGraphNs38.combinatorics_graph_eq_of_matrix_lem_30 (W : Matrix (Fin g) (Fin g) ℂ) :
    (CombinatoricsGraphNs38.core_arithmetic_eq_lem_114 : CombinatoricsGraphNs38 g M δ).sub.null W = matrixDef_668 M W :=
  funext fun _ => one_mul _

theorem CombinatoricsGraphNs38.combinatorics_graph_eq_of_matrix_lem_24 (Ω : Matrix (Fin g) (Fin g) ℂ) : (CombinatoricsGraphNs38.core_arithmetic_eq_lem_114 : CombinatoricsGraphNs38 g M δ).CoreArithmeticNs3616 Φ k Ω Ω :=
  ⟨1, one_ne_zero, by rw [CombinatoricsGraphNs38.combinatorics_graph_eq_of_matrix_lem_30, one_smul], fun j => by simp [CombinatoricsGraphNs38.core_arithmetic_eq_lem_114]⟩

theorem CombinatoricsGraphNs38.matrix_eq_lem_282 : (CombinatoricsGraphNs38.core_arithmetic_eq_lem_114 : CombinatoricsGraphNs38 g M δ).CoreArithmeticNs44 Φ k :=
  ⟨fun Ω h_step_hyp_61992 => ⟨Ω, h_step_hyp_61992, CombinatoricsGraphNs38.combinatorics_graph_eq_of_matrix_lem_24 Ω⟩, fun Ω h_step_hyp_61992 => ⟨Ω, h_step_hyp_61992, CombinatoricsGraphNs38.combinatorics_graph_eq_of_matrix_lem_24 Ω⟩⟩

theorem CombinatoricsGraphNs38.CoreArithmeticNs3616.trans {r s : CombinatoricsGraphNs38 g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hr : r.CoreArithmeticNs3616 Φ k Ω W) (hs : s.CoreArithmeticNs3616 Φ k W Z) : (r.trans s).CoreArithmeticNs3616 Φ k Ω Z := by
  obtain ⟨c, c0, h₁, h₂⟩ := hr
  obtain ⟨d, d0, k₁, k₂⟩ := hs
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, fun j => ?_⟩
  · simp only [h₁, Pi.smul_apply, CoreArithmeticNs160.null, k₁, smul_eq_mul, Function.comp_apply, CombinatoricsGraphNs38.trans]
    ring
  · rw [h₂ j, mul_pow _ (Φ W _), k₂]
    simp only [CombinatoricsGraphNs38.trans, Equiv.trans_apply]
    ring

theorem core_arithmetic_exists_of_inj_sum_lem_2 (hΦ : IsAbelianHeightsExistsPred164 M Φ k) (T : CoreArithmeticNs194 (Fin g)) :
    ∃ t : CombinatoricsGraphNs38 g M δ, ∀ Ω W κ, MatrixLinearNs1282 Ω → MatrixLinearNs1282 W → T.MatrixLinearNs1850 Ω W κ → t.CoreArithmeticNs3616 Φ k Ω W := by
  obtain ⟨s, π, ζ, hζ, h⟩ := hΦ T
  exact ⟨⟨s, π, ζ, hζ⟩, fun Ω W κ h_step_hyp_61992 hW hT => ⟨κ, hT.1, (h Ω W κ h_step_hyp_61992 hW hT).1, (h Ω W κ h_step_hyp_61992 hW hT).2⟩⟩

theorem combinatorics_graph_prop_of_matrix_lem_10 (hΦ : IsAbelianHeightsExistsPred164 M Φ k) {Ω W : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω)
    (c : Relation.ReflTransGen CoreArithmeticNs2522.CoreArithmeticNs24 Ω W) : ∃ t : CombinatoricsGraphNs38 g M δ, t.CoreArithmeticNs44 Φ k ∧ t.CoreArithmeticNs3616 Φ k Ω W := by
  induction c with
  | refl => exact ⟨CombinatoricsGraphNs38.core_arithmetic_eq_lem_114, CombinatoricsGraphNs38.matrix_eq_lem_282, CombinatoricsGraphNs38.combinatorics_graph_eq_of_matrix_lem_24 _⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := CoreArithmeticNs2522.CoreArithmeticNs24.matrix_exists_lem_276 st
    obtain ⟨s, hs⟩ := core_arithmetic_exists_of_inj_sum_lem_2 hΦ T
    have key (Z) (IsConvexMeasureExistsPred82 : MatrixLinearNs1282 Z) : s.CoreArithmeticNs3616 Φ k Z (f Z) :=
      (hf Z IsConvexMeasureExistsPred82).2.2.elim fun κ hκ => hs _ _ κ IsConvexMeasureExistsPred82 (hf Z IsConvexMeasureExistsPred82).1 hκ
    refine ⟨r.trans s, ⟨fun X hX => ?_, fun Z IsConvexMeasureExistsPred82 => ?_⟩, r₂.trans (key _ (abs_eq_lem_1432 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, e.trans (key Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z IsConvexMeasureExistsPred82).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, e.trans (key Y hY)⟩

theorem matrix_linear_ne_zero_of_matrix_lem {t t' : CombinatoricsGraphNs38 g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (ht : t.CoreArithmeticNs3616 Φ k Ω W)
    (ht' : t'.CoreArithmeticNs3616 Φ k Ω Z) (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ t.sub.null W = c • t'.sub.null Z ∧
      t.value_2 Φ n W = c ^ (4 * k) • t'.value_2 Φ n Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := ht
  obtain ⟨d, hd, k₁, k₂⟩ := ht'
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, funext fun j => ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · have e := (h₂ j).symm.trans (k₂ j)
    have c0 : c ^ (4 * k) ≠ 0 := pow_ne_zero _ hc
    simp only [CombinatoricsGraphNs38.value_2, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ c0
    calc c ^ (4 * k) * (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4
        = (n : ℂ) ^ 4 * (c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4) := by ring
      _ = (n : ℂ) ^ 4 * (d ^ (4 * k) * (t'.phase j * Φ Z (t'.perm j)) ^ 4) := by rw [e]
      _ = c ^ (4 * k) * ((c⁻¹ * d) ^ (4 * k) * (t'.phase j * ((n : ℂ) * Φ Z (t'.perm j))) ^ 4) := by
        rw [mul_pow c⁻¹, inv_pow]
        field_simp

private theorem norm_eq_lem_56 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (b c : MatrixLinearNs1568 (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖coreArithmeticDef_2526 c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.combinatorics_graph_eq_lem_258 b) (by positivity), norm_eq_one_of_pow_eq_one (abs_ne_zero_lem_282 c) (by positivity)⟩

private theorem norm_eq_of_matrix_lem_30 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω)
    (b : MatrixLinearNs1568 (Fin g) M) : ‖s.null Ω b‖ = ‖CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 (s.map b))‖ := by
  rw [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 h.1, norm_mul, norm_mul, (norm_eq_lem_56 hM s b b).1,
    (norm_eq_lem_56 hM s b _).2, one_mul, one_mul]

private theorem core_arithmetic_ne_zero_lem_370 (hM : M ≠ 0) (b : MatrixLinearNs1568 (Fin g) M) : IsOfFinOrder (coreArithmeticDef_2526 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, abs_ne_zero_lem_282 b⟩

private theorem combinatorics_graph_prop_lem_1488 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (b : MatrixLinearNs1568 (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.combinatorics_graph_eq_lem_258 b⟩

private theorem card_abs_ne_zero_lem_2 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem abs_exists_lem_484 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (b : MatrixLinearNs1568 (Fin g) M) :
    CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (2 * g + 2) fun ξ => s.null (matrixSumDef M ξ) b :=
  (((combinatorics_graph_eq_lem_328 g M (s.map b) none).combinatorics_graph_eq_lem_8 (core_arithmetic_ne_zero_lem_370 hM (s.map b))).combinatorics_graph_eq_lem_8
    (combinatorics_graph_prop_lem_1488 hM s b)).congr fun ξ hξ => by
      rw [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 hξ.1, matrix_linear_eq_lem_10374 hξ.1, Option.elim_none, one_mul]

private theorem norm_le_lem_264 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : MatrixLinearNs242 (1 / (4 * (g + 1).factorial : ℕ)) (matrixSumDef M ξ)) (b : MatrixLinearNs1568 (Fin g) M) :
    ‖s.null (matrixSumDef M ξ) b‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := by
  have MatrixLinearNs1918 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.sumDef_8 (by positivity)
  generalize matrixSumDef M ξ = Ω at h k ⊢
  rw [norm_eq_of_matrix_lem_30 hM _ k, ← core_arithmetic_eq_lem_7624 k.1]
  exact (norm_le_lem_460 MatrixLinearNs1918 h _ _).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])

private theorem matrix_norm_ne_zero_lem (hM : M ≠ 0) (t : CombinatoricsGraphNs38 g M δ) (j : δ) : ‖t.phase j‖ = 1 :=
  norm_eq_one_of_pow_eq_one (t.combinatorics_graph_eq_lem_258 j) (by positivity)

private theorem norm_eq_of_matrix_lem_4 (hM : M ≠ 0) (t : CombinatoricsGraphNs38 g M δ) (n : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) :
    ‖t.value_2 Φ n W j‖ = ‖(n : ℂ) * Φ W (t.perm j)‖ ^ 4 := by
  rw [CombinatoricsGraphNs38.value_2, norm_pow, norm_mul (t.phase j), matrix_norm_ne_zero_lem hM, one_mul]

private theorem abs_eq_lem_94 [Fintype δ] {n A : ℕ} (hM : M ≠ 0) (hs : NormAbsStruct M Φ n A) (t : CombinatoricsGraphNs38 g M δ)
    (j : δ) : CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (4 * (A + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      t.value_2 Φ n (matrixSumDef M ξ) j :=
  ((hs.combinatorics_graph_exists_lem_66 (t.perm j)).combinatorics_graph_eq_lem_8
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, t.combinatorics_graph_eq_lem_258 j⟩)).pow 4

private theorem card_le_lem_416 [Fintype δ] (hM : M ≠ 0) (p : CombinatoricsGraphNs38 g M δ → Prop) :
    Finite {t // p t} ∧ Nat.card {t // p t} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) *
      (Fintype.card δ ^ Fintype.card δ * (4 * M ^ 2) ^ Fintype.card δ) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {t // p t} → (MatrixLinearNs1568 (Fin g) M → MatrixLinearNs1568 (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) × (δ → δ) ×
      (δ → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) := fun t =>
    (fun b => (t.1.sub.map b, ⟨t.1.sub.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.sub.combinatorics_graph_eq_lem_258 b)⟩),
      t.1.perm, fun j => ⟨t.1.phase j, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.combinatorics_graph_eq_lem_258 j)⟩)
  have inj : Function.Injective f := by
    rintro ⟨⟨s, π, ζ, hζ⟩, _⟩ ⟨⟨s', π', ζ', hζ'⟩, _⟩ e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hs : s = s' := CoreArithmeticNs160.ext (funext fun b => congrArg Prod.fst (congrFun e₁ b))
      (funext fun b => congrArg (·.2.1) (congrFun e₁ b))
    have hπ : π = π' := Equiv.ext (congrFun e₂)
    have hz : ζ = ζ' := funext fun j => congrArg Subtype.val (congrFun e₃ j)
    subst hs hπ hz
    rfl
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (MatrixLinearNs1568 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have r : Nat.card (Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) ≤ 4 * M ^ 2 := by
    rw [Nat.card_eq_finsetCard]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  simp only [Nat.card_prod, Nat.card_fun, e, Nat.card_eq_fintype_card (α := δ)]
  gcongr

def IsCardLePred44 (g M A : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) +
  M ^ (2 * g) + (g + 1) ^ 2 + 4 * (A + (g + 1) ^ 2) + (2 * g + 2) + M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  12 ^ (4 * (g + 1).factorial * g) + A ^ 4 + A

theorem combinatorics_graph_le_lem_1864 {G G' : ℕ → ℕ} (hG : Lift G G') (g M A : ℕ) : IsCardLePred44 g M A ≤ G' (g + M + A) := by
  have h := hG.1
  have lv : ∀ {x : ℕ}, x ≤ g + M + A → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.core_arithmetic_le_lem_262 _ _)
  have polynomial_rings_not_lem_24 : ∀ {x : ℕ}, x ≤ 1000 → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.core_arithmetic_le_lem_2840 _)
  have g2 := lv (x := g) (by omega)
  have M2 := lv (x := M) (by omega)
  have A2 := lv (x := A) (by omega)
  have core_arithmetic_eq_lem_18438 := polynomial_rings_not_lem_24 (x := 1) (by norm_num)
  have h_eq_hyp_3688 := polynomial_rings_not_lem_24 (x := 2) (by norm_num)
  have h_eq_hyp_2724 := polynomial_rings_not_lem_24 (x := 4) (by norm_num)
  have h_eq_hyp_108 := polynomial_rings_not_lem_24 (x := 12) (by norm_num)
  have tg : 2 * g ≤ G^[3] (g + M + A) := h.tensor_liouville_le_lem_8 h_eq_hyp_3688 g2
  have g1 : g + 1 ≤ G^[3] (g + M + A) := h.log_le_lem_14 g2 core_arithmetic_eq_lem_18438
  have ArtinGaloisNs2070 : M ^ 2 ≤ G^[3] (g + M + A) := h.artin_galois_le_of_nat_deg_lem M2 h_eq_hyp_3688
  have A1 : A + 1 ≤ G^[3] (g + M + A) := h.log_le_lem_14 A2 core_arithmetic_eq_lem_18438
  have MatrixLinearNs224 : A ^ 4 ≤ G^[3] (g + M + A) := h.artin_galois_le_of_nat_deg_lem A2 h_eq_hyp_2724
  have MatrixLinearNs1858 : M ^ (2 * g) ≤ G^[4] (g + M + A) := h.artin_galois_le_of_nat_deg_lem (h.up M2 (by norm_num)) tg
  have combinatoricsGraphDef_404 : 4 * M ^ 2 ≤ G^[4] (g + M + A) := h.tensor_liouville_le_lem_8 (h.up h_eq_hyp_2724 (by norm_num)) ArtinGaloisNs2070
  have subsetLogPrice : (g + 1) ^ 2 ≤ G^[4] (g + M + A) := h.artin_galois_le_of_nat_deg_lem g1 (h.up h_eq_hyp_3688 (by norm_num))
  have h_le_hyp_9392 : 2 * g + 2 ≤ G^[4] (g + M + A) := h.log_le_lem_14 tg (h.up h_eq_hyp_3688 (by norm_num))
  have convexMeasureDef_320 : (g + 1).factorial ≤ G^[4] (g + M + A) := h.core_arithmetic_le_lem_62 g1
  have IsSubmoduleIffPred42 : (A + 1) ^ A ≤ G^[4] (g + M + A) := h.artin_galois_le_of_nat_deg_lem A1 (h.up A2 (by norm_num))
  have IsMatrixLinearSubsetPred4 : (4 * M ^ 2) ^ A ≤ G^[5] (g + M + A) := h.artin_galois_le_of_nat_deg_lem combinatoricsGraphDef_404 (h.up A2 (by norm_num))
  have CoreArithmeticNs3660 : M ^ (2 * g) * (4 * M ^ 2) ≤ G^[5] (g + M + A) := h.tensor_liouville_le_lem_8 MatrixLinearNs1858 combinatoricsGraphDef_404
  have MvpolyPolyFinrankStruct26 : (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) ≤ G^[6] (g + M + A) := h.artin_galois_le_of_nat_deg_lem CoreArithmeticNs3660 (h.up MatrixLinearNs1858 (by norm_num))
  have MvpolyPolyStruct106 : (A + 1) ^ A * (4 * M ^ 2) ^ A ≤ G^[6] (g + M + A) := h.tensor_liouville_le_lem_8 (h.up IsSubmoduleIffPred42 (by norm_num)) IsMatrixLinearSubsetPred4
  have T1 := h.tensor_liouville_le_lem_8 MvpolyPolyFinrankStruct26 MvpolyPolyStruct106
  have CoreArithmeticNs3388 : A + (g + 1) ^ 2 ≤ G^[5] (g + M + A) := h.log_le_lem_14 (h.up A2 (by norm_num)) subsetLogPrice
  have PolynomialRingsNs736 : 4 * (A + (g + 1) ^ 2) ≤ G^[6] (g + M + A) := h.tensor_liouville_le_lem_8 (h.up h_eq_hyp_2724 (by norm_num)) CoreArithmeticNs3388
  have CoreArithmeticNs1920 : M ^ 2 * (2 * g + 2) ≤ G^[5] (g + M + A) := h.tensor_liouville_le_lem_8 (h.up ArtinGaloisNs2070 (by norm_num)) h_le_hyp_9392
  have artin_galois_prop_of_ideal_lem_22 : 4 * (g + 1).factorial ≤ G^[5] (g + M + A) := h.tensor_liouville_le_lem_8 (h.up h_eq_hyp_2724 (by norm_num)) convexMeasureDef_320
  have MatrixLinearNs2380 : M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) ≤ G^[6] (g + M + A) := h.tensor_liouville_le_lem_8 CoreArithmeticNs1920 artin_galois_prop_of_ideal_lem_22
  have fg : 4 * (g + 1).factorial * g ≤ G^[6] (g + M + A) := h.tensor_liouville_le_lem_8 artin_galois_prop_of_ideal_lem_22 (h.up g2 (by norm_num))
  have MatrixLinearNs1292 : 12 ^ (4 * (g + 1).factorial * g) ≤ G^[7] (g + M + A) := h.artin_galois_le_of_nat_deg_lem (h.up h_eq_hyp_108 (by norm_num)) fg
  have s2 := h.log_le_lem_14 T1 (h.up MatrixLinearNs1858 (by norm_num))
  have witt_subspace_eq_lem_2272 := h.log_le_lem_14 s2 (h.up subsetLogPrice (by norm_num))
  have witt_subspace_eq_lem_3180 := h.log_le_lem_14 witt_subspace_eq_lem_2272 (h.up PolynomialRingsNs736 (by norm_num))
  have witt_subspace_le_lem_560 := h.log_le_lem_14 witt_subspace_eq_lem_3180 (h.up h_le_hyp_9392 (by norm_num))
  have core_arithmetic_eq_lem_5898 := h.log_le_lem_14 witt_subspace_le_lem_560 (h.up MatrixLinearNs2380 (by norm_num))
  have val_mem_lem_44 := h.log_le_lem_14 core_arithmetic_eq_lem_5898 (h.up MatrixLinearNs1292 (by norm_num))
  have h_eq_hyp_2210 := h.log_le_lem_14 val_mem_lem_44 (h.up MatrixLinearNs224 (by norm_num))
  have h_eq_hyp_860 := h.log_le_lem_14 h_eq_hyp_2210 (h.up A2 (by norm_num))
  exact hG.le h_eq_hyp_860 (by norm_num)

end CombinatoricsGraphNs492

open CombinatoricsGraphNs492 in
theorem combinatorics_graph_ne_zero_lem_332 : CombinatoricsGraphNs492 := by
  intro G G' hG g M k n A δ _ Φ hL _ _ hΦ hs
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  have hD := combinatorics_graph_le_lem_1864 hG g M A
  generalize G' (g + M + A) = D at hD ⊢
  unfold IsCardLePred44 at hD
  generalize hT : 12 ^ (4 * (g + 1).factorial * g) = T at hD
  obtain ⟨fin, card⟩ := card_le_lem_416 (g := g) (M := M) (δ := δ) hM (CombinatoricsGraphNs38.CoreArithmeticNs44 Φ k)
  let := Fintype.ofFinite {t : CombinatoricsGraphNs38 g M δ // t.CoreArithmeticNs44 Φ k}
  have MatrixLinearNs1918 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs10 Ω → MatrixLinearNs242 (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (matrix_abs_prop_lem g).val_fld_1818
  have one : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (by have := Nat.one_le_pow 2 (g + 1) (Nat.succ_pos g); omega)
  have h_le_hyp_6116 : ((12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ D := Nat.cast_le.2 (by rw [hT]; omega)
  have combinatorics_graph_le_lem_1372 : (A : ℝ) ^ 4 ≤ D := by exact_mod_cast (show A ^ 4 ≤ D by omega)
  have unit : ∀ B, CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} B fun ξ => sumDef_510 (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 :=
    fun B => ((CombinatoricsGraphNs868.const IsOfFinOrder.one).congr fun ξ _ => by simp [sumDef_510]).mono B.zero_le
  have zmodMatrixZmodDef_10 : ∀ (t : CombinatoricsGraphNs38 g M δ) {ξ : Sym2 (Fin g) → ℂ},
      MatrixLinearNs242 (1 / (4 * (g + 1).factorial : ℕ)) (matrixSumDef M ξ) → ∀ j, ‖t.value_2 Φ n (matrixSumDef M ξ) j‖ ≤ D :=
    fun t ξ h j => (norm_eq_of_matrix_lem_4 hM t n _ j).trans_le ((pow_le_pow_left₀ (norm_nonneg _)
      (hs.norm_le _ (h.sumDef_8 (by positivity)) h _) 4).trans combinatorics_graph_le_lem_1372)
  let X : CombinatoricsGraphNs98 (Sym2 (Fin g)) (CoreArithmeticNs3768 g M) Unit δ {t : CombinatoricsGraphNs38 g M δ // t.CoreArithmeticNs44 Φ k}
      (4 * k) 0 :=
    { domain := {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}
      reduced := {ξ | CombinatoricsGraphNs10 (matrixSumDef M ξ)}
      base := fun t ξ => t.1.sub.null (matrixSumDef M ξ)
      fibre := fun _ _ => 1
      form := fun t ξ => t.1.value_2 Φ n (matrixSumDef M ξ)
      denominator := 0
      size := fun ξ => matrixSumMatrixDef_2 (matrixSumDef M ξ)
      isOpen := cont_abs_eq_lem_4
      isPreconnected := convex_abs_eq_lem_2
      val_fld_4358 := fun ξ hξ => CombinatoricsGraphNs10.absDef_314 hξ
      abelian_heights_mem_lem_42 := fun ξ hξ t ht => matrix_linear_le_lem_154 hξ ht
      prop_fld_250 := fun t b => ⟨_, abs_exists_lem_484 hM t.1.sub b⟩
      prop_fld_386 := fun _ _ => ⟨0, unit 0⟩
      card_abs_exists_lem_10 := fun t j => ⟨_, (abs_eq_lem_94 hM hs t.1 j).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun t t' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := t'.2.1 Ω h₁
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := matrix_linear_ne_zero_of_matrix_lem h₃ k₃ n
        exact ⟨val_fld_48, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun t ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem h₁
        obtain ⟨u, k₃, k₄⟩ := combinatorics_graph_prop_of_matrix_lem_10 hΦ h₁ k₂
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := matrix_linear_ne_zero_of_matrix_lem h₃ k₄ n
        exact ⟨⟨u, k₃⟩, val_fld_48, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), D,
        {ξ | MatrixLinearNs242 (1 / (4 * (g + 1).factorial : ℕ)) (matrixSumDef M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => MatrixLinearNs242.sumDef_8 (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift MatrixLinearNs1918 hB ht,
        fun t ξ hξ => ⟨fun a => (norm_le_lem_264 hM t.1.sub hξ a).trans h_le_hyp_6116, fun _ => norm_one.trans_le one,
          zmodMatrixZmodDef_10 t.1 hξ⟩⟩
      lower := fun t ξ hξ => by
        obtain ⟨b, hb⟩ := CombinatoricsGraphNs10.norm_exists_lem_194 hξ hL
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        exact ⟨⟨a, hb.trans_eq (norm_eq_of_matrix_lem_30 hM _ (CombinatoricsGraphNs10.absDef_314 hξ) a).symm⟩, (), by norm_num⟩
      compact := fun r => ⟨_, compact_abs_mem_of_matrix_lem hM (compact_abs_le_lem_2 g r), fun ξ hξ => hξ.1.absDef_314,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      prop_fld_526 := fun t ξ hξ u _ v hd _ => by
        refine matrix_linear_ne_zero_lem_468 hM (CombinatoricsGraphNs10.combinatorics_graph_eq_zero_of_has_deriv_lem_2 hξ hL (matrix_linear_eq_lem_8514 v) (c := u)
          fun b => ?_)
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        have p := norm_eq_lem_56 hM t.1.sub a (t.1.sub.map a)
        have p0 : t.1.sub.phase a * coreArithmeticDef_2526 (t.1.sub.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (t.1.sub.phase a * coreArithmeticDef_2526 (t.1.sub.map a))⁻¹
        simp only [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 (matrix_linear_eq_lem_8514 _), ← mul_assoc (t.1.sub.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [matrix_lt_lem_158] using k }
  have c₂ : Fintype.card (MatrixLinearNs1568 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have cS : Nat.card {t : CombinatoricsGraphNs38 g M δ // t.CoreArithmeticNs44 Φ k} ≤
      (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) := by
    refine card.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_))
    · exact (Nat.pow_le_pow_left (by have := hs.card_le; omega) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hs.card_le)
    · exact Nat.pow_le_pow_right (by positivity) hs.card_le
  have sized : X.Sized2 D :=
    { card := ⟨(card_abs_ne_zero_lem_2 g).trans (by omega), by
        rw [show Fintype.card (CoreArithmeticNs3768 g M) = _ from c₂]; omega, by simp; omega,
        by have := hs.card_le; omega, by rw [← Nat.card_eq_fintype_card]; omega⟩
      degree := by simp [X]
      base := fun t a => (abs_exists_lem_484 hM t.1.sub a).mono (by omega)
      fibre := fun _ _ => unit _
      form := fun t j => ((abs_eq_lem_94 hM hs t.1 j).mono (by have := card_abs_ne_zero_lem_2 g; omega)).congr
        fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift MatrixLinearNs1918 (le_trans (by omega) hB) ht
        exact ⟨MatrixLinearNs242.sumDef_8 (by positivity) k, fun s => ⟨fun a => (norm_le_lem_264 hM s.1.sub k a).trans h_le_hyp_6116,
          fun _ => norm_one.trans_le one, zmodMatrixZmodDef_10 s.1 k⟩⟩ }
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    fun r hr => ?_, fun _ _ => rfl, rfl, ⟨CombinatoricsGraphNs38.core_arithmetic_eq_lem_114, CombinatoricsGraphNs38.matrix_eq_lem_282⟩, fun Ω h_step_hyp_61992 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.sub.IsAbsExistsPred210 χ hχ (core_arithmetic_eq_lem_118 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_eq_of_matrix_lem_30 hM _ (CombinatoricsGraphNs10.absDef_314 hξ) _).trans_le (CombinatoricsGraphNs10.exp_norm_le_lem_34 hξ ha)⟩
  · obtain ⟨c, c0, hc⟩ := hr
    refine ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩
    obtain ⟨j, hj⟩ := hc _ hξ
    refine ⟨t.1.perm.symm j, ?_⟩
    change _ * Real.exp (-(_ * matrixSumMatrixDef_2 (matrixSumDef M ξ))) ≤ ‖t.1.value_2 Φ n (matrixSumDef M ξ) (t.1.perm.symm j)‖
    rw [norm_eq_of_matrix_lem_4 hM, Equiv.apply_symm_apply, norm_mul, Complex.norm_natCast]
    have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hs.pos
    calc c ^ 4 * Real.exp (-(4 * r * matrixSumMatrixDef_2 (matrixSumDef M ξ)))
        = (c * Real.exp (-(r * matrixSumMatrixDef_2 (matrixSumDef M ξ)))) ^ 4 := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
      _ ≤ ‖Φ (matrixSumDef M ξ) j‖ ^ 4 := pow_le_pow_left₀ (by positivity) hj 4
      _ ≤ (n * ‖Φ (matrixSumDef M ξ) j‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) n1) 4
  · obtain ⟨ξ, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM h_step_hyp_61992.1
    exact ⟨ξ, h_step_hyp_61992, CombinatoricsGraphNs38.combinatorics_graph_eq_of_matrix_lem_30 _, funext fun j => by simp [X, CombinatoricsGraphNs38.value_2, CombinatoricsGraphNs38.core_arithmetic_eq_lem_114]⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
