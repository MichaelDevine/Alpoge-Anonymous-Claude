module
public import Proofs.WittSubspace.WittSubspaceNs60Specialize
public import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticLe
public import Proofs.ArtinGalois.Arithmetic2ArtinGaloisLe
public import Proofs.MatrixLinear.Arithmetic2CoeffNatDeg
public import Proofs.MatrixLinear.Arithmetic2DetCardLe
public import Proofs.MatrixLinear.Arithmetic2LogLe1348

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60.WittSubspaceLawsNs8
open NumberField Module
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

theorem witt_subspace_le_lem_752 : PolyFinrankStruct :=
  core_arithmetic_le_lem_676 artin_galois_eq_lem_1814 matrix_linear_eq_lem_6068 mvpoly_poly_ne_zero_lem_194 matrix_linear_le_lem_2360

theorem log_le_lem_1324 (n : ℤ) : 0 ≤ artinGaloisDef n := Real.log_nonneg (le_max_left _ _)

theorem exp_abs_le_lem_24 (n : ℤ) : |(n : ℝ)| ≤ Real.exp (artinGaloisDef n) := by
  unfold artinGaloisDef
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem log_abs_le_lem_16 {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : artinGaloisDef m ≤ artinGaloisDef n := by
  unfold artinGaloisDef
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le_max le_rfl h)

theorem log_le_of_abs_lem_24 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : artinGaloisDef n ≤ Real.log B := by
  unfold artinGaloisDef
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem log_abs_le_lem_66 (m n : ℤ) : artinGaloisDef (m * n) ≤ artinGaloisDef m + artinGaloisDef n := by
  unfold artinGaloisDef
  rw [← Real.log_mul (lt_max_of_lt_left one_pos).ne' (lt_max_of_lt_left one_pos).ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (zero_le_one.trans (le_max_left _ _)))

theorem log_abs_eq_lem_2 {w : ℕ} (hw : 1 ≤ w) : artinGaloisDef (w : ℤ) = Real.log w := by
  unfold artinGaloisDef
  have : (1 : ℝ) ≤ w := by exact_mod_cast hw
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right this]

section Laws
variable (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {F : Type} [Field F] [NumberField F]
include witt_subspace_eq_of_mvpoly_poly_lem_350

theorem discr_abs_le_lem_18 : 1 ≤ discrLogAbsDef_6 F := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1

theorem polynomial_rings_le_lem_316 (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x y).1

theorem witt_subspace_le_lem_850 (x y : 𝓞 F) : logHeightFinrankDef_2 (x + y) ≤ max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) + 1 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x y).2.1

theorem combinatorics_graph_eq_lem_1380 (x : 𝓞 F) : logHeightFinrankDef_2 (-x) = logHeightFinrankDef_2 x := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.1

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.2.1

theorem finrank_le_lem_92 (x : 𝓞 F) {y : 𝓞 F} (hy : y ≠ 0) :
    logHeightFinrankDef_2 x ≤ logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * logHeightFinrankDef_2 y :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x y).2.2.2.2.1 hy

theorem inf_place_exp_le_lem_8 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    logHeightFinrankDef_2 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem combinatorics_graph_eq_lem_2140 (n : ℤ) : logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem log_height_eq_zero_lem_14 : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  have h := combinatorics_graph_eq_lem_2140 witt_subspace_eq_of_mvpoly_poly_lem_350 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  simp [artinGaloisDef]

theorem witt_subspace_eq_zero_lem_246 : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  have h := combinatorics_graph_eq_lem_2140 witt_subspace_eq_of_mvpoly_poly_lem_350 (F := F) 1
  rw [Int.cast_one] at h
  rw [h]
  simp [artinGaloisDef]

theorem abs_le_lem_486 (x : 𝓞 F) (n : ℕ) : logHeightFinrankDef_2 (x ^ n) ≤ n * logHeightFinrankDef_2 x := by
  induction n with
  | zero => simp [witt_subspace_eq_zero_lem_246 witt_subspace_eq_of_mvpoly_poly_lem_350]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [polynomial_rings_le_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 (x ^ n) x]

theorem witt_subspace_le_lem_138 (n : ℤ) (x : 𝓞 F) : logHeightFinrankDef_2 (n • x) ≤ artinGaloisDef n + logHeightFinrankDef_2 x := by
  rw [zsmul_eq_mul, ← combinatorics_graph_eq_lem_2140 witt_subspace_eq_of_mvpoly_poly_lem_350 (F := F)]
  exact polynomial_rings_le_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _

theorem card_sum_le_lem_26 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, logHeightFinrankDef_2 (g i) ≤ B) : logHeightFinrankDef_2 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_height_eq_zero_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350 (F := F), hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := witt_subspace_le_lem_850 witt_subspace_eq_of_mvpoly_poly_lem_350 (g a) (∑ i ∈ s, g i)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (logHeightFinrankDef_2 (g a)) (logHeightFinrankDef_2 (∑ i ∈ s, g i)) ≤ B + s.card := max_le (by linarith) h2
    push_cast
    linarith

end Laws

theorem witt_subspace_eq_lem_2510 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) : IsFinrankExistsPred36 := by
  intro d
  refine ⟨2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d, ?_⟩
  intro F _ _ hd x m hm
  obtain ⟨θ, f, Δ, co, hT⟩ := witt_subspace_le_lem_752 F d hd
  have hD : 1 ≤ discrLogAbsDef_6 F := discr_abs_le_lem_18 witt_subspace_eq_of_mvpoly_poly_lem_350
  have hK : logHeightFinrankDef_2 θ ≤ (primitiveElementConstant d : ℝ) * discrLogAbsDef_6 F := hT.hθ
  have hΔ : artinGaloisDef Δ ≤ (primitiveElementConstant d : ℝ) * discrLogAbsDef_6 F := hT.prop_fld_2086
  have h_ne_zero_hyp_1882 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) - ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have h_le_hyp_10234 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := finrank_le_lem_92 witt_subspace_eq_of_mvpoly_poly_lem_350 y h_le_hyp_10234
  rw [hd, combinatorics_graph_eq_lem_2140 witt_subspace_eq_of_mvpoly_poly_lem_350] at h1
  have h_abs_hyp_36 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      logHeightFinrankDef_2 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ artinGaloisDef Δ + artinGaloisDef m + d * logHeightFinrankDef_2 θ := by
    intro a _
    have r1 := witt_subspace_le_lem_138 witt_subspace_eq_of_mvpoly_poly_lem_350 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : artinGaloisDef (co x a % (Δ * m)) ≤ artinGaloisDef (Δ * m) := by
      apply log_abs_le_lem_16
      have hn := Int.emod_nonneg (co x a) h_ne_zero_hyp_1882
      have hl := Int.emod_lt (co x a) h_ne_zero_hyp_1882
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have matrix_linear_le_lem_238 := log_abs_le_lem_66 Δ m
    have matrix_linear_le_lem_1950 := abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 θ a
    have val_fld_864 : (a : ℝ) * logHeightFinrankDef_2 θ ≤ d * logHeightFinrankDef_2 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 θ)
    linarith
  have hB : 0 ≤ artinGaloisDef Δ + artinGaloisDef m + d * logHeightFinrankDef_2 θ := by
    have := log_le_lem_1324 Δ; have := log_le_lem_1324 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 θ)
    linarith
  have h2 := card_sum_le_lem_26 witt_subspace_eq_of_mvpoly_poly_lem_350 Finset.univ _ hB h_abs_hyp_36
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have core_arithmetic_eq_lem_3242 : ((d : ℝ) - 1) * artinGaloisDef Δ ≤ d * artinGaloisDef Δ := by nlinarith [log_le_lem_1324 Δ]
  have h_det_mem_hyp : (d : ℝ) * artinGaloisDef Δ ≤ d * ((primitiveElementConstant d : ℝ) * discrLogAbsDef_6 F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_le_hyp_10174 : (d : ℝ) * logHeightFinrankDef_2 θ ≤ d * ((primitiveElementConstant d : ℝ) * discrLogAbsDef_6 F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_le_hyp_12744 : (d : ℝ) ≤ d * discrLogAbsDef_6 F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

end Arithmetic2.V.WittSubspaceNs60.WittSubspaceLawsNs8
