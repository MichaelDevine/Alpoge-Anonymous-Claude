import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.MatrixLinear.PureShimuraAbsLe2318
import Proofs.MatrixLinear.ZSumZmodEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1450
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974)
open MatrixLinearNs790 (matrixMatrixDef_106)
variable {n : ℕ} {U V W : MatrixLinearNs1520 n} {X Y : ℕ}

theorem polynomialRingsDef_2 (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem mono (h : MatrixLinearNs1724 U X) (l : X ≤ Y) : MatrixLinearNs1724 U Y := le_trans h (Submodule.span_mono
  fun _ ⟨m, a, e, b⟩ => ⟨m, a, e, fun i => (b i).trans (Int.ofNat_le.2 l)⟩)
theorem abs_eq_lem_14 (h : MatrixLinearNs1724 U X) (k : MatrixLinearNs1724 V X) : MatrixLinearNs1724 (U ⊔ V) X :=
  sup_le (le_trans h (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_left m.1, m.2⟩))
    (le_trans k (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_right m.1, m.2⟩))
theorem propIndicator (h : MatrixLinearNs1724 U X) (k : ∀ a, submoduleDef_248 a ∈ U → (∀ i, |a i| ≤ X) → submoduleDef_248 a ∈ W) : U ≤ W :=
  le_trans h (Submodule.span_le.2 (by rintro _ ⟨m, a, rfl, b⟩; exact k a m b))
theorem IsMvpolyPolyCardExistsPred10 {f g : Fin n → ℤ} {a b : ℕ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) : |∑ i, f i * g i| ≤ (n * (a * b) : ℕ) := by
  have := MatrixLinearNs790.Z.card_abs_sum_le_lem_2 (f := f) (g := g) (a := a) (b := b) (fun i => by exact_mod_cast hf i) fun i => by exact_mod_cast hg i
  rw [Fintype.card_fin] at this
  exact_mod_cast this

def CutOutInWeight (U : MatrixLinearNs1520 n) (X : ℕ) : Prop := ∃ S : Set (IsPolynomialRingsEqPred490 n ℤ), (∀ s ∈ S, ∀ i, |s i| ≤ X) ∧ ∀ x, x ∈ U ↔ ∀ s ∈ S, x ⬝ᵥ submoduleDef_248 s = 0
theorem card_eq_lem_12 (n : ℕ) : ∃ c, ∀ (W : MatrixLinearNs1520 n) X, CutOutInWeight W X → MatrixLinearNs1724 W ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := MatrixLinearNs790.Z.matrix_linear_mem_lem_1776 (Fin n)
  refine ⟨c, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : CoreArithmeticNs1920 n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (submoduleDef_248 s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ MatrixLinearNs790.core_arithmetic_eq_of_tendsto_lem _ from fun _ => MatrixLinearNs790.Z.matrix_linear_eq_zero_of_submodule_matrix_lem_6 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (matrixMatrixDef_106 z) (submoduleDef_248 s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
def sum_eq_lem_42 (x : IsPolynomialRingsEqPred490 n ℚ) : MatrixLinearNs1520 n := LinearMap.ker (dotProductBilin ℚ ℚ x)
theorem core_arithmetic_prop_lem_2 (n : ℕ) : ∃ c, ∀ (V : MatrixLinearNs1520 n) X, MatrixLinearNs1724 V X → CutOutInWeight V ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := card_eq_lem_12 n
  refine ⟨c, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, sum_eq_lem_42 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | submoduleDef_248 a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (propIndicator (W := sum_eq_lem_42 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (submoduleDef_248 a ∈ ⨅ x ∈ V, sum_eq_lem_42 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (propIndicator (W := sum_eq_lem_42 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : PolynomialRingsNs280}
theorem matrix_iff_lem_144 (a : IsPolynomialRingsEqPred490 D.n ℤ) : ad D.L ℚ (submoduleDef_248 a) = matrixMatrixDef_106 (ad D.L ℤ a) := by
  ext p q
  simp only [ad, submoduleDef_248, matrixMatrixDef_106, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem submodule_iff_lem_46 {U V : MatrixLinearNs1520 D.n} {z : IsPolynomialRingsEqPred490 D.n ℚ} : z ∈ matrixLinearDef_916 D U V ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z ∈ V := by
  simp only [matrixLinearDef_916, Submodule.mem_iInf]; rfl
theorem abs_le_lem_488 (D : PolynomialRingsNs280) : ∃ C : ℕ, ∀ (a : IsPolynomialRingsEqPred490 D.n ℤ) (X : ℕ), (∀ i, |a i| ≤ X) → ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  obtain ⟨C, h⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => (D.L.c p.1 p.2.1 p.2.2).natAbs
  refine ⟨C, fun a X b i j => ?_⟩
  rw [ad, Matrix.sum_apply]
  exact IsMvpolyPolyCardExistsPred10 b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h (l, i, j)))

theorem den (D : PolynomialRingsNs280) : ∃ C c : ℕ, ∀ U X y, MatrixLinearNs1724 U X → D.ArtinGaloisNs1668 U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ^ 2, D.SchemesCurvesNs30 U N := by
  obtain ⟨C, hC⟩ := abs_le_lem_488 D
  obtain ⟨c, H⟩ := MatrixLinearNs790.Z.matrix_linear_mem_lem_1776 (Fin D.n)
  refine ⟨C, c, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨MatrixLinearNs996, d⟩, b⟩ := (H (U.map (matrixDef_478 D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (propIndicator h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, matrix_iff_lem_144 a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [WittSubspaceNs26.matrix_linear_eq_zero_lem_812 o m fun a q => (matrix_linear_eq_lem_12614 _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have linear_recurrence_eq_lem_476 : ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (det_ne_zero_lem_14 (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos MatrixLinearNs996 (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 linear_recurrence_eq_lem_476)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : submoduleDef_248 (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = matrixMatrixDef_106 (matrix_linear_mem_lem_2370 D.L ℤ) *ᵥ w := funext fun i => by
    have := matrix_linear_eq_lem_12614 (L := D.L) (submoduleDef_248 (Pi.single i 1)) w
    rw [matrix_iff_lem_144, matrix_linear_eq_lem_13338 w, e, MatrixLinearNs790.Z.submodule_matrix_eq_zero_lem, show submoduleDef_248 (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [submoduleDef_248, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : submoduleDef_248 (((matrix_linear_mem_lem_2370 D.L ℤ).det • (matrix_linear_mem_lem_2370 D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (matrix_linear_mem_lem_2370 D.L ℤ).det (matrix_linear_mem_lem_2370 D.L ℤ).adjugate (matrix_linear_mem_lem_2370 D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [matrix_linear_eq_of_matrix_lem_974, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← matrix_iff_lem_144, ← e, matrix_linear_eq_lem_13338, ← map_smul, ← map_sub, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_12614] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]

open Polynomial in
theorem matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296 := fun D => by
  obtain ⟨a, ha⟩ := card_eq_lem_12 D.n
  obtain ⟨b, hb⟩ := core_arithmetic_prop_lem_2 D.n
  obtain ⟨e, he⟩ := abs_le_lem_488 D
  obtain ⟨f, g, hd⟩ := den D
  obtain ⟨c, H⟩ := polynomialRingsDef_2 ((C D.n * (Polynomial.X * C f) + 2) ^ g * C ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ^ 2) + ((Polynomial.X + 2) ^ b + 2) ^ a +
    (C D.n * ((Polynomial.X + 2) ^ b * (C D.n * (Polynomial.X * C e))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | submoduleDef_248 a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact IsMvpolyPolyCardExistsPred10 (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ submoduleDef_248 (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (submoduleDef_248 a) *ᵥ z) ⬝ᵥ submoduleDef_248 s := fun s a => by
      rw [← mulVec_transpose, matrix_linear_eq_of_matrix_lem_974, dotProduct_mulVec, ← mulVec_transpose, matrix_iff_lem_144]
      rfl
    simp only [submodule_iff_lem_46, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [matrix_eq_lem_1910]
    exact neg_mem (propIndicator (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, matrix_eq_lem_1910]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)

end PureShimura.MatrixLinearNs806.MatrixLinearNs1450
