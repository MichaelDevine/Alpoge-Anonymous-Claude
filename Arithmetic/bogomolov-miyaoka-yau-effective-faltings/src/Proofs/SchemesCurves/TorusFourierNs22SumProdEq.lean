import Mathlib.Topology.UniformSpace.Uniformizable
import Proofs.ComplexAnalytic.TorusFourierNs22ComplexAnalyticEq

namespace ExplicitBounds.TorusFourierNs22

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}
section

theorem sum_prod_eq_of_norm_lem_4 {Z : Type} (R : ℕ) (f : Fin R → Z → ℂ) (h : ∀ i, Summable fun l =>
    ‖f i l‖) :
    (Summable fun L : Fin R → Z => ‖∏ i, f i (L i)‖) ∧
      ∑' L : Fin R → Z, ∏ i, f i (L i) = ∏ i, ∑' l, f i l := by
  induction R with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ R ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    have e : ∀ t : Z × (Fin R → Z), ∏ i, f i (Fin.consEquiv (fun _ => Z) t i) =
        f 0 t.1 * ∏ i : Fin R, f i.succ (t.2 i) := fun t => Fin.prod_univ_succ _
    constructor
    · refine (Fin.consEquiv fun _ => Z).summable_iff.1 ?_
      simp only [Function.comp_def, e]
      exact Summable.mul_norm (f := f 0) (g := fun L : Fin R → Z => ∏ i : Fin R, f i.succ (L i))
        (h 0) a
    · rw [← (Fin.consEquiv fun _ => Z).tsum_eq, Fin.prod_univ_succ, ← b]
      simp only [e]
      exact (tsum_mul_tsum_of_summable_norm (f := f 0)
        (g := fun L : Fin R → Z => ∏ i : Fin R, f i.succ (L i)) (h 0) a).symm

def hasSumSumProdDef (Ω : Matrix n n ℂ) (m y x : n → ℂ) : ℂ := m ⬝ᵥ Ω *ᵥ m + 2 * m ⬝ᵥ y - x ⬝ᵥ y

theorem has_sum_sum_prod_eq_lem_2 (h : ComplexAnalyticNs12 Ω) {R : ℕ} (a : Fin R → WittSubspaceStruct296 n) :
    HasSum (fun L : Fin R → n → ℤ =>
    wittSubspaceDef_304 (∑ i, hasSumSumProdDef Ω ((fun j => (L i j : ℂ)) + fun j => ((a i).1 j : ℂ)) (fun j =>
      (a i).2 j)
      fun j => (a i).1 j)) (∏ i, matrixDef_518 Ω (wittSubspaceDef_998 (a i))) := by
  obtain ⟨c, c0, hc⟩ := abs_sum_le_of_matrix_lem_2 h.2
  obtain ⟨s, e⟩ :=
    sum_prod_eq_of_norm_lem_4 R (fun i (l : n → ℤ) =>
    wittSubspaceDef_304 (matrixDef_856 (wittSubspaceDef_998 (a i)).1 ⬝ᵥ matrixDef_640 Ω (wittSubspaceDef_998 (a i))) *
    wittSubspaceDef_304 ((fun j => (l j : ℂ)) ⬝ᵥ (Ω *ᵥ (fun j => (l j : ℂ)) + 2 • matrixDef_640 Ω
      (wittSubspaceDef_998 (a i))))) fun i => by
      simp only [norm_mul]
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_prod_le_of_mvpoly_poly_lem (half_pos c0)
        (fun x => by simpa [mul_div_cancel₀] using hc x) (fun i j => by
          simpa using (half_pos c0).le)
        fun j => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ j))
        (exp_abs_sum_eq_lem_6.mul_left _)).mul_left _
  simp only [tsum_mul_left] at e
  have := s.of_norm.hasSum
  rw [e] at this
  refine this.congr_fun fun L => ?_
  rw [sum_prod_mem_lem_238]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← matrix_linear_eq_lem_13108]
  congr 1
  have e1 : matrixDef_856 (wittSubspaceDef_998 (a i)).1 = fun j => ((a i).1 j : ℂ) := by
    funext j; simp [matrixDef_856, wittSubspaceDef_998]
  have e2 : matrixDef_856 (wittSubspaceDef_998 (a i)).2 = fun j => ((a i).2 j : ℂ) := by
    funext j; simp [matrixDef_856, wittSubspaceDef_998]
  rw [hasSumSumProdDef, matrixDef_640, e1, e2]
  generalize (fun j => ((a i).1 j : ℂ)) = x
  generalize (fun j => ((a i).2 j : ℂ)) = y
  generalize (fun j => (L i j : ℂ)) = l
  have : x ⬝ᵥ Ω *ᵥ l = l ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, two_smul, this]
  ring

omit [DecidableEq n] in
theorem sum_eq_lem_412 {r : ℕ} (hr : r ≠ 0) (M : (n → ℂ) →ₗ[ℂ] n →
    ℂ) (u v : Fin (2 * r) → n → ℂ) :
    ∑ i, (u i - (r : ℂ)⁻¹ • ∑ j, u j) ⬝ᵥ M (v i - (r : ℂ)⁻¹ • ∑ j, v j) = ∑ i, u i ⬝ᵥ M (v i) := by
  have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  simp only [map_sub, map_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    Finset.sum_sub_distrib, smul_eq_mul, ← Finset.mul_sum, Finset.sum_const]
  simp only [← sum_dotProduct, ← dotProduct_sum, ← map_sum, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [DecidableEq n] in
theorem sum_eq_lem_218 {r : ℕ} (hr : r ≠ 0) (m y x : Fin (2 * r) → n → ℂ) :
    ∑ i, hasSumSumProdDef Ω (m i - (r : ℂ)⁻¹ • ∑ j, m j) (y i - (r : ℂ)⁻¹ • ∑ j, y j)
      (x i - (r : ℂ)⁻¹ • ∑ j, x j) = ∑ i, hasSumSumProdDef Ω (m i) (y i) (x i) := by
  simp only [hasSumSumProdDef, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact congrArg₂ _ (congrArg₂ _ (sum_eq_lem_412 hr Ω.mulVecLin m m)
    (congrArg _ (sum_eq_lem_412 hr .id m y)))
    (sum_eq_lem_412 hr .id x y)

theorem card_sum_dvd_lem_2 {r : ℕ} (hr : r ≠ 0) (w : n → ℤ) :
    ∑ b : n → Fin r, wittSubspaceDef_304 (∑ j, 2 * (w j : ℂ) / r * (b j : ℕ)) =
      if ∀ j, (r : ℤ) ∣ w j then (r : ℂ) ^ Fintype.card n else 0 := by
  have abelianHeightsDef_526 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have tensorPower : ∀ (t : ℂ) (k : ℕ), wittSubspaceDef_304 (t * k) = wittSubspaceDef_304 t ^ k := fun t k => by
    rw [wittSubspaceDef_304, wittSubspaceDef_304, ← Complex.exp_nat_mul]; congr 1; ring
  simp only [sum_prod_mem_lem_238, tensorPower]
  rw [← Fintype.prod_sum fun j (k : Fin r) => wittSubspaceDef_304 (2 * (w j : ℂ) / r) ^ (k : ℕ)]
  split_ifs with H
  · rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨u, hu⟩ := H j
    rw [hu, show 2 * ((r * u : ℤ) : ℂ) / r = 2 * u by push_cast; field_simp, sum_prod_mem_lem_124]
    simp
  · obtain ⟨j, hj⟩ := not_forall.1 H
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => wittSubspaceDef_304 (2 * (w j : ℂ) / r) ^ k), geom_sum_eq, ← tensorPower,
      div_mul_cancel₀ _ abelianHeightsDef_526, sum_prod_mem_lem_124, sub_self, zero_div]
    intro e
    obtain ⟨u, hu⟩ := Complex.exp_eq_one_iff.1 e
    refine hj ⟨u, Int.cast_injective (α := ℂ) ?_⟩
    have p0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp at hu
    linear_combination hu

end

theorem schemes_curves_eq_lem_1198 (h : ComplexAnalyticNs12 Ω) {r : ℕ} (hr : r ≠ 0) :
    ArtinGaloisNs1016 r (fun t => wittSubspaceDef_304 t) fun a => matrixDef_518 Ω (wittSubspaceDef_998 a) := by
  have := NeZero.mk hr
  have abelianHeightsDef_526 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  refine ⟨fun s t => by rw [Rat.cast_add, matrix_linear_eq_lem_13108], by simpa using matrix_linear_eq_lem_10804 1,
    fun a => ?_, fun a l hl => ?_, 0, fun a => ?_⟩
  · rw [← complex_analytic_eq_lem_130]
    congr 1
    ext <;> simp [wittSubspaceDef_998]
  · choose k₁ h₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 (hl.1 i trivial)
    choose k₂ h₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 (hl.2 i trivial)
    obtain rfl : l = (fun i => (k₁ i : ℚ), fun i => (k₂ i : ℚ)) := by
      ext i
      · simpa using (h₁ i).symm
      · simpa using (h₂ i).symm
    have := congrFun (h.complex_analytic_eq_lem_76 (k₁, k₂)) (wittSubspaceDef_998 a)
    rw [complex_analytic_prop_lem_48, ← matrix_linear_eq_lem_10804, Pi.smul_apply, smul_eq_mul,
      ← eq_inv_mul_iff_mul_eq₀ (matrix_linear_ne_zero_lem_250 _),
      ← mul_assoc, wittSubspaceDef_304, ← Complex.exp_neg, wittSubspaceDef_304, ← Complex.exp_add] at this
    refine (congrArg _ (by ext <;> simp [wittSubspaceDef_998, wittSubspaceDef_170])).trans (this.trans ?_)
    rw [wittSubspaceDef_304]
    congr 2
    simp [wittSubspaceDef_194, wittSubspaceDef_82, wittSubspaceDef_998, wittSubspaceDef_170, dotProduct, mul_comm]
    ring
  let x : Fin (2 * r) → n → ℂ := fun i j => (a i).1 j
  let y : Fin (2 * r) → n → ℂ := fun i j => (a i).2 j
  let G : (Fin (2 * r) → n → ℂ) → ℂ := fun d => wittSubspaceDef_304 (∑ i, hasSumSumProdDef Ω (d i + x i) (y i) (x i))
  let c : (n → ℤ) → n → ℂ := fun l j => l j
  have cs : ∀ L : Fin (2 * r) → n → ℤ, c (∑ i, L i) = ∑ i, c (L i) := fun L => by
    funext j
    simp [c]
  have lhs : HasSum (fun L : Fin (2 * r) → n → ℤ => G fun i => c (L i) - (r : ℂ)⁻¹ • ∑ j, c (L j))
      (∏ i, matrixDef_518 Ω (wittSubspaceDef_998 (a i - (r : ℚ)⁻¹ • ∑ j, a j))) := by
    convert has_sum_sum_prod_eq_lem_2 h fun i => a i - (r : ℚ)⁻¹ • ∑ j, a j using 2 with L
    refine congrArg wittSubspaceDef_304 ((sum_eq_lem_218 hr _ _ _).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_))
    congr 1 <;> funext j <;> simp [x, y, c, Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum]
    field_simp
    ring
  have rhs : ∀ b : CoreArithmeticStruct10 n r, HasSum (fun K : Fin (2 * r) → n → ℤ =>
      wittSubspaceDef_304 (∑ j, 2 * ((∑ i, K i j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i j => K i j + (b.1 j : ℕ) / r)
      (wittSubspaceDef_304 ((0 : CoreArithmeticStruct10 n r → ℚ) b + wittSubspaceDef_194 (wittSubspaceDef_624 b) (∑ j,
        a j) : ℚ) * ∏ i, matrixDef_518 Ω (wittSubspaceDef_998 (a i + wittSubspaceDef_624 b))) := fun b => by
    refine ((has_sum_sum_prod_eq_lem_2 h fun i => a i + wittSubspaceDef_624 b).mul_left _).congr_fun fun K =>
      ?_
    rw [← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108]
    congr 1
    simp only [hasSumSumProdDef, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have : ∀ i, ((fun j => (K i j : ℂ) + (b.1 j : ℕ) / r) + x i) =
        (fun j => (K i j : ℂ)) + fun j => (((a i + wittSubspaceDef_624 b).1 j : ℚ) : ℂ) := fun i => by
      funext j
      simp [x, wittSubspaceDef_624]
      ring
    simp only [this]
    rw [← sub_eq_zero]
    generalize (∑ i : Fin (2 * r), (_ : n → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [dotProduct, Finset.mul_sum,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 * r))))]
    simp only [wittSubspaceDef_194, wittSubspaceDef_624, x, y, dotProduct, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_apply, Pi.add_apply,
      Pi.zero_apply, zero_add, Prod.fst_add, Prod.snd_add]
    push_cast
    suffices e : ∀ A B C D E S T : n → ℂ, (∀ j, A j + B j - C j = S j - T j + D j - E j) →
      ∑ j, A j + (q + ∑ j, B j - ∑ j, C j) - (∑ j, S j - ∑ j, T j + (q + ∑ j, D j - ∑ j,
        E j)) = 0 from
      e _ _ _ _ _ _ _ fun j => by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
    intro A B C D E S T e
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => e j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
    linear_combination this
  let w : (Fin (2 * r) → n → ℤ) → n → Fin r := fun L j =>
    ⟨((-∑ i, L i j) % r).toNat, by
      have := Int.emod_lt_of_pos (-∑ i, L i j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-∑ i, L i j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  let J : (Fin (2 * r) → n → ℤ) → (n → Fin r) × (Fin (2 * r) → n → ℤ) := fun L =>
    (w L, fun i j => L i j + (-∑ i, L i j) / r)
  have h_sum_hyp_170 : ∀ L j, ∑ i, (J L).2 i j + (J L).1 j = r * ((-∑ i, L i j) / r) := fun L j => by
    simp only [J, hw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linear_combination Int.emod_add_mul_ediv (-∑ i, L i j) r
  have inj : Function.Injective J := fun L L' e => funext₂ fun i j => by
    have a := h_sum_hyp_170 L j
    rw [e, h_sum_hyp_170, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
    have := congrFun₂ (congrArg Prod.snd e) i j
    simp only [J] at this
    omega
  let F : (n → Fin r) × (Fin (2 * r) → n → ℤ) → ℂ := fun t => ∑ b : n → Fin r,
    wittSubspaceDef_304 (∑ j, 2 * ((∑ i, t.2 i j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i j => t.2 i j + (t.1 j : ℕ) / r
  have tot : HasSum F (r ^ Fintype.card n * ∏ i, matrixDef_518 Ω (wittSubspaceDef_998 (a i - (r : ℚ)⁻¹ • ∑ j,
    a j))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, card_sum_dvd_lem_2 hr]
      rw [ite_eq_right fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -∑ i, (t.2 i j - u j) = t.1 j + r * u j := fun j => by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i j => t.2 i j - u j, Prod.ext (funext fun j =>
        Fin.ext (Nat.cast_injective (R := ℤ) ?_))
        (funext₂ fun i j => ?_)⟩
      · refine (hw (fun i j => t.2 i j - u j) j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · simp only [J]
        rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add, sub_add_cancel]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, card_sum_dvd_lem_2 hr]
      rw [ite_eq_left fun j => ⟨_, h_sum_hyp_170 L j⟩]
      congr 2
      funext i j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-∑ i, L i j) r)
      rw [← hw] at this
      simp only [J, c, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

theorem ArtinGaloisNs1016.matrix_linear_prop_of_mvpoly_poly_lem {R k k' : Type} [CommRing R] [Field k] [Field k'] {f : R →+* k}
    (hf : Function.Injective f) (g : R →+* k') {r : ℕ} {e : ℚ → R} {θ : WittSubspaceStruct296 n → R} {c : k}
    (hc : c ≠ 0) (h : ArtinGaloisNs1016 r (fun t => f (e t)) fun a => c * f (θ a)) :
    ArtinGaloisNs1016 r (fun t => g (e t)) fun a => g (θ a) := by
  refine ⟨fun s t => ?_, ?_, fun a => ?_, fun a l hl => ?_, h.norm_sum_exists_of_card_lem.imp fun d hd a => ?_⟩
  · rw [← map_mul]
    exact congrArg g (hf ((h.add s t).trans (map_mul f _ _).symm))
  · rw [show e 1 = -1 from hf (h.one.trans (by simp)), map_neg, map_one]
  · exact congrArg g (hf (mul_left_cancel₀ hc (h.even a)))
  · rw [← map_mul]
    exact congrArg g (hf (mul_left_cancel₀ hc ((h.convex_measure_exists_lem_240 a l hl).trans (by rw [map_mul]; ring))))
  · have : (r : R) ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
        ∑ b, e (d b + wittSubspaceDef_194 (wittSubspaceDef_624 b) (∑ j, a j)) * ∏ i,
          θ (a i + wittSubspaceDef_624 b) :=
      hf (mul_left_cancel₀ (pow_ne_zero (2 * r) hc) (by
        have := hd a
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
        simpa only [map_mul, map_pow, map_natCast, map_prod, map_sum] using this))
    simpa only [map_mul, map_pow, map_natCast, map_prod, map_sum] using congrArg g this

end ExplicitBounds.TorusFourierNs22

section
open ExplicitBounds.AbelianVariety ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}

theorem schemes_curves_eq_of_matrix_lem_6 {k : Type} [CommRing k] (A : Matrix (Fin g) (Fin g) k)
    (u v : Fin g → k) :
    A *ᵥ u ⬝ᵥ v = u ⬝ᵥ Aᵀ *ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem sum_eq_of_matrix_lem_148 {m : ℕ} {r : ℂ} (F : Matrix (Fin g) (Fin g) ℂ)
    (A A' : Fin m → Matrix (Fin g) (Fin g) ℂ)
    (h : ∀ i u v, A i *ᵥ u ⬝ᵥ F *ᵥ v = u ⬝ᵥ F *ᵥ A' i *ᵥ v)
    (h' : ∀ v, ∑ i, A' i *ᵥ A' i *ᵥ v = (2 * r) • v) {u v : Fin m → Fin g → ℂ} {μ η : Fin g → ℂ}
    (hu : r • μ = ∑ i, A i *ᵥ u i) (core_arithmetic_eq_lem_15176 : r • η = ∑ i, A' i *ᵥ v i) :
    ∑ i, (u i - A i *ᵥ μ) ⬝ᵥ F *ᵥ (v i - A' i *ᵥ η) = ∑ i, u i ⬝ᵥ F *ᵥ v i := by
  have e₁ : ∑ i, u i ⬝ᵥ F *ᵥ A' i *ᵥ η = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [← h]
    rw [← sum_dotProduct, ← hu, smul_dotProduct, smul_eq_mul]
  have e₂ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ v i = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, ← core_arithmetic_eq_lem_15176, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have e₃ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ A' i *ᵥ η = 2 * r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, h', mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib, e₁, e₂, e₃]
  ring

noncomputable def schemesCurvesDef_718 : (Fin g → ℚ) →+ Fin g → ℂ :=
  (Rat.castHom ℂ).toAddMonoidHom.compLeft _

def schemesCurvesDef_406 : (Fin g → ℤ) →+ Fin g → ℂ := (Int.castRingHom ℂ).toAddMonoidHom.compLeft _

private theorem schemes_curves_eq_lem_228 (u : Fin g → ℚ) (i) : schemesCurvesDef_718 u i = u i := rfl

private theorem matrix_eq_lem_2096 (u : Fin g → ℤ) (i) : schemesCurvesDef_406 u i = u i := rfl

theorem schemes_curves_eq_of_matrix_lem_36 (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℚ) :
    schemesCurvesDef_718 (A.map (↑) *ᵥ u) = A.map (↑) *ᵥ schemesCurvesDef_718 u := by
  funext i
  simp [schemes_curves_eq_lem_228, mulVec, dotProduct]

theorem schemes_curves_eq_of_matrix_lem_38 (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℤ) :
    schemesCurvesDef_406 (A *ᵥ u) = A.map (↑) *ᵥ schemesCurvesDef_406 u := by
  funext i
  simp [matrix_eq_lem_2096, mulVec, dotProduct]

theorem prod_prop_of_matrix_card_lem (h : ComplexAnalyticNs12 Ω) {r m : ℕ} (hr : r ≠ 0) (S : Fin m →
    Matrix (Fin g) (Fin g) ℤ)
    (hS : ∑ i, S i * S i = (2 * r : ℤ) • 1)
    (polynomialRingsDef_124 : ∀ i, Ω * (S i).map (↑) = (S i)ᵀ.map (↑) * Ω) (a : Fin m →
      WittSubspaceStruct296 (Fin g)) (τ : WittSubspaceStruct296 (Fin g))
    (hτ : r • τ = ∑ i, matrixDef_118 (S i) (a i)) :
    r ^ Fintype.card (Fin g) * ∏ i, matrixDef_518 Ω (wittSubspaceDef_998 (a i - matrixDef_118 (S i) τ)) =
      ∑ b : CoreArithmeticStruct10 (Fin g) r, wittSubspaceDef_304 (wittSubspaceDef_194 (wittSubspaceDef_624 b) (r • τ) : ℚ) * ∏ i,
        matrixDef_518 Ω (wittSubspaceDef_998 (a i + matrixDef_118 (S i) (wittSubspaceDef_624 b))) := by
  have := NeZero.mk hr
  have abelianHeightsDef_526 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  let A : Fin m → Matrix (Fin g) (Fin g) ℂ := fun i => (S i).map (↑)
  have ArtinGaloisNs1958 : ∀ i, (S i)ᵀ.map (↑) = (A i)ᵀ := fun _ => rfl
  have coreArithmeticDef_2880 : ∑ i, A i * A i = (2 * r : ℂ) • 1 := by
    have := congrArg (Int.castRingHom ℂ).mapMatrix hS
    rw [map_sum, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ] at this
    simp only [map_mul] at this
    exact_mod_cast this
  have s₁ : ∀ v, ∑ i, A i *ᵥ A i *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, coreArithmeticDef_2880, smul_mulVec, one_mulVec]
  have s₂ : ∀ v, ∑ i, (A i)ᵀ *ᵥ (A i)ᵀ *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec, ← transpose_mul]
    rw [← sum_mulVec, ← transpose_sum, coreArithmeticDef_2880, transpose_smul, transpose_one, smul_mulVec, one_mulVec]
  have s₃ : ∀ v, ∑ i, S i *ᵥ S i *ᵥ v = (2 * r : ℤ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, hS, smul_mulVec, one_mulVec]
  have matrix_linear_eq_zero_lem_1342 : ∀ {u y x : Fin m → Fin g → ℂ} {μ η ξ : Fin g → ℂ}, (r : ℂ) • μ = ∑ i, A i *ᵥ u i →
      (r : ℂ) • η = ∑ i, (A i)ᵀ *ᵥ y i → (r : ℂ) • ξ = ∑ i, A i *ᵥ x i →
      ∑ i, hasSumSumProdDef Ω (u i - A i *ᵥ μ) (y i - (A i)ᵀ *ᵥ η) (x i - A i *ᵥ ξ) =
        ∑ i, hasSumSumProdDef Ω (u i) (y i) (x i) := fun hu hy hx => by
    have o₁ := sum_eq_of_matrix_lem_148 Ω A A (fun i u v => by
      rw [schemes_curves_eq_of_matrix_lem_6, mulVec_mulVec, mulVec_mulVec, polynomialRingsDef_124]; rfl) s₁ hu hu
    have o := fun {u μ} hu => sum_eq_of_matrix_lem_148 1 A (fun i => (A i)ᵀ) (fun i u v => by
      rw [schemes_curves_eq_of_matrix_lem_6, one_mulVec, one_mulVec]) s₂ (u := u) (μ := μ) hu hy
    simp only [one_mulVec] at o
    simp only [hasSumSumProdDef, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, o₁,
      o hu, o hx]
  let x : Fin m → Fin g → ℂ := fun i => schemesCurvesDef_718 (a i).1
  let y : Fin m → Fin g → ℂ := fun i => schemesCurvesDef_718 (a i).2
  have hx : (r : ℂ) • schemesCurvesDef_718 τ.1 = ∑ i, A i *ᵥ x i := by
    have := congrArg (fun z => schemesCurvesDef_718 z.1) hτ
    simpa only [Prod.smul_fst, Prod.fst_sum, map_nsmul, map_sum, matrixDef_118, schemes_curves_eq_of_matrix_lem_36,
      ← Nat.cast_smul_eq_nsmul ℂ] using this
  have hy : (r : ℂ) • schemesCurvesDef_718 τ.2 = ∑ i, (A i)ᵀ *ᵥ y i := by
    have := congrArg (fun z => schemesCurvesDef_718 z.2) hτ
    simp only [Prod.smul_snd, Prod.snd_sum, map_nsmul, map_sum, matrixDef_118, schemes_curves_eq_of_matrix_lem_36,
      ← Nat.cast_smul_eq_nsmul ℂ] at this
    exact this
  let G : (Fin m → Fin g → ℂ) → ℂ := fun d => wittSubspaceDef_304 (∑ i, hasSumSumProdDef Ω (d i + x i) (y i) (x i))
  let W : (Fin m → Fin g → ℤ) → Fin g → ℤ := fun L => ∑ i, S i *ᵥ L i
  have hW : ∀ L, schemesCurvesDef_406 (W L) = ∑ i, A i *ᵥ schemesCurvesDef_406 (L i) := fun L => by
    simp only [W, map_sum, schemes_curves_eq_of_matrix_lem_38, A]
  have pt : ∀ a : Fin m → WittSubspaceStruct296 (Fin g), HasSum (fun L : Fin m → Fin g → ℤ =>
      wittSubspaceDef_304 (∑ i, hasSumSumProdDef Ω (schemesCurvesDef_406 (L i) + schemesCurvesDef_718 (a i).1) (schemesCurvesDef_718 (a i).2)
        (schemesCurvesDef_718 (a i).1)))
      (∏ i, matrixDef_518 Ω (wittSubspaceDef_998 (a i))) := has_sum_sum_prod_eq_lem_2 h
  have lhs : HasSum (fun L : Fin m → Fin g → ℤ =>
      G fun i => schemesCurvesDef_406 (L i) - A i *ᵥ (r : ℂ)⁻¹ • schemesCurvesDef_406 (W L))
      (∏ i, matrixDef_518 Ω (wittSubspaceDef_998 (a i - matrixDef_118 (S i) τ))) := by
    refine (pt fun i => a i - matrixDef_118 (S i) τ).congr_fun fun L => congrArg wittSubspaceDef_304 ?_
    rw [← matrix_linear_eq_zero_lem_1342 (μ := schemesCurvesDef_718 τ.1 - (r : ℂ)⁻¹ • schemesCurvesDef_406 (W L)) ?_ hy hx]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.fst_sub, Prod.snd_sub, map_sub, matrixDef_118, schemes_curves_eq_of_matrix_lem_36,
        mulVec_sub]
      congr 1
      simp only [x, A]
      abel
    · simp only [mulVec_add, mulVec_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, s₁, ← hx,
        ← hW, smul_sub, smul_smul]
      rw [mul_inv_cancel₀ abelianHeightsDef_526, mul_assoc, mul_inv_cancel₀ abelianHeightsDef_526]
      module
  let β : (Fin g → Fin r) → Fin g → ℂ := fun b j => (b j : ℕ) / r
  have rhs : ∀ b : CoreArithmeticStruct10 (Fin g) r, HasSum (fun K : Fin m → Fin g → ℤ =>
      wittSubspaceDef_304 (∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i => schemesCurvesDef_406 (K i) + A i *ᵥ β b.1)
      (wittSubspaceDef_304 (wittSubspaceDef_194 (wittSubspaceDef_624 b) (r • τ) : ℚ) * ∏ i,
        matrixDef_518 Ω (wittSubspaceDef_998 (a i + matrixDef_118 (S i) (wittSubspaceDef_624 b)))) := fun b => by
    refine ((pt fun i => a i + matrixDef_118 (S i) (wittSubspaceDef_624 b)).mul_left
      _).congr_fun fun K => ?_
    rw [← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108]
    congr 1
    have b₁ : schemesCurvesDef_718 (wittSubspaceDef_624 b).1 = β b.1 :=
      funext fun j => by simp [schemes_curves_eq_lem_228, wittSubspaceDef_624, β]
    have b₂ : schemesCurvesDef_718 (wittSubspaceDef_624 b).2 = β b.2 :=
      funext fun j => by simp [schemes_curves_eq_lem_228, wittSubspaceDef_624, β]
    have c₁ : ∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ) =
        2 * (schemesCurvesDef_406 (W K) ⬝ᵥ β b.2 + r * β b.1 ⬝ᵥ β b.2) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, β, matrix_eq_lem_2096]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      field_simp
    have c₂ : ((wittSubspaceDef_194 (wittSubspaceDef_624 b) (r • τ) : ℚ) : ℂ) =
        r * β b.1 ⬝ᵥ schemesCurvesDef_718 τ.2 - r * schemesCurvesDef_718 τ.1 ⬝ᵥ β b.2 := by
      rw [← b₁, ← b₂]
      simp only [wittSubspaceDef_194, dotProduct, Finset.mul_sum, schemes_curves_eq_lem_228, Prod.smul_fst,
        Prod.smul_snd,
        Pi.smul_apply]
      simp only [nsmul_eq_mul]
      push_cast
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    have e₁ : ∑ i, x i ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = r * schemesCurvesDef_718 τ.1 ⬝ᵥ β b.2 := by
      simp only [← schemes_curves_eq_of_matrix_lem_6]
      rw [← sum_dotProduct, ← hx, smul_dotProduct, smul_eq_mul]
    have e₂ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ y i = r * β b.1 ⬝ᵥ schemesCurvesDef_718 τ.2 := by
      simp only [schemes_curves_eq_of_matrix_lem_6]
      rw [← dotProduct_sum, ← hy, dotProduct_smul, smul_eq_mul]
    have e₃ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = 2 * r * β b.1 ⬝ᵥ β b.2 := by
      simp only [schemes_curves_eq_of_matrix_lem_6]
      rw [← dotProduct_sum, s₂, dotProduct_smul, smul_eq_mul]
    have e₄ : ∑ i, schemesCurvesDef_406 (K i) ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = schemesCurvesDef_406 (W K) ⬝ᵥ β b.2 := by
      simp only [← schemes_curves_eq_of_matrix_lem_6]
      rw [← sum_dotProduct, ← hW]
    simp only [Prod.fst_add, Prod.snd_add, map_add, matrixDef_118, schemes_curves_eq_of_matrix_lem_36, b₁, b₂, c₁,
      c₂, ArtinGaloisNs1958]
    change _ = _ + ∑ i, hasSumSumProdDef Ω (schemesCurvesDef_406 (K i) + (x i + A i *ᵥ β b.1))
      (y i + (A i)ᵀ *ᵥ β b.2)
      (x i + A i *ᵥ β b.1)
    simp only [show ∀ i, schemesCurvesDef_406 (K i) + (x i + A i *ᵥ β b.1) = schemesCurvesDef_406
      (K i) + A i *ᵥ β b.1 + x i from
      fun i => by abel, hasSumSumProdDef, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    generalize (∑ i : Fin m, (_ : Fin g → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [add_dotProduct, dotProduct_add, ← Finset.mul_sum, Finset.sum_add_distrib,
      e₁, e₂, e₃, e₄]
    ring
  let w : (Fin m → Fin g → ℤ) → Fin g → Fin r := fun L j =>
    ⟨((-W L j) % r).toNat, by
      have := Int.emod_lt_of_pos (-W L j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-W L j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  have h_step_hyp_62816 : ∀ L v j, W (fun i => L i + S i *ᵥ v) j = W L j + 2 * r * v j := fun L v j => by
    simp only [W, mulVec_add, Finset.sum_add_distrib, s₃]
    rfl
  let J : (Fin m → Fin g → ℤ) → (Fin g → Fin r) × (Fin m → Fin g → ℤ) := fun L =>
    (w L, fun i => L i + S i *ᵥ fun j => (-W L j) / r)
  have h_sum_hyp_170 : ∀ L j, W (J L).2 j + (J L).1 j = r * ((-W L j) / r) := fun L j => by
    simp only [J, hw, h_step_hyp_62816]
    linear_combination Int.emod_add_mul_ediv (-W L j) r
  have inj : Function.Injective J := fun L L' e => funext fun i => by
    have a : (fun j => (-W L j) / r) = fun j => (-W L' j) / r := funext fun j => by
      have a := h_sum_hyp_170 L j
      rw [e, h_sum_hyp_170, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
      exact a.symm
    have := congrFun (congrArg Prod.snd e) i
    simp only [J, a] at this
    exact add_right_cancel this
  let F : (Fin g → Fin r) × (Fin m → Fin g → ℤ) → ℂ := fun t => ∑ b : Fin g → Fin r,
    wittSubspaceDef_304 (∑ j, 2 * ((W t.2 j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i => schemesCurvesDef_406 (t.2 i) + A i *ᵥ β t.1
  have tot : HasSum F (r ^ Fintype.card (Fin g) * ∏ i,
    matrixDef_518 Ω (wittSubspaceDef_998 (a i - matrixDef_118 (S i) τ))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, card_sum_dvd_lem_2 hr]
      rw [ite_eq_right fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -W (fun i => t.2 i + S i *ᵥ (-u)) j = t.1 j + r * u j := fun j => by
        rw [h_step_hyp_62816, Pi.neg_apply]
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i => t.2 i + S i *ᵥ (-u),
        Prod.ext (funext fun j => Fin.ext (Nat.cast_injective (R := ℤ) ?_)) (funext fun i => ?_)⟩
      · refine (hw _ j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · have : (fun j => -W (fun i => t.2 i + S i *ᵥ (-u)) j / r) = u := funext fun j => by
          rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add]
        simp only [J, this]
        rw [mulVec_neg, neg_add_cancel_right]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, card_sum_dvd_lem_2 hr]
      rw [ite_eq_left fun j => ⟨_, h_sum_hyp_170 L j⟩]
      congr 2
      funext i
      simp only [J, map_add, schemes_curves_eq_of_matrix_lem_38]
      rw [add_assoc, ← mulVec_add, sub_eq_add_neg, ← mulVec_neg]
      congr 2
      funext j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-W L j) r)
      rw [← hw] at this
      simp only [β, matrix_eq_lem_2096, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

theorem schemes_curves_eq_lem_1640 (a : WittSubspaceStruct296 (Fin g)) : matrixDef_118 1 a = a := by
  simp [matrixDef_118]

end ExplicitBounds.TorusFourierNs22

end
