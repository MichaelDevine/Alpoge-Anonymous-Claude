import Proofs.MatrixLinear.MatrixLinearNs1342PolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1342
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IsMvpolyPolyEqPred104 r} {s : Finset (IsMvpolyPolyEqPred104 r)} {col I : Finset (Fin r)} {i : Fin r}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Submodule ℂ (CombinatoricsGraphNs978 ι)} {X Z : CombinatoricsGraphNs978 ι}
theorem comp {𝒟 : Set (ι → ℤ)} (h : ∀ d ∈ 𝒟, AbelianHeightsNs16 (matrix_linear_le_lem_12 d) W) (m : Z ∈ W) (c : ι → ι → ℂ) (k : ∀ p q p' q', Z p q ≠ 0 → Z p' q' ≠ 0 →
    (∀ d ∈ 𝒟, d p - d q = d p' - d q') → c p q = c p' q') : (of fun p q => c p q * Z p q) ∈ W := by
  classical
  induction e : #{x : ι × ι | Z x.1 x.2 ≠ 0} using Nat.strong_induction_on generalizing Z with | _ n ih => ?_
  by_cases a : ∃ p q p' q', Z p q ≠ 0 ∧ Z p' q' ≠ 0 ∧ c p q ≠ c p' q'
  · obtain ⟨p, q, p', q', a, a', b⟩ := a
    obtain ⟨d, d1, d2⟩ : ∃ d ∈ 𝒟, d p - d q ≠ d p' - d q' := by simpa using mt (k p q p' q' a a') b
    have t : ∀ p q, Z p q ≠ 0 → (of fun x y => c x y * ((((d x - d y - (d p - d q) : ℤ) : ℂ)) * Z x y)) ∈ W := fun p q a =>
      ih _ (e ▸ card_lt_card ⟨fun x => by simp, fun l => by simpa [a] using @l (p, q)⟩)
        (Z := of fun x y => ((d x - d y - (d p - d q) : ℤ) : ℂ) * Z x y) (by
          convert sub_mem (h d d1 Z m) (W.smul_mem ((d p - d q : ℤ) : ℂ) m) using 1
          ext x y
          simp [matrix_linear_le_lem_12]; ring) (fun _ _ _ _ u v => k _ _ _ _ (right_ne_zero_of_mul u) (right_ne_zero_of_mul v)) rfl
    refine (W.smul_mem_iff (Int.cast_ne_zero.2 (sub_ne_zero.2 d2) : ((_ : ℤ) : ℂ) ≠ 0)).1 ?_
    convert sub_mem (t p' q' a') (t p q a) using 1
    ext x y
    simp; ring
  push Not at a
  by_cases z : ∃ p q, Z p q ≠ 0
  · obtain ⟨p, q, z⟩ := z
    convert W.smul_mem (c p q) m using 1
    ext x y
    by_cases u : Z x y = 0
    exacts [by simp [u], congrArg (· * Z x y) (a x y p q u z)]
  · push Not at z
    convert W.zero_mem using 1
    ext x y
    simp [z]
def submoduleDef_184 (X : CombinatoricsGraphNs978 ι) (W : Submodule ℂ (CombinatoricsGraphNs978 ι)) : Submodule ℂ (CombinatoricsGraphNs978 ι) := W.comap (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X)
theorem matrix_linear_iff_lem_286 : Z ∈ submoduleDef_184 X W ↔ X * Z - Z * X ∈ W := Iff.rfl
omit [DecidableEq ι] in
theorem matrix_linear_eq_lem_2540 (h : X * Z - Z * X ∈ W) : Z * X - X * Z ∈ W := neg_sub (X * Z) _ ▸ neg_mem h
theorem AbelianHeightsNs16.matrix_linear_le_of_matrix_lem_2 {Y : CombinatoricsGraphNs978 ι} (a : AbelianHeightsNs16 X W) (b : AbelianHeightsNs16 Y W) : AbelianHeightsNs16 (X * Y - Y * X) W := fun Z m => by
  convert sub_mem (a _ (b Z m)) (b _ (a Z m)) using 1
  noncomm_ring
theorem mvpoly_poly_det_exists_lem_2 (d d' : ι → ℂ) : diagonal d * diagonal d' = diagonal d' * diagonal d := by simp [mul_comm]
theorem matrix_linear_eq_lem_13908 {C : CombinatoricsGraphNs978 ι} {d : ι → ℤ} (h : C * matrix_linear_le_lem_12 d = matrix_linear_le_lem_12 d * C) {p q : ι} (n : C p q ≠ 0) : d p = d q := by
  have := congrFun₂ h p q
  simp only [matrix_linear_le_lem_12, mul_diagonal, diagonal_mul, mul_comm (C p q)] at this
  exact_mod_cast (mul_right_cancel₀ n this).symm
theorem matrix_linear_iff_lem_452 {C : CombinatoricsGraphNs978 ι} {d d' : ι → ℂ} (h : ∀ p q, C p q ≠ 0 → d q = d' p) : C * diagonal d = diagonal d' * C :=
  Matrix.ext fun p q => by
    rw [mul_diagonal, diagonal_mul]
    by_cases z : C p q = 0
    exacts [by simp [z], h p q z ▸ mul_comm _ _]
end

theorem matrix_linear_mem_of_submodule_lem_240 {Y Z : CombinatoricsGraphNs978 s} {W : Submodule ℂ (CombinatoricsGraphNs978 s)} (m : Z ∈ complexAnalyticDef_6 A ϖ s col I)
    (a : ∀ v, ArtinGaloisNs2632 A I v → Y * zmodDef_102 A ϖ s col v - zmodDef_102 A ϖ s col v * Y ∈ W)
    (b : ∀ i ∈ I, Y * PolynomialRingsNs216 A ϖ s (Pi.single i 1) - PolynomialRingsNs216 A ϖ s (Pi.single i 1) * Y ∈ W) : Y * Z - Z * Y ∈ W :=
  matrix_linear_iff_lem_286.1 (card_abs_le_of_matrix_lem_16 (P := submoduleDef_184 Y W) a b m)
theorem rep {Z : CombinatoricsGraphNs978 s} (h : Z ∈ complexAnalyticDef_6 A ϖ s col I) : (∀ p q, Z p q ≠ 0 → q.1 - p.1 = 0 ∨ ArtinGaloisNs2632 A I (q.1 - p.1)) ∧
    diagonal Z.diag ∈ Submodule.span ℂ ((fun i => PolynomialRingsNs216 A ϖ s (Pi.single i 1)) '' I) ∧
    ∀ v ≠ 0, ∃ c : ℂ, (of fun p q : s => (if q.1 - p.1 = v then 1 else 0) * Z p q) = c • zmodDef_102 A ϖ s col v := by
  induction h using Submodule.span_induction with
  | mem Z h =>
    rcases h with ⟨u, h, rfl⟩ | ⟨i, h, rfl⟩
    · have n : u ≠ 0 := fun z => by simpa [z] using h.1
      refine ⟨fun p q a => .inr ?_, ?_, fun v _ => ⟨if u = v then 1 else 0, Matrix.ext fun p q => ?_⟩⟩
      · rwa [(ite_ne_right_iff.1 a).1, add_sub_cancel_left]
      · rw [show (zmodDef_102 A ϖ s col u).diag = 0 from funext fun p => by simp [zmodDef_102, n], diagonal_zero']
        exact zero_mem _
      · simp only [zmodDef_102, of_apply, Matrix.smul_apply, ← sub_eq_iff_eq_add', smul_eq_mul]
        grind
    · refine ⟨fun p q a => .inl ?_, Submodule.subset_span ⟨i, h, by simp [matrix_linear_eq_zero_lem_1400]⟩, fun v n => ⟨0, Matrix.ext fun p q => ?_⟩⟩
      · rw [(ite_ne_right_iff.1 a).1, sub_self]
      · by_cases e : p = q <;> simp [e, n.symm]
  | zero => exact ⟨by simp, by simp, fun v _ => ⟨0, by ext; simp⟩⟩
  | add X Y _ _ a b =>
    refine ⟨fun p q n => (not_and_or.1 fun z => n (by simp [z])).elim (a.1 p q) (b.1 p q), ?_, fun v n => ?_⟩
    · exact Set.mem_of_eq_of_mem (diagonal_add _ _).symm (add_mem a.2.1 b.2.1)
    · obtain ⟨⟨c, e⟩, d, f⟩ := And.intro (a.2.2 v n) (b.2.2 v n)
      exact ⟨c + d, by rw [add_smul, ← e, ← f]; ext; exact mul_add _ _ _⟩
  | smul t X _ a =>
    refine ⟨fun p q n => a.1 p q (right_ne_zero_of_mul n), ?_, fun v n => ?_⟩
    · simpa [diagonal_smul] using Submodule.smul_mem _ t a.2.1
    · obtain ⟨c, e⟩ := a.2.2 v n
      exact ⟨t * c, by rw [mul_smul, ← e]; ext; exact mul_left_comm _ _ _⟩
theorem matrix_det_le_of_cont_lem {Z : CombinatoricsGraphNs978 s} {P : Submodule ℂ (CombinatoricsGraphNs978 s)} (h : Z ∈ complexAnalyticDef_6 A ϖ s col I)
    (a : ∀ p q, Z p q ≠ 0 → q.1 - p.1 ≠ 0 ∧ zmodDef_102 A ϖ s col (q.1 - p.1) ∈ P) : Z ∈ P := by
  classical
  rw [show Z = ∑ v ∈ image (fun x : s × s => x.2.1 - x.1.1) {x | Z x.1 x.2 ≠ 0}, of fun p q : s =>
    (if q.1 - p.1 = v then 1 else 0) * Z p q from Matrix.ext fun p q => by
      simp only [Matrix.sum_apply, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq]
      exact (ite_eq_left_iff.2 fun n => by_contra fun z => n (mem_image.2 ⟨(p, q), by simpa [eq_comm] using z, rfl⟩)).symm]
  refine sum_mem fun v m => ?_
  obtain ⟨x, b, rfl⟩ := mem_image.1 m
  obtain ⟨c, e⟩ := (rep h).2.2 _ (a _ _ (mem_filter.1 b).2).1
  exact e ▸ P.smul_mem c (a _ _ (mem_filter.1 b).2).2

namespace MatrixLinearNs2862
variable (w : MatrixLinearNs2862 A ϖ s col)
include w
theorem det_deriv_eq_zero_lem (a : ∀ i ∉ I, v i = 0) (b : ∀ i ∈ I, (A *ᵥ v) i = 0) : v = 0 := by_contra fun n => (w.pos v n).ne'
  (sum_eq_zero fun i _ => by by_cases e : i ∈ I <;> simp [a, b, e])
theorem absDef_16 (p q : s) : v ⬝ᵥ wt A ϖ p - v ⬝ᵥ wt A ϖ q = v ⬝ᵥ A *ᵥ (q.1 - p.1) := by
  rw [← add_sub_cancel p.1 q.1, w.coreArithmeticDef_1110, dotProduct_sub, sub_sub_cancel, add_sub_cancel_left]
theorem ArtinGaloisNs2080 (u : IsMvpolyPolyEqPred104 r) : AbelianHeightsNs16 (PolynomialRingsNs216 A ϖ s u) (complexAnalyticDef_6 A ϖ s col I) := fun _ m => matrix_linear_mem_of_submodule_lem_240 m
  (fun _ a => w.MatrixLinearNs1970 ▸ Submodule.smul_mem _ _ (mvpoly_poly_mem_lem_184 a)) fun _ _ => Set.mem_of_eq_of_mem (sub_eq_zero.2 (mvpoly_poly_det_exists_lem_2 _ _)) (zero_mem _)
theorem sum_eq_lem_6 : ∀ X ∈ complexAnalyticDef_6 A ϖ s col I, AbelianHeightsNs16 X (complexAnalyticDef_6 A ϖ s col I) := fun X a Z b => matrix_linear_mem_of_submodule_lem_240 b (fun v c => matrix_linear_eq_lem_2540
  (matrix_linear_mem_of_submodule_lem_240 a (fun u d => (by
    by_cases e : -1 ≤ v ⬝ᵥ A *ᵥ u
    · rw [w.matrix_linear_le_of_matrix_lem_2 c d e]
      split_ifs with k
      exacts [Submodule.smul_mem _ _ (mvpoly_poly_mem_lem_184 ⟨by rw [w.cont_measurable_norm_eq_lem, c.1, d.1, k]; rfl, fun i n => by simp [c.2 i n, d.2 i n]⟩), by simp]
    obtain rfl : u = -v := eq_neg_of_add_eq_zero_right (by_contra fun n => by
      have := w.pos _ n
      rw [w.cont_measurable_norm_eq_lem, c.1, d.1] at this
      omega)
    have := w.matrix_linear_eq_lem_8816 c ▸ submodule_matrix_sum_lt_lem (col := col) c.2
    rwa [w.MatrixLinearNs312, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Submodule.smul_mem_iff _ (left_ne_zero_of_mul_eq_one artin_galois_not_lem_62)] at this))
    fun _ _ => matrix_linear_eq_lem_2540 (w.ArtinGaloisNs2080 _ _ (mvpoly_poly_mem_lem_184 c)))) fun _ _ => matrix_linear_eq_lem_2540 (w.ArtinGaloisNs2080 _ _ a)
open scoped ComplexOrder in
theorem matrix_linear_le_lem_2338 (c : IsTensorLiouvilleEqPred A I) : CoreArithmeticNs3798 (complexAnalyticDef_6 A ϖ s col I) := by
  classical
  refine ⟨w.sum_eq_lem_6, ?_, fun W le st => or_iff_not_imp_left.2 fun n => le_antisymm le ?_⟩
  · obtain ⟨i, a⟩ := card_pos.1 (two_pos.trans_le c.1)
    refine ⟨_, submodule_matrix_sum_lt_lem (w.matrix_linear_eq_zero_lem_142 a).2, fun k => smul_ne_zero ?_ (w.matrix_linear_ne_zero_lem_226 i) (w.MatrixLinearNs1970.symm.trans (sub_eq_zero.2 (k _ (mvpoly_poly_mem_lem_184 (w.matrix_linear_eq_zero_lem_142 a)))))⟩
    simp [w.two]
  have linear_recurrence_eq_lem_486 : ∀ v, ArtinGaloisNs2632 A I v → zmodDef_102 A ϖ s col v ∈ W → PolynomialRingsNs216 A ϖ s v ∈ W := fun v a b => w.matrix_linear_eq_lem_8816 a ▸ matrix_linear_eq_lem_2540 (st _ (w.submodule_mem_lem_360 a) _ b)
  have linear_recurrence_eq_lem_500 : ∀ u v, ArtinGaloisNs2632 A I v → PolynomialRingsNs216 A ϖ s u ∈ W → u ⬝ᵥ A *ᵥ v ≠ 0 → zmodDef_102 A ϖ s col v ∈ W := fun u v a b e =>
    (W.smul_mem_iff (Int.cast_ne_zero.2 e : ((_ : ℤ) : ℂ) ≠ 0)).1 (w.MatrixLinearNs1970 ▸ matrix_linear_eq_lem_2540 (st _ (mvpoly_poly_mem_lem_184 a) _ b))
  have linear_recurrence_eq_lem_320 : ∀ Z ∈ W, ∀ p q, Z p q ≠ 0 → ArtinGaloisNs2632 A I (q.1 - p.1) → ∃ i ∈ I, zmodDef_102 A ϖ s col (Pi.single i 1) ∈ W := fun Z m p q z a => by
    obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := rep (le m)
    obtain ⟨t, e⟩ := polynomial_rings_eq_lem_4406 (q.1 - p.1) fun z => by simpa [z] using a.1
    have sp : ∀ p q, Z p q ≠ 0 → ∀ i ∉ I, (q.1 - p.1) i = 0 := fun p q z i n => (mvpoly_poly_eq_lem_1986 p q z).elim (congrFun · i) (·.2 i n)
    have := comp (𝒟 := (fun i (p : s) => Pi.single i 1 ⬝ᵥ wt A ϖ p.1) '' I) (Set.forall_mem_image.2 fun i b =>
      st _ (submodule_matrix_sum_lt_lem (w.matrix_linear_eq_zero_lem_142 b).2)) m (fun x y => if y.1 - x.1 = q.1 - p.1 then 1 else 0) fun x y x' y' u u' k => by
        rw [sub_eq_zero.1 (w.det_deriv_eq_zero_lem (v := y.1 - x.1 - (y'.1 - x'.1)) (fun i n => by rw [Pi.sub_apply, sp _ _ u i n, sp _ _ u' i n]; rfl)
          fun i b => by
            have := k _ ⟨i, b, rfl⟩
            simp only [w.absDef_16] at this
            simpa [mulVec_sub _ (y.1 - x.1), sub_eq_zero] using this)]
    rw [e] at this
    obtain ⟨i, b, d⟩ := a.ex
    exact ⟨i, b, linear_recurrence_eq_lem_500 _ _ (w.matrix_linear_eq_zero_lem_142 b) (linear_recurrence_eq_lem_486 _ a ((W.smul_mem_iff fun t0 => z (by simpa [t0] using congrFun₂ e p q)).1 this))
      (by rw [w.deriv_eq_zero_lem, one_mul]; exact right_ne_zero_of_mul d.ne')⟩
  have linear_recurrence_eq_lem_844 := (c.2 {i ∈ I | zmodDef_102 A ϖ s col (Pi.single i 1) ∈ W} (filter_subset _ _) ?_ fun i a j b z => mem_filter.2
    ⟨b, linear_recurrence_eq_lem_500 _ _ (w.matrix_linear_eq_zero_lem_142 b) (linear_recurrence_eq_lem_486 _ (w.matrix_linear_eq_zero_lem_142 (mem_filter.1 a).1) (mem_filter.1 a).2) (by simpa using z)⟩).ge
  · have linear_recurrence_eq_lem_372 := fun i a => linear_recurrence_eq_lem_486 _ (w.matrix_linear_eq_zero_lem_142 a) (mem_filter.1 (@linear_recurrence_eq_lem_844 i a)).2
    exact card_abs_le_of_matrix_lem_16 (fun v a => let ⟨i, b, d⟩ := a.ex; linear_recurrence_eq_lem_500 _ _ a (linear_recurrence_eq_lem_372 i b) (by simpa using right_ne_zero_of_mul d.ne')) linear_recurrence_eq_lem_372
  obtain ⟨Z, m, z⟩ := (Submodule.ne_bot_iff _).1 n
  by_contra ne
  replace linear_recurrence_eq_lem_320 := fun Z m p q a b => ne ((linear_recurrence_eq_lem_320 Z m p q a b).imp fun _ => mem_filter.2)
  have mvpoly_poly_tot_deg_le_lem_236 : ∀ Z ∈ W, Z = diagonal Z.diag := fun Z m => Matrix.ext fun p q => by
    by_cases e : p = q
    · simp [e]
    · exact (by_contra fun a => ((rep (le m)).1 p q a).elim (fun b => e (Subtype.ext (sub_eq_zero.1 b).symm))
        (linear_recurrence_eq_lem_320 Z m p q a) : Z p q = 0).trans (diagonal_apply_ne _ e).symm
  refine z (trace_conjTranspose_mul_self_eq_zero_iff.1 (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ
    LinearMap.mulLeft ℂ Zᴴ)).2 (Set.forall_mem_image.2 fun i a => ?_) (Set.mem_of_eq_of_mem (mvpoly_poly_tot_deg_le_lem_236 Z m) (rep (le m)).2.1)))
  have e : zmodDef_102 A ϖ s col (Pi.single i 1) * Z = Z * zmodDef_102 A ϖ s col (Pi.single i 1) := sub_eq_zero.1 ((mvpoly_poly_tot_deg_le_lem_236 _ (st _ (mvpoly_poly_mem_lem_184 (w.matrix_linear_eq_zero_lem_142 a)) Z m)).trans
    (by rw [mvpoly_poly_tot_deg_le_lem_236 Z m]; ext p q; simp [diagonal_apply, mul_comm]))
  have t : (PolynomialRingsNs216 A ϖ s (Pi.single i 1) * Z).trace = 0 := by
    rw [← w.matrix_linear_eq_lem_8816 (w.matrix_linear_eq_zero_lem_142 a), sub_mul, trace_sub, mul_assoc _ᵀ, e, mul_assoc, trace_mul_comm, mul_assoc, sub_self]
  simpa [← trace_conjTranspose, matrix_linear_eq_zero_lem_1400, Pi.star_def] using congrArg star t
theorem submodule_lt_lem : IsLeast {W : Submodule ℂ (CombinatoricsGraphNs978 s) | (∀ X ∈ W, AbelianHeightsNs16 X W) ∧ ∀ i ∈ I, zmodDef_102 A ϖ s col (Pi.single i 1) ∈ W ∧
    (zmodDef_102 A ϖ s col (Pi.single i 1))ᵀ ∈ W} (complexAnalyticDef_6 A ϖ s col I) := by
  refine ⟨⟨w.sum_eq_lem_6, fun i a => ⟨mvpoly_poly_mem_lem_184 (w.matrix_linear_eq_zero_lem_142 a), w.submodule_mem_lem_360 (w.matrix_linear_eq_zero_lem_142 a)⟩⟩, fun W ⟨a, b⟩ => ?_⟩
  have n : ∀ u v, matrix_det_ne_zero_of_lin_indep_lem_4 A col u v ≠ 0 := fun _ _ => left_ne_zero_of_mul_eq_one artin_galois_not_lem_62
  have z : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 → zmodDef_102 A ϖ s col (Pi.single i c) ∈ W ∧ ArtinGaloisNs2632 A I (Pi.single i c) := by
    rintro i m _ (rfl | rfl)
    · exact ⟨(b i m).1, w.matrix_linear_eq_zero_lem_142 m⟩
    · rw [Pi.single_neg]
      exact ⟨(W.smul_mem_iff (n _ _)).1 (w.MatrixLinearNs312 ▸ (b i m).2), (w.matrix_linear_eq_zero_lem_142 m).mvpoly_poly_eq_lem_14⟩
  refine card_abs_le_of_matrix_lem_16 (fun v => w.core_arithmetic_prop_lem_2778 (P := fun v => zmodDef_102 A ϖ s col v ∈ W) (fun i m c e => (z i m c e).1) fun i m c e v h k ih => ?_)
    fun i m => w.matrix_linear_eq_lem_8816 (w.matrix_linear_eq_zero_lem_142 m) ▸ a _ (b i m).1 _ (b i m).2
  have := a _ ih _ (z i m c e).1
  rwa [w.matrix_linear_le_of_matrix_lem_2 h (z i m c e).2 (by rw [w.deriv_eq_zero_lem, k]), w.deriv_eq_zero_lem, if_pos k, W.smul_mem_iff (n _ _)] at this
end MatrixLinearNs2862

end PureShimura.MatrixLinearNs1342
