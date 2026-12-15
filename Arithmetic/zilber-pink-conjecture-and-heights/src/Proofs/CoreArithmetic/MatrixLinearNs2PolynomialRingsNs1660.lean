import Proofs.MatrixLinear.MatrixLinearNs2CoreArithmeticNs654
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : CoreArithmeticNs1920 n R}

variable (H Λ) in
def PolynomialRingsNs1660 (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ν ≠ 0
theorem PolynomialRingsNs1660.mvpoly_poly_eq_lem_14 (h : PolynomialRingsNs1660 H Λ ν) : PolynomialRingsNs1660 H Λ (-ν) := fun i a b => by rw [dotProduct_neg]; exact neg_ne_zero.2 (h i a b)
theorem val_le_lem_114 {v : Fin l → ℤ} (h : 0 ≤ v) (h0 : v ≠ 0) : 0 < v ⬝ᵥ 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  exact Finset.sum_pos' (fun k _ => by simpa using h k) ⟨k, Finset.mem_univ _, by simpa using lt_of_le_of_ne (h k) (Ne.symm hk)⟩
theorem core_arithmetic_eq_lem_14434 (σ : Std H) : PolynomialRingsNs1660 H Λ 1 := fun i a _ => (σ.base.2 i).elim (fun h => (val_le_lem_114 h a).ne') fun h e => by
  have := val_le_lem_114 (neg_nonneg.2 h) (neg_ne_zero.2 a)
  rw [neg_dotProduct, e] at this; omega
variable (H Λ) in
structure MatrixLinearNs42 (i : Fin n) (ν h_step_hyp_23374 ν' : Fin l → ℤ) : Prop where
  mem : H.wt i ∈ Λ
  pos : 0 < H.wt i ⬝ᵥ ν
  zero : H.wt i ⬝ᵥ h_step_hyp_23374 = 0
  neg : H.wt i ⬝ᵥ ν' < 0
  prop_fld_2 : ∀ a, a ≠ i → H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ h_step_hyp_23374 ∧ 0 < H.wt a ⬝ᵥ ν'
theorem matrix_linear_eq_lem_192 (σ : Std H) (hν : PolynomialRingsNs1660 H Λ ν) (h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0) :
    ∃ i h_step_hyp_23374 ν', H.wt i ⬝ᵥ μ < 0 ∧ MatrixLinearNs42 H Λ i ν h_step_hyp_23374 ν' := by
  obtain ⟨i, hi, mvpolyPolySumDef_62⟩ := Set.exists_min_image {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0} (fun i => H.wt i ⬝ᵥ ν) (Set.toFinite _) h
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨j, e⟩ := matrix_linear_eq_lem_3368 σ i
  obtain ⟨_, ρ, c⟩ := σ.artin_galois_exists_lem_268 (matrix_linear_exists_lem_420 h2.ne') e
  refine ⟨i, (2 : ℤ) • ν - (H.wt i ⬝ᵥ ν) • ρ, (4 : ℤ) • ν - (2 * (H.wt i ⬝ᵥ ν) + 1) • ρ, h3, h1, h2, ?_, ?_, fun a a1 a2 a3 => ?_⟩ <;>
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  · rw [c.two]; omega
  · rw [c.two]; omega
  have polynomial_rings_eq_lem_4406 := (c.IsMvpolyPolyCardExistsPred10 a).2
  by_cases k : 0 < H.wt a ⬝ᵥ ρ
  · obtain ⟨b, hb⟩ := ideal_prime_eq_zero_lem c k
    have e1 := H.matrixLinearDef_1292 _ _ _ hb
    have matrix_linear_eq_lem_4104 : H.wt b ≠ 0 := fun z => a1 (H.one _ _ (by rw [e1, z, add_zero]) (matrix_linear_exists_lem_420 a3.ne'))
    have mvpoly_poly_eq_lem_1986 : H.wt b ∈ Λ := by simpa [e1] using sub_mem a2 h1
    obtain ⟨b', e'⟩ := matrix_linear_eq_lem_3368 σ b
    have e2 : ∀ s, H.wt a ⬝ᵥ s = H.wt i ⬝ᵥ s + H.wt b ⬝ᵥ s := fun s => by rw [e1, add_dotProduct]
    have witt_subspace_eq_lem_336 := hν b matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986
    have core_arithmetic_exists_lem_182 := e2 ν
    have matrix_linear_ne_zero_lem_334 := e2 μ
    have core_arithmetic_exists_lem_1208 := matrix_linear_eq_zero_lem_1654 e' ν
    have polynomial_rings_eq_lem_2634 := matrix_linear_eq_zero_lem_1654 e' μ
    have core_arithmetic_eq_lem_8902 : 0 < H.wt b ⬝ᵥ ν := by
      by_contra f
      by_cases f' : H.wt a ⬝ᵥ μ < 0
      · have : H.wt i ⬝ᵥ ν ≤ H.wt a ⬝ᵥ ν := mvpolyPolySumDef_62 a ⟨a2, a3, f'⟩
        omega
      · have : H.wt i ⬝ᵥ ν ≤ H.wt b' ⬝ᵥ ν := mvpolyPolySumDef_62 b' ⟨artin_galois_mem_lem_760 e' mvpoly_poly_eq_lem_1986, by omega, by omega⟩
        omega
    have := mul_nonneg h2.le (sub_nonneg.2 polynomial_rings_eq_lem_4406)
    constructor <;> nlinarith
  · have := mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 k))
    constructor <;> nlinarith
theorem MatrixLinearNs42.core_arithmetic_ne_lem {h_step_hyp_23374 ν'} (d : MatrixLinearNs42 H Λ i ν h_step_hyp_23374 ν') (σ : Std H) (hν : PolynomialRingsNs1660 H Λ ν) {a} (h : H.wt a ∈ Λ) (p : 0 < H.wt a ⬝ᵥ h_step_hyp_23374) :
    a ≠ i ∧ 0 < H.wt a ⬝ᵥ ν := by
  obtain ⟨b, e⟩ := matrix_linear_eq_lem_3368 σ a
  have q0 := hν a (matrix_linear_exists_lem_420 p.ne') h
  have witt_subspace_eq_lem_336 := matrix_linear_eq_zero_lem_1654 e h_step_hyp_23374
  have core_arithmetic_exists_lem_182 := d.prop_fld_2 b (fun f => by rw [f, d.zero] at witt_subspace_eq_lem_336; omega) (artin_galois_mem_lem_760 e h)
  rw [matrix_linear_eq_zero_lem_1654 e, witt_subspace_eq_lem_336] at core_arithmetic_exists_lem_182
  exact ⟨fun f => by rw [f, d.zero] at p; omega, by omega⟩
theorem core_arithmetic_prop_lem_2506 (σ : Std H) (hμ : PolynomialRingsNs1660 H Λ μ) {P : (Fin l → ℤ) → Prop}
    (st : ∀ i ν h_step_hyp_23374 ν', PolynomialRingsNs1660 H Λ ν → PolynomialRingsNs1660 H Λ ν' → H.wt i ⬝ᵥ μ < 0 → MatrixLinearNs42 H Λ i ν h_step_hyp_23374 ν' → P ν' → P ν)
    (b : ∀ ν, (∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 < H.wt i ⬝ᵥ μ) → P ν) (hν : PolynomialRingsNs1660 H Λ ν) : P ν := by
  obtain ⟨N, hN⟩ : ∃ N, {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0}.ncard < N := ⟨_, Nat.lt_succ_self _⟩
  induction N generalizing ν with
  | zero => omega
  | succ N ih =>
    by_cases h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0
    · obtain ⟨i, h_step_hyp_23374, ν', h3, d⟩ := matrix_linear_eq_lem_192 σ hν h
      have linear_recurrence_eq_lem_486 : ∀ a, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (H.wt a ⬝ᵥ ν' < 0 → H.wt a ⬝ᵥ μ < 0) := fun a b c => by
        by_cases f : a = i
        · rw [f]; exact ⟨d.neg.ne, fun _ => h3⟩
        · have := d.prop_fld_2 a f b c; omega
      have linear_recurrence_eq_lem_500 : ∀ a, H.wt a ≠ 0 → H.wt a ∈ Λ → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (0 < H.wt a ⬝ᵥ ν' → H.wt a ⬝ᵥ μ < 0 → 0 < H.wt a ⬝ᵥ ν) := fun a b c => by
        obtain ⟨a', e'⟩ := matrix_linear_eq_lem_3368 σ a
        have q0 := hν a b c
        have witt_subspace_eq_lem_336 := linear_recurrence_eq_lem_486 a c
        have core_arithmetic_exists_lem_182 := linear_recurrence_eq_lem_486 a' (artin_galois_mem_lem_760 e' c)
        rw [matrix_linear_eq_zero_lem_1654 e', matrix_linear_eq_zero_lem_1654 e', matrix_linear_eq_zero_lem_1654 e'] at core_arithmetic_exists_lem_182
        omega
      have r : PolynomialRingsNs1660 H Λ ν' := fun a b c => (linear_recurrence_eq_lem_500 a b c).1
      refine st i ν h_step_hyp_23374 ν' hν r h3 d (ih r (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (Set.toFinite _)) (Nat.le_of_lt_succ hN)))
      exact ⟨fun a c => ⟨c.1, (linear_recurrence_eq_lem_500 a (matrix_linear_exists_lem_420 c.2.1.ne') c.1).2 c.2.1 c.2.2, c.2.2⟩, fun c => d.neg.not_gt (c ⟨d.mem, d.pos, h3⟩).2.1⟩
    · exact b ν fun i a c => lt_of_le_of_ne (not_lt.1 fun e => h ⟨i, a, c, e⟩) (hμ i (matrix_linear_exists_lem_420 c.ne') a).symm
theorem core_arithmetic_iff_lem_22 (Λ : ArtinGaloisFramesNs l) : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem core_arithmetic_iff_lem_422 (γ : ArtinGaloisNs636 H R) : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν ↔ MatrixLinearNs2814 H.L g ∧ g - 1 ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ν 0) :=
  ⟨fun h => (γ.card_eq_lem_386 (core_arithmetic_iff_lem_22 Λ)).ge h, fun h => (γ.card_eq_lem_386 (core_arithmetic_iff_lem_22 Λ)).le h⟩
theorem submodule_abs_mem_lem_6 {S : Submonoid (CoreArithmeticNs1920 n R)} {s : List (Fin n)} {a : IsPolynomialRingsEqPred490 n R} (h : ∀ i ∈ s, x H i (a i) ∈ S) : F H s a ∈ S :=
  list_prod_mem fun _ b => by obtain ⟨i, c, rfl⟩ := List.mem_map.1 b; exact h i c
theorem split (γ : ArtinGaloisNs636 H R) (h1 : H.wt i ∈ Λ) (h2 : 0 < H.wt i ⬝ᵥ ν) (hg : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) :
    ∃ u ∈ U H ⊤ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν ∧ v ≠ H.wt i}, ∃ a, g = u * x H i a := by
  classical
  obtain ⟨s, nd, hs⟩ : ∃ s : List (Fin n), s.Nodup ∧ ∀ a, a ∈ s ↔ a ≠ i ∧ H.wt a ∈ convex_measure_le_lem_54 Λ ν 0 :=
    ⟨((Finset.univ.filter fun a => H.wt a ∈ convex_measure_le_lem_54 Λ ν 0).erase i).toList, Finset.nodup_toList _, by simp⟩
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) (s := s.concat i) (List.Nodup.concat (fun b => ((hs i).1 b).1 rfl) nd) (fun a => by
    rw [List.concat_eq_append, List.mem_append, List.mem_singleton, hs]
    by_cases f : a = i
    · exact iff_of_true (Or.inr f) (f ▸ ⟨h1, h2⟩)
    · simp [f]) ((core_arithmetic_iff_lem_422 γ).1 hg)
  refine ⟨F H s a, submodule_abs_mem_lem_6 fun b c => ?_, a i, by simp [F]⟩
  obtain ⟨c1, c2⟩ := (hs b).1 c
  exact matrix_linear_ne_zero_lem_592 (matrix_linear_ne_zero_lem_148 c2) ⟨c2.1, c2.2, fun f => c1 (H.one _ _ f (matrix_linear_ne_zero_lem_148 c2))⟩ trivial
section
variable (γ : ArtinGaloisNs636 H R) (σ : Std H) {Z : Set (CoreArithmeticNs1920 n R)}
  (IsConvexMeasureExistsPred82 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (hμ : PolynomialRingsNs1660 H Λ μ)
include γ σ IsConvexMeasureExistsPred82 hμ
theorem MatrixLinearNs72 (hν : PolynomialRingsNs1660 H Λ ν) (hg : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) {z} (hz : z ∈ Z) : ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z' := by
  refine core_arithmetic_prop_lem_2506 σ hμ (P := fun ν => ∀ g ∈ CoreArithmeticNs3786 H Λ ⊤ ν, ∀ z ∈ Z, ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z')
    (fun i ν h_step_hyp_23374 ν' _ _ _ d ih g hg z hz => ?_) (fun ν h g hg z hz => ⟨g, matrix_linear_mem_lem_1288 hg fun i _ b => ⟨b.1, h i b.1 b.2⟩, z, hz, rfl⟩) hν g hg z hz
  obtain ⟨j, e⟩ := matrix_linear_eq_lem_3368 σ i
  obtain ⟨v, core_arithmetic_eq_lem_15176, a, rfl⟩ := split γ d.mem d.pos hg
  obtain ⟨b, z', hz', e1⟩ := IsConvexMeasureExistsPred82 i j (matrix_linear_exists_lem_420 d.pos.ne') d.mem e a z hz
  rw [mul_assoc, e1, ← mul_assoc]
  exact ih _ (mul_mem (matrix_linear_mem_lem_1288 core_arithmetic_eq_lem_15176 fun a _ c => ⟨c.1, (d.prop_fld_2 a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).2⟩)
    (matrix_linear_mem_lem_2126 (artin_galois_mem_lem_760 e d.mem) (by have := d.neg; rw [matrix_linear_eq_zero_lem_1654 e]; omega) trivial)) z' hz'
theorem SchemesCurvesNs32 (h1 : 1 ∈ Z) (hT : ∀ u, ∀ z ∈ Z, artin_galois_eq_lem_1714 H u * z ∈ Z) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ z ∈ Z, g = u * z := by
  have := matrix_linear_prop_lem_2156 (P := fun g => ∀ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∀ z ∈ Z, ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ z' ∈ Z, g * (u * z) = u' * z')
    (fun t _ u a z b => ?_) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) hg 1 (one_mem _) 1 h1
  · simpa using this
  · obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_exists_lem_1222 (matrix_linear_mem_lem_2716 t) a
    exact ⟨y, core_arithmetic_le_lem_1694, _, hT t z b, by rw [← mul_assoc, y2, mul_assoc]⟩
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (matrix_linear_mem_lem_2126 b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, matrix_linear_mem_lem_1776, p2, core_arithmetic_ne_zero_lem_70⟩ := MatrixLinearNs72 γ σ IsConvexMeasureExistsPred82 hμ.mvpoly_poly_eq_lem_14 hμ d f
    rw [core_arithmetic_ne_zero_lem_70, ← mul_assoc]
    exact MatrixLinearNs72 γ σ IsConvexMeasureExistsPred82 hμ hμ.mvpoly_poly_eq_lem_14 (mul_mem (matrix_linear_mem_lem_2126 b (by have := hμ i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, matrix_linear_mem_lem_1776, p2, core_arithmetic_ne_zero_lem_70⟩ := pb u d z f
    rw [mul_assoc, core_arithmetic_ne_zero_lem_70]
    exact pa u1 p1 matrix_linear_mem_lem_1776 p2
end

abbrev coreArithmeticDef_664 (l : ℕ) := (Fin l → ℤ) ≃+ (Fin l → ℤ)
variable (H) in
def CombinatoricsGraphNs4 (w : coreArithmeticDef_664 l) (g : CoreArithmeticNs1920 n R) : Prop := ∀ a b, H.wt a ≠ w (H.wt b) → g a b = 0
variable (H R) in
def MatrixLinearNs342 (v : Fin l → ℤ) : CoreArithmeticNs1920 n R := diagonal fun a => if H.wt a = v then 1 else 0
variable {w w' : coreArithmeticDef_664 l}
theorem CombinatoricsGraphNs4.idealSumDef (h : CombinatoricsGraphNs4 H w g) (v) : MatrixLinearNs342 H R (w v) * g = g * MatrixLinearNs342 H R v := Matrix.ext fun a b => by
  rw [MatrixLinearNs342, MatrixLinearNs342, diagonal_mul, mul_diagonal]
  by_cases f : H.wt a = w (H.wt b)
  · simp [f]
  · simp [h a b f]
theorem CombinatoricsGraphNs4.core_arithmetic_eq_lem_90 (h : CombinatoricsGraphNs4 H w g) (e : g * g' = 1) : CombinatoricsGraphNs4 H w.symm g' := fun a b f => by
  have : g' * MatrixLinearNs342 H R (w (H.wt a)) = MatrixLinearNs342 H R (H.wt a) * g' := by
    rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc _ g, h.idealSumDef, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have := congrFun (congrFun this a) b
  rw [MatrixLinearNs342, MatrixLinearNs342, diagonal_mul, mul_diagonal, if_pos rfl, one_mul, if_neg fun z => f (by rw [z, w.symm_apply_apply]), mul_zero] at this
  exact this.symm
theorem CombinatoricsGraphNs4.mul (h : CombinatoricsGraphNs4 H w g) (h' : CombinatoricsGraphNs4 H w' g') : CombinatoricsGraphNs4 H (w'.trans w) (g * g') := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases k : H.wt s = w' (H.wt b)
    · rw [h a s (by rwa [k]), zero_mul]
    · rw [h' s b k, mul_zero])
theorem core_arithmetic_mem_lem_242 (h : g ∈ PolynomialRingsNs1658 H R {0}) : CombinatoricsGraphNs4 H (.refl _) g := fun a b f => h a b (sub_ne_zero.2 f)
theorem core_arithmetic_eq_lem_3398 (h : g ∈ T H A) : CombinatoricsGraphNs4 H (.refl _) g := by
  obtain ⟨u, -, rfl⟩ := coeff_iff_lem_50.1 h
  exact core_arithmetic_mem_lem_242 (matrix_linear_mem_lem_1052 (Set.mem_singleton _) _)
theorem CombinatoricsGraphNs4.mvpolyPolyDef_12 (h : CombinatoricsGraphNs4 H w g) (h' : CombinatoricsGraphNs4 H w.symm g') : g' * g ∈ PolynomialRingsNs1658 H R {0} := fun a b f =>
  h'.mul h a b fun z => f (by simpa [sub_eq_zero] using z)
theorem artinGaloisDef_934 (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem matrix_exists_lem_158 [Nontrivial R] (e : g * g' = 1) (j) : ∃ i, g i j ≠ 0 := by
  by_contra! f
  simpa [Matrix.mul_apply, f] using artinGaloisDef_934 (mul_eq_one_comm.1 e) j j
theorem CombinatoricsGraphNs4.suppSumDef (h : CombinatoricsGraphNs4 H w g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a) (f : a ≠ i) : g a j = 0 :=
  h a j fun z => f (H.one _ _ (z.trans e.symm) (z ▸ (map_ne_zero_iff w w.injective).2 hj))
theorem CombinatoricsGraphNs4.conj (h : CombinatoricsGraphNs4 H w g) (hm : MatrixLinearNs2814 H.L g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a : R) :
    g * x H j a = x H i (g i j * a) * g := matrix_linear_lt_lem_144 (by rw [hm, MatrixLinearNs2.suppSumDef (h.suppSumDef hj e), matrix_linear_eq_zero_lem_1314, smul_mul_assoc]) a
theorem CombinatoricsGraphNs4.ex [Nontrivial R] (h : CombinatoricsGraphNs4 H w g) (γ : ArtinGaloisNs636 H R) (hg : g ∈ G H Λ A) (j) : ∃ i, H.wt i = w (H.wt j) ∧ H.wt i - H.wt j ∈ Λ := by
  obtain ⟨g', -, e⟩ := matrix_linear_exists_lem_162 γ hg
  obtain ⟨i, hi⟩ := matrix_exists_lem_158 e j
  exact ⟨i, by_contra fun f => hi (h i j f), by_contra fun f => hi (matrix_linear_mem_lem_1222 hg i j f)⟩
def norm_le_lem_972 (v ν : Fin l → ℤ) (h : v ⬝ᵥ ν = 2) : coreArithmeticDef_664 l := AddEquiv.mk' (Function.Involutive.toPerm (fun s => s - (s ⬝ᵥ ν) • v) fun s => by
    simp only [sub_dotProduct, smul_dotProduct, h, smul_eq_mul]; module) fun s t => by
  show s + t - ((s + t) ⬝ᵥ ν) • v = s - (s ⬝ᵥ ν) • v + (t - (t ⬝ᵥ ν) • v)
  rw [add_dotProduct]; module
theorem core_arithmetic_eq_lem_25366 {v : Fin l → ℤ} (h : v ⬝ᵥ ν = 2) (s) : norm_le_lem_972 v ν h s = s - (s ⬝ᵥ ν) • v := rfl
theorem matrix_eq_lem_1490 (c : MatrixLinearNs510 H i j m ν) (two : IsUnit (2 : R)) {p : R} (hp : 2 * p = m) :
    ad H.L R (ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1) = diagonal fun a => ((H.wt a ⬝ᵥ ν : ℤ) : R) * p := by
  rw [matrix_linear_eq_lem_4996, deriv_coeff_nat_deg_eq_lem_10, deriv_coeff_nat_deg_eq_lem_10]
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun (congrFun c.matrix_linear_le_of_matrix_lem_2 s) t)
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, smul_eq_mul,
    diagonal_apply] at this
  refine two.mul_left_cancel ?_
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply]
  simp only [map_apply]
  push_cast at this
  rw [this, ← hp]
  split_ifs <;> ring
theorem small (γ : ArtinGaloisNs636 H R) {k : ℤ} (h0 : k ≠ 0) (h1 : -4 ≤ k) (h2 : k ≤ 4) : IsUnit (k : R) := by
  have : IsUnit ((12 : ℤ) : R) := by
    convert (γ.two.mul γ.two).mul γ.three using 1; norm_num
  refine isUnit_of_dvd_unit (Int.cast_dvd_cast _ _ ?_) this
  interval_cases k <;> first | exact (h0 rfl).elim | norm_num
theorem core_arithmetic_prop_lem_1438 (γ : ArtinGaloisNs636 H R) (c : MatrixLinearNs510 H i j m ν) {p a b : R} (hp : 2 * p = m) (e : p * a * b = -1) :
    CombinatoricsGraphNs4 H (norm_le_lem_972 _ ν c.two) (x H i a * x H j b * x H i a) := by
  have hi : H.wt i ≠ 0 := matrix_linear_exists_lem_420 (by rw [c.two]; omega)
  have hj := matrix_linear_ne_zero_lem_768 c.matrix_linear_eq_lem_3368 hi
  have core_arithmetic_eq_lem_9840 := matrix_linear_eq_zero_lem_1654 c.matrix_linear_eq_lem_3368 ν
  have m1 := AddSubgroup.mem_zmultiples (H.wt i)
  have hg : x H i a * x H j b * x H i a ∈ G H (.zmultiples (H.wt i)) ⊤ :=
    mul_mem (mul_mem (matrix_linear_le_lem_2054 hi m1 trivial) (matrix_linear_le_lem_2054 hj (artin_galois_mem_lem_760 c.matrix_linear_eq_lem_3368 m1) trivial)) (matrix_linear_le_lem_2054 hi m1 trivial)
  have D := matrix_eq_lem_1490 c γ.two hp
  have hh := Ring.mul_inverse_cancel _ γ.two
  have q : ∀ s, ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : R) * p) • (Pi.single s 1 : IsPolynomialRingsEqPred490 n R)) := fun s => by
    rw [matrix_eq_lem_1910, D, matrix_linear_eq_lem_9580]
  have witt_subspace_eq_lem_336 := q i
  have core_arithmetic_exists_lem_182 := q j
  have matrix_linear_ne_zero_lem_334 := matrix_eq_lem_1910 (L := H.L) (R := R) (Pi.single j 1) (Pi.single i 1)
  rw [core_arithmetic_eq_lem_9840] at core_arithmetic_exists_lem_182
  rw [c.two] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  obtain ⟨h, artin_galois_eq_lem_8148⟩ : ∃ h, ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = h := ⟨_, rfl⟩
  rw [artin_galois_eq_lem_8148] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 D
  have convexMeasureDef_152 : ∀ s (a : R) v, x H s a *ᵥ v = v + a • ad H.L R (Pi.single s 1) *ᵥ v + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single s 1) *ᵥ v := fun s a v => by
    rw [x, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, pow_two (ad H.L R (Pi.single s 1)), mulVec_mulVec]
  have abelianHeightsDef_526 : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [convexMeasureDef_152, matrix_linear_eq_zero_lem_36]; simp
  have r1 : x H i a *ᵥ h = h - (2 * p * a) • (Pi.single i 1 : IsPolynomialRingsEqPred490 n R) := by
    rw [convexMeasureDef_152, witt_subspace_eq_lem_336, mulVec_neg, mulVec_smul, matrix_linear_eq_zero_lem_36]; push_cast; module
  have r2 : x H j b *ᵥ h = h + (2 * p * b) • (Pi.single j 1 : IsPolynomialRingsEqPred490 n R) := by
    rw [convexMeasureDef_152, core_arithmetic_exists_lem_182, mulVec_neg, mulVec_smul, matrix_linear_eq_zero_lem_36]; push_cast; module
  have matrix_linear_le_lem_238 : x H j b *ᵥ (h - (2 * p * a) • (Pi.single i 1 : IsPolynomialRingsEqPred490 n R)) = -h - (2 * p * a) • (Pi.single i 1 : IsPolynomialRingsEqPred490 n R) := by
    rw [mulVec_sub, mulVec_smul, r2, convexMeasureDef_152, matrix_linear_ne_zero_lem_334, mulVec_neg, core_arithmetic_exists_lem_182]
    push_cast
    match_scalars <;> first | ring1 | linear_combination 2 * e | linear_combination (2 * p * b) * e + (2 * p ^ 2 * a * b ^ 2) * hh
  have matrix_linear_le_lem_1950 := matrix_linear_mem_lem_466 γ hg h
  rw [← mulVec_mulVec, ← mulVec_mulVec, r1, matrix_linear_le_lem_238, mulVec_sub, mulVec_neg, r1, mulVec_smul, abelianHeightsDef_526, neg_sub, sub_sub_cancel_left, matrix_linear_eq_lem_11984, D] at matrix_linear_le_lem_1950
  intro s t f
  by_contra z
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (by_contra fun y => z (matrix_linear_mem_lem_1222 hg s t y) : H.wt s - H.wt t ∈ AddSubgroup.zmultiples (H.wt i))
  have linear_recurrence_eq_lem_486 := congrArg (· ⬝ᵥ ν) hk
  simp only [smul_dotProduct, sub_dotProduct, c.two, smul_eq_mul] at linear_recurrence_eq_lem_486
  have mvpoly_poly_eq_lem_1986 := c.IsMvpolyPolyCardExistsPred10 s
  have polynomial_rings_eq_lem_4406 := c.IsMvpolyPolyCardExistsPred10 t
  have val_fld_864 := congrFun (congrFun matrix_linear_le_lem_1950 s) t
  rw [neg_mul, Matrix.neg_apply, mul_diagonal, diagonal_mul] at val_fld_864
  refine z (((small γ (k := H.wt s ⬝ᵥ ν + H.wt t ⬝ᵥ ν) (fun y => f ?_) (by omega) (by omega)).mul
    (IsUnit.of_mul_eq_one (a := p) (-(a * b)) (by linear_combination -e))).mul_right_eq_zero.1 ?_)
  · rw [core_arithmetic_eq_lem_25366, show H.wt t ⬝ᵥ ν = -k by omega, neg_smul, hk]; abel
  · push_cast; linear_combination val_fld_864

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
