import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct322
import Proofs.CoreArithmetic.CoreArithmeticNs50WittSubspaceMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs364
open ArtinGaloisNs1868.V Polynomial
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} {d : Derivation K L L} {k : ℕ}
  {Δ : SchemesCurvesNs262 K L m} {R : Subring K}

theorem core_arithmetic_ne_zero_lem_16 (h : Δ.CoreArithmeticNs3170 R Q d k) (b : Bool) : Δ.u b ≠ 0 := by
  obtain ⟨β, -, hβ⟩ := h.cover b
  obtain ⟨c, hc, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hβ ▸ one_ne_zero)
  exact fun e => (h.artin_galois_eq_lem_7100 b c hc).2.2.2.2.1 (by rw [e, zero_div])

theorem abs_le_lem_318 {y : L} (hy : ArtinGaloisNs544 R Δ.e y) (b : Bool) : y / Δ.u b ∈ Δ.ring R b := by
  obtain ⟨a, ha, rfl⟩ := hy
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, mul_div_assoc]
  exact mul_mem (core_arithmetic_iff_lem_466 (ha i)) (witt_subspace_mem_lem_370 ⟨i, rfl⟩)

theorem artin_galois_mem_lem_880 (h : Δ.CoreArithmeticNs3170 R Q d k) (W : ValuationSubring L) (hW : ∀ a ∈ R, algebraMap K L a ∈ W) :
    ∃ b, Δ.ring R b ≤ W.toSubring := by
  have : ∃ b, Δ.φ b ∈ W := (W.mem_or_inv_mem Δ.f).elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨b, hb⟩ := this
  refine ⟨b, ideal_eventually_lem.2 ⟨hW, ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  have le : gen R {Δ.φ b} ≤ W.toSubring := ideal_eventually_lem.2 ⟨hW, Set.singleton_subset_iff.2 hb⟩
  have hi : IsIntegral W (Δ.e i / Δ.u b) :=
    (core_arithmetic_iff_lem_894.1 (h.integral b i)).map_of_comp_eq (Subring.inclusion le) (RingHom.id L) rfl
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact show Δ.e i / Δ.u b ∈ W from hw ▸ w.2

theorem artin_galois_mem_lem_720 (c : ComplexAnalyticNs64 K L m) {C : Subring L} {p : K[X][Y]} (hp : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C)
    (h : c.φ ∈ C) (h' : c.z ∈ C) : c.val p ∈ C := by
  rw [ComplexAnalyticNs64.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem h' _)
  rw [Algebra.smul_def]
  exact mul_mem (hp i j) (pow_mem h _)

theorem matrix_linear_mem_lem_1640 (h : Δ.CoreArithmeticNs3170 R Q d k) {b : Bool} {c : ComplexAnalyticNs64 K L m} (hc : c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b) : c.val c.h ∈ Δ.ring R b := by
  obtain ⟨h1, h2, h3, -⟩ := h.artin_galois_eq_lem_7100 b c hc
  exact artin_galois_mem_lem_720 c (fun i j => core_arithmetic_iff_lem_466 (h2.coeff i j).2) (h1 ▸ (h.mem b).2) h3

theorem core_arithmetic_eq_lem_16904 (h : Δ.CoreArithmeticNs3170 R Q d k) {b : Bool} {c : ComplexAnalyticNs64 K L m} (hc : c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b) :
    Subring.closure (insert (c.val c.h)⁻¹ (Δ.ring R b : Set L)) = c.ring R := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.artin_galois_eq_lem_7100 b c hc
  apply le_antisymm
  · rw [Subring.closure_le, Set.insert_subset_iff]
    exact ⟨witt_subspace_mem_lem_370 (by simp), ideal_eventually_lem.2 ⟨fun a => core_arithmetic_iff_lem_466, Set.range_subset_iff.2 h4⟩⟩
  · refine ideal_eventually_lem.2 ⟨fun a ha => Subring.subset_closure (.inr (core_arithmetic_iff_lem_466 ha)), ?_⟩
    rintro _ (rfl | rfl | rfl)
    · exact Subring.subset_closure (.inr (h1 ▸ (h.mem b).2))
    · exact Subring.subset_closure (.inr h3)
    · exact Subring.subset_closure (.inl rfl)

theorem artin_galois_le_lem_702 (h : Δ.CoreArithmeticNs3170 R Q d k) (W : ValuationSubring L) {b : Bool} (hW : Δ.ring R b ≤ W.toSubring) :
    ∃ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, c.ring R ≤ W.toSubring := by
  obtain ⟨β, hb, hβ⟩ := h.cover b
  have : ∃ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, 1 ≤ W.valuation (β c * c.val c.h) := by
    by_contra! H
    have := W.valuation.map_sum_lt one_ne_zero H
    simp [hβ] at this
  obtain ⟨c, hc, h1⟩ := this
  refine ⟨c, hc, ?_⟩
  rw [← core_arithmetic_eq_lem_16904 h hc, Subring.closure_le, Set.insert_subset_iff]
  refine ⟨(W.valuation_le_one_iff _).1 ?_, hW⟩
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ (h1.trans ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hb c)))

variable (A : MatrixLinearNs52 Q d k)

def artinGaloisDef_50 (x : Fin A.n × Σ j, Fin (A.Δ j).n ⊕ Bool) : L :=
  if x.2.1 ∈ A.J then algebraMap K L (A.ρ x.1 * A.r x.2.1) * x.2.2.elim (A.Δ x.2.1).e (A.Δ x.2.1).u else 0

theorem core_arithmetic_ne_zero_lem_780 {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) : artinGaloisDef_50 A (j, ⟨j, .inr b⟩) ≠ 0 := by
  simp [artinGaloisDef_50, hj, (A.ne j hj).1, (A.ne j hj).2, core_arithmetic_ne_zero_lem_16 (A.good j hj) b]

theorem core_arithmetic_eq_lem_20666 [CharZero K] {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) :
    mvpoly_poly_finrank_eq_zero_lem (artinGaloisDef_50 A) (j, ⟨j, .inr b⟩) = (A.Δ j).ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) b := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have h1 := (map_ne_zero (algebraMap K L)).2 (A.ne j hj).1
  have h2 := (map_ne_zero (algebraMap K L)).2 (A.ne j hj).2
  have h3 := core_arithmetic_ne_zero_lem_16 (A.good j hj) b
  apply le_antisymm
  · rw [mvpoly_poly_finrank_eq_zero_lem, Subring.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨⟨i, j', a⟩, rfl⟩)
    · rw [← map_ratCast (algebraMap K L)]
      exact core_arithmetic_iff_lem_466 (Subring.subset_closure (.inl ⟨q, rfl⟩))
    by_cases hj' : j' ∈ A.J
    swap
    · simp [artinGaloisDef_50, hj']
    obtain ⟨-, g1, g2⟩ := A.glue j hj j' hj'
    have g : ArtinGaloisNs544 (mvpoly_poly_finrank_eq_zero_lem A.ρ j) (A.Δ j).e ((A.r j' / A.r j) • a.elim (A.Δ j').e (A.Δ j').u) := by
      cases a
      · exact g1 _
      · exact g2 _
    have hi : A.ρ i / A.ρ j ∈ mvpoly_poly_finrank_eq_zero_lem A.ρ j := Subring.subset_closure (.inr ⟨i, rfl⟩)
    have := mul_mem (core_arithmetic_iff_lem_466 hi) (abs_le_lem_318 g b)
    convert SetLike.mem_coe.2 this using 1
    simp only [artinGaloisDef_50, hj, hj', ite_true, map_mul, map_div₀, Algebra.smul_def, Sum.elim_inr]
    field_simp
  · refine ideal_eventually_lem.2 ⟨?_, ?_⟩
    · change mvpoly_poly_finrank_eq_zero_lem A.ρ j ≤ Subring.comap (algebraMap K L) (mvpoly_poly_finrank_eq_zero_lem (artinGaloisDef_50 A) (j, ⟨j, .inr b⟩))
      rw [mvpoly_poly_finrank_eq_zero_lem, Subring.closure_le]
      rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
      · exact Subring.subset_closure (.inl ⟨q, (map_ratCast _ _).symm⟩)
      · refine Subring.subset_closure (.inr ⟨(i, ⟨j, .inr b⟩), ?_⟩)
        simp only [artinGaloisDef_50, hj, ite_true, map_mul, map_div₀, Sum.elim_inr]
        field_simp
    · rintro _ ⟨i, rfl⟩
      refine Subring.subset_closure (.inr ⟨(j, ⟨j, .inl i⟩), ?_⟩)
      simp only [artinGaloisDef_50, hj, ite_true, map_mul, Sum.elim_inr, Sum.elim_inl]
      field_simp

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs364
