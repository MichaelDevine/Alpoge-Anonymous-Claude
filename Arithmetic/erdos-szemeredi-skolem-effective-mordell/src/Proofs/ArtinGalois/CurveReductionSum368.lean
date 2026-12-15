module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23
public import Proofs.MatrixLinear.CurveReductionArtinGaloisEq

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

section h_step_hyp_60744

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]

private def sumDef_368 (N n : ℕ) (a : Fin N × Fin n → R) : R[X][Y] :=
  ∑ j : Fin n, C (∑ i : Fin N, C (a (i, j)) * X ^ (i : ℕ)) * Y ^ (j : ℕ)

private theorem sum_eq_lem_468 (x y : A) (N n : ℕ) (a : Fin N × Fin n → R) :
    aevalAeval x y (sumDef_368 N n a) =
      ∑ p, algebraMap R A (a p) * (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  simp [sumDef_368, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc]

private theorem artin_galois_eq_lem_5894 (f : R →+* S) (N n : ℕ) (a : Fin N × Fin n → R) :
    (sumDef_368 N n a).map (mapRingHom f) = sumDef_368 N n (f ∘ a) := by
  simp [sumDef_368, Polynomial.map_sum]

private theorem deg_lt_lem_42 (N n : ℕ) (a : Fin N × Fin n → R) :
    (sumDef_368 N n a).degree < n :=
  degree_sum_fin_lt _

private theorem coeff_eq_of_deg_sum_lem_6 {T : Type} [CommRing T] {r : T[X]} {m : ℕ}
    (h : r.degree < m) :
    ∑ i : Fin m, C (r.coeff i) * X ^ (i : ℕ) = r :=
  (sum_fin (fun i a => C a * X ^ i) (fun _ => by simp) h).trans (sum_C_mul_X_pow_eq r)

private theorem coeff_exists_of_deg_lem (q : R[X][Y]) {n : ℕ} (hq : q.degree < n) :
    ∃ N, q = sumDef_368 N n fun p => (q.coeff p.2).coeff p.1 := by
  refine ⟨q.support.sup (fun j => (q.coeff j).natDegree) + 1, ?_⟩
  have hN (j : ℕ) :
      (q.coeff j).degree < ((q.support.sup fun j => (q.coeff j).natDegree) + 1 : ℕ) := by
    by_cases hj : q.coeff j = 0
    · simp [hj]
    · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le ?_))
      exact Finset.le_sup (f := fun j => (q.coeff j).natDegree) (mem_support_iff.2 hj)
  calc q = ∑ j : Fin n, C (q.coeff j) * Y ^ (j : ℕ) := (coeff_eq_of_deg_sum_lem_6 hq).symm
    _ = _ := by simp only [sumDef_368, coeff_eq_of_deg_sum_lem_6 (hN _)]

end h_step_hyp_60744

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] {x y : K} {G : k[X][Y]}

theorem ArtinGaloisNs1122.witt_subspace_exists_of_supp_lem
    (h : ArtinGaloisNs1122 (algebraMap K L x) (algebraMap K L y) G) {q : k[X][Y]}
    (hq : q.degree < G.natDegree) {w : K}
    (hw : aevalAeval (algebraMap K L x) (algebraMap K L y) q = algebraMap K L w) :
    ∃ q₀ : F[X][Y], q₀.map (mapRingHom (algebraMap F k)) = q ∧ aevalAeval x y q₀ = w := by
  obtain ⟨N, h_dvd_hyp_110⟩ := coeff_exists_of_deg_lem q hq
  let m : Fin N × Fin G.natDegree → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  let u : Option (Fin N × Fin G.natDegree) → K := fun o => o.elim w m
  let c : Option (Fin N × Fin G.natDegree) → k :=
    fun o => o.elim (-1) fun p => (q.coeff p.2).coeff p.1
  have core_arithmetic_eq_lem_15176 : aevalAeval (algebraMap K L x) (algebraMap K L y) q =
      ∑ p : Fin N × Fin G.natDegree, algebraMap k L ((q.coeff p.2).coeff p.1) *
        (algebraMap K L x ^ (p.1 : ℕ) * algebraMap K L y ^ (p.2 : ℕ)) := by
    conv_lhs => rw [h_dvd_hyp_110]
    rw [sum_eq_lem_468]
  have hc : ∑ i, c i • algebraMap K L (u i) = 0 := by
    rw [Fintype.sum_option]
    simp only [c, u, m, Option.elim, map_mul, map_pow, Algebra.smul_def]
    rw [← core_arithmetic_eq_lem_15176, hw, map_neg, map_one, neg_one_mul, neg_add_cancel]
  have hmem := submodule_abs_sum_eq_zero_lem (F := F) (k := k) (L := L) u hc
  obtain ⟨a, ha, ha0⟩ :
      ∃ a : Option (Fin N × Fin G.natDegree) → F, ∑ i, a i • u i = 0 ∧ a none ≠ 0 := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    have hle : Submodule.span k
        ((fun (a : Option (Fin N × Fin G.natDegree) → F) i => algebraMap F k (a i)) ''
          {a | ∑ i, a i • u i = 0}) ≤
        LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ => k) none) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simp [coeff_ne_zero_of_val_lem a ha]
    simpa [c] using hle hmem
  set b : Fin N × Fin G.natDegree → F := fun p => -(a none)⁻¹ * a (some p)
  have hw₀ : aevalAeval x y (sumDef_368 N G.natDegree b) = w := by
    rw [Fintype.sum_option] at ha
    have hA : algebraMap F K (a none) ≠ 0 := by simpa using ha0
    simp only [u, m, Option.elim, Algebra.smul_def] at ha
    simp only [sum_eq_lem_468, b, map_mul, map_neg, map_inv₀, neg_mul, mul_assoc,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right ha]
    field_simp
  refine ⟨sumDef_368 N G.natDegree b, sub_eq_zero.1 (h.artin_galois_eq_zero_of_deg_nat_deg_lem_2 ?_ ?_), hw₀⟩
  · rw [artin_galois_eq_lem_5894]
    exact (degree_sub_le _ _).trans_lt (max_lt (deg_lt_lem_42 _ _ _) hq)
  · rw [map_sub, artin_galois_eq_lem_5894, sum_eq_lem_468, hw, ← hw₀, sum_eq_lem_468]
    simp [map_sum, ← IsScalarTower.algebraMap_apply]

theorem ArtinGaloisNs1122.core_arithmetic_eq_lem_18102 [Algebra.IsAlgebraic F k]
    (h : ArtinGaloisNs1122 (algebraMap K L x) (algebraMap K L y) G) :
    ∃ G₀ : F[X][Y], G₀.map (mapRingHom (algebraMap F k)) = G ∧ ArtinGaloisNs1122 x y G₀ := by
  have IsPolyCoeffNatDegLePred6 : (G - Y ^ G.natDegree).degree < (G.natDegree : WithBot ℕ) := by
    have hG := h.monic
    rw [← degree_eq_natDegree hG.ne_zero]
    exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]) hG.ne_zero
      (by rw [hG.leadingCoeff, leadingCoeff_X_pow])
  obtain ⟨q₀, mvpoly_poly_coeff_eq_lem_106, hq₀⟩ :=
    h.witt_subspace_exists_of_supp_lem (F := F) (q := G - Y ^ G.natDegree) IsPolyCoeffNatDegLePred6 (w := -y ^ G.natDegree)
    (by rw [map_sub, h.aeval_eq_zero]; simp)
  have hinj : Function.Injective (mapRingHom (algebraMap F k)) :=
    Polynomial.map_injective _ (algebraMap F k).injective
  have hG₀ : (q₀ + Y ^ G.natDegree).map (mapRingHom (algebraMap F k)) = G := by
    simp [Polynomial.map_add, mvpoly_poly_coeff_eq_lem_106]
  have hx := (matrix_linear_iff_lem_856 (F := F) k L).1 h.transcendental
  refine ⟨_, hG₀, ⟨hx, ?_, ?_, ?_, ?_⟩⟩
  · apply hinj
    rw [← leadingCoeff_map_of_injective hinj, hG₀, h.monic.leadingCoeff, map_one]
  · rw [map_add, hq₀]
    simp
  · apply matrix_linear_eq_lem_5094 (k := k) (L := L)
    rw [Set.image_pair]
    exact h.artin_galois_eq_lem_5068
  · rw [← natDegree_map_eq_of_injective hinj, hG₀, h.natDegree_eq,
      finrank_eq_lem_252 k L hx]

end Arithmetic2.CurveReduction
