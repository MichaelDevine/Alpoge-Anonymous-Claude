module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24
public import Proofs.IntermediateField.IntermediateFieldPolyFinrank12

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

section h_step_53757

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]

private def polySumDef_22 (N n : ℕ) (a : Fin N × Fin n → R) : R[X][Y] :=
  ∑ j : Fin n, C (∑ i : Fin N, C (a (i, j)) * X ^ (i : ℕ)) * Y ^ (j : ℕ)

private theorem alg_hom_sum_lem_2 (x y : A) (N n : ℕ) (a : Fin N × Fin n → R) :
    aevalAeval x y (polySumDef_22 N n a) =
      ∑ p, algebraMap R A (a p) * (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  simp [polySumDef_22, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc]

private theorem eq_of_ring_hom_lem_260 (f : R →+* S) (N n : ℕ) (a : Fin N × Fin n → R) :
    (polySumDef_22 N n a).map (mapRingHom f) = polySumDef_22 N n (f ∘ a) := by
  simp [polySumDef_22, Polynomial.map_sum]

private theorem aux_lt_lem_1247 (N n : ℕ) (a : Fin N × Fin n → R) :
    (polySumDef_22 N n a).degree < n :=
  degree_sum_fin_lt _

private theorem coeff_sum_eq_of_poly_lem_11 {T : Type} [CommRing T] {r : T[X]} {m : ℕ}
    (h : r.degree < m) :
    ∑ i : Fin m, C (r.coeff i) * X ^ (i : ℕ) = r :=
  (sum_fin (fun i a => C a * X ^ i) (fun _ => by simp) h).trans (sum_C_mul_X_pow_eq r)

private theorem coeff_eq_of_poly_lem_31 (q : R[X][Y]) {n : ℕ} (hq : q.degree < n) :
    ∃ N, q = polySumDef_22 N n fun p => (q.coeff p.2).coeff p.1 := by
  refine ⟨q.support.sup (fun j => (q.coeff j).natDegree) + 1, ?_⟩
  have hN (j : ℕ) :
      (q.coeff j).degree < ((q.support.sup fun j => (q.coeff j).natDegree) + 1 : ℕ) := by
    by_cases hj : q.coeff j = 0
    · simp [hj]
    · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le ?_))
      exact Finset.le_sup (f := fun j => (q.coeff j).natDegree) (mem_support_iff.2 hj)
  calc q = ∑ j : Fin n, C (q.coeff j) * Y ^ (j : ℕ) := (coeff_sum_eq_of_poly_lem_11 hq).symm
    _ = _ := by simp only [polySumDef_22, coeff_sum_eq_of_poly_lem_11 (hN _)]

end h_step_53757

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] {x y : K} {G : k[X][Y]}

theorem AuxNs2547.aux_eq_lem_5312
    (h : AuxNs2547 (algebraMap K L x) (algebraMap K L y) G) {q : k[X][Y]}
    (hq : q.degree < G.natDegree) {w : K}
    (hw : aevalAeval (algebraMap K L x) (algebraMap K L y) q = algebraMap K L w) :
    ∃ q₀ : F[X][Y], q₀.map (mapRingHom (algebraMap F k)) = q ∧ aevalAeval x y q₀ = w := by
  obtain ⟨N, h_step_23624⟩ := coeff_eq_of_poly_lem_31 q hq
  let m : Fin N × Fin G.natDegree → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  let u : Option (Fin N × Fin G.natDegree) → K := fun o => o.elim w m
  let c : Option (Fin N × Fin G.natDegree) → k :=
    fun o => o.elim (-1) fun p => (q.coeff p.2).coeff p.1
  have aux_sym_6589 : aevalAeval (algebraMap K L x) (algebraMap K L y) q =
      ∑ p : Fin N × Fin G.natDegree, algebraMap k L ((q.coeff p.2).coeff p.1) *
        (algebraMap K L x ^ (p.1 : ℕ) * algebraMap K L y ^ (p.2 : ℕ)) := by
    conv_lhs => rw [h_step_23624]
    rw [alg_hom_sum_lem_2]
  have hc : ∑ i, c i • algebraMap K L (u i) = 0 := by
    rw [Fintype.sum_option]
    simp only [c, u, m, Option.elim, map_mul, map_pow, Algebra.smul_def]
    rw [← aux_sym_6589, hw, map_neg, map_one, neg_one_mul, neg_add_cancel]
  have hmem := submodule_alg_hom_eq_zero_lem (F := F) (k := k) (L := L) u hc
  obtain ⟨a, ha, ha0⟩ :
      ∃ a : Option (Fin N × Fin G.natDegree) → F, ∑ i, a i • u i = 0 ∧ a none ≠ 0 := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    have hle : Submodule.span k
        ((fun (a : Option (Fin N × Fin G.natDegree) → F) i => algebraMap F k (a i)) ''
          {a | ∑ i, a i • u i = 0}) ≤
        LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ => k) none) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simp [aux_sym_8036 a ha]
    simpa [c] using hle hmem
  set b : Fin N × Fin G.natDegree → F := fun p => -(a none)⁻¹ * a (some p)
  have hw₀ : aevalAeval x y (polySumDef_22 N G.natDegree b) = w := by
    rw [Fintype.sum_option] at ha
    have hA : algebraMap F K (a none) ≠ 0 := by simpa using ha0
    simp only [u, m, Option.elim, Algebra.smul_def] at ha
    simp only [alg_hom_sum_lem_2, b, map_mul, map_neg, map_inv₀, neg_mul, mul_assoc,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right ha]
    field_simp
  refine ⟨polySumDef_22 N G.natDegree b, sub_eq_zero.1 (h.eq_zero_of_poly_lem_7 ?_ ?_), hw₀⟩
  · rw [eq_of_ring_hom_lem_260]
    exact (degree_sub_le _ _).trans_lt (max_lt (aux_lt_lem_1247 _ _ _) hq)
  · rw [map_sub, eq_of_ring_hom_lem_260, alg_hom_sum_lem_2, hw, ← hw₀, alg_hom_sum_lem_2]
    simp [map_sum, ← IsScalarTower.algebraMap_apply]

theorem AuxNs2547.aux_sym_7831 [Algebra.IsAlgebraic F k]
    (h : AuxNs2547 (algebraMap K L x) (algebraMap K L y) G) :
    ∃ G₀ : F[X][Y], G₀.map (mapRingHom (algebraMap F k)) = G ∧ AuxNs2547 x y G₀ := by
  have aux_sym_8921 : (G - Y ^ G.natDegree).degree < (G.natDegree : WithBot ℕ) := by
    have hG := h.monic
    rw [← degree_eq_natDegree hG.ne_zero]
    exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]) hG.ne_zero
      (by rw [hG.leadingCoeff, leadingCoeff_X_pow])
  obtain ⟨q₀, aux_sym_5060, hq₀⟩ :=
    h.aux_eq_lem_5312 (F := F) (q := G - Y ^ G.natDegree) aux_sym_8921 (w := -y ^ G.natDegree)
    (by rw [map_sub, h.aeval_eq_zero]; simp)
  have hinj : Function.Injective (mapRingHom (algebraMap F k)) :=
    Polynomial.map_injective _ (algebraMap F k).injective
  have hG₀ : (q₀ + Y ^ G.natDegree).map (mapRingHom (algebraMap F k)) = G := by
    simp [Polynomial.map_add, aux_sym_5060]
  have hx := (alg_hom_iff_lem_42 (F := F) k L).1 h.transcendental
  refine ⟨_, hG₀, ⟨hx, ?_, ?_, ?_, ?_⟩⟩
  · apply hinj
    rw [← leadingCoeff_map_of_injective hinj, hG₀, h.monic.leadingCoeff, map_one]
  · rw [map_add, hq₀]
    simp
  · apply eq_of_alg_hom_lem_106 (k := k) (L := L)
    rw [Set.image_pair]
    exact h.aux_sym_5582
  · rw [← natDegree_map_eq_of_injective hinj, hG₀, h.natDegree_eq,
      finrank_alg_hom_eq_lem_14 k L hx]

end aux_sym_5167.aux_sym_3096
