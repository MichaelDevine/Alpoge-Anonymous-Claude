import Proofs.ArtinGalois.PolynomialRingsNsConvexMeasureEq
set_option autoImplicit false

namespace ArtinGaloisNs2890.C
open PolynomialRingsNs Polynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [MatrixLinearNs232 k Φ]
  [Field E] [Algebra k E] [MatrixLinearNs232 k E] [Field L] [Algebra k L] [MatrixLinearNs232 k L]

def MatrixLinearNs2330 (O : Place k Φ) (a : Φ) : Prop := ∀ v, v ≠ O → v.ArtinGaloisNs3068 a 0
structure ArtinGaloisNs144 (O : Place k Φ) (x : Φ) : Prop where
  reg : MatrixLinearNs2330 O x
  neg : O.nat_deg_exists_lem x < 0
  min : ∀ a, MatrixLinearNs2330 O a → O.nat_deg_exists_lem a < 0 → O.nat_deg_exists_lem a ≤ O.nat_deg_exists_lem x
variable {O : Place k Φ} {a x : Φ}

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem artin_galois_iff_lem_36 (v : Place k Φ) {n : ℤ} (hn : n ≤ 0) : v.ArtinGaloisNs3068 a n ↔ n ≤ v.nat_deg_exists_lem a :=
  v.artin_galois_iff_lem_442.trans ⟨fun h => h.elim (fun e => by simpa [e] using hn) id, .inr⟩
theorem MatrixLinearNs2330.convex_measure_eq_lem_3452 (h : MatrixLinearNs2330 O a) : (deg_ne_lem k a : ℤ) = max (-O.nat_deg_exists_lem a) 0 := by
  rw [← artin_galois_le_of_sum_lem_14, finsum_eq_single _ O fun v core_arithmetic_eq_lem_15176 => max_eq_right (neg_nonpos.2 ((artin_galois_iff_lem_36 v le_rfl).1 (h v core_arithmetic_eq_lem_15176)))]
theorem MatrixLinearNs2330.const (h : MatrixLinearNs2330 O a) (h0 : 0 ≤ O.nat_deg_exists_lem a) : ∃ c : k, a = algebraMap k Φ c := by
  by_contra e
  have h1 := matrix_linear_lt_lem_2 (matrix_linear_ne_lem_2.2 (not_exists.1 e))
  have h2 := h.convex_measure_eq_lem_3452
  omega
omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem MatrixLinearNs2330.mvpolyPolyIdealDef_66 (h : MatrixLinearNs2330 O x) (α β : k) : MatrixLinearNs2330 O (α • x + algebraMap k Φ β) :=
  fun v core_arithmetic_eq_lem_15176 => ((h v core_arithmetic_eq_lem_15176).smul α).add (v.artin_galois_eq_lem_1500 β)
theorem ArtinGaloisNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 (h : ArtinGaloisNs144 O x) (ha : MatrixLinearNs2330 O a) (h1 : O.nat_deg_exists_lem x ≤ O.nat_deg_exists_lem a) : ∃ α β : k, a = α • x + algebraMap k Φ β := by
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  obtain ⟨α, hα⟩ := O.abelian_heights_prop_of_mvpoly_poly_lem_34 (u := a * x⁻¹) (by
    simpa using ((O.artin_galois_iff_lem_220 a).mono h1).mul (O.artin_galois_iff_lem_220 x⁻¹))
  have h2 := hα.mul (O.artin_galois_iff_lem_220 x)
  rw [sub_mul, inv_mul_cancel_right₀ x0, ← Algebra.smul_def, artin_galois_iff_lem_36 _ (by have := h.neg; omega)] at h2
  have h3 : MatrixLinearNs2330 O (a - α • x) := fun v core_arithmetic_eq_lem_15176 => (ha v core_arithmetic_eq_lem_15176).core_arithmetic_prop_lem_12 ((h.reg v core_arithmetic_eq_lem_15176).smul α)
  obtain ⟨β, e⟩ := h3.const (by_contra fun n => by have := h.min _ h3 (not_le.1 n); omega)
  exact ⟨α, β, by rw [← e, add_sub_cancel]⟩
omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem ArtinGaloisNs144.mvpolyPolyIdealDef_66 (h : ArtinGaloisNs144 O x) {α : k} (hα : α ≠ 0) (β : k) :
    ArtinGaloisNs144 O (α • x + algebraMap k Φ β) ∧ O.nat_deg_exists_lem (α • x + algebraMap k Φ β) = O.nat_deg_exists_lem x := by
  have h1 := (artin_galois_iff_lem_36 O h.neg.le).1 (((O.artin_galois_iff_lem_220 x).smul α).add ((O.artin_galois_eq_lem_1500 β).mono h.neg.le))
  have h2 : O.nat_deg_exists_lem (α • x + algebraMap k Φ β) < 0 := by_contra fun n => by
    have h3 := (((artin_galois_iff_lem_36 O le_rfl).2 (not_lt.1 n)).core_arithmetic_prop_lem_12 (O.artin_galois_eq_lem_1500 β)).smul α⁻¹
    rw [add_sub_cancel_right, inv_smul_smul₀ hα, artin_galois_iff_lem_36 O le_rfl] at h3
    exact h3.not_gt h.neg
  exact ⟨⟨h.reg.mvpolyPolyIdealDef_66 α β, h2, fun a b c => (h.min a b c).trans h1⟩, (h.min _ (h.reg.mvpolyPolyIdealDef_66 α β) h2).antisymm h1⟩
omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem artin_galois_exists_lem_170 (h : MatrixLinearNs2330 O a) (h0 : O.nat_deg_exists_lem a < 0) : ∃ x, ArtinGaloisNs144 O x ∧ O.nat_deg_exists_lem a ≤ O.nat_deg_exists_lem x := by
  obtain ⟨_, ⟨x, h1, h2, rfl⟩, h3⟩ := Int.exists_greatest_of_bdd (P := fun n => ∃ x, MatrixLinearNs2330 O x ∧ n < 0 ∧ O.nat_deg_exists_lem x = n)
    ⟨0, fun _ ⟨_, _, e, _⟩ => e.le⟩ ⟨_, a, h, h0, rfl⟩
  exact ⟨x, ⟨h1, h2, fun b c d => h3 _ ⟨b, c, d, rfl⟩⟩, h3 _ ⟨a, h, h0, rfl⟩⟩

theorem ArtinGaloisNs144.ideal_mem_of_mvpoly_poly_lem (h : ArtinGaloisNs144 O x) {m n : ℕ} (hm : -(m : ℤ) ≤ O.nat_deg_exists_lem x) (S : Finset (Place k Φ)) (hS : O ∉ S)
    (hn : m * n < S.card) : ∃ V : Finset k, n < V.card ∧ ∀ c ∈ V, ∃ v ∈ S, v.ArtinGaloisNs3068 (x - algebraMap k Φ c) 1 := by
  classical
  choose! c hc using fun v (core_arithmetic_eq_lem_15176 : v ∈ S) => v.abelian_heights_prop_of_mvpoly_poly_lem_34 (h.reg v fun e => hS (e ▸ core_arithmetic_eq_lem_15176))
  refine ⟨S.image c, Nat.lt_of_mul_lt_mul_left (hn.trans_le (Finset.card_le_mul_card_image S m fun b _ => ?_)),
    fun b hb => (Finset.mem_image.1 hb).elim fun v e => ⟨v, e.1, by rw [← e.2]; exact hc v e.1⟩⟩
  obtain ⟨h1, h2⟩ := h.mvpolyPolyIdealDef_66 one_ne_zero (-b)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  have h0 : x - algebraMap k Φ b ≠ 0 := fun e => by simpa [e] using h1.neg
  obtain ⟨T, t1, t2⟩ := sum_iff_lem_92 (k := k) (x - algebraMap k Φ b)
  have h3 := Finset.card_le_card (show S.filter (c · = b) ⊆ T from fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨e1, rfl⟩ := Finset.mem_filter.1 core_arithmetic_eq_lem_15176
    exact (t1 v).2 ((v.artin_galois_iff_lem_16 h0).1 (hc v e1)))
  have h4 := Finset.card_nsmul_le_sum T _ (1 : ℤ) fun v core_arithmetic_eq_lem_15176 => (t1 v).1 core_arithmetic_eq_lem_15176
  rw [t2, h1.reg.convex_measure_eq_lem_3452, h2, nsmul_one] at h4
  omega

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem coeff_sum_prod_mem_lem_10 (W : Place k Φ) {ι : Type} (s : Finset ι) (ρ : ι → Φ) (n : ι → ℤ) (h : ∀ i, n i ≤ 0 ∧ W.ArtinGaloisNs3068 (ρ i) (n i)) :
    ∀ j, W.ArtinGaloisNs3068 ((∏ i ∈ s, (X - C (ρ i))).coeff j) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; rw [Finset.prod_empty, coeff_one]; split_ifs; exacts [W.matrix_linear_eq_lem_7612, W.matrix_linear_eq_lem_12404 _]
  | insert i s hi ih =>
    intro j
    rw [Finset.prod_insert hi, Finset.sum_insert hi, sub_mul, coeff_sub, coeff_C_mul]
    refine Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_12 ?_ ((h i).2.mul (ih j))
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact W.matrix_linear_eq_lem_12404 _
    · rw [coeff_X_mul]; exact (ih j).mono (by have := (h i).1; omega)

theorem artin_galois_eq_lem_8430 {M : Type} [Field M] [Algebra k M] [MatrixLinearNs232 k M] (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) :
    artinGaloisDef_56 (ψ.comp φ) = artinGaloisDef_56 ψ * artinGaloisDef_56 φ := by
  obtain ⟨t, h1, -⟩ := MatrixLinearNs232.out (k := k) (Φ := E)
  have h2 := artin_galois_le_lem_2252 (k := k) ![t, 1] 0 1
  have h3 := matrix_linear_lt_lem_2 h1
  have h4 := (linear_recurrence_eq_lem_410 (ψ.comp φ) ![t, 1]).symm.trans (linear_recurrence_eq_lem_410 ψ fun i => φ (![t, 1] i))
  rw [linear_recurrence_eq_lem_410 φ, ← mul_assoc] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at h2
  exact_mod_cast mul_right_cancel₀ (by omega) h4

theorem irred_coeff_deg_eq_zero_lem (φ : E →ₐ[k] L) {O : Place k L} {x : L} (h : MatrixLinearNs2330 O x) (h0 : O.nat_deg_exists_lem x ≤ 0) :
    ∃ p : E[X], p.Monic ∧ Irreducible p ∧ p.natDegree ≤ artinGaloisDef_56 φ ∧ p.eval₂ (φ : E →+* L) x = 0 ∧
      (∀ q : E[X], q.degree < p.degree → q.eval₂ (φ : E →+* L) x = 0 → q = 0) ∧
      ∀ j, MatrixLinearNs2330 (tensor_liouville_le_lem_2 φ O) (p.coeff j) ∧ O.nat_deg_exists_lem x ≤ (tensor_liouville_le_lem_2 φ O).nat_deg_exists_lem (p.coeff j) := by
  classical
  letI : Algebra E L := (φ : E →+* L).toAlgebra
  haveI : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have e0 : Module.finrank E L = artinGaloisDef_56 φ :=
    Algebra.finrank_eq_of_equiv_equiv φ.equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ artin_galois_lt_lem_434 φ)
  have hx : IsIntegral E x := .of_finite E x
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  let j : E →ₐ[k] M := IsScalarTower.toAlgHom k E M
  haveI : MatrixLinearNs232 k M := by
    obtain ⟨t, h1, -⟩ := MatrixLinearNs232.out (k := k) (Φ := E)
    have := (MatrixLinearStruct102 (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, matrix_linear_finite_lem_2 ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact MatrixLinearStruct102.2
  have sp : ((minpoly E x).map (algebraMap E M)).Splits := by
    rw [← minpoly.algebraMap_eq (algebraMap L M).injective]
    exact Normal.splits inferInstance _
  have e1 := sp.eq_prod_roots_of_monic ((minpoly.monic hx).map _)
  have e2 := (card_roots' ((minpoly E x).map (algebraMap E M))).trans (natDegree_map_le.trans (minpoly.natDegree_le x))
  have matrix_linear_eq_lem_9940 : ∀ ρ ∈ ((minpoly E x).map (algebraMap E M)).roots, ∃ ψ : L →ₐ[k] M, ψ x = ρ ∧ ψ.comp φ = j := fun ρ hρ => by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := E) (x := ρ) (y := algebraMap L M x) (.of_finite E _) (by
      rw [minpoly.algebraMap_eq (algebraMap L M).injective, aeval_def, ← eval_map]
      exact isRoot_of_mem_roots hρ)
    exact ⟨((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k, hσ,
      AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes⟩
  obtain ⟨n, ρ, matrix_linear_eq_lem_662⟩ : ∃ (n : ℕ) (ρ : Fin n → M), ((minpoly E x).map (algebraMap E M)).roots = Finset.univ.val.map ρ := by
    induction ((minpoly E x).map (algebraMap E M)).roots using Quotient.inductionOn with
    | h l => exact ⟨_, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  rw [matrix_linear_eq_lem_662] at e1 e2 matrix_linear_eq_lem_9940
  rw [Multiset.card_map, Finset.card_val, Finset.card_fin, e0] at e2
  choose ψ p1 p2 using fun i => matrix_linear_eq_lem_9940 _ (Multiset.mem_map_of_mem ρ (Finset.mem_univ_val i))
  have key : ∀ (W : Place k M) i, W.ArtinGaloisNs3068 (j ((minpoly E x).coeff i))
      (∑ l, if tensor_liouville_le_lem_2 (ψ l) W = O then IsArtinGaloisLtPred2 (ψ l) W * O.nat_deg_exists_lem x else 0) := fun W i => by
    have h1 := coeff_sum_prod_mem_lem_10 W Finset.univ ρ (fun l => if tensor_liouville_le_lem_2 (ψ l) W = O then IsArtinGaloisLtPred2 (ψ l) W * O.nat_deg_exists_lem x else 0) (fun l => by
      rw [← p1]
      split_ifs with e
      · exact ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, (artin_galois_iff_lem_328 _ _ _ _).2 (e ▸ O.artin_galois_iff_lem_220 x)⟩
      · exact ⟨le_rfl, (artin_galois_iff_lem_436 _ _ _).2 (h _ e)⟩) i
    rw [Multiset.map_map] at e1
    rwa [show ∏ l, (X - C (ρ l)) = _ from e1.symm, coeff_map] at h1
  have matrixLinearDef_666 : ∀ l W, tensor_liouville_le_lem_2 (ψ l) W = O → tensor_liouville_le_lem_2 j W = tensor_liouville_le_lem_2 φ O := fun l W e => by rw [← p2 l, artin_galois_eq_lem_1292, e]
  refine ⟨_, minpoly.monic hx, minpoly.irreducible hx, e0 ▸ minpoly.natDegree_le x, minpoly.aeval E x,
    fun q a b => by_contra fun c => (minpoly.degree_le_of_ne_zero E x c b).not_gt a, fun i => ⟨fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩⟩
  · obtain ⟨W, rfl⟩ := surj_eq_lem_28 j v
    have h1 := key W i
    rwa [Finset.sum_eq_zero fun l _ => if_neg fun e => core_arithmetic_eq_lem_15176 (matrixLinearDef_666 l W e), artin_galois_iff_lem_436] at h1
  have h1 : ∑ W ∈ abs_le_lem_6 j (tensor_liouville_le_lem_2 φ O), ∑ l, (if tensor_liouville_le_lem_2 (ψ l) W = O then IsArtinGaloisLtPred2 (ψ l) W * O.nat_deg_exists_lem x else 0) ≤
      ∑ W ∈ abs_le_lem_6 j (tensor_liouville_le_lem_2 φ O), IsArtinGaloisLtPred2 j W * (tensor_liouville_le_lem_2 φ O).nat_deg_exists_lem ((minpoly E x).coeff i) :=
    Finset.sum_le_sum fun W hW => by
      rw [← sum_iff_lem_32.1 hW, ← artin_galois_iff_lem_626]
      refine (artin_galois_iff_lem_36 W (Finset.sum_nonpos fun l _ => ?_)).1 (key W i)
      split_ifs
      exacts [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, le_rfl]
  have h2 : ∀ l, ∑ W ∈ abs_le_lem_6 j (tensor_liouville_le_lem_2 φ O), (if tensor_liouville_le_lem_2 (ψ l) W = O then IsArtinGaloisLtPred2 (ψ l) W * O.nat_deg_exists_lem x else 0) =
      artinGaloisDef_56 (ψ l) * O.nat_deg_exists_lem x := fun l => by
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Nat.cast_sum, ← sum_mem_lem_272 (ψ l) O]
    congr 3
    ext W
    simp only [Finset.mem_filter, sum_iff_lem_32]
    exact ⟨fun e => e.2, fun e => ⟨matrixLinearDef_666 l W e, e⟩⟩
  have h3 : ∑ l, artinGaloisDef_56 (ψ l) ≤ artinGaloisDef_56 j := Nat.le_of_mul_le_mul_right (by
    rw [Finset.sum_mul]
    simp only [← artin_galois_eq_lem_8430, p2, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ e2) (artin_galois_lt_lem_434 φ)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => h2 l, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Nat.cast_sum, sum_mem_lem_272] at h1
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonpos_right (Nat.cast_le.2 h3) h0).trans h1) (Nat.cast_pos.2 (artin_galois_lt_lem_434 j))

theorem matrix_linear_eq_lem_192 (φ : E →ₐ[k] L) {O : Place k L} {x : L} {z : E} (h : ArtinGaloisNs144 O x) (h' : ArtinGaloisNs144 (tensor_liouville_le_lem_2 φ O) z) :
    O.nat_deg_exists_lem x ≤ (tensor_liouville_le_lem_2 φ O).nat_deg_exists_lem z ∧ ((tensor_liouville_le_lem_2 φ O).nat_deg_exists_lem z ≤ O.nat_deg_exists_lem x → ∃ (m : ℕ) (α β : ℕ → k), 0 < m ∧ m ≤ artinGaloisDef_56 φ ∧
      (m = 1 → artinGaloisDef_56 φ = 1) ∧ x ^ m + ∑ i ∈ Finset.range m, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 ∧
      (∀ α' β' : ℕ → k, ∑ i ∈ Finset.range m, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
        ∀ i < m, α' i = 0 ∧ β' i = 0) ∧
      ∀ c : k, c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i = 0 → ∑ i ∈ Finset.range m, α i * c ^ i ≠ 0) := by
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522⟩ := irred_coeff_deg_eq_zero_lem φ h.reg h.neg.le
  have core_arithmetic_eq_lem_9912 := O.sum_iff_lem_90 h.neg.ne
  have m0 := p2.natDegree_pos
  have le : O.nat_deg_exists_lem x ≤ (tensor_liouville_le_lem_2 φ O).nat_deg_exists_lem z := by_contra fun n => by
    obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap k E) p).1 ((lifts_iff_coeff_lifts p).2 fun i =>
      ((matrix_linear_eq_lem_10522 i).1.const (by_contra fun e => n ((matrix_linear_eq_lem_10522 i).2.trans (h'.min _ (matrix_linear_eq_lem_10522 i).1 (not_le.1 e))))).imp fun _ => Eq.symm)
    refine core_arithmetic_eq_lem_9912 ⟨q, fun e => p1.ne_zero (by rw [e, Polynomial.map_zero]), ?_⟩
    rwa [eval₂_map, φ.comp_algebraMap] at matrix_linear_le_lem_512
  refine ⟨le, fun ge => ?_⟩
  choose α β e using fun i => h'.matrix_linear_prop_of_mvpoly_poly_lem_16 (matrix_linear_eq_lem_10522 i).1 (ge.trans (matrix_linear_eq_lem_10522 i).2)
  have mvpolyPolySumDef_62 : ∀ α' β' : ℕ → k, ∑ i ∈ Finset.range p.natDegree, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
      ∀ i < p.natDegree, α' i = 0 ∧ β' i = 0 := fun α' β' r i hi => by
    have h1 := congrArg (coeff · i) (core_arithmetic_iff_lem_736 (∑ i ∈ Finset.range p.natDegree, C (α' i • z + algebraMap k E (β' i)) * X ^ i)
      (by rw [Finset.sum_range, degree_eq_natDegree p1.ne_zero]; exact degree_sum_fin_lt _)
      (by simpa [eval₂_finset_sum] using r))
    simp only [finset_sum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hi, if_true, coeff_zero] at h1
    have h2 : α' i = 0 := by_contra fun n => by simpa [h1] using (h'.mvpolyPolyIdealDef_66 n (β' i)).1.neg
    exact ⟨h2, by simpa [h2] using h1⟩
  have rel : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 := by
    rw [p1.as_sum] at matrix_linear_le_lem_512
    simpa [eval₂_finset_sum, e] using matrix_linear_le_lem_512
  refine ⟨_, α, β, m0, core_arithmetic_ne_zero_lem_70, fun e1 => ?_, rel, mvpolyPolySumDef_62, fun c r r' => ?_⟩
  · rw [e1, Finset.sum_range_one, pow_one, pow_zero, mul_one, add_eq_zero_iff_neg_eq] at rel
    have a0 : α 0 ≠ 0 := fun n => by simpa [n, h.neg.ne] using congrArg O.nat_deg_exists_lem rel
    obtain ⟨-, a2⟩ := h'.mvpolyPolyIdealDef_66 a0 (β 0)
    have a3 : ∀ w, w.nat_deg_exists_lem x = IsArtinGaloisLtPred2 φ w * (tensor_liouville_le_lem_2 φ w).nat_deg_exists_lem (α 0 • z + algebraMap k E (β 0)) := fun w => by
      rw [← artin_galois_iff_lem_626, map_add, map_smul, φ.commutes, ← rel, Place.artin_galois_eq_lem_102]
    have polynomial_rings_le_lem_1128 := a3 O
    rw [a2, ← le.antisymm ge, eq_comm, mul_eq_right₀ h.neg.ne] at polynomial_rings_le_lem_1128
    rw [← sum_mem_lem_272 φ (tensor_liouville_le_lem_2 φ O), Finset.sum_eq_single_of_mem O (sum_iff_lem_32.2 rfl) fun w hw n => ?_]
    · exact_mod_cast polynomial_rings_le_lem_1128
    have polynomial_rings_le_lem_1056 := (artin_galois_iff_lem_36 w le_rfl).1 (h.reg w n)
    rw [a3, sum_iff_lem_32.1 hw, a2] at polynomial_rings_le_lem_1056
    exact absurd (mul_neg_of_pos_of_neg (Nat.cast_pos.2 (artin_galois_lt_lem_686 φ w)) h'.neg) polynomial_rings_le_lem_1056.not_gt
  · have h1 : p.IsRoot (algebraMap k E c) := by
      have h2 := congrArg (algebraMap k E) r
      have h3 := congrArg (fun t => z * algebraMap k E t) r'
      rw [IsRoot, p1.as_sum]
      simp only [map_add, map_sum, map_mul, map_pow, map_zero, Finset.mul_sum, mul_zero] at h2 h3
      simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, e, add_mul, Finset.sum_add_distrib,
        Algebra.smul_def, mul_comm _ z, mul_assoc, h3, zero_add, h2]
    rw [← eq_of_monic_of_associated (monic_X_sub_C _) p1
      ((irreducible_X_sub_C _).associated_of_dvd p2 (dvd_iff_isRoot.2 h1))] at matrix_linear_le_lem_512
    exact matrix_linear_ne_lem_2.1 core_arithmetic_eq_lem_9912 c (by simpa [sub_eq_zero] using matrix_linear_le_lem_512)

end
end ArtinGaloisNs2890.C
