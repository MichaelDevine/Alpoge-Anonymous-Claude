import Proofs.ArtinGalois.MatrixLinearNs70MvpolyPolyEq
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs70
open MvPolynomial IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs
noncomputable section
variable {σ : CoreArithmeticNs3364}

theorem artin_galois_exists_lem_748 {D : ArtinGaloisNs2300 σ} (c : D.IsMatrixLinearExistsPred170) (j) : X j ∉ D.I := fun h => X_ne_zero j (c.1 _ h (isHomogeneous_X _ j))
theorem artin_galois_exists_lem_652 {D : ArtinGaloisNs2300 σ} (c : D.IsMatrixLinearExistsPred170) (j) {G : ArtinGaloisNs1316 D.M σ.Q} {e : ℕ} (g : G.IsHomogeneous e) (n : G ∉ D.I) :
    ∃ x ∈ D.P, x j = 1 ∧ eval x G ≠ 0 := by
  obtain ⟨x, hx, z⟩ := D.dense _ _ (g.mul (isHomogeneous_X _ j)) fun m => (D.prime.mem_or_mem m).elim n (artin_galois_exists_lem_748 c j)
  rw [map_mul, eval_X, mul_ne_zero_iff] at z
  exact ⟨_, (artin_galois_le_lem_3374 _ hx z.2).1, (artin_galois_le_lem_3374 _ hx z.2).2, (matrix_linear_eq_lem_13884 g _ x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero z.2)) z.1)⟩
theorem artin_galois_lt_lem_676 (D : ArtinGaloisNs2300 σ) (c : D.IsMatrixLinearExistsPred170) (n : ℕ) :
    ∃ D' : ArtinGaloisNs2300 σ, D'.IsMatrixLinearExistsPred170 ∧ D'.M = D.M ∧ ∀ j : Fin (D'.M + 1), j.1 < n → Pi.single j 1 ∈ D'.P := by
  induction n with
  | zero => exact ⟨D, c, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨D', c, m, ih⟩ := ih
    by_cases l : n < D'.M + 1
    swap
    · exact ⟨D', c, m, fun j _ => ih j (by omega)⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin (D'.M + 1), j.1 = n := ⟨⟨n, l⟩, rfl⟩
    obtain ⟨p, hp, p1, -⟩ := artin_galois_exists_lem_652 c j (isHomogeneous_X _ j) (artin_galois_exists_lem_748 c j)
    obtain ⟨s, hs⟩ : ∃ s : (Fin (D'.M + 1) → σ.Q) → Fin (D'.M + 1) → ArtinGaloisNs1316 D'.M σ.Q, ∀ v l, s v l = X l + C (v l) * X j := ⟨_, fun _ _ => rfl⟩
    have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ l).add ((isHomogeneous_X _ j).C_mul _)
    have s2 : ∀ v l, v j = 0 → bind₁ (s (-v)) (s v l) = X l := fun v l e => by simp [hs, e]
    have witt_subspace_eq_lem_2272 : ∀ (v x : Fin (D'.M + 1) → σ.Q) l, MatrixLinearNs98 (s v) x l = x l + v l * x j := fun v x l => by simp [MatrixLinearNs98, hs]
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, v = Function.update p j 0 := ⟨_, rfl⟩
    have v0 : v j = 0 := by simp [core_arithmetic_eq_lem_15176]
    have r : ∀ l, ArtinGaloisNs2632 (v l) := fun l => by
      rw [core_arithmetic_eq_lem_15176, Function.update_apply]
      split_ifs
      exacts [by simpa using artin_galois_eq_lem_9790 0, hp.2.2.1 l]
    obtain ⟨h, a, -⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 D' (s v) (s (-v)) (s1 _) (s1 _) (fun l => s2 v l v0) (fun l => by simpa using s2 (-v) l (by simp [v0]))
      (fun x k l => witt_subspace_eq_lem_2272 v x l ▸ artin_galois_eq_lem_4368 (k l) (artin_galois_eq_lem_5204 (r l) (k j))) fun x k l => witt_subspace_eq_lem_2272 (-v) x l ▸ artin_galois_eq_lem_4368 (k l) (artin_galois_eq_lem_5204 (artin_galois_ne_zero_lem_318 (r l)) (k j))
    refine ⟨h.matrix_linear_eq_lem_14106, h.tendsto_eq_lem_400 c, m, fun (i : Fin (D'.M + 1)) hi => h.convex_measure_mem_lem_12 (x := Pi.single i 1) ?_⟩
    rw [a]
    rcases eq_or_ne i j with rfl | e
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) hp
      rcases eq_or_ne l i with rfl | e
      · simp [witt_subspace_eq_lem_2272, v0, p1]
      · simp [witt_subspace_eq_lem_2272, core_arithmetic_eq_lem_15176, e]
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) (ih i (by have := Fin.val_ne_of_ne e; omega))
      simp [witt_subspace_eq_lem_2272, e.symm]
def MatrixLinearNs718 (D : ArtinGaloisNs2300 σ) : Prop := D.IsMatrixLinearExistsPred170 ∧ 1 ∈ D.P ∧ ∀ j, Pi.single j 1 ∈ D.P
theorem artin_galois_eq_lem_6980 (D : ArtinGaloisNs2300 σ) (c : D.IsMatrixLinearExistsPred170) : ∃ D' : ArtinGaloisNs2300 σ, MatrixLinearNs718 D' ∧ D'.F 0 ∉ D'.I := by
  obtain ⟨D, c, m, e⟩ := artin_galois_lt_lem_676 D c (D.M + 1)
  replace e := fun j => e j (m ▸ j.2)
  have := D.prime
  obtain ⟨p, hp, z⟩ := D.dense (∏ j, X j) _ (IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X _ j) fun m =>
    let ⟨j, _, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m; artin_galois_exists_lem_748 c j m
  replace z : ∀ j, p j ≠ 0 := by simpa [Finset.prod_eq_zero_iff] using z
  obtain ⟨j, hj⟩ := Function.ne_iff.1 fun k => hp.1 (D.nd p hp.2.1 k)
  obtain ⟨t, t0, tt⟩ : ∃ t : Fin (D.M + 1) → Fin (D.M + 1), t 0 = j ∧ ∀ l, t (t l) = l :=
    ⟨Equiv.swap 0 j, Equiv.swap_apply_left _ _, Equiv.swap_apply_self _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : (Fin (D.M + 1) → σ.Q) → Fin (D.M + 1) → ArtinGaloisNs1316 D.M σ.Q, ∀ v l, s v l = C (v l) * X (t l) := ⟨_, fun _ _ => rfl⟩
  have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ _).C_mul _
  have s2 : ∀ v w l, v l * w (t l) = 1 → bind₁ (s w) (s v l) = X l := fun v w l e => by
    rw [hs, map_mul, bind₁_C_right, bind₁_X_right, hs, tt, ← mul_assoc, ← map_mul, e, map_one, one_mul]
  have witt_subspace_eq_lem_2272 : ∀ (v x : Fin (D.M + 1) → σ.Q) l, MatrixLinearNs98 (s v) x l = v l * x (t l) := fun v x l => by simp [MatrixLinearNs98, hs]
  obtain ⟨h, a, b⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 D (s p) (s fun l => (p (t l))⁻¹) (s1 _) (s1 _) (fun l => s2 _ _ l (by rw [tt, mul_inv_cancel₀ (z l)]))
    (fun l => s2 _ _ l (inv_mul_cancel₀ (z _))) (fun x k l => witt_subspace_eq_lem_2272 _ x l ▸ artin_galois_eq_lem_5204 (hp.2.2.1 l) (k _))
    fun x k l => witt_subspace_eq_lem_2272 _ x l ▸ artin_galois_eq_lem_5204 (artin_galois_eq_lem_2288 (hp.2.2.1 _)) (k _)
  refine ⟨h.matrix_linear_eq_lem_14106, ⟨h.tendsto_eq_lem_400 c, h.convex_measure_mem_lem_12 (x := 1) ?_, fun i : Fin (D.M + 1) => h.convex_measure_mem_lem_12 (x := Pi.single i 1) ?_⟩, fun k => ?_⟩
  · rw [a]
    exact (funext fun l => by simp [witt_subspace_eq_lem_2272] : p = MatrixLinearNs98 (s p) 1) ▸ hp
  · rw [a]
    refine Set.mem_of_eq_of_mem (funext fun l => ?_) (artin_galois_mem_lem_746 _ (e (t i)) (z (t i)) (hp.2.2.1 _))
    rcases eq_or_ne l (t i) with rfl | n
    · simp [witt_subspace_eq_lem_2272, tt]
    · have : t l ≠ i := fun y => n (by rw [← y, tt])
      simp [witt_subspace_eq_lem_2272, n, this]
  · have := (congrFun (h.sum_eq_lem_20 hp.2.1) 0).symm.trans (h.artin_galois_eq_zero_lem_322 hp.2.1 _ k)
    rw [b, Pi.smul_apply, witt_subspace_eq_lem_2272, t0] at this
    exact mul_ne_zero h.c0 (mul_ne_zero (inv_ne_zero (z _)) hj) this
def S (D : ArtinGaloisNs2300 σ) : Set σ.Q := {u | ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ ∃ j, x j = u}
theorem core_arithmetic_eq_lem_22106 (polynomial_rings_prop_lem_664 : IsCardExistsPred114) (D : ArtinGaloisNs2300 σ) (c : D.IsMatrixLinearExistsPred170) : ∃ D' : ArtinGaloisNs2300 σ, MatrixLinearNs718 D' ∧ CoreArithmeticNs2824 (adjoin ℚ (S D')) D'.I D'.F := by
  obtain ⟨D, ⟨c, e⟩, n⟩ := artin_galois_eq_lem_6980 D c
  obtain ⟨a, F, a0, hF, d⟩ := polynomial_rings_prop_lem_664 ℚ σ.Q (adjoin ℚ (S D)) D.M D.δ D.I D.F {x | (x ∈ D.P ∧ x 0 = 1) ∧ matrix_linear_exists_lem_20 D.F x 0 ≠ 0} D.prime D.hom
    (artin_galois_eq_lem_1890 _) D.nd (fun G e g m => by
      obtain ⟨x, hx, x0, z⟩ := artin_galois_exists_lem_652 c 0 (g.mul (artin_galois_eq_lem_1890 _ 0)) fun k => (D.prime.mem_or_mem k).elim m n
      rw [map_mul, mul_ne_zero_iff] at z
      exact ⟨x, ⟨⟨hx, x0⟩, z.2⟩, z.1⟩) fun x ⟨hx, z⟩ => ⟨hx.1.2.1, fun j => subset_adjoin _ _ ⟨x, hx, j, rfl⟩, by
      obtain ⟨a, ha⟩ := D.artin_galois_exists_of_submodule_lem x hx.1
      have a0 : a ≠ 0 := fun k => ha.1 (by rw [k, zero_smul])
      have z : (a • matrix_linear_exists_lem_20 D.F x) 0 ≠ 0 := mul_ne_zero a0 z
      exact ⟨_, mul_ne_zero (inv_ne_zero z) a0, fun j => subset_adjoin _ _ ⟨_, artin_galois_le_lem_3374 _ ha z, j, (mul_assoc _ _ _).symm⟩⟩⟩
  have i : ∀ x : Fin (D.M + 1) → σ.Q, MatrixLinearNs98 (R := σ.Q) X x = x := fun x => funext (aeval_X x)
  let h : ArtinGaloisNs2120 D := ⟨X, X, F, isHomogeneous_X _, isHomogeneous_X _, bind₁_X_right _, bind₁_X_right _, fun x k => (i x).symm ▸ k,
    fun x k => (i x).symm ▸ k, D.I, fun G => by simp, fun j => (hF j).1, a, a0, fun j => by simpa using (hF j).2⟩
  have p : h.pre.P = D.P := Set.ext fun x => ⟨fun k => i x ▸ h.artin_galois_eq_zero_lem_970 k, fun k => i x ▸ h.artin_galois_eq_zero_lem_826 k⟩
  have q : S h.matrix_linear_eq_lem_14106 = S D := Set.ext fun u => exists_congr fun x => and_congr_left' (and_congr_left' (Set.ext_iff.1 p x))
  exact ⟨h.matrix_linear_eq_lem_14106, ⟨h.tendsto_eq_lem_400 c, p.ge e.1, fun j => p.ge (e.2 j)⟩, q ▸ d⟩
theorem witt_subspace_le_of_matrix_det_lem_2 {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] {E : IntermediateField k Q} {I : Ideal (ArtinGaloisNs1316 M Q)}
    {F : Fin (M + 1) → ArtinGaloisNs1316 M Q} (h : CoreArithmeticNs2824 E I F) : ∃ T : Finset Q, (∀ a ∈ T, a ∈ E) ∧ ∀ E' : IntermediateField k Q, (∀ a ∈ T, a ∈ E') → CoreArithmeticNs2824 E' I F := by
  classical
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ArtinGaloisNs1316 M Q) (MvPolynomial.map (algebraMap E Q) ''
    (I.comap (MvPolynomial.map (algebraMap E Q)) : Set (ArtinGaloisNs1316 M E)))).1 (IsNoetherian.noetherian _)
  replace s2 : I = Submodule.span (ArtinGaloisNs1316 M Q) s := h.2.symm.trans s2
  refine ⟨s.biUnion coeffs ∪ Finset.univ.biUnion fun j => (F j).coeffs, fun a ha => ?_, fun E' e => ⟨fun j α => ?_,
    le_antisymm Ideal.map_comap_le (s2.trans_le (Submodule.span_le.2 fun p hp => ?_))⟩⟩
  · rcases Finset.mem_union.1 ha with ha | ha <;> obtain ⟨p, hp, ha⟩ := Finset.mem_biUnion.1 ha <;>
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    · obtain ⟨q, -, rfl⟩ := s1 hp
      rw [coeff_map]; exact (q.coeff α).2
    · exact h.1 p α
  · by_cases z : (F j).coeff α = 0
    · rw [z]; exact zero_mem _
    · exact e _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, mem_coeffs_iff.2 ⟨α, mem_support_iff.2 z, rfl⟩⟩))
  · obtain ⟨q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap E' Q) (x := p)).2 fun a ha =>
      ⟨⟨a, e a (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, ha⟩))⟩, rfl⟩
    exact Ideal.mem_map_of_mem _ (s2.ge (Submodule.subset_span hp))
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (D : ArtinGaloisNs2300 σ) (c : D.IsMatrixLinearExistsPred170) : ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ Tendsto (fun i => affineHeight (IsMvpolyPolyCoeffEventuallyPred x i)) σ.U atTop := by
  have m : 0 < D.M := by
    have := D.dim.ge.trans ((trdeg_le_of_surjective _ (Ideal.Quotient.mkₐ_surjective σ.Q D.I)).trans_eq trdeg_of_isDomain)
    rw [Cardinal.lift_id, Cardinal.mk_fin, Nat.cast_le] at this
    have := D.pos
    omega
  obtain ⟨j, ideal_zmod_eventually_lem⟩ : ∃ j : Fin (D.M + 1), j ≠ 0 := ⟨Fin.last _, fun e => m.ne' (congrArg Fin.val e)⟩
  obtain ⟨V, hV⟩ := artin_galois_iff_of_mvpoly_poly_lem_62 D.I
  have := D.prime
  obtain ⟨z, hz⟩ := σ.prod_eq_lem_8 (fun n i (z : Fin (D.M + 1) → ArtinGaloisStruct462) => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : ArtinGaloisStruct462), m < n ∧ (matrix_linear_exists_lem_20 (D.f i))^[n] z = c • (matrix_linear_exists_lem_20 (D.f i))^[m] z) ∧ (n : ℝ) ≤ affineHeight z)
    (fun n n' i z l h => ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩) fun n => by
      have l : ∀ a : σ.Q, (X j - C a * X 0 : ArtinGaloisNs1316 D.M σ.Q).IsHomogeneous 1 := fun a =>
        (isHomogeneous_X _ j).sub ((isHomogeneous_X _ 0).C_mul a)
      obtain ⟨x, hx, x0, e⟩ := artin_galois_exists_lem_652 c 0 (IsHomogeneous.prod (abs_exists_lem_226 n).toFinset _ _ fun a _ => l (algebraMap ArtinGaloisStruct462 σ.Q a)) fun k => by
        obtain ⟨a, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 k
        simpa [ideal_zmod_eventually_lem.symm] using congrArg (eval (Pi.single j 1)) (c.1 _ k (l _))
      rw [map_prod, Finset.prod_ne_zero_iff] at e
      have e' : ∀ᶠ i in σ.U, ∀ a ∈ (abs_exists_lem_226 n).toFinset, ¬ σ.rep (x j) i = a := (eventually_all_finset _).2 fun a ha =>
        Ultrafilter.eventually_not.2 fun k => e a ha (by
          have : x j = algebraMap ArtinGaloisStruct462 σ.Q a := σ.combinatorics_graph_iff_lem_408.2 ((k.and (σ.artin_galois_eventually_lem_128 a)).mono fun _ k => k.1.trans k.2.symm)
          simp [x0, this])
      filter_upwards [e', σ.artin_galois_eventually_lem_120, (hV x).1 hx.2.1, eventually_all.2 hx.2.2.1, hx.2.2.2] with i e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308
      have core_arithmetic_eq_lem_18972 : IsMvpolyPolyCoeffEventuallyPred x i 0 = 1 := by rw [IsMvpolyPolyCoeffEventuallyPred, x0, e2]
      refine ⟨IsMvpolyPolyCoeffEventuallyPred x i, ⟨core_arithmetic_eq_lem_18972, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩, le_of_not_ge fun k => e1 _ ((Set.Finite.mem_toFinset _).2 ⟨matrix_linear_eq_lem_662 j, ?_⟩) rfl⟩
      have h_eq_hyp_5750 : ![1, σ.rep (x j) i] = IsMvpolyPolyCoeffEventuallyPred x i ∘ ![0, j] := funext (Fin.forall_fin_two.2 ⟨core_arithmetic_eq_lem_18972.symm, rfl⟩)
      exact (congrArg affineHeight h_eq_hyp_5750).trans_le ((log_height_abs_exists_lem_2 (IsMvpolyPolyCoeffEventuallyPred x i) ![0, j]).trans k)
  obtain ⟨x, hx⟩ := artin_galois_eventually_lem_130 z
  have k := fun n => ((hz n).and hx).mono fun i h => (congrArg (fun z => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : ArtinGaloisStruct462), m < n ∧ (matrix_linear_exists_lem_20 (D.f i))^[n] z = c • (matrix_linear_exists_lem_20 (D.f i))^[m] z) ∧ (n : ℝ) ≤ affineHeight z) h.2).mpr h.1
  have x0 : x 0 = 1 := σ.combinatorics_graph_iff_lem_408.2 (((k 0).and σ.artin_galois_eventually_lem_120).mono fun _ h => h.1.1.1.trans h.2.symm)
  exact ⟨x, ⟨⟨fun e => one_ne_zero (x0.symm.trans (congrFun e 0)), (hV x).2 ((k 0).mono fun _ h => h.1.2.1),
    fun l => (k 0).mono fun _ h => h.1.2.2.1 l, (k 0).mono fun _ h => h.1.2.2.2⟩, x0⟩,
    tendsto_atTop.2 fun r => (k ⌈r⌉₊).mono fun _ h => (Nat.le_ceil r).trans h.2⟩

theorem matrixLinearDef_1116 (polynomial_rings_prop_lem_664 : IsCardExistsPred114) : MvpolyPolyCoeffStruct60 := fun σ D c => by
  obtain ⟨D, ⟨c, e⟩, d⟩ := core_arithmetic_eq_lem_22106 polynomial_rings_prop_lem_664 D c
  obtain ⟨T, t1, t2⟩ := witt_subspace_le_of_matrix_det_lem_2 d
  obtain ⟨x, hx, t⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 D c
  choose W abelianHeightsDef_260 complexAnalyticDef_38 using fun a : T => exists_finset_of_mem_adjoin (t1 a.1 a.2)
  choose z matrix_linear_mem_lem_1776 l matrix_linear_ne_zero_lem_38 using fun q : Σ a : T, W a => abelianHeightsDef_260 q.1 q.2.2
  let g := Fintype.equivFin (Option (Σ a : T, W a))
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ : ∃ y : Fin _ → Fin (D.M + 1) → σ.Q, (∀ i, y i ∈ D.P ∧ y i 0 = 1) ∧ y (g none) = x ∧ ∀ q, y (g (some q)) = z q :=
    ⟨fun i => (g.symm i).elim x z, fun i => by
      beta_reduce
      cases g.symm i
      exacts [hx, matrix_linear_mem_lem_1776 _], by simp, fun q => by simp⟩
  let σ' : CoreArithmeticNs3364 := ⟨σ.I, σ.U, fun i => affineHeight (IsMvpolyPolyCoeffEventuallyPred y.uncurry i), tendsto_atTop_mono (fun i => by
    rw [← y2]; exact log_height_abs_exists_lem_2 (IsMvpolyPolyCoeffEventuallyPred y.uncurry i) fun j => (g none, j)) t⟩
  have d : CoreArithmeticNs2824 (adjoin ℚ (Set.range y.uncurry)) D.I D.F := t2 _ fun a ha => adjoin.mono ℚ _ (Set.range y.uncurry) (fun u hu =>
    ⟨(g (some ⟨⟨a, ha⟩, u, hu⟩), l ⟨⟨a, ha⟩, u, hu⟩), (congrFun (h_val_hyp_172 _) _).trans (matrix_linear_ne_zero_lem_38 _)⟩) (complexAnalyticDef_38 ⟨a, ha⟩)
  exact ⟨σ', ⟨{
    M := D.M, δ := D.δ, two := D.two, f := D.f, prop_fld_1646 := D.prop_fld_1646, F := D.F, lim := D.lim, I := D.I, prime := D.prime, hom := D.hom
    maps := D.maps, nd := D.nd, κ := D.κ, pos := D.pos, dim := D.dim, artin_galois_exists_of_submodule_lem := D.artin_galois_exists_of_submodule_lem, dense := D.dense, tendsto_eq_lem_400 := c, frame := e
    s := _, y := y, mem := core_arithmetic_le_lem_1694, one := σ'.artin_galois_eventually_lem_118, polynomial_rings_prop_lem_664 := d }⟩⟩

end
end MatrixLinearNs2160.MatrixLinearNs70
