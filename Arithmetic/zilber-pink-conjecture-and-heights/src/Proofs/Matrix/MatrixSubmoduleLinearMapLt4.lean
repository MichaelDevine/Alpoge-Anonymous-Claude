import Proofs.MvPolynomial.MvpolyMatrixSubmodule71

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388.aux_sym_9538
open aux_sym_6671 aux_sym_6671.L aux_sym_6671.N.aux_sym_10325 Matrix K
open aux_sym_9078 (matrixDef_73)
variable {D : AuxStruct54} {R : ℕ} (s : aux_sym_2788 D R) {w : aux_sym_3583 D.n ℝ} {G : aux_sym_5046 D.n ℤ}
include s
open aux_sym_10665.G in
theorem aux_sym_5438 (t : aux_sym_4952 D w) (g : aux_sym_5458 R G (N.A.ev w 2)) : ∃ π : Fin 5 → aux_sym_5046 D.n ℚ, (∀ i, AuxNs4330 (A 60 R) (π i)) ∧
    (∀ u, aux_sym_8218 u ∈ N.A.ev w 2 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.AuxNs199 D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  obtain ⟨x, -, t, -⟩ := t
  have := AuxNs366.aux_lem_6265.aux_sym_10768 s.1
  have : aux_sym_4596 (aux_sym_10768 s.1) D 0 := ⟨s⟩
  have : ∀ i j, aux_sym_2733 (aux_sym_10768 s.1) (G i j).natAbs 0 := fun i j => .aux_lem_90 (g.1 i j)
  have W : ∀ u, u ∈ aux_sym_7418 D.L ((2 : ℝ)⁻¹ • w) 1 ↔ u ∈ N.A.ev w 2 := fun u => by
    rw [aux_iff_lem_1556, N.A.aux_lem_16614, aux_sym_8511, smul_mulVec, one_smul, inv_smul_eq_iff₀ two_ne_zero]; rfl
  generalize (2 : ℝ)⁻¹ • w = h at t W
  obtain ⟨u, hu⟩ : ∃ u : Fin D.n → aux_sym_3583 D.n ℚ, u = fun j i => (G i j : ℚ) := ⟨_, rfl⟩
  have : K.aux_sym_8737 ℚ (aux_sym_10768 s.1) u 9 := ⟨hu ▸ K.aux_sym_13 (aux_sym_10768 s.1) 9⟩
  have u1 : ∀ v, matrixDef_73 G *ᵥ v = ∑ j, v j • aux_sym_8218 (u j) := fun v => funext fun i => by
    simp [hu, matrixDef_73, aux_sym_8218, mulVec, dotProduct, mul_comm]
  have aux_sym_8753 : ∀ j, aux_sym_8218 (u j) ∈ aux_sym_7418 D.L h 1 := fun j => (W _).2 ((g.2 _).2 ⟨Pi.single j 1, by simp [u1, Pi.single_apply]⟩)
  have k : ∀ z : Fin D.n × Fin D.n → ℚ, (∀ p : Fin D.n × Fin D.n, (fun q : Fin D.n × Fin D.n => (ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) ⬝ᵥ z +
      u p.1 p.2 = 0) ↔ ∀ j, ad D.L ℚ (u j) *ᵥ ∑ i, ad D.L ℚ (u i) *ᵥ (fun l => z (i, l)) = -u j := fun z => by
    simp only [funext_iff, Prod.forall, mulVec_sum, mulVec_mulVec]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.neg_apply, add_eq_zero_iff_eq_neg]
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  obtain ⟨p, hp, m, -, -, e1⟩ := t.aux_sym_74
  obtain ⟨v, rfl⟩ := (g.2 p).1 ((W p).1 hp)
  have m1 : ∀ p q : Fin D.n × Fin D.n, aux_sym_1701 (A 28 R) ((ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) := fun p q => aux_decl_274 (aux_sym_10768 s.1) 28
  have aux_sym_1112 : ∀ p : Fin D.n × Fin D.n, aux_sym_1701 (A 28 R) (u p.1 p.2) := fun p => aux_decl_274 (aux_sym_10768 s.1) 28
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_3958 (AuxNs4961.aux_sym_7269 (j := 28) s.1) (aux_sym_5 (aux_sym_10768 s.1) _ 28) m1 aux_sym_1112 (z := fun q => φ (2 * v q.1 * m q.2)) ((k _).2 fun j => by
      have a : φ ∘ h = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => φ (2 * v i * m l) := by
        rw [e1, u1, sum_eq_of_finset_lem_161, sum_mulVec, Finset.smul_sum]
        refine (map_sum (φ.compLeft _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [aux_sym_8511, smul_mulVec, smul_smul, ← mulVec_smul, aux_eq_lem_11692]
        exact eq_of_matrix_linear_map_lem_13 φ _ _
      rw [← a, aux_eq_lem_10312, ← aux_eq_lem_3564, aux_iff_lem_1556.1 (aux_sym_8753 j), one_smul]
      exact congrArg _ (funext fun i => LinearMap.congr_fun e _))
  rw [k] at aux_sym_7014
  have : K.aux_sym_8737 ℚ (aux_sym_10768 s.1) z 29 := ⟨fun q => AuxNs924.aux_sym_8505 (aux_sym_619 q.1) AuxNs4961.aux_eq_lem_6854.le⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => z (i, l) := ⟨_, rfl⟩
  have : K.aux_sym_8737 ℚ (aux_sym_10768 s.1) X 39 := ⟨hX ▸ K.aux_sym_13 (aux_sym_10768 s.1) 39⟩
  obtain ⟨π, a, b, c⟩ := sum_iff_lem_7 t (X := X) (by
    rw [hX, show aux_sym_8218 _ = _ from map_sum ((Algebra.linearMap ℚ ℝ).compLeft _) _ _]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, aux_sym_8753 i, _, (aux_eq_lem_7051 _ _).symm⟩) fun y m => by
      obtain ⟨v, rfl⟩ := (g.2 y).1 ((W y).1 m)
      rw [u1, mulVec_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul, aux_eq_lem_7051, aux_eq_lem_10312, hX, aux_sym_7014, neg_neg]
  have : ∀ i, K.aux_sym_8737 ℚ (aux_sym_10768 s.1) (aux_sym_115 i) 9 := fun i => ⟨by unfold aux_sym_115; exact K.aux_sym_13 (aux_sym_10768 s.1) 9⟩
  have d : aux_sym_6662 (A 55 R) fun E : Fin 5 → aux_sym_5046 D.n ℝ => ∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (aux_sym_8218 X) * E i = (aux_sym_115 i : ℝ) • E i := aux_sym_10488 (aux_sym_10768 s.1) 55
  replace d := ((aux_le_lem_6270 (AuxNs4961.aux_sym_7269 s.1) (aux_sym_5 (aux_sym_10768 s.1) _ 55) d ((a _).2 rfl)).2
    (Set.Subsingleton.countable fun _ p _ q => ((a _).1 p).trans ((a _).1 q).symm)).1
  exact ⟨π, fun i p q => aux_sym_138 (d (i, p, q, ())), fun y m => b y ((W _).2 m), c⟩

end aux_sym_4729.aux_sym_3388.aux_sym_9538
