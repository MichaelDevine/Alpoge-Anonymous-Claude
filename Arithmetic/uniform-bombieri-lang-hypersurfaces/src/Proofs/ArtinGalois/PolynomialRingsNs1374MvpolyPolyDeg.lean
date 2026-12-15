import Proofs.WittSubspace.ArtinGaloisNs928ArtinGaloisNs2818

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs928.PolynomialRingsNs1374
open IntermediateField PolynomialRingsNs Module
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem mvpoly_poly_deg_le_lem_6 (X : Place k E →₀ ℕ) {T : Finset (Place k E)} (h : X.support ⊆ T) : (X.degree : ℤ) = ∑ v ∈ T, (X v : ℤ) := by
  rw [show X.degree = ∑ v ∈ X.support, X v from rfl, Finset.sum_subset h fun v _ m => Finsupp.notMem_support_iff.1 m, Nat.cast_sum]
theorem submoduleZmodDef_2 (v : Place k E) (n : ℤ) : v.ArtinGaloisNs3068 (v.deriv_norm_eventually_lem ^ n) n := v.artin_galois_iff_lem_442.2 (Or.inr (by simp))
variable [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k E]
theorem matrix_det_eq_lem_252 {n : ℕ} {f : Fin n → E} (li : LinearIndependent k f) {a : Place k E → ℤ} (h : ∀ i (v : Place k E), v.ArtinGaloisNs3068 (f i) (a v)) (D : Place k E →₀ ℕ) (l : D.degree < n) :
    ∃ g ≠ (0 : E), ∀ v : Place k E, v.ArtinGaloisNs3068 g (D v + a v) := by
  choose α hα using fun (v : Place k E) i => v.sum_exists_lem_8 (D v) (f i * v.deriv_norm_eventually_lem ^ (-a v)) (((h i v).mul (submoduleZmodDef_2 v _)).mono (add_neg_cancel _).ge)
  have matrixLinearDef_216 : ¬ LinearIndependent k fun i (p : Σ v : D.support, Fin (D v)) => α p.1 i p.2 := fun q => by
    have c := q.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_fin] at c
    simp only [Fintype.card_fin] at c
    rw [Finset.sum_coe_sort D.support fun v => D v] at c
    exact l.not_ge c
  obtain ⟨c, z, i₀, c0⟩ := Fintype.not_linearIndependent_iff.1 matrixLinearDef_216
  refine ⟨∑ i, c i • f i, fun q => c0 (Fintype.linearIndependent_iff.1 li c q i₀), fun v => ?_⟩
  have z' : ∀ j, ∑ i, c i * α v i j = 0 := fun j => by
    have := congrFun z ⟨⟨v, Finsupp.mem_support_iff.2 j.pos.ne'⟩, j⟩
    simpa using this
  have e : ∑ i, c i • f i = (∑ i, c i • (f i * v.deriv_norm_eventually_lem ^ (-a v) - ∑ j, α v i j • v.deriv_norm_eventually_lem ^ (j : ℕ))) * v.deriv_norm_eventually_lem ^ a v := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, z', zero_smul, Finset.sum_const_zero, sub_zero, Finset.sum_mul, smul_mul_assoc, mul_assoc, ← zpow_add₀ v.artin_galois_ne_zero_lem_320, neg_add_cancel,
      zpow_zero, mul_one]
  rw [e]
  exact (Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun i _ => (hα v i).smul _).mul (submoduleZmodDef_2 v _)
theorem mvpoly_poly_eq_lem_14 {f : E} (linear_recurrence_eq_lem_96 : f ≠ 0) {D D' : Place k E →₀ ℕ} (h : ∀ v : Place k E, v.ArtinGaloisNs3068 f (D' v + -D v)) : D'.degree ≤ D.degree := by
  classical
  let T := (abs_ne_zero_lem_46 (k := k) f).toFinset ∪ (D.support ∪ D'.support)
  have a := artin_galois_eq_zero_of_sum_lem_28 (k := k) f
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v m => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 m)] at a
  have b : ∑ v ∈ T, ((D' v : ℤ) + -D v) ≤ ∑ v ∈ T, v.nat_deg_exists_lem f := Finset.sum_le_sum fun v _ => (v.artin_galois_iff_lem_16 linear_recurrence_eq_lem_96).1 (h v)
  rw [a, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← mvpoly_poly_deg_le_lem_6 D (Finset.subset_union_left.trans Finset.subset_union_right),
    ← mvpoly_poly_deg_le_lem_6 D' (Finset.subset_union_right.trans Finset.subset_union_right)] at b
  omega
theorem top (D : Place k E →₀ ℕ) (n : ℕ) (f : Fin n → E) (li : LinearIndependent k f) (h : ∀ i (v : Place k E), v.ArtinGaloisNs3068 (f i) (-D v)) : n ≤ D.degree + 1 := by
  obtain ⟨t, ht, -⟩ := MatrixLinearNs232.out (k := k) (Φ := E)
  obtain ⟨T, -, s⟩ := sum_iff_lem_92 (k := k) t
  obtain ⟨v, -⟩ := Finset.nonempty_of_sum_ne_zero (s.trans_ne (Nat.cast_ne_zero.2 (matrix_linear_lt_lem_2 ht).ne'))
  have e : (D + Finsupp.single v 1).degree = D.degree + 1 := by simp
  refine not_lt.1 fun l => ?_
  obtain ⟨g, matrixLinearDef_936, q⟩ := matrix_det_eq_lem_252 li h (D + Finsupp.single v 1) (e.trans_lt l)
  have := mvpoly_poly_eq_lem_14 matrixLinearDef_936 q
  omega
theorem core_arithmetic_le_lem_36 {t u : E} (h : ∀ v : Place k E, v.ArtinGaloisNs3068 t 0 → v.ArtinGaloisNs3068 u 0) : ∃ d, ArtinGaloisFramesNs k t u d := by
  refine ⟨∑ v ∈ (abs_ne_zero_lem_46 (k := k) u).toFinset, (v.nat_deg_exists_lem u).natAbs, fun v => ?_⟩
  rcases le_or_gt 0 (v.nat_deg_exists_lem t) with l | l
  · rw [min_eq_right l, mul_zero]
    exact h v (v.artin_galois_iff_lem_442.2 (Or.inr l))
  have a : (v.nat_deg_exists_lem u).natAbs ≤ ∑ v ∈ (abs_ne_zero_lem_46 (k := k) u).toFinset, (v.nat_deg_exists_lem u).natAbs := by
    by_cases q : v.nat_deg_exists_lem u = 0
    · rw [q]
      exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun v : Place k E => (v.nat_deg_exists_lem u).natAbs) (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 q)
  generalize ∑ v ∈ (abs_ne_zero_lem_46 (k := k) u).toFinset, (v.nat_deg_exists_lem u).natAbs = d at a ⊢
  have b : (d : ℤ) * v.nat_deg_exists_lem t ≤ d * -1 := mul_le_mul_of_nonneg_left (by omega) d.cast_nonneg
  rw [min_eq_left l.le]
  exact (v.artin_galois_iff_lem_220 u).mono (by omega)
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem matrix_linear_eq_of_mvpoly_poly_lem {t : E} (ht : Transcendental k t) : ∃ (ω : Fin (deg_ne_lem k t) → E) (d : Fin (deg_ne_lem k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ ∀ j, ArtinGaloisFramesNs k t (ω j) (d j) := by
  have := matrix_linear_eq_lem_1434 ht
  have h : ∀ u : E, ∃ (y : k⟮t⟯ˣ) (d : ℕ), ArtinGaloisFramesNs k t (y • u) d := fun u => by
    obtain ⟨y, sumDef_200, q⟩ := ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {t}) k⟮t⟯ E).2 (Algebra.IsAlgebraic.isAlgebraic u)).exists_integral_multiple
    exact ⟨Units.mk0 (algebraMap (Algebra.adjoin k {t}) k⟮t⟯ y) ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 sumDef_200), core_arithmetic_le_lem_36 fun v m => v.matrix_linear_prop_lem_794 m q⟩
  choose y d h using h
  let b := Module.finBasis k⟮t⟯ E
  exact ⟨_, fun j => d (b j), b.linearIndependent.units_smul fun j => y (b j), fun j => h (b j)⟩

theorem norm_sum_exists_of_card_lem (matrix_linear_eq_lem_10240 : ArtinGaloisNs928.IsLinIndepDegSumExistsPred) : ArtinGaloisNs928.IsDiffContNormExistsPred := by
  intro k E _ _ _ _ _ _
  have key : ∀ t : E, Transcendental k t → ∀ (ω : Fin (deg_ne_lem k t) → E) (d : Fin (deg_ne_lem k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, ArtinGaloisFramesNs k t (ω j) (d j)) → deg_ne_lem k t ≤ ∑ j, d j + 1 ∧
      ∑ j, d j + 1 - deg_ne_lem k t ∈ {g | ∀ D : Place k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : Place k E), v.ArtinGaloisNs3068 (f i) (-D v)} := fun t ht ω d li l => by
    have r := matrix_linear_eq_lem_10240 k E t ht ω d li l
    obtain ⟨f, a, b⟩ := r 0
    have c := top 0 _ f a b
    refine ⟨by omega, fun D => ?_⟩
    rw [show D.degree + 1 - (∑ j, d j + 1 - deg_ne_lem k t) = D.degree + deg_ne_lem k t - ∑ j, d j by omega]
    exact r D
  obtain ⟨t₀, h₀, -⟩ := MatrixLinearNs232.out (k := k) (Φ := E)
  obtain ⟨h_step_hyp_41136, d₀, a₀, b₀⟩ := matrix_linear_eq_of_mvpoly_poly_lem h₀
  have one : ∀ D : Place k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - genus k E) → E, LinearIndependent k f ∧ ∀ i (v : Place k E), v.ArtinGaloisNs3068 (f i) (-D v) :=
    Nat.sInf_mem ⟨_, (key t₀ h₀ h_step_hyp_41136 d₀ a₀ b₀).2⟩
  refine ⟨fun D => ⟨one D, top D, fun D' l => ?_⟩, fun v => ?_, fun t ht ω d li l => ?_⟩
  · obtain ⟨f, a, b⟩ := one D
    exact (matrix_det_eq_lem_252 a b D' (by omega)).imp fun g h => ⟨h.1, fun v => (h.2 v).mono (sub_eq_add_neg _ _).le⟩
  · obtain ⟨f, a, b⟩ := one (Finsupp.single v (genus k E + 1))
    have c : ∀ i, ∀ w : Place k E, w ≠ v → w.ArtinGaloisNs3068 (f i) 0 := fun i w q => (b i w).mono (by simp [q])
    obtain ⟨i, q⟩ : ∃ i, ¬ v.ArtinGaloisNs3068 (f i) 0 := not_forall.1 fun h => by
      have := top 0 _ f a fun i w => (show w.ArtinGaloisNs3068 (f i) 0 from (eq_or_ne w v).elim (fun e => e ▸ h i) (c i w)).mono (by simp)
      simp only [Finsupp.degree_single, map_zero] at this
      omega
    obtain ⟨linear_recurrence_eq_lem_96, q⟩ := not_or.1 (v.artin_galois_iff_lem_442.not.1 q)
    have s := artin_galois_le_of_sum_lem_14 (k := k) (f i)
    rw [finsum_eq_single _ v fun w m => max_eq_right (neg_nonpos.2 ((w.artin_galois_iff_lem_16 linear_recurrence_eq_lem_96).1 (c i w m)))] at s
    have u := (v.artin_galois_iff_lem_16 linear_recurrence_eq_lem_96).1 (b i v)
    rw [Finsupp.single_eq_same] at u
    exact ⟨f i, ⟨not_le.1 q, c i⟩, by omega⟩
  · obtain ⟨a, b⟩ := key t ht ω d li l
    have c : genus k E ≤ _ := Nat.sInf_le b
    omega
end ArtinGaloisNs928.PolynomialRingsNs1374
