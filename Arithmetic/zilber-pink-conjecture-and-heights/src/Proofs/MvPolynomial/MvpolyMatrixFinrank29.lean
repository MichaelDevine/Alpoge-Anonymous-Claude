import Proofs.MvPolynomial.MvpolyMatrixSubmodule59

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.C
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

def linearMapDef_124 (r : ℕ) : AuxNs4330 r ℚ →ₗ[ℚ] aux_sym_6554 r → ℚ where
  toFun := aux_sym_8218
  map_add' S S' := funext fun o => by simp [aux_sym_8218, add_mulVec]
  map_smul' a S := funext fun o => by simp [aux_sym_8218, smul_mulVec]
def aux_sym_7043 (β : aux_sym_3063 g r M →₀ ℕ) : AuxNs4330 r ℚ →ₗ[ℚ] ℚ := Fintype.linearCombination ℚ (fun o => (aux_sym_2926 β o : ℚ)) ∘ₗ linearMapDef_124 r
theorem aux_eq_lem_10197 (β : aux_sym_3063 g r M →₀ ℕ) (S : AuxNs4330 r ℚ) : aux_sym_7043 β S = wt (aux_sym_8218 S) β := by
  rw [aux_sym_7043, LinearMap.comp_apply, Fintype.linearCombination_apply, sum_eq_lem_514]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem aux_iff_lem_1686 {β β' : aux_sym_3063 g r M →₀ ℕ} : sumDef_207 𝔲 β β' ↔ degree β = degree β' ∧ ∀ S ∈ 𝔲, aux_sym_7043 β S = aux_sym_7043 β' S :=
  and_congr_right' (forall₂_congr fun S _ => by rw [aux_eq_lem_10197, aux_eq_lem_10197, ← aux_lem_13047, ← aux_lem_13047]; rfl)
theorem finrank_sum_eq_lem_7 (Z : aux_sym_4509 g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → AuxNs4330 r ℚ, (∀ j, S j ∈ 𝔲) ∧
    (∀ i j, aux_sym_7043 (Z.β i) (S j) - aux_sym_7043 (Z.β' i) (S j) = if i = j then 1 else 0) ∧
    ∀ A ∈ 𝔲, A = ∑ j, (aux_sym_7043 (Z.β j) A - aux_sym_7043 (Z.β' j) A) • S j := by
  let e := (LinearMap.pi fun i => (aux_sym_7043 (Z.β i) - aux_sym_7043 (Z.β' i)) ∘ₗ 𝔲.subtype).linearEquivOfInjective
    ((injective_iff_map_eq_zero _).2 fun A h => Subtype.ext (Z.ind A A.2 fun i => aux_iff_lem_1686.2 ⟨Z.deg i, fun S m =>
      LinearMap.eqOn_span (by rintro _ rfl; exact sub_eq_zero.1 (congrFun h i)) m⟩)) (by simp)
  refine ⟨fun j => e.symm (Pi.single j 1), fun j => (e.symm _).2, fun i j =>
    (congrFun (e.apply_symm_apply (Pi.single j 1)) i).trans (Pi.single_apply _ _ _), fun A h => ?_⟩
  have := congrArg (fun x => 𝔲.subtype (e.symm x)) (pi_eq_sum_univ' (e ⟨A, h⟩))
  simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at this
  exact this
theorem finrank_complex_iff_lem (Z : aux_sym_4509 g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → aux_sym_3628 r, (∀ A, A ∈ aux_sym_9204 ℂ 𝔲 ↔ ∃ a : _ → ℂ, ∑ j, a j • S j = A) ∧
    ∀ (a : _ → ℂ) i, aux_decl_439 (Z.β i) (∑ j, a j • S j) = a i + aux_decl_439 (Z.β' i) (∑ j, a j • S j) := by
  obtain ⟨S, h1, h2, h3⟩ := finrank_sum_eq_lem_7 Z
  refine ⟨fun j => (2 : ℂ) • (S j).map Rat.cast, fun A => ⟨fun h => ?_, ?_⟩, fun a i => ?_⟩
  · refine (Submodule.mem_span_range_iff_exists_fun ℂ).1 (Submodule.span_le.2 ?_ h)
    rintro _ ⟨B, hB, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => (aux_sym_7043 (Z.β j) B - aux_sym_7043 (Z.β' j) B : ℚ) / 2, ?_⟩
    conv_rhs => rw [h3 B hB]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rintro ⟨a, rfl⟩
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1 j, rfl⟩))
  · simp only [map_sum, map_smul, aux_sym_2471, ← aux_eq_lem_10197, sub_eq_iff_eq_add.1 (h2 _ _), smul_eq_mul]
    simp [add_div, mul_add, Finset.sum_add_distrib, apply_ite (Rat.cast : ℚ → ℂ), ite_div]
theorem mem_of_subfield_complex_lem_9 (D : AuxNs462 g r M 𝔲) (K : Subfield ℂ) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) {β β' : aux_sym_3063 g r M →₀ ℕ}
    (k : sumDef_207 𝔲 β β') : aux_sym_1403 (co M T) β / aux_sym_1403 (co M T) β' ∈ aux_sym_4696 K (D.θ T) := by
  obtain ⟨γ, e, j, j', n0, k⟩ := aux_sym_10162 (D.gen T h) k
  rw [← mul_div_mul_right _ _ n0, (k _).1, (k _).2, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => mem_of_subfield_complex_lem_5 K (D.θ T) _ _
theorem of_complex_lem_564 (D : AuxNs462 g r M 𝔲) (Z : aux_sym_4509 g r M 𝔲) {K E : Subfield ℂ} {T : aux_sym_3628 (g + r)} (h : T ∈ Z.AuxStruct4)
    (le : aux_sym_4696 K (D.θ T) ≤ E) (m : ∀ i, aux_sym_1403 (co M T) (Z.β i) / aux_sym_1403 (co M T) (Z.β' i) ∈ E) (k₀ k : aux_sym_3063 g r M) :
    IsAlgebraic E (co M T k / co M T k₀) := by
  obtain ⟨S, -, -, h3⟩ := finrank_sum_eq_lem_7 Z
  obtain ⟨N, aux_sym_3759, a, ha⟩ := aux_lem_739 fun j => aux_sym_8218 (S j) k.1 - aux_sym_8218 (S j) k₀.1
  have := le (mem_of_subfield_complex_lem_9 D K h.1
    (β := Finsupp.single k N + ∑ i, ((a i).toNat • Z.β' i + (-a i).toNat • Z.β i))
    (β' := Finsupp.single k₀ N + ∑ i, ((a i).toNat • Z.β i + (-a i).toNat • Z.β' i)) (aux_iff_lem_1686.2 ⟨by
      simp only [map_add, map_sum, map_nsmul, Finsupp.degree_single, Z.deg], fun A hA => by
      have e : ∀ o, aux_sym_8218 A o = ∑ j, (aux_sym_7043 (Z.β j) A - aux_sym_7043 (Z.β' j) A) * aux_sym_8218 (S j) o := fun o => by
        have := congrFun (congrArg (linearMapDef_124 r) (h3 A hA)) o
        simp only [map_sum, map_smul, Finset.sum_apply] at this
        exact this
      simp only [aux_eq_lem_10197, map_add, map_sum, map_nsmul, aux_eq_lem_7716, nsmul_eq_mul] at e ⊢
      rw [e k.1, e k₀.1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ((a j).toNat : ℚ) - (-a j).toNat = a j := by exact_mod_cast Int.toNat_sub_toNat_neg (a j)
      linear_combination (wt (aux_sym_8218 A) (Z.β' j) - wt (aux_sym_8218 A) (Z.β j)) * (this.trans (ha j))⟩))
  simp only [aux_eq_lem_2507, sum_prod_eq_of_finset_lem_2, aux_eq_lem_9712, finsupp_eq_lem_18] at this
  rw [mul_div_mul_comm, ← div_pow, ← Finset.prod_div_distrib] at this
  refine .of_pow aux_sym_3759 (aux_lem_29707 ?_)
  have n0 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => div_ne_zero
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).2) (pow_ne_zero (-a i).toNat (h.2 i).1))
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).1) (pow_ne_zero (-a i).toNat (h.2 i).2))
  rw [← mul_div_cancel_right₀ (_ ^ N) n0]
  refine div_mem this (prod_mem fun i _ => ?_)
  rw [mul_div_mul_comm, ← div_pow, ← div_pow, ← inv_div (aux_sym_176 _ _ _) (aux_sym_176 Z.β' _ _)]
  exact mul_mem (pow_mem (inv_mem (m i)) _) (pow_mem (m i) _)
theorem aux_lem_7773 (aux_sym_4960 : ∀ S ∈ 𝔲, S.IsSymm) (c : aux_sym_6554 r → aux_sym_6119 g M) : ∃ Z : aux_sym_4509 g r M 𝔲, ∀ T ∈ aux_sym_10858 g r,
    (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.AuxStruct4 := by
  obtain ⟨ψ, hψ⟩ := (linearMapDef_124 r ∘ₗ 𝔲.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun A h => Subtype.ext (aux_lem_8427 (aux_sym_4960 _ A.2) h))
  let e := (Module.finBasis ℚ 𝔲).equivFun
  obtain ⟨N, aux_sym_3759, a, ha⟩ := aux_lem_739 fun p : _ × aux_sym_6554 r => e (ψ (Pi.single p.2 1)) p.1
  refine ⟨⟨fun i => aux_decl_220 c (fun o => (a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (-a (i, o)).toNat),
    fun i => aux_decl_220 c (fun o => (-a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (a (i, o)).toNat),
    fun i => by simp only [finsupp_sum_eq_lem_11, map_add, map_sum, Finsupp.degree_single, add_comm], fun S m h => ?_⟩, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine congrArg Subtype.val ((e.map_eq_zero_iff (x := ⟨S, m⟩)).1 (funext fun i => ?_))
    have := (aux_iff_lem_1686.1 (h i)).2 S (Submodule.mem_span_singleton_self S)
    rw [aux_eq_lem_10197, aux_eq_lem_10197, map_add, map_add, aux_eq_lem_7716, aux_eq_lem_7716, show aux_sym_8218 S none = 0 by simp [aux_sym_8218, aux_sym_317, dotProduct],
      mul_zero, mul_zero, add_zero, add_zero, sum_eq_lem_514, sum_eq_lem_514, aux_eq_lem_2537, aux_eq_lem_2537, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at this
    rw [← show ψ (aux_sym_8218 S) = ⟨S, m⟩ from LinearMap.congr_fun hψ ⟨S, m⟩, pi_eq_sum_univ' (aux_sym_8218 S), map_sum, map_sum,
      Finset.sum_apply]
    refine (mul_eq_zero.1 (Eq.trans ?_ this)).resolve_left (Nat.cast_ne_zero.2 aux_sym_3759.ne')
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have : ((a (i, o)).toNat : ℚ) - (-a (i, o)).toNat = a (i, o) := by exact_mod_cast Int.toNat_sub_toNat_neg _
    rw [← sub_mul, this, ha, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · constructor <;> exact (aux_eq_lem_2507 _ _ _).trans_ne (mul_ne_zero
      (prod_eq_of_complex_lem_3 _ _ _ ▸ Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)) (finsupp_eq_lem_18 _ _ _ ▸ pow_ne_zero _ (h _)))
theorem matrix_complex_lem_40 (aux_sym_8407 : aux_sym_10729) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) (β : aux_sym_3063 g r M →₀ ℕ) :
    AnalyticAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => aux_sym_1403 (co M (Matrix.of x)) β) T := by
  simpa only [eval_eq_of_complex_lem_14, one_mul] using complex_analytic_of_mvpoly_lem_9 (f := fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x))
    (fun k => ((aux_sym_8407 g r).1 T h).2.2.1 _) (monomial β 1)

theorem aux_lem_7137 (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) (aux_sym_9404 : aux_sym_7922) : auxDef_4329 := by
  intro g r M c 𝒯 hg 𝔲 D
  refine ⟨?_, fun Z T hT => ?_⟩
  · choose Z aux_sym_5944 using aux_lem_7773 (g := g) (M := M) D.symm
    refine ⟨_, Set.finite_range Z, fun T hT => ?_⟩
    choose c hc using ((aux_sym_9404 g r M c 𝒯 hg).off T hT).2
    exact ⟨_, ⟨c, rfl⟩, aux_sym_5944 c T hT hc⟩
  obtain ⟨S, h1, h2⟩ := finrank_complex_iff_lem Z
  have aux_sym_4960 := fun a => aux_lem_6210 D.symm ((h1 _).2 ⟨a, rfl⟩)
  have key : ∀ x ∈ Z.AuxStruct4, ∀ a : _ → ℂ, x + aux_sym_161 g (∑ j, a j • S j) ∈ Z.Z ↔
      ∀ i, ex (a i) = aux_sym_1403 (co M x) (Z.β' i) / aux_sym_1403 (co M x) (Z.β i) := fun x h a =>
    (and_iff_right (aux_eq_lem_15581 l aux_sym_8407 h.1 (aux_sym_4960 a)).1).trans (funext_iff.trans (forall_congr' fun i => by
      change aux_sym_1403 _ _ = aux_sym_1403 _ _ ↔ _
      rw [aux_eq_lem_8435 l aux_sym_8407 h.1 (aux_sym_4960 a), aux_eq_lem_8435 l aux_sym_8407 h.1 (aux_sym_4960 a), h2, add_comm, aux_lem_32162, mul_assoc,
        mul_right_inj' (aux_ne_zero_lem_866 _)]
      exact (eq_div_iff (h.2 i).1).symm))
  rw [aux_lem_8873 l D.symm hT.1]
  refine ⟨?_, ?_, fun z => of_complex_lem_564 D Z hT le_rfl fun i => ?_, ?_⟩
  · rintro _ ⟨A, m, rfl⟩
    have s := aux_lem_6210 D.symm m
    exact ⟨(aux_eq_lem_15581 l aux_sym_8407 hT.1 s).1, fun i => ⟨(aux_eq_lem_8435 l aux_sym_8407 hT.1 s _).trans_ne (mul_ne_zero (aux_ne_zero_lem_866 _) (hT.2 i).1),
      (aux_eq_lem_8435 l aux_sym_8407 hT.1 s _).trans_ne (mul_ne_zero (aux_ne_zero_lem_866 _) (hT.2 i).2)⟩⟩
  · refine (Set.countable_range fun n : _ → ℤ => T + aux_sym_161 g (∑ j, (n j + log (aux_sym_1403 (co M T) (Z.β' j) /
      aux_sym_1403 (co M T) (Z.β j)) / (2 * Real.pi * I)) • S j)).mono ?_
    rintro _ ⟨⟨A, m, rfl⟩, z⟩
    obtain ⟨a, rfl⟩ := (h1 A).1 m
    choose n hn using fun i => aux_eq_lem_10596 (((key T hT a).1 z i).trans (log_eq_of_complex_lem_4 (div_ne_zero (hT.2 i).2 (hT.2 i).1)).symm)
    exact ⟨n, by simp only [sub_eq_iff_eq_add.1 (hn _)]; rfl⟩
  · rw [show aux_sym_1403 _ _ / aux_sym_1403 _ _ = 1 from (div_eq_one_iff_eq (hT.2 i).2).2 (congrFun z.2 i)]
    exact one_mem _
  · let ρ := fun (x : Fin (g + r) → Fin (g + r) → ℂ) i =>
      aux_sym_1403 (co M (Matrix.of x)) (Z.β' i) / aux_sym_1403 (co M (Matrix.of x)) (Z.β i)
    have aux_sym_9724 : ∀ x ∈ Z.AuxStruct4, ∀ i, ρ x i ≠ 0 := fun x h i => div_ne_zero (h.2 i).2 (h.2 i).1
    refine ⟨fun x => ∑ j, (log (ρ x j / ρ T j) / (2 * Real.pi * I) + log (ρ T j) / (2 * Real.pi * I)) •
      Matrix.of.symm (S j), Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.fun_smul (.add (.div_const (.clog
        (.div_const ((matrix_complex_lem_40 aux_sym_8407 hT.1 _).div (matrix_complex_lem_40 aux_sym_8407 hT.1 _) (hT.2 j).1))
        (show ρ T j / ρ T j ∈ _ by rw [div_self (aux_sym_9724 T hT j)]; exact one_mem_slitPlane))) analyticAt_const) analyticAt_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun i =>
      ((matrix_complex_lem_40 aux_sym_8407 hT.1 _).continuousAt.eventually_ne (hT.2 i).1).and
        ((matrix_complex_lem_40 aux_sym_8407 hT.1 _).continuousAt.eventually_ne (hT.2 i).2))] with x h h'
    exact ⟨(h1 _).2 ⟨_, rfl⟩, (key x ⟨h, h'⟩ _).2 fun i => by
      rw [aux_lem_32162, log_eq_of_complex_lem_4 (div_ne_zero (aux_sym_9724 x ⟨h, h'⟩ i) (aux_sym_9724 T hT i)), log_eq_of_complex_lem_4 (aux_sym_9724 T hT i), div_mul_cancel₀ _ (aux_sym_9724 T hT i)]
      rfl⟩

end aux_sym_2832.C
