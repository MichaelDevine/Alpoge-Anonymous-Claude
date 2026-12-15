module
public import Proofs.CombinatoricsGraph.ACoreArithmetic1432

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.A
noncomputable section
variable {O : ValuationSubring ℂ} {a b : ℂ} {θ c F G : MatrixLinearNs718 → ℂ} {P Q : MatrixLinearNs718}

theorem val_iff_lem_8 (ha : a ∈ O) (hb : b ∈ O.nonunits) : a * b ∈ O.nonunits := by
  rw [O.mem_nonunits_iff] at hb ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans_lt hb
theorem matrix_linear_le_lem_562 (ha : a ∉ O.nonunits) (hb : b ∉ O.nonunits) : a * b ∉ O.nonunits := by
  rw [O.mem_nonunits_iff, not_lt] at ha hb ⊢
  rw [map_mul]; exact one_le_mul ha hb
theorem core_arithmetic_eq_lem_18 : (1 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff]
theorem tensor_liouville_eq_lem_620 (ha : a ∉ O.nonunits) : a ≠ 0 ∧ a⁻¹ ∈ O := by rwa [O.mem_nonunits_iff_or, not_or, not_not] at ha
theorem IsSubmoduleAbsExistsPred82 (ha : a ∉ O.nonunits) (hb : b - a ∈ O.nonunits) : b ∉ O.nonunits :=
  fun h => ha (by simpa using sub_mem h hb)
theorem polynomial_rings_eq_of_matrix_lem_166 (ha : a ∈ O) (hb : b - a ∈ O.nonunits) : b ∈ O := by simpa using add_mem (O.nonunits_subset hb) ha

theorem generic {ι κ : Type} [Finite ι] [Fintype κ] (d : ι → κ → ℂ) (h1 : ∀ i a, d i a ∈ O)
    (h2 : ∀ i, ∃ a, d i a ∉ O.nonunits) : ∃ u : κ → ℂ, (∀ a, u a ∈ O) ∧ ∀ i, ∑ a, u a * d i a ∉ O.nonunits := by
  have separable_eq_lem_16 : ∀ x : O, IsLocalRing.residue O x = 0 ↔ (x : ℂ) ∈ O.nonunits := fun x =>
    (IsLocalRing.residue_eq_zero_iff x).trans O.coe_mem_nonunits_iff.symm
  have : Infinite (IsLocalRing.ResidueField O) := ⟨fun fin => by
    have := Fintype.ofFinite (IsLocalRing.ResidueField O)
    have l : 1 < Fintype.card (IsLocalRing.ResidueField O) := Fintype.one_lt_card
    have e := FiniteField.pow_card (K := IsLocalRing.ResidueField O)
    generalize Fintype.card (IsLocalRing.ResidueField O) = n at l e
    have dg : (X + C 1 : ℂ[X]).degree < n := by rw [degree_X_add_C]; exact_mod_cast l
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ n - (X + C 1) : ℂ[X]) (by
      rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]; exact_mod_cast (by omega))
    have m := core_arithmetic_mem_of_coeff_lem_6 (O := O) (monic_X_pow_sub dg) (fun i => by
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_C]
      refine sub_mem ?_ (add_mem ?_ ?_) <;> split_ifs <;> simp) hz
    have q : (⟨z, m⟩ : O) ^ n = ⟨z, m⟩ + 1 := Subtype.ext (by simpa [sub_eq_zero] using hz)
    have := congrArg (IsLocalRing.residue O) q
    rw [map_pow, e, map_add, map_one] at this
    simp at this⟩
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => Fintype.linearCombination (IsLocalRing.ResidueField O) fun a => IsLocalRing.residue O ⟨_, h1 i a⟩)
    fun i => let ⟨a, h⟩ := h2 i; ⟨Pi.single a 1, by simpa using mt (separable_eq_lem_16 ⟨_, h1 i a⟩).1 h⟩
  choose u hu using fun a => IsLocalRing.residue_surjective (x a)
  refine ⟨fun a => u a, fun a => (u a).2, fun i h => hx i ?_⟩
  have := (separable_eq_lem_16 (∑ a, u a * ⟨_, h1 i a⟩)).2 (by simpa using h)
  simpa [hu, Fintype.linearCombination_apply] using this

theorem abs_mem_lem_330 (h : F ∈ PolynomialRingsNs1660 O θ) (h4 : P.c₄ ∈ O) (ht : θ P ∈ O) : F P ∈ O := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [h, h4, val_ne_zero_lem_8 two_ne_zero (by rw [← core_arithmetic_eq_lem_692, core_arithmetic_eq_lem_8390]; exact sub_mem (pow_mem h4 3) (ofNat_mem O 1728)), ht]
  | zero => exact zero_mem _
  | one => exact one_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | neg _ _ a => exact neg_mem a
  | mul _ _ _ _ a b => exact mul_mem a b

variable (O θ c P Q) in
def CoreArithmeticNs1746 (F : MatrixLinearNs718 → ℂ) : Prop := ∃ G ∈ PolynomialRingsNs1660 O θ, ∃ F' ∈ PolynomialRingsNs1660 O θ, G P ∉ O.nonunits ∧ ∀ R, ArtinGaloisNs636 R → G R * F R = (c R - c Q) * F' R
theorem CoreArithmeticNs1746.polynomial_rings_mem_lem_2 {F₁ F₂ A₁ A₂ : MatrixLinearNs718 → ℂ} (h₁ : CoreArithmeticNs1746 O θ c P Q F₁) (h₂ : CoreArithmeticNs1746 O θ c P Q F₂) (a₁ : A₁ ∈ PolynomialRingsNs1660 O θ)
    (a₂ : A₂ ∈ PolynomialRingsNs1660 O θ) (g : G ∈ PolynomialRingsNs1660 O θ) (u : G P ∉ O.nonunits)
    (e : ∀ R, ArtinGaloisNs636 R → G R * F R = A₁ R * F₁ R + A₂ R * F₂ R) : CoreArithmeticNs1746 O θ c P Q F := by
  obtain ⟨G₁, p1, H₁, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := h₁
  obtain ⟨G₂, witt_subspace_eq_lem_336, H₂, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := h₂
  refine ⟨G₁ * G₂ * G, mul_mem (mul_mem p1 witt_subspace_eq_lem_336) g, A₁ * G₂ * H₁ + A₂ * G₁ * H₂,
    add_mem (mul_mem (mul_mem a₁ witt_subspace_eq_lem_336) p2) (mul_mem (mul_mem a₂ p1) core_arithmetic_exists_lem_182), matrix_linear_le_lem_562 (matrix_linear_le_lem_562 core_arithmetic_ne_zero_lem_70 matrix_linear_ne_zero_lem_334) u, fun R r => ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply]
  linear_combination G₁ R * G₂ R * e R r + A₁ R * G₂ R * matrix_linear_le_lem_512 R r + A₂ R * G₁ R * core_arithmetic_exists_lem_1208 R r
theorem ideal_submodule_eq_zero_lem_2 (e : ∀ R, F R = 0) : CoreArithmeticNs1746 O θ c P Q F := ⟨1, one_mem _, 0, zero_mem _, core_arithmetic_eq_lem_18, by simp [e]⟩
theorem complex_analytic_eq_lem_700 {θ' : MatrixLinearNs718 → ℂ} (l : PolynomialRingsNs1660 O θ' ≤ PolynomialRingsNs1660 O θ) (matrix_linear_le_lem_1238 : Q.c₄ ∈ O) (witt_subspace_prop_lem_328 : θ Q ∈ O)
    (h4 : CoreArithmeticNs1746 O θ c P Q fun R => R.c₄ - Q.c₄) (core_arithmetic_eq_lem_23628 : CoreArithmeticNs1746 O θ c P Q fun R => R.c₆ - Q.c₆)
    (ht : CoreArithmeticNs1746 O θ c P Q fun R => θ' R - θ' Q) (h : F ∈ PolynomialRingsNs1660 O θ') : CoreArithmeticNs1746 O θ c P Q fun R => F R - F Q := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [ideal_submodule_eq_zero_lem_2 (by simp), h4, core_arithmetic_eq_lem_23628, ht]
  | zero => exact ideal_submodule_eq_zero_lem_2 (by simp)
  | one => exact ideal_submodule_eq_zero_lem_2 (by simp)
  | add _ _ _ _ a b => exact a.polynomial_rings_mem_lem_2 b (one_mem _) (one_mem _) (one_mem _) core_arithmetic_eq_lem_18 fun R _ => by simp; ring
  | neg _ _ a => exact a.polynomial_rings_mem_lem_2 a (neg_mem (one_mem _)) (zero_mem _) (one_mem _) core_arithmetic_eq_lem_18 fun R _ => by simp; ring
  | mul _ _ p q a b => exact a.polynomial_rings_mem_lem_2 b (combinatorics_graph_mem_lem_314 (abs_mem_lem_330 (l q) matrix_linear_le_lem_1238 witt_subspace_prop_lem_328)) (l p) (one_mem _) core_arithmetic_eq_lem_18 fun R _ => by simp; ring

theorem WittSubspaceNs356 (T : Finset MatrixLinearNs718) (l : MatrixLinearNs718 → Filter MatrixLinearNs718) (ne : ∀ Q, (l Q).NeBot) (hc : c ∈ PolynomialRingsNs1660 O θ)
    (matrix_linear_le_lem_368 : ∀ F ∈ PolynomialRingsNs1660 O θ, ∀ Q, Tendsto F (l Q) (𝓝 (F Q))) (ev : ∀ Q ∈ T, ∀ᶠ R in l Q, ArtinGaloisNs636 R ∧ c R ≠ c Q)
    (inj : Set.InjOn c T) (val_iff_lem_160 : ∀ Q ∈ T, ∀ F ∈ PolynomialRingsNs1660 O θ, CoreArithmeticNs1746 O θ c P Q fun R => F R - F Q) (k : ℕ) :
    ∀ n : MatrixLinearNs718 → ℕ, ∑ Q ∈ T, n Q = k → ∀ F ∈ PolynomialRingsNs1660 O θ, (∀ Q ∈ T, F =O[l Q] fun R => (c R - c Q) ^ n Q) →
      ∃ G ∈ PolynomialRingsNs1660 O θ, ∃ F' ∈ PolynomialRingsNs1660 O θ, G P ∉ O.nonunits ∧
        ∀ R, ArtinGaloisNs636 R → G R * F R = (∏ Q ∈ T, (c R - c Q) ^ n Q) * F' R := by
  induction k with
  | zero =>
    refine fun n h F m _ => ⟨1, one_mem _, F, m, core_arithmetic_eq_lem_18, fun R _ => ?_⟩
    rw [Finset.prod_eq_one fun Q q => by rw [Finset.sum_eq_zero_iff.1 h Q q, pow_zero]]; rfl
  | succ k ih =>
    intro n h F m o
    obtain ⟨Q, q, n0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne k.succ_ne_zero)
    obtain ⟨n, rfl⟩ : ∃ n' : MatrixLinearNs718 → ℕ, n = fun R => n' R + if R = Q then 1 else 0 :=
      ⟨fun R => n R - if R = Q then 1 else 0, funext fun R => by beta_reduce; split_ifs with e <;> subst_vars <;> omega⟩
    have := ne Q
    have z : F Q = 0 := tendsto_nhds_unique (matrix_linear_le_lem_368 F m Q) ((o Q q).trans_tendsto (by
      simpa using ((matrix_linear_le_lem_368 c hc Q).sub_const (c Q)).pow (n Q + 1)))
    obtain ⟨G, g1, H, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := val_iff_lem_160 Q q F m
    simp only [z, sub_zero] at artin_galois_eq_lem_10278
    obtain ⟨G', p1, H', p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := ih n (by simpa [Finset.sum_add_distrib, q] using h) H g2 fun Q' q' => by
      have b := (((matrix_linear_le_lem_368 G g1 Q').isBigO_one ℂ).mul (o Q' q'))
      by_cases e : Q' = Q
      · subst e
        refine (b.mul (isBigO_refl (fun R => (c R - c Q')⁻¹) _)).congr' ?_ ?_ <;> filter_upwards [ev Q' q'] with R r <;>
          have := sub_ne_zero.2 r.2
        · rw [artin_galois_eq_lem_10278 R r.1]; field_simp
        · rw [if_pos rfl]; field_simp; ring
      · have n1 : c Q' - c Q ≠ 0 := sub_ne_zero.2 fun k => e (inj q' q k)
        have t := (matrix_linear_le_lem_368 c hc Q').sub_const (c Q)
        refine (b.mul ((t.inv₀ n1).isBigO_one ℂ)).congr' ?_ (.of_forall fun R => by simp [e])
        filter_upwards [ev Q' q', t.eventually_ne n1] with R r k
        rw [artin_galois_eq_lem_10278 R r.1]; field_simp
    refine ⟨G' * G, mul_mem p1 g1, H', p2, matrix_linear_le_lem_562 core_arithmetic_ne_zero_lem_70 coreArithmeticDef_2204, fun R r => ?_⟩
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', if_pos q, Pi.mul_apply]
    linear_combination G' R * artin_galois_eq_lem_10278 R r + (c R - c Q) * matrix_linear_le_lem_512 R r

def artin_galois_eq_lem_7100 (Q : MatrixLinearNs718) (τ : ℍ) : MatrixLinearNs718 := ⟨τ, Q.u * (abelianHeightsDef_74 τ / abelianHeightsDef_74 Q.τ) ^ ((6 : ℕ) : ℂ)⁻¹, by
  rw [mul_pow, Complex.cpow_nat_inv_pow _ (by norm_num), Q.matrix_linear_eq_lem_10600, mul_div_cancel₀ _ (discr_ne_zero_lem_16 _)]⟩
theorem tendsto_ne_lem_6 {N k : ℕ} [Fact (1 < N)] (h : Hom O N k F) (Q : MatrixLinearNs718) :
    Tendsto F (map (artin_galois_eq_lem_7100 Q) (𝓝[≠] Q.τ)) (𝓝 (F Q)) := by
  obtain ⟨_, ⟨f, A, φ, a, b⟩, rfl⟩ := h
  have d : Continuous abelianHeightsDef_74 := by
    rw [funext discr_eq_lem_68]; exact continuous_const.mul CuspForm.discriminant.holo'.continuous
  have e : Tendsto (fun τ => (artin_galois_eq_lem_7100 Q τ).u) (𝓝 Q.τ) (𝓝 Q.u) := by
    have := (((d.tendsto Q.τ).div_const (abelianHeightsDef_74 Q.τ)).cpow (tendsto_const_nhds (x := ((6 : ℕ) : ℂ)⁻¹))
      (by simp [discr_ne_zero_lem_16])).const_mul Q.u
    rwa [div_self (discr_ne_zero_lem_16 _), Complex.one_cpow, mul_one] at this
  rw [tendsto_map'_iff]
  simp only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, b, convexMeasureDef_8]
  exact (((a.complex_analytic_prop_of_matrix_zmod_lem_2 (zero_lt_one.trans Fact.out)).continuous.tendsto _).mul
    ((tendsto_const_nhds.div e (core_arithmetic_ne_zero_lem_572 Q)).pow k)).mono_left nhdsWithin_le_nhds
theorem tendsto_ne_lem_2 {N k : ℕ} [Fact (1 < N)] (t : Hom O N k θ) (h : F ∈ PolynomialRingsNs1660 O θ) (Q : MatrixLinearNs718) :
    Tendsto F (map (artin_galois_eq_lem_7100 Q) (𝓝[≠] Q.τ)) (𝓝 (F Q)) := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [tendsto_const_nhds, tendsto_ne_lem_6 (O := O) (N := N) core_arithmetic_eq_lem_22564 Q, tendsto_ne_lem_6 (O := O) (N := N) core_arithmetic_eq_lem_7992 Q, tendsto_ne_lem_6 t Q]
  | zero => exact tendsto_const_nhds
  | one => exact tendsto_const_nhds
  | add _ _ _ _ a b => exact a.add b
  | neg _ _ a => exact a.neg
  | mul _ _ _ _ a b => exact a.mul b

theorem abs_eq_lem_1508 (h : WithoutComplexMultiplication Q.τ) : ArtinGaloisNs636 Q := by
  have k : Nat.card {g : SL(2, ℤ) // g • Q.τ = Q.τ} ≤ Nat.card ({1, -1} : Set SL(2, ℤ)) := by
    refine Nat.card_mono (s := {g : SL(2, ℤ) | g • Q.τ = Q.τ}) (Set.toFinite _) fun g e => ?_
    obtain ⟨k, hk⟩ := h g.1 ⟨by simp, by
      have := congrArg UpperHalfPlane.coe (show g • Q.τ = Q.τ from e)
      have a := core_arithmetic_ne_zero_lem_224 g Q
      rw [coe_specialLinearGroup_apply, div_eq_iff (by simpa [CoreArithmeticNs172.abelianHeightsDef_82] using a)] at this
      simpa [mul_comm] using this⟩
    have d := g.2
    rw [hk, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at d
    rcases d with rfl | rfl
    exacts [.inl (Subtype.ext (by simpa using hk)), .inr (Subtype.ext (by simpa using hk))]
  rw [core_arithmetic_eq_lem_20694.2.2.2.2.2, Nat.card_coe_set_eq] at k
  have := k.trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at this
  split_ifs at this with a b
  · omega
  · omega
  exact ⟨fun e => a (by rw [core_arithmetic_eq_lem_8390, e]; simp), fun e => b (sub_eq_zero.1 (by rw [core_arithmetic_eq_lem_692, e]; simp))⟩

theorem complex_analytic_ne_of_diff_lem {f : ℍ → ℂ} (hf : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f) (g : ArtinGaloisNs636 Q) :
    (∀ᶠ τ in 𝓝[≠] Q.τ, discrMatrixDef τ ≠ discrMatrixDef Q.τ) ∧
      ∀ m : ℕ, m ≤ nat_deg_exists_lem f Q.τ → f =O[𝓝[≠] Q.τ] fun τ => (discrMatrixDef τ - discrMatrixDef Q.τ) ^ m := by
  have matrix_linear_eq_lem_6810 : ∀ f : ℍ → ℂ, MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f →
      AnalyticAt ℂ (fun z => f (ofComplex z)) Q.τ := fun f h =>
    (UpperHalfPlane.mdifferentiable_iff.1 h).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds Q.τ.2)
  have t : Tendsto UpperHalfPlane.coe (𝓝[≠] Q.τ) (𝓝 Q.τ) :=
    (UpperHalfPlane.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
  have o := core_arithmetic_eq_lem_20694.2.1 Q.τ
  rw [if_neg (by rw [core_arithmetic_eq_lem_8390]; exact pow_ne_zero _ g.1), if_neg fun e => pow_ne_zero 2 g.2 (by rw [← core_arithmetic_eq_lem_692, e, sub_self])] at o
  obtain ⟨h, h1, h2, h3⟩ := (((matrix_linear_eq_lem_6810 _ core_arithmetic_eq_lem_20694.2.2.2.2.1.choose_spec.2.1).sub analyticAt_const).analyticOrderAt_eq_natCast
    (n := 1)).1 o
  replace h3 := t.eventually h3
  simp only [Pi.sub_apply, ofComplex_apply, pow_one, smul_eq_mul] at h3
  have h4 := h1.continuousAt.tendsto.comp t
  refine ⟨?_, fun m l => ?_⟩
  · filter_upwards [h3, h4.eventually_ne h2, self_mem_nhdsWithin] with τ a b c
    exact sub_ne_zero.1 (a ▸ mul_ne_zero (sub_ne_zero.2 (mt UpperHalfPlane.ext c)) b)
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (natCast_le_analyticOrderAt (matrix_linear_eq_lem_6810 f hf)).1 l
  replace linear_recurrence_eq_lem_500 := t.eventually linear_recurrence_eq_lem_500
  simp only [ofComplex_apply, smul_eq_mul] at linear_recurrence_eq_lem_500
  refine ((isBigO_refl (fun τ => (discrMatrixDef τ - discrMatrixDef Q.τ) ^ m) _).mul
    (((linear_recurrence_eq_lem_486.continuousAt.tendsto.comp t).div (h4.pow m) (pow_ne_zero _ h2)).isBigO_one ℂ)).congr' ?_ (by simp)
  filter_upwards [h3, h4.eventually_ne h2, linear_recurrence_eq_lem_500] with τ a b c
  simp only [Function.comp, Pi.div_apply] at b ⊢
  rw [a, c, mul_pow]; field_simp
end
end AbelianHeightsNs304.A
