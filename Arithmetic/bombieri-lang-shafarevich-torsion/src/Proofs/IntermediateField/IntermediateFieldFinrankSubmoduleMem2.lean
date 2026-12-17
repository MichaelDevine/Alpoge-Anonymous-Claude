import Proofs.IntermediateField.IntermediateFieldDerivationFinrankDefs
import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule6
set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs2170
open Module Submodule Set Pointwise MvPowerSeries Filter

section
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] {q : ℕ} (τ : F →ₐ[k] MvPowerSeries (Fin q) F)
  {s s' : MvPowerSeries (Fin q) K}
theorem aux_mem_lem_1439 {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : aux_decl_349 τ u c ∈ aux_sym_4509 τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem aux_sym_511 {U : Set K} {u : K} (h : u ∈ U) (c : F) : C u * MvPowerSeries.map (algebraMap F K) (τ c) ∈ aux_sym_4509 τ U := by
  have := aux_mem_lem_1439 τ (fun _ : Unit => u) (fun _ => c) fun _ => h
  rwa [aux_decl_349, Fintype.sum_unique] at this
theorem aux_mem_lem_2103 {U : Set K} {u : K} (h : u ∈ U) : C u ∈ aux_sym_4509 τ U := by
  have := aux_sym_511 τ h 1
  rwa [map_one, map_one, mul_one] at this
variable {τ}
theorem aux_mem_lem_875 {U : Set K} (h : s ∈ aux_sym_4509 τ U) (h' : s' ∈ aux_sym_4509 τ U) : s + s' ∈ aux_sym_4509 τ U := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨m, u', c', hu', rfl⟩ := h'
  have := aux_mem_lem_1439 τ (U := U) (Sum.elim u u') (Sum.elim c c') fun i => Sum.casesOn i (fun i => hu ⟨i, rfl⟩) fun i => hu' ⟨i, rfl⟩
  rwa [aux_decl_349, Fintype.sum_sum_type] at this
theorem coeff_mem_lem_32 {U : Set K} (h : s ∈ aux_sym_4509 τ U) (γ : Fin q →₀ ℕ) : coeff γ s ∈ span F U := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  rw [aux_decl_349, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact smul_mem _ _ (subset_span (hu ⟨i, rfl⟩))
variable [Algebra k K] {U : Submodule k K} {n m : ℕ}
theorem aux_lem_12812 (h : s ∈ aux_sym_4509 τ ((U ^ n :) : Set K)) (h' : s' ∈ aux_sym_4509 τ ((U ^ m :) : Set K)) : s * s' ∈ aux_sym_4509 τ ((U ^ (n + m) :) : Set K) := by
  obtain ⟨a, u, c, hu, rfl⟩ := h
  obtain ⟨b, u', c', hu', rfl⟩ := h'
  have := aux_mem_lem_1439 τ (U := ((U ^ (n + m) :) : Set K)) (fun p : Fin a × Fin b => u p.1 * u' p.2) (fun p => c p.1 * c' p.2) fun p => by
    rw [pow_add]
    exact mul_mem_mul (hu ⟨p.1, rfl⟩) (hu' ⟨p.2, rfl⟩)
  have e : aux_decl_349 τ u c * aux_decl_349 τ u' c' = aux_decl_349 τ (fun p : Fin a × Fin b => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [aux_decl_349, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rwa [e]
variable (τ U) in
def aux_sym_10140 (n : ℕ) (g : MvPowerSeries (Fin q) K) : Prop := ∃ w : K, w ≠ 0 ∧ C w * g ∈ aux_sym_4509 τ ((U ^ n :) : Set K)
theorem aux_sym_10140.mul (h : aux_sym_10140 τ U n s) (h' : aux_sym_10140 τ U m s') : aux_sym_10140 τ U (n + m) (s * s') := by
  obtain ⟨w, aux_sym_6643, h⟩ := h
  obtain ⟨v, v0, h'⟩ := h'
  refine ⟨w * v, mul_ne_zero aux_sym_6643 v0, ?_⟩
  rw [map_mul, mul_mul_mul_comm]
  exact aux_lem_12812 h h'
theorem aux_lem_2459 (hU : U ≠ ⊥) (n : ℕ) : aux_sym_10140 τ U n 1 := by
  obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  refine ⟨u ^ n, pow_ne_zero _ u0, ?_⟩
  rw [mul_one]
  exact aux_mem_lem_2103 τ (Submodule.pow_mem_pow U hu n)
theorem aux_sym_10140.mono (hU : U ≠ ⊥) (h : aux_sym_10140 τ U n s) (l : n ≤ m) : aux_sym_10140 τ U m s := by
  have := h.mul (aux_lem_2459 hU (m - n))
  rwa [mul_one, Nat.add_sub_cancel' l] at this
theorem aux_mem_lem_2412 (hU : U ≠ ⊥) {T : Set (MvPowerSeries (Fin q) K)} (h : ∀ g ∈ T, aux_sym_10140 τ U n g) (i : ℕ) : ∀ g ∈ T ^ i, aux_sym_10140 τ U (n * i) g := by
  induction i with
  | zero =>
    intro g hg
    rw [pow_zero] at hg
    rw [Set.mem_one.1 hg]
    exact aux_lem_2459 hU _
  | succ i ih =>
    rw [pow_succ]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (ih a ha).mul (h b hb)
theorem aux_decl_204 (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] (h : U.FG) : FiniteDimensional F (span F (U : Set K)) := by
  obtain ⟨T, rfl⟩ := h
  rw [Submodule.span_span_of_tower]
  exact FiniteDimensional.span_finset F T
theorem exists_of_intermediate_field_lem_5 (gen : IntermediateField.adjoin k {a | ∃ g ∈ (U : Set K), ∃ g' ∈ (U : Set K), a = g / g'} = ⊤) {t : F} {i : Fin q}
    (e : τ t = C t + X i) : ∃ c, aux_sym_10140 τ U c (X i) := by
  obtain ⟨c, w, h1, h2, h3⟩ := aux_sym_177 U (a := algebraMap F K t) (by rw [gen]; exact IntermediateField.mem_top)
  refine ⟨c, w, h2, ?_⟩
  have e' : (C w * X i : MvPowerSeries (Fin q) K) = C w * MvPowerSeries.map (algebraMap F K) (τ t) + C (-(w * algebraMap F K t)) := by
    rw [e, map_add, map_C, map_X, map_neg, map_mul]
    ring
  rw [e']
  exact aux_mem_lem_875 (aux_sym_511 τ h1 t) (aux_mem_lem_2103 τ ((U ^ c).neg_mem h3))
theorem sum_lem_197 {ι : Type} [Fintype ι] (f : ι → MvPowerSeries (Fin q) K) (h : ∀ i, f i ∈ aux_sym_4509 τ (U : Set K)) : ∑ i, f i ∈ aux_sym_4509 τ (U : Set K) := by
  refine Finset.sum_induction f (fun x => x ∈ aux_sym_4509 τ (U : Set K)) (fun _ _ ha hb => aux_mem_lem_875 ha hb) ?_ fun i _ => h i
  have := aux_mem_lem_2103 τ (U := (U : Set K)) U.zero_mem
  rwa [map_zero] at this
theorem aux_sym_1281 (aux_sym_8036 : U ≠ ⊥) (hq : 0 < q) {c a B j : ℕ} {S : Set (MvPowerSeries (Fin q) K)} (aux_sym_5059 : S.Finite) (hS : ∀ g ∈ S, aux_sym_10140 τ U 1 g)
    (ho : ∀ g ∈ S, (a : ℕ∞) ≤ g.order) (hY : ∀ g ∈ range (X : Fin q → MvPowerSeries (Fin q) K), aux_sym_10140 τ U c g)
    (hB : Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K)) ^ B ≤ Ideal.span S) (hj : c * B ≤ j) :
    ∃ (n : ℕ) (g : Fin n → MvPowerSeries (Fin q) K), (∀ i, aux_sym_10140 τ U (2 * j) (g i)) ∧ AuxNs292 g ∧ (a * j + q - 1).choose q ≤ n := by
  have hE : ∀ i < j, ∀ d < B, S ^ i * range (X : Fin q → MvPowerSeries (Fin q) K) ^ d ⊆ {g | aux_sym_10140 τ U (2 * j) g} := by
    intro i hi d hd z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hz
    have l : c * d ≤ c * B := Nat.mul_le_mul_left c hd.le
    have l' : 1 * i + c * d ≤ 2 * j := by omega
    exact aux_sym_10140.mono aux_sym_8036 (aux_sym_10140.mul (aux_mem_lem_2412 aux_sym_8036 hS i x hx) (aux_mem_lem_2412 aux_sym_8036 hY d y hy)) l'
  obtain ⟨n, g, h1, h2, h3⟩ := aux_decl_49 (K := K) (m := Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K))) aux_decl_367 aux_sym_5059 (finite_range _) rfl hB hE
  exact ⟨n, g, fun i => (h1 i).1, h2, low hq (a * j) (Ideal.span S ^ j) (aux_sym_61 ho j) g fun f => h3 f Submodule.mem_top⟩
theorem finrank_le_lem_74 [IsScalarTower k F K] (hU : U.FG) (hτ : ∀ f, constantCoeff (τ f) = f) {j : ℕ} (g : Fin n → MvPowerSeries (Fin q) K)
    (h1 : ∀ i, aux_sym_10140 τ U (2 * j) (g i)) (h2 : AuxNs292 g) (fin : (coeffDef_5 τ ((U ^ (3 * j) :) : Set K)).Finite) :
    finrank F (span F ((U ^ j :) : Set K)) * n ≤ (coeffDef_5 τ ((U ^ (3 * j) :) : Set K)).ncard * finrank F (span F ((U ^ (3 * j) :) : Set K)) := by
  choose w aux_sym_6643 hw using h1
  have f1 := aux_decl_204 F (hU.pow j)
  have aux_sym_2616 := aux_decl_204 F (hU.pow (3 * j))
  obtain ⟨u, u1, -, aux_sym_8753⟩ := Submodule.exists_fun_fin_finrank_span_eq F ((U ^ j :) : Set K)
  obtain ⟨τ', e⟩ : ∃ τ' : F →+* MvPowerSeries (Fin q) K, ∀ f, τ' f = MvPowerSeries.map (algebraMap F K) (τ f) :=
    ⟨(MvPowerSeries.map (algebraMap F K)).comp τ.toRingHom, fun _ => rfl⟩
  refine aux_decl_297 τ' (fun f => by rw [e, constantCoeff_map, hτ]) g h2 w aux_sym_6643 u aux_sym_8753 (span F ((U ^ (3 * j) :) : Set K))
    (aux_sym_4509 τ ((U ^ (3 * j) :) : Set K)) (fun c => sum_lem_197 _ fun p => ?_) (fun s hs γ => coeff_mem_lem_32 hs γ) _ fin fun s hs γ a1 a2 => ⟨s, hs, a1, a2⟩
  rw [e, ← mul_assoc, mul_comm _ (C (u p.2)), show 3 * j = j + 2 * j by omega]
  exact aux_lem_12812 (aux_sym_511 τ (u1 p.2) (c p)) (hw p.1)
end

theorem aux_sym_2606 (aux_sym_8814 : aux_sym_9017.auxDef_11301) : aux_sym_9017.eventuallyDef_6 := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U ty hU aux_sym_8036 gen hq a N S hS hN
  have hX : ∀ i, ∃ c, aux_sym_10140 τ U c (X i) := fun i => exists_of_intermediate_field_lem_5 gen ((aux_sym_8814.1 k F ty.toAuxStruct153.fg (Fin q) t D ty.toAuxStruct153).2 τ ty i)
  choose c hc using hX
  have hY : ∀ g ∈ range (X : Fin q → MvPowerSeries (Fin q) K), aux_sym_10140 τ U (Finset.univ.sup c) g := by
    rintro _ ⟨i, rfl⟩
    exact (hc i).mono aux_sym_8036 (Finset.le_sup (f := c) (Finset.mem_univ i))
  have hS1 : ∀ g ∈ (S : Set (MvPowerSeries (Fin q) K)), aux_sym_10140 τ U 1 g := fun g hg => ⟨1, one_ne_zero, by
    rw [map_one, one_mul, pow_one]
    exact (hS g hg).1⟩
  have hr : Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K)) ≤ (Ideal.span (S : Set (MvPowerSeries (Fin q) K))).radical :=
    Ideal.span_le.2 (range_subset_iff.2 fun i => Ideal.mem_radical_iff.2 ⟨N, hN i⟩)
  obtain ⟨B, hB⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (Submodule.fg_span (finite_range _))
  refine (eventually_ge_atTop (Finset.univ.sup c * B)).mono fun j hj fin => ?_
  obtain ⟨n, g, h1, h2, l1⟩ := aux_sym_1281 aux_sym_8036 hq S.finite_toSet hS1 (fun s hs => (hS s hs).2) hY hB hj
  unfold aux_sym_332
  exact (Nat.mul_le_mul_left _ l1).trans (finrank_le_lem_74 hU ty.const g h1 h2 fin)

end aux_sym_9017.AuxNs2170
