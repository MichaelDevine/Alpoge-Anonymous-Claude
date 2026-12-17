import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs557

open IsLocalRing Module

lemma aux_eq_zero_lem_1189 {O : Type} (F : Type) {E : Type} [CommRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] [AddCommGroup E] [Module F E] [Module O E] [IsScalarTower O F E]
    {a : O} (ha : a ≠ 0) {e : E} (h : a • e = 0) : e = 0 := by
  rw [← algebraMap_smul F a e] at h
  exact (smul_eq_zero.mp h).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr ha)

section

variable {O F E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F] [AddCommGroup E] [Module F E] [Module O E]
  [IsScalarTower O F E]

lemma submodule_iff_lem_18 {π : O} (hπ : Irreducible π) {n : ℕ} {x y : O} :
    x ≡ y [SMOD (maximalIdeal O ^ n • ⊤ : Submodule O O)] ↔ π ^ n ∣ x - y := by
  rw [SModEq.sub_mem, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]

def submoduleSumDef_4 (π : O) (N : Submodule O E) {r : ℕ} (v : Fin r → E) : Prop :=
  ∀ a : Fin r → O, (∃ w ∈ N, ∑ i, a i • v i = π • w) → ∀ i, a i ∈ maximalIdeal O

lemma lin_indep_of_submodule_lem_2 [IsAdicComplete (maximalIdeal O) O] {π : O}
    (hπ : Irreducible π) {N : Submodule O E} {r : ℕ} {v : Fin r → E} (aux_sym_6589 : submoduleSumDef_4 π N v) :
    LinearIndependent F v := by
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have key : ∀ n : ℕ, ∀ a : Fin r → O, ∑ i, a i • v i = 0 → ∀ i, a i ∈ maximalIdeal O ^ n := by
    intro n
    induction n with
    | zero => intro a _ i; simp
    | succ n ih =>
      intro a ha i
      have hmem : ∀ j, a j ∈ maximalIdeal O := aux_sym_6589 a ⟨0, N.zero_mem, by rw [ha, smul_zero]⟩
      have hb : ∀ j, ∃ b, a j = π * b := fun j => by
        have h := hmem j
        rw [hm, Ideal.mem_span_singleton] at h
        exact h
      choose b hb using hb
      have hsum : π • ∑ j, b j • v j = 0 := by
        rw [Finset.smul_sum]
        simp_rw [smul_smul, ← hb]
        exact ha
      have h := ih b (aux_eq_zero_lem_1189 F hπ.ne_zero hsum) i
      rw [hb i, pow_succ']
      exact Ideal.mul_mem_mul (by rw [hm]; exact Ideal.mem_span_singleton_self π) h
  rw [← LinearIndependent.iff_fractionRing O F, Fintype.linearIndependent_iff]
  intro a ha i
  refine IsHausdorff.haus' (I := maximalIdeal O) (a i) fun n => ?_
  rw [submodule_iff_lem_18 hπ, sub_zero, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hm]
  exact key n a ha i

lemma sum_eq_of_submodule_lem_8 {π : O} (hπ : Irreducible π) {N : Submodule O E} {r : ℕ}
    {v : Fin r → E} (aux_sym_6589 : submoduleSumDef_4 π N v)
    (hmax : ∀ x ∈ N, ¬ submoduleSumDef_4 π N (Fin.snoc v x : Fin (r + 1) → E)) :
    ∀ x ∈ N, ∃ a : Fin r → O, ∃ w ∈ N, x = ∑ i, a i • v i + π • w := by
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  intro x hx
  by_contra hno
  apply hmax x hx
  rintro a ⟨w, hw, hsum⟩
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  have hlast : a (Fin.last r) ∈ maximalIdeal O := by
    by_contra hu
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hu
    apply hno
    refine ⟨fun i => -(↑u⁻¹ * a (Fin.castSucc i)), (↑u⁻¹ : O) • w, N.smul_mem _ hw, ?_⟩
    have hx' : x = (↑u⁻¹ : O) • (π • w - ∑ i, a (Fin.castSucc i) • v i) := by
      rw [← hsum, add_sub_cancel_left, ← hu, smul_smul, Units.inv_mul, one_smul]
    rw [hx', smul_sub, smul_comm _ π w, Finset.smul_sum]
    simp only [smul_smul, neg_smul, Finset.sum_neg_distrib]
    abel
  have hdvd : π ∣ a (Fin.last r) := by
    rw [hm, Ideal.mem_span_singleton] at hlast
    exact hlast
  obtain ⟨c, hc⟩ := hdvd
  have h_step_12352 := aux_sym_6589 (fun i => a (Fin.castSucc i)) ⟨w - c • x, N.sub_mem hw (N.smul_mem c hx), by
    rw [smul_sub, smul_smul, ← hc, ← hsum]
    abel⟩
  intro i
  exact Fin.lastCases (motive := fun i => a i ∈ maximalIdeal O) hlast (fun j => h_step_12352 j) i

lemma aux_lem_376 [IsAdicComplete (maximalIdeal O) O] {π : O} (hπ : Irreducible π)
    {N : Submodule O E} {r : ℕ} {v : Fin r → E} (h_step_54789 : ∀ i, v i ∈ N)
    (hcov : ∀ x ∈ N, ∃ a : Fin r → O, ∃ w ∈ N, x = ∑ i, a i • v i + π • w)
    (x : E) (hx : x ∈ N) :
    ∃ L : Fin r → O, ∀ n : ℕ, ∃ w ∈ N, x - ∑ i, L i • v i = π ^ n • w := by
  choose A W hW h_step_25723 using fun z : N => hcov z.1 z.2
  let aux_sym_9445 : ℕ → N := fun k => Nat.rec ⟨x, hx⟩ (fun _ z => ⟨W z, hW z⟩) k
  have hzs : ∀ k, (aux_sym_9445 (k + 1)).1 = W (aux_sym_9445 k) := fun _ => rfl
  let c : ℕ → Fin r → O := fun k i => ∑ j ∈ Finset.range k, π ^ j * A (aux_sym_9445 j) i
  have hc : ∀ k i, c (k + 1) i = c k i + π ^ k * A (aux_sym_9445 k) i :=
    fun k i => Finset.sum_range_succ _ _
  have hxk : ∀ k, x = ∑ i, c k i • v i + π ^ k • (aux_sym_9445 k).1 := by
    intro k
    induction k with
    | zero => simp [c, aux_sym_9445]
    | succ k ih =>
      rw [hzs]
      conv_lhs => rw [ih, h_step_25723 (aux_sym_9445 k)]
      simp only [hc, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul,
        pow_succ]
      abel
  have h_step_50291 : ∀ i {m n : ℕ}, m ≤ n → π ^ m ∣ c n i - c m i := by
    intro i m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [hc, add_sub_right_comm]
      exact dvd_add ih (dvd_mul_of_dvd_left (pow_dvd_pow π hmn) _)
  have hlim : ∀ i, ∃ L : O, ∀ n, π ^ n ∣ c n i - L := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (IsAdicComplete.toIsPrecomplete (I := maximalIdeal O))
      (f := fun k => c k i) (fun {m n} hmn => (submodule_iff_lem_18 hπ).mpr (by
        rw [← neg_sub]; exact (dvd_neg).mpr (h_step_50291 i hmn)))
    exact ⟨L, fun n => (submodule_iff_lem_18 hπ).mp (hL n)⟩
  choose L hL using hlim
  refine ⟨L, fun n => ?_⟩
  choose d hd using fun i => hL i n
  refine ⟨∑ i, d i • v i + (aux_sym_9445 n).1, N.add_mem (N.sum_mem fun i _ => N.smul_mem _ (h_step_54789 i)) (aux_sym_9445 n).2, ?_⟩
  conv_lhs => rw [hxk n]
  rw [smul_add, Finset.smul_sum]
  simp only [smul_smul, ← hd, sub_smul, Finset.sum_sub_distrib]
  abel

lemma mem_of_submodule_lem_2 {π : O} (hπ : Irreducible π) {N : Submodule O E} {y : E}
    (hy : ∀ n : ℕ, ∃ w ∈ N, y = π ^ n • w) (t : F) : t • y ∈ N := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) t
  dsimp only at hab
  have aux_sym_989 : (b : O) ≠ 0 := nonZeroDivisors.ne_zero b.2
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible aux_sym_989 hπ
  obtain ⟨w, hw, rfl⟩ := hy n
  have hunit : algebraMap O F ↑u * algebraMap O F ↑u⁻¹ = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have ht : t * algebraMap O F (π ^ n) = algebraMap O F (a * ↑u⁻¹) := by
    rw [map_mul, ← hab, hu, map_mul]
    linear_combination (-(t * algebraMap O F (π ^ n))) * hunit
  rw [← algebraMap_smul F (π ^ n) w, smul_smul, ht, algebraMap_smul]
  exact N.smul_mem _ hw

end

end AuxNs557

theorem AuxNs557 : aux_sym_388 := by
  unfold aux_sym_388 localRingDef_7
  intro O F _ _ _ _ _ _ hcomp E _ _ _ _ _ N h_step_39849
  have := hcomp
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let P : ℕ → Prop := fun r => ∃ v : Fin r → E, (∀ i, v i ∈ N) ∧ AuxNs557.submoduleSumDef_4 π N v
  have hP0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ i => i.elim0⟩
  have h_step_39703 : ∀ r, P r → r ≤ Module.finrank F E := fun r ⟨_, _, aux_sym_6589⟩ => by
    simpa using (AuxNs557.lin_indep_of_submodule_lem_2 (F := F) hπ aux_sym_6589).fintype_card_le_finrank
  obtain ⟨v, h_step_54789, aux_sym_6589⟩ : P (Nat.findGreatest P (Module.finrank F E)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ x ∈ N, ¬ AuxNs557.submoduleSumDef_4 π N
      (Fin.snoc v x : Fin (Nat.findGreatest P (Module.finrank F E) + 1) → E) := by
    intro x hx h
    have hP : P (Nat.findGreatest P (Module.finrank F E) + 1) :=
      ⟨Fin.snoc v x, fun i => Fin.lastCases (motive := fun i => (Fin.snoc v x : _ → E) i ∈ N)
        (by simpa using hx) (fun j => by simpa using h_step_54789 j) i, h⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h_step_39703 _ hP) hP
  have hcov := AuxNs557.sum_eq_of_submodule_lem_8 hπ aux_sym_6589 hmax
  refine ⟨Finset.univ.image v, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h_step_54789 i
  · intro x hx
    obtain ⟨L, hL⟩ := AuxNs557.aux_lem_376 hπ h_step_54789 hcov x hx
    have h0 := h_step_39849 _ (AuxNs557.mem_of_submodule_lem_2 hπ hL)
    rw [sub_eq_zero] at h0
    rw [h0]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end aux_sym_5167.AuxNs2369
