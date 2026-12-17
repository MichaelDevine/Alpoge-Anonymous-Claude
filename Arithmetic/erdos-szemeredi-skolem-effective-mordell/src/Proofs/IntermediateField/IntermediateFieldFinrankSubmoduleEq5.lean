import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs4207

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_20864 {N M P : Submodule k K} (hNM : N ≤ M) (h_step_24403 : M ≤ P) :
    Module.rank k (Quot P N) = Module.rank k (Quot P M) + Module.rank k (Quot M N) := by
  have hS : N.submoduleOf P ≤ M.submoduleOf P := fun x hx => hNM hx
  let g : Quot P N →ₗ[k] Quot P M := Submodule.factor hS
  let f : M →ₗ[k] Quot P N := (N.submoduleOf P).mkQ ∘ₗ Submodule.inclusion h_step_24403
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk p, rfl⟩
  have aux_sym_5181 : LinearMap.ker f = N.submoduleOf M := by
    ext x
    show (N.submoduleOf P).mkQ (Submodule.inclusion h_step_24403 x) = 0 ↔ x ∈ N.submoduleOf M
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  have hrange : LinearMap.range f = LinearMap.ker g := by
    ext q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨x, hx⟩
      have h1 := (Submodule.Quotient.eq _).mp hx
      simp only [LinearMap.mem_ker, g]
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have h2 : ((p : K)) = (x : K) - ((Submodule.inclusion h_step_24403 x - p : P) : K) := by
        simp
      show (p : K) ∈ M
      rw [h2]
      exact M.sub_mem x.2 (hNM h1)
    · intro hp
      simp only [LinearMap.mem_ker, g] at hp
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hp
      exact ⟨⟨p, hp⟩, rfl⟩
  have e1 : Quot M N ≃ₗ[k] LinearMap.range f :=
    (Submodule.quotEquivOfEq _ _ aux_sym_5181.symm).trans f.quotKerEquivRange
  have h3 := LinearMap.rank_range_add_rank_ker g
  rw [LinearMap.range_eq_top.mpr hg, rank_top, ← hrange, ← e1.rank_eq] at h3
  exact h3.symm

theorem aux_lem_550 {M N : Submodule k K} (h : M ≤ N) : Module.rank k (Quot M N) = 0 := by
  have : Subsingleton (Quot M N) := by
    constructor
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    exact h (M.sub_mem a.2 b.2)
  exact rank_subsingleton' k _

theorem aux_eq_lem_2247 (f : K →ₗ[k] K) (hf : Function.Injective f) {M N M' N' : Submodule k K}
    (hM : M.map f = M') (hN : N.map f = N') :
    Module.rank k (Quot M N) = Module.rank k (Quot M' N') := by
  subst hM hN
  let e := M.equivMapOfInjective f hf
  refine (Submodule.Quotient.equiv (N.submoduleOf M) ((N.map f).submoduleOf (M.map f)) e ?_).rank_eq
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro hy
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨w, hw, hwy⟩ := y.2
    have hzw : z = w := hf (hzy.trans hwy.symm)
    subst hzw
    refine ⟨⟨z, hw⟩, hz, ?_⟩
    ext
    simp [e, hwy]

theorem eq_of_submodule_lem_39 (p p' : Submodule k K) :
    Module.rank k (Quot p (p ⊓ p')) = Module.rank k (Quot (p ⊔ p') p') := by
  refine ((Submodule.quotEquivOfEq _ _ ?_).trans
    (LinearMap.quotientInfEquivSupQuotient p p')).rank_eq
  ext x
  simp [Submodule.submoduleOf]

theorem eq_of_submodule_lem_19 {h_step_43083 L : Submodule k K} (h : h_step_43083 ≤ L) :
    Module.rank k L = Module.rank k (Quot L h_step_43083) + Module.rank k h_step_43083 := by
  rw [← (Submodule.submoduleOfEquivOfLe h).rank_eq]
  exact (Submodule.rank_quotient_add_rank _).symm

end AuxNs4207

namespace AuxNs4207

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem linear_map_iff_of_submodule_lem {B : Submodule k K} {u x : K} (hu : u ≠ 0) :
    x ∈ B.map (LinearMap.mulLeft k u) ↔ u⁻¹ * x ∈ B := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa [← mul_assoc, inv_mul_cancel₀ hu] using hb
  · intro h
    exact ⟨u⁻¹ * x, h, by simp [← mul_assoc, mul_inv_cancel₀ hu]⟩

theorem aux_lem_88 {t x : K} : x ∈ aux_sym_354 k t ↔ IsIntegral (Algebra.adjoin k {t}) x := by
  unfold aux_sym_354
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem aux_sym_8657 (t : K) : t ∈ aux_sym_354 k t :=
  aux_lem_88.mpr (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
    (x := ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩))

theorem aux_sym_6068 {t : K} (aux_sym_9449 : t ≠ 0) (m : ℕ) : aux_sym_1962 k t m =
    (aux_sym_354 k t).toSubmodule ⊓ (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  apply le_antisymm
  · rw [aux_sym_1962, Submodule.span_le]
    rintro f ⟨h1, h2⟩
    refine ⟨aux_lem_88.mpr h1, (linear_map_iff_of_submodule_lem (pow_ne_zero _ aux_sym_9449)).mpr ?_⟩
    rw [← div_eq_inv_mul]
    exact aux_lem_88.mpr h2
  · rintro f ⟨h1, h2⟩
    apply Submodule.subset_span
    refine ⟨aux_lem_88.mp h1, ?_⟩
    rw [div_eq_inv_mul]
    exact aux_lem_88.mp ((linear_map_iff_of_submodule_lem (pow_ne_zero _ aux_sym_9449)).mp h2)

section
variable {t : K} (aux_sym_9449 : t ≠ 0)
include aux_sym_9449

theorem linear_map_mem_lem_2 {m : ℕ} {b x : K} (hb : b ∈ aux_sym_354 k t⁻¹)
    (hx : x ∈ (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    b * x ∈ (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  rw [linear_map_iff_of_submodule_lem (pow_ne_zero _ aux_sym_9449)] at hx ⊢
  rw [mul_left_comm]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem hb hx)

theorem aux_le_lem_3152 {m m' : ℕ} (h : m ≤ m') :
    (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
      (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m')) := by
  have hs : ∀ j : ℕ, (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ j)) ≤
      (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ (j + 1))) := by
    intro j x hx
    rw [linear_map_iff_of_submodule_lem (pow_ne_zero _ aux_sym_9449)] at hx ⊢
    have : (t ^ (j + 1))⁻¹ * x = t⁻¹ * ((t ^ j)⁻¹ * x) := by
      rw [pow_succ, mul_inv, mul_comm (t ^ j)⁻¹, mul_assoc]
    rw [this]
    exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (aux_sym_8657 _) hx)
  exact monotone_nat_of_le_succ hs h

theorem linear_map_le_lem_2 (m : ℕ) : (aux_sym_354 k t⁻¹).toSubmodule ≤
    (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  intro x hx
  rw [linear_map_iff_of_submodule_lem (pow_ne_zero _ aux_sym_9449), ← inv_pow]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (pow_mem (aux_sym_8657 _) _) hx)

omit aux_sym_9449 in
theorem aux_sym_3613 (m : ℕ) : (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
    (aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹).toSubmodule := by
  rintro x ⟨b, hb, rfl⟩
  exact (Subalgebra.mem_toSubmodule _).mpr
    (mul_mem (pow_mem (Algebra.mem_sup_left (aux_sym_8657 t)) _) (Algebra.mem_sup_right hb))

theorem linear_map_eq_lem_34 (n : ℕ) (hn : Module.rank k (Quot (aux_sym_354 k t⁻¹).toSubmodule
      ((aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n) (m : ℕ) :
    Module.rank k (Quot ((aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)))
      (aux_sym_354 k t⁻¹).toSubmodule) = ((m * n : ℕ) : Cardinal) := by
  induction m with
  | zero =>
    rw [aux_lem_550]
    · simp
    · intro x hx
      rw [linear_map_iff_of_submodule_lem (pow_ne_zero _ aux_sym_9449)] at hx
      simpa using hx
  | succ m ih =>
    rw [aux_lem_20864 (linear_map_le_lem_2 aux_sym_9449 m) (aux_le_lem_3152 aux_sym_9449 (Nat.le_succ m)), ih]
    have aux_sym_5060 : Module.rank k (Quot ((aux_sym_354 k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ (m + 1)))) ((aux_sym_354 k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ m)))) = n := by
      rw [← hn]
      symm
      refine aux_eq_lem_2247 (LinearMap.mulLeft k (t ^ (m + 1))) ?_ rfl ?_
      · intro a b hab
        exact mul_left_cancel₀ (pow_ne_zero _ aux_sym_9449) hab
      · ext x
        rw [linear_map_iff_of_submodule_lem (pow_ne_zero _ aux_sym_9449), linear_map_iff_of_submodule_lem (inv_ne_zero aux_sym_9449),
          linear_map_iff_of_submodule_lem (pow_ne_zero _ aux_sym_9449)]
        have : t⁻¹⁻¹ * ((t ^ (m + 1))⁻¹ * x) = (t ^ m)⁻¹ * x := by
          rw [inv_inv, ← mul_assoc, pow_succ, mul_inv, mul_comm (t ^ m)⁻¹, ← mul_assoc,
            mul_inv_cancel₀ aux_sym_9449, one_mul]
        rw [this]
    rw [aux_sym_5060]
    push_cast
    ring

end

end AuxNs4207

namespace AuxNs4207

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem eq_of_alg_hom_lem_213 {t : K}
    (h2 : ∀ W : ValuationSubring K, Over k W → ((aux_sym_354 k t : Set K) ⊆ W ↔ t ∈ W))
    (h2' : ∀ W : ValuationSubring K, Over k W → ((aux_sym_354 k t⁻¹ : Set K) ⊆ W ↔ t⁻¹ ∈ W))
    (hPl : ∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f)
    (hc : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) :
    (aux_sym_354 k t).toSubmodule ⊓ (aux_sym_354 k t⁻¹).toSubmodule = k ∙ (1 : K) := by
  apply le_antisymm
  · rintro f ⟨h0, h1⟩
    have aux_sym_3246 : ∀ W : ValuationSubring K, Over k W → f ∈ W := by
      intro W hW
      rcases W.mem_or_inv_mem t with h | h
      · exact (h2 W hW).mpr h h0
      · exact (h2' W hW).mpr h h1
    obtain ⟨c, hc'⟩ := hc f ((hPl f).mp aux_sym_3246)
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, mul_one, hc']⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨one_mem (aux_sym_354 k t), one_mem (aux_sym_354 k t⁻¹)⟩

theorem aux_le_lem_4237 {t : K} (aux_sym_9449 : t ≠ 0)
    [Module.Finite k (Quot (aux_sym_354 k t).toSubmodule
      ((aux_sym_354 k t).toSubmodule.map (LinearMap.mulLeft k t)))]
    (h3 : ∀ f, f ∈ aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ aux_sym_354 k t)
    (h_step_54981 : ∀ f, f ∈ aux_sym_354 k t⁻¹ ⊔ aux_sym_354 k t⁻¹⁻¹ ↔ ∃ n : ℕ, t⁻¹ ^ n * f ∈ aux_sym_354 k t⁻¹) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → (aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹).toSubmodule ≤
      (aux_sym_354 k t).toSubmodule ⊔
        (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := k) (M := Quot (aux_sym_354 k t).toSubmodule
      ((aux_sym_354 k t).toSubmodule.map (LinearMap.mulLeft k t)))
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (s i)
  have hM : ∀ i, ∃ n : ℕ,
      (y i : K) ∈ (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ n)) := by
    intro i
    obtain ⟨n, hn⟩ := (h_step_54981 (y i)).mp (by rw [inv_inv]; exact Algebra.mem_sup_right (y i).2)
    refine ⟨n, (linear_map_iff_of_submodule_lem (pow_ne_zero _ aux_sym_9449)).mpr ?_⟩
    rw [← inv_pow]
    exact hn
  choose M hM using hM
  refine ⟨Finset.univ.sup M, fun m hm => ?_⟩
  have hy' : ∀ i, (y i : K) ∈ (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) :=
    fun i => aux_le_lem_3152 aux_sym_9449 ((Finset.le_sup (Finset.mem_univ i)).trans hm) (hM i)
  have key : ∀ j : ℕ, ∀ x ∈ aux_sym_354 k t, t⁻¹ ^ j * x ∈ (aux_sym_354 k t).toSubmodule ⊔
      (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
    intro j
    induction j with
    | zero =>
      intro x hx
      rw [pow_zero, one_mul]
      exact Submodule.mem_sup_left hx
    | succ j ih =>
      intro x hx
      have hx' : Submodule.Quotient.mk (p := ((aux_sym_354 k t).toSubmodule.map
          (LinearMap.mulLeft k t)).submoduleOf (aux_sym_354 k t).toSubmodule)
          (⟨x, hx⟩ : (aux_sym_354 k t).toSubmodule) ∈ span k (Set.range s) := by
        rw [hs]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx'
      have hdiff : (⟨x, hx⟩ : (aux_sym_354 k t).toSubmodule) - ∑ i, c i • y i ∈
          ((aux_sym_354 k t).toSubmodule.map (LinearMap.mulLeft k t)).submoduleOf
            (aux_sym_354 k t).toSubmodule := by
        rw [← Submodule.Quotient.eq, ← hc, ← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hy]
      obtain ⟨x1, hx1, h_step_30431⟩ := hdiff
      have hxe : x = ∑ i, c i • (y i : K) + t * x1 := by
        have h := h_step_30431
        simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
          Submodule.coe_sum, Submodule.coe_smul] at h
        linear_combination -h
      rw [hxe, mul_add, Finset.mul_sum]
      refine add_mem (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => ?_)) ?_
      · rw [mul_smul_comm]
        exact Submodule.smul_mem _ _ (linear_map_mem_lem_2 aux_sym_9449 (pow_mem (aux_sym_8657 _) _) (hy' i))
      · have : t⁻¹ ^ (j + 1) * (t * x1) = t⁻¹ ^ j * x1 := by
          rw [pow_succ, mul_assoc, ← mul_assoc t⁻¹ t x1, inv_mul_cancel₀ aux_sym_9449, one_mul]
        rw [this]
        exact ih x1 hx1
  intro f hf
  obtain ⟨n, hn⟩ := (h3 f).mp hf
  have : f = t⁻¹ ^ n * (t ^ n * f) := by
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ aux_sym_9449), one_mul]
  rw [this]
  exact key n _ hn

end AuxNs4207

namespace AuxNs4207

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_decl_297 {t : K} (aux_sym_9449 : t ≠ 0) (n : ℕ)
    (hn : Module.rank k (Quot (aux_sym_354 k t⁻¹).toSubmodule
      ((aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n)
    (h_step_14704 : Module.rank k ↥((aux_sym_354 k t).toSubmodule ⊓ (aux_sym_354 k t⁻¹).toSubmodule) = 1)
    (m : ℕ) (hm : (aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹).toSubmodule ≤
      (aux_sym_354 k t).toSubmodule ⊔ (aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    FiniteDimensional k (H (aux_sym_354 k t) (aux_sym_354 k t⁻¹)) ∧
      finrank k (aux_sym_1962 k t m) + finrank k (H (aux_sym_354 k t) (aux_sym_354 k t⁻¹)) = m * n + 1 := by
  have h5 := linear_map_eq_lem_34 aux_sym_9449 n hn m
  have h_step_55585 := linear_map_le_lem_2 aux_sym_9449 (k := k) m
  have h_step_39703 := aux_sym_3613 (k := k) (t := t) m
  rw [aux_sym_6068 aux_sym_9449 m]
  unfold H
  set aux_sym_9577 := (aux_sym_354 k t).toSubmodule with hB0
  set aux_sym_10729 := (aux_sym_354 k t⁻¹).toSubmodule with hB1
  set P := aux_sym_10729.map (LinearMap.mulLeft k (t ^ m)) with hP
  have h_step_35633 : aux_sym_9577 ≤ (aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹).toSubmodule := fun x hx => Algebra.mem_sup_left hx
  have h_step_46224 : aux_sym_10729 ≤ (aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹).toSubmodule :=
    fun x hx => Algebra.mem_sup_right hx
  have hsup : P ⊔ (aux_sym_9577 ⊔ aux_sym_10729) = (aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹).toSubmodule :=
    le_antisymm (sup_le h_step_39703 (sup_le h_step_35633 h_step_46224))
      (hm.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left))
  have aux_sym_3024 : P ⊓ aux_sym_9577 ⊔ aux_sym_10729 = P ⊓ (aux_sym_9577 ⊔ aux_sym_10729) := inf_sup_assoc_of_le aux_sym_9577 h_step_55585
  have h1 := aux_lem_20864 (le_sup_right : aux_sym_10729 ≤ P ⊓ aux_sym_9577 ⊔ aux_sym_10729) (sup_le inf_le_left h_step_55585)
  have h2 := eq_of_submodule_lem_39 P (aux_sym_9577 ⊔ aux_sym_10729)
  rw [hsup] at h2
  have h3 := (eq_of_submodule_lem_39 (P ⊓ aux_sym_9577) aux_sym_10729).symm
  have hinf : P ⊓ aux_sym_9577 ⊓ aux_sym_10729 = aux_sym_9577 ⊓ aux_sym_10729 := by
    rw [inf_assoc]
    exact inf_eq_right.mpr (inf_le_right.trans h_step_55585)
  rw [hinf] at h3
  have h4 := eq_of_submodule_lem_19 (le_inf (inf_le_right.trans h_step_55585) inf_le_left : aux_sym_9577 ⊓ aux_sym_10729 ≤ P ⊓ aux_sym_9577)
  rw [aux_sym_3024] at h1
  rw [aux_sym_3024] at h3
  rw [h5, h2, h3] at h1
  rw [h_step_14704] at h4
  have hlt := Cardinal.add_lt_aleph0_iff.mp (by rw [← h1]; exact Cardinal.natCast_lt_aleph0)
  have h_step_13707 := Module.rank_lt_aleph0_iff.mp hlt.1
  have hQf := Module.rank_lt_aleph0_iff.mp hlt.2
  have h_step_34942 : FiniteDimensional k ↥(P ⊓ aux_sym_9577) := by
    apply Module.rank_lt_aleph0_iff.mp
    rw [h4]
    exact Cardinal.add_lt_aleph0 hlt.2 Cardinal.one_lt_aleph0
  refine ⟨h_step_13707, ?_⟩
  rw [inf_comm]
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h1
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h4
  norm_cast at h1 h4
  omega

end AuxNs4207

theorem AuxNs4207 : auxDef_4586 := by
  intro _ h_step_7988 h_step_2609 hPl k K _ _ _ _ h_step_28077 h_step_36822 t ht
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hti : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨hfd, -, -⟩ := h_step_7988 k K h_step_28077
  have := hfd t ht
  obtain ⟨-, h2, h3, -, h5⟩ := h_step_2609 k K h_step_28077 t ht
  obtain ⟨-, h2', h_step_54981, -, h_step_5302⟩ := h_step_2609 k K h_step_28077 t⁻¹ hti
  obtain ⟨-, hP2, -, -⟩ := hPl k K h_step_28077
  have hadj : IntermediateField.adjoin k {t⁻¹} = IntermediateField.adjoin k {t} := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t)))
    (IntermediateField.adjoin_simple_le_iff.mpr (by
      simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)))
  rw [hadj] at h_step_5302
  have hnpos : 0 < Module.finrank (IntermediateField.adjoin k {t}) K := Module.finrank_pos
  have := Module.finite_of_finrank_pos (h5 ▸ hnpos)
  have := Module.finite_of_finrank_pos (h_step_5302 ▸ hnpos)
  have hn : Module.rank k (Quot (aux_sym_354 k t⁻¹).toSubmodule
      ((aux_sym_354 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) =
      Module.finrank (IntermediateField.adjoin k {t}) K := by
    rw [← Module.finrank_eq_rank, h_step_5302]
  have h_step_14704 : Module.rank k ↥((aux_sym_354 k t).toSubmodule ⊓ (aux_sym_354 k t⁻¹).toSubmodule) = 1 := by
    rw [AuxNs4207.eq_of_alg_hom_lem_213 h2 h2' hP2 h_step_36822.2, ← Module.finrank_eq_rank,
      finrank_span_singleton one_ne_zero, Nat.cast_one]
  obtain ⟨m0, hm0⟩ := AuxNs4207.aux_le_lem_4237 aux_sym_9449 h3 h_step_54981
  refine ⟨(AuxNs4207.aux_decl_297 aux_sym_9449 _ hn h_step_14704 m0 (hm0 m0 le_rfl)).1, ?_⟩
  rw [Filter.eventually_atTop]
  exact ⟨m0, fun m hm => (AuxNs4207.aux_decl_297 aux_sym_9449 _ hn h_step_14704 m (hm0 m hm)).2⟩

end aux_sym_5167.AuxNs2369
