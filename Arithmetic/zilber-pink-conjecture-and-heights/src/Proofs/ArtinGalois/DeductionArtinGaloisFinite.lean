import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionIdeal70

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

open NumberField NumberField.InfinitePlace

open scoped nonZeroDivisors

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma artin_galois_finite_lem_46 {α β : Type} [Finite β] (r : α → α → Prop) (f : α → β)
    (h : ∀ a b, f a = f b → r a b) : Finite (Quot r) := by
  classical
  let g : Set.range f → Quot r := fun y => Quot.mk r y.2.choose
  refine Finite.of_surjective g ?_
  intro q
  induction q using Quot.ind with
  | mk a =>
    refine ⟨⟨f a, a, rfl⟩, ?_⟩
    have hs : f (⟨f a, a, rfl⟩ : Set.range f).2.choose = f a :=
      (⟨f a, a, rfl⟩ : Set.range f).2.choose_spec
    exact Quot.sound (h _ _ hs)

private lemma ideal_coprime_ne_lem_2 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (c : ClassGroup (𝓞 K)) :
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ IsCoprime J m ∧
      ∀ (I : Ideal (𝓞 K)) (hI : I ∈ (Ideal (𝓞 K))⁰), ClassGroup.mk0 ⟨I, hI⟩ = c →
        (I * J).IsPrincipal := by
  obtain ⟨R, rfl⟩ := ClassGroup.mk0_surjective c
  have hR : (R : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero R
  have key : ∃ y : 𝓞 K, y ≠ 0 ∧ y ∈ (R : Ideal (𝓞 K)) ∧
      (m = ⊤ ∨ (R : Ideal (𝓞 K)) * m ⊔ Ideal.span {y} = R) := by
    by_cases hmt : m = ⊤
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
      exact ⟨y, hy0, hy, Or.inl hmt⟩
    · obtain ⟨y, hy⟩ := IsDedekindDomain.exists_sup_span_eq
        (Ideal.mul_le_left : (R : Ideal (𝓞 K)) * m ≤ R) (mul_ne_zero hR hm)
      have hyR : y ∈ (R : Ideal (𝓞 K)) :=
        hy ▸ (le_sup_right : Ideal.span {y} ≤ _) (Ideal.mem_span_singleton_self y)
      refine ⟨y, ?_, hyR, Or.inr hy⟩
      rintro rfl
      apply hmt
      rw [Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq] at hy
      apply mul_left_cancel₀ hR
      rw [Ideal.mul_top, hy]
  obtain ⟨y, hy0, hyR, hcop⟩ := key
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := Ideal.dvd_span_singleton.mpr hyR
  have h_lt_hyp_1466 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at matrix_eq_zero_lem_168
    exact hy0 matrix_eq_zero_lem_168
  have hJ' : J ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero h_lt_hyp_1466
  refine ⟨J, h_lt_hyp_1466, ?_, ?_⟩
  · rcases hcop with h | h
    · rw [h, Ideal.isCoprime_iff_sup_eq, sup_top_eq]
    · rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
      apply mul_left_cancel₀ hR
      rw [Ideal.mul_sup, Ideal.mul_top, ← matrix_eq_zero_lem_168, h]
  · intro I hI hc
    have hIJ : I * J ∈ (Ideal (𝓞 K))⁰ := Submonoid.mul_mem _ hI hJ'
    rw [← ClassGroup.mk0_eq_one_iff hIJ]
    have e : (⟨I * J, hIJ⟩ : (Ideal (𝓞 K))⁰) = ⟨I, hI⟩ * ⟨J, hJ'⟩ := rfl
    rw [e, map_mul, hc, ← map_mul]
    have h_eq_hyp_7892 : (R : Ideal (𝓞 K)) * J ∈ (Ideal (𝓞 K))⁰ := Submonoid.mul_mem _ R.2 hJ'
    refine (ClassGroup.mk0_eq_one_iff h_eq_hyp_7892).mpr ?_
    rw [← matrix_eq_zero_lem_168]
    exact ⟨⟨y, rfl⟩⟩

private lemma witt_subspace_eq_lem_3462 (m : Ideal (𝓞 K)) (a : 𝓞 K) (h : IsCoprime (Ideal.span {a}) m) :
    ∃ g : 𝓞 K, g ≠ 0 ∧ a * g - 1 ∈ m := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at h
  obtain ⟨y, hy, z, hz, hyz⟩ := h
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  by_cases hg : g = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    have matrix_linear_eq_lem_13028 : z = 1 := by simpa [hg] using hyz
    rw [(Ideal.eq_top_iff_one m).mpr (matrix_linear_eq_lem_13028 ▸ hz)]
    exact Submodule.mem_top
  · refine ⟨g, hg, ?_⟩
    have e : a * g - 1 = -z := by linear_combination hyz
    rw [e]
    exact m.neg_mem hz

omit [IsGalois K M] in
private lemma artin_galois_prop_of_inf_place_ideal_lem (m : Ideal (𝓞 K)) (x y g : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0)
    (hxg : x * g - 1 ∈ m) (hxy : x - y ∈ m)
    (hs : ∀ v : {v : InfinitePlace K // v.IsReal},
      (0 < embedding_of_isReal v.2 (x : K) ↔ 0 < embedding_of_isReal v.2 (y : K))) :
    ArtinGaloisNs2962 K M m (x * y * g ^ 2) := by
  refine ⟨by simp [hx, hy, hg], ?_, ?_⟩
  · have e : x * y * g ^ 2 - 1 = (x * g - 1) * (y * g) + (x * g - 1) - (x - y) * g := by ring
    rw [e]
    exact m.sub_mem (m.add_mem (m.mul_mem_right _ hxg) hxg) (m.mul_mem_right _ hxy)
  · intro v _
    have hx' : embedding_of_isReal v.2 (x : K) ≠ 0 :=
      (map_ne_zero _).mpr (by simpa using hx)
    have hy' : embedding_of_isReal v.2 (y : K) ≠ 0 :=
      (map_ne_zero _).mpr (by simpa using hy)
    have hg' : embedding_of_isReal v.2 (g : K) ≠ 0 :=
      (map_ne_zero _).mpr (by simpa using hg)
    have mvpoly_poly_eq_lem_1066 : ((x * y * g ^ 2 : 𝓞 K) : K) = (x : K) * (y : K) * (g : K) ^ 2 := by push_cast; ring
    rw [mvpoly_poly_eq_lem_1066, map_mul, map_mul, map_pow]
    have hxy' : 0 < embedding_of_isReal v.2 (x : K) * embedding_of_isReal v.2 (y : K) := by
      rcases lt_or_gt_of_ne hx' with h | h
      · have h_step_hyp_18182 : embedding_of_isReal v.2 (y : K) < 0 := by
          rcases lt_or_gt_of_ne hy' with h' | h'
          · exact h'
          · exact absurd ((hs v).mpr h') (not_lt.mpr h.le)
        exact mul_pos_of_neg_of_neg h h_step_hyp_18182
      · exact mul_pos h ((hs v).mp h)
    exact mul_pos hxy' (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg')))

theorem artin_galois_lt_of_ideal_lem (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : 0 < cardIdealDef_2 K M m := by
  classical
  have : Finite (𝓞 K ⧸ m) := Ideal.finiteQuotientOfFreeOfNeBot m hm
  choose J h_lt_hyp_1466 h_step_hyp_51740 h_step_hyp_17242 using fun c : ClassGroup (𝓞 K) => ideal_coprime_ne_lem_2 m hm c
  have hP : ∀ I : SchemesCurvesStruct150 K m, ∃ a : 𝓞 K,
      I.1 * J (ClassGroup.mk0 ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1⟩) = Ideal.span {a} :=
    fun I => (h_step_hyp_17242 _ I.1 _ rfl).principal
  choose α hα using hP
  let f : SchemesCurvesStruct150 K m → ClassGroup (𝓞 K) × (𝓞 K ⧸ m) × ({v : InfinitePlace K // v.IsReal} → Bool) :=
    fun I => (ClassGroup.mk0 ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1⟩, Ideal.Quotient.mk m (α I),
      fun v => decide (0 < embedding_of_isReal v.2 ((α I : 𝓞 K) : K)))
  have coeff_ne_zero_of_val_lem : ∀ I : SchemesCurvesStruct150 K m, α I ≠ 0 := by
    intro I h0
    have h1 := hα I
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at h1
    rcases Ideal.mul_eq_bot.mp h1 with h | h
    · exact I.2.1 h
    · exact h_lt_hyp_1466 _ h
  have : Finite (Quot fun I J : SchemesCurvesStruct150 K m => IsIdealCoprimeIdealExistsPred K M m I.1 J.1) := by
    refine artin_galois_finite_lem_46 _ f ?_
    intro I I' hf
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨hc, hq, hs⟩ := hf
    have h1 := hα I
    have h2 := hα I'
    rw [← hc] at h2
    have hcop : IsCoprime (Ideal.span {α I}) m := by
      rw [← h1]
      exact I.2.2.mul_left (h_step_hyp_51740 _)
    obtain ⟨γ, h_le_hyp_8336, hγ⟩ := witt_subspace_eq_lem_3462 m (α I) hcop
    have absDef_164 : α I - α I' ∈ m := Ideal.Quotient.eq.mp hq
    have artin_galois_eq_lem_4258 : ∀ v : {v : InfinitePlace K // v.IsReal},
        (0 < embedding_of_isReal v.2 ((α I : 𝓞 K) : K) ↔
          0 < embedding_of_isReal v.2 ((α I' : 𝓞 K) : K)) :=
      fun v => decide_eq_decide.mp (congrFun hs v)
    have htop : IsCoprime (⊤ : Ideal (𝓞 M)) (m.map (algebraMap (𝓞 K) (𝓞 M))) :=
      Ideal.isCoprime_iff_sup_eq.mpr (top_sup_eq _)
    refine ⟨α I * α I' * γ ^ 2, α I * α I * γ ^ 2, ⊤, ⊤,
      artin_galois_prop_of_inf_place_ideal_lem m (α I) (α I') γ (coeff_ne_zero_of_val_lem I) (coeff_ne_zero_of_val_lem I') h_le_hyp_8336 hγ absDef_164 artin_galois_eq_lem_4258,
      artin_galois_prop_of_inf_place_ideal_lem m (α I) (α I) γ (coeff_ne_zero_of_val_lem I) (coeff_ne_zero_of_val_lem I) h_le_hyp_8336 hγ (by simp) (fun v => Iff.rfl),
      top_ne_bot, top_ne_bot, htop, htop, ?_⟩
    rw [Ideal.relNorm_top, Ideal.mul_top, Ideal.mul_top]
    have e1 : Ideal.span {α I * α I' * γ ^ 2} =
        Ideal.span {α I} * Ideal.span {α I'} * Ideal.span {γ ^ 2} := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton]
    have e2 : Ideal.span {α I * α I * γ ^ 2} =
        Ideal.span {α I} * Ideal.span {α I} * Ideal.span {γ ^ 2} := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton]
    rw [e1, e2, ← h2]
    nth_rewrite 2 [← h1]
    ring
  have : Nonempty (Quot fun I J : SchemesCurvesStruct150 K m => IsIdealCoprimeIdealExistsPred K M m I.1 J.1) :=
    ⟨Quot.mk _ (⟨⊤, WittSubspaceNs4.ideal_coprime_ne_zero_lem m⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m})⟩
  exact Nat.card_pos

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
