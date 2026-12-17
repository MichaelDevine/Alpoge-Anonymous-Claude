module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrank16

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
namespace AuxNs5634

open Polynomial IntermediateField AuxNs3019.AuxNs6255

variable {K : Type} [Field K]

theorem mem_of_sum_lem_11 (O : ValuationSubring K) {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → K)
    (c : ι → ι → K) (hsq : ∀ l, x l * x l = ∑ a, c l a * x a) (hc : ∀ l a, c l a ∈ O) (l : ι) : x l ∈ O := by
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (x l)) Finset.univ_nonempty
  have key : O.valuation (x l₀) ≤ 1 := by
    by_contra h
    push Not at h
    have h1 : O.valuation (x l₀ * x l₀) ≤ O.valuation (x l₀) := by
      rw [hsq]
      refine Valuation.map_sum_le _ fun a _ => ?_
      rw [map_mul]
      calc O.valuation (c l₀ a) * O.valuation (x a) ≤ 1 * O.valuation (x a) :=
            mul_le_mul_of_nonneg_right ((O.valuation_le_one_iff _).2 (hc _ _)) zero_le
        _ ≤ O.valuation (x l₀) := by rw [one_mul]; exact hl₀ a (Finset.mem_univ _)
    rw [map_mul] at h1
    have h2 : O.valuation (x l₀) * 1 < O.valuation (x l₀) * O.valuation (x l₀) :=
      mul_lt_mul_of_pos_left h (zero_lt_one.trans h)
    rw [mul_one] at h2
    exact absurd h1 (not_le.2 h2)
  exact (O.valuation_le_one_iff _).1 ((hl₀ l (Finset.mem_univ _)).trans key)

variable {k : Type} [Field k] [Algebra k K]

theorem aux_sym_8037 (O : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ O) {t : K} (ht : t ∈ O)
    (p : k[X]) : aeval t p ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hk _) (pow_mem ht _)

theorem aeval_mem_lem_2 (O : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ O) {t u : K}
    (htu : t * u = 1) (hu : u ∈ O) (p : k[X]) {e : ℕ} (he : p.natDegree ≤ e) : aeval t p * u ^ e ∈ O := by
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hi' : i ≤ e := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans he
  have : p.coeff i • t ^ i * u ^ e = algebraMap k K (p.coeff i) * u ^ (e - i) := by
    rw [Algebra.smul_def, ← Nat.sub_add_cancel hi', pow_add, Nat.add_sub_cancel]
    calc algebraMap k K (p.coeff i) * t ^ i * (u ^ (e - i) * u ^ i)
        = algebraMap k K (p.coeff i) * u ^ (e - i) * (t * u) ^ i := by ring
      _ = _ := by rw [htu, one_pow, mul_one]
  rw [this]
  exact mul_mem (hk _) (pow_mem hu _)

theorem aux_lem_24988 (O : ValuationSubring K) {a : K} (ha : a ∈ O) {w : Ω[K⁄k]}
    (hw : w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}) :
    a • w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u} := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨a * c, mul_mem ha hc, u, hu, by rw [mul_smul]⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

theorem mem_of_alg_hom_lem_16 (𝓑 : AuxNs143 k K) (O : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ O)
    (ht : 𝓑.t ∈ O) (l : Fin (𝓑.m + 1)) : 𝓑.ω l ∈ O :=
  mem_of_sum_lem_11 O (fun l => 𝓑.ω l) (fun l a => aeval 𝓑.t (𝓑.table l l a)) (fun l => 𝓑.mul_eq l l)
    (fun _ _ => aux_sym_8037 O hk ht _) l

theorem mem_of_alg_hom_lem_4 (𝓑 : AuxNs143 k K) (O : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ O)
    (ht : 𝓑.t ∉ O) (l : Fin (𝓑.m + 1)) : 𝓑.ω l * 𝓑.t⁻¹ ^ 𝓑.d l ∈ O := by
  have aux_sym_9449 : 𝓑.t ≠ 0 := fun h => ht (h ▸ O.zero_mem)
  have hu : 𝓑.t⁻¹ ∈ O := (O.mem_or_inv_mem 𝓑.t).resolve_left ht
  have htu : 𝓑.t * 𝓑.t⁻¹ = 1 := mul_inv_cancel₀ aux_sym_9449
  refine mem_of_sum_lem_11 O (fun l => 𝓑.ω l * 𝓑.t⁻¹ ^ 𝓑.d l)
    (fun l a => aeval 𝓑.t (𝓑.table l l a) * 𝓑.t⁻¹ ^ (𝓑.d l + 𝓑.d l - 𝓑.d a)) (fun l => ?_) (fun l a => ?_) l
  · calc 𝓑.ω l * 𝓑.t⁻¹ ^ 𝓑.d l * (𝓑.ω l * 𝓑.t⁻¹ ^ 𝓑.d l)
        = 𝓑.ω l * 𝓑.ω l * 𝓑.t⁻¹ ^ (𝓑.d l + 𝓑.d l) := by ring
      _ = _ := by
        rw [𝓑.mul_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h0 : 𝓑.table l l a = 0
        · simp [h0]
        · have hle := 𝓑.poly_fld_10 l l a h0
          obtain ⟨e, he⟩ : ∃ e, 𝓑.d l + 𝓑.d l = e + 𝓑.d a := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
          rw [he, Nat.add_sub_cancel, pow_add]
          ring
  · by_cases h0 : 𝓑.table l l a = 0
    · simp [h0]
    · have hle := 𝓑.poly_fld_10 l l a h0
      exact aeval_mem_lem_2 O hk htu hu _ (by omega)

theorem aux_lem_2792 (𝓑 : AuxNs143 k K) {s : K} (hs : AuxNs3019.AuxNs6255.AuxNs19 k 𝓑.t s)
    (aux_sym_1270 : AuxNs3019.AuxNs6255.AuxNs19 k 𝓑.t (𝓑.t * s)) (l : Fin (𝓑.m + 1)) (hl : 𝓑.d l ≤ 1) : AuxNs3019.AuxNs6255.AuxNs19 k 𝓑.t (𝓑.ω l * s) := by
  unfold AuxNs3019.AuxNs6255.AuxNs19 AuxNs3019.AuxNs6255.aux_decl_512 at *
  simp only [Submodule.mem_iInf] at *
  intro O hk
  by_cases ht : 𝓑.t ∈ O
  · rw [mul_smul]
    exact aux_lem_24988 O (mem_of_alg_hom_lem_16 𝓑 O hk ht l) (hs O hk)
  · have aux_sym_9449 : 𝓑.t ≠ 0 := fun h => ht (h ▸ O.zero_mem)
    have h := mem_of_alg_hom_lem_4 𝓑 O hk ht l
    have hmem : 𝓑.ω l * 𝓑.t⁻¹ ∈ O := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with h0 | h1
      · rw [h0, pow_zero, mul_one] at h
        exact mul_mem h ((O.mem_or_inv_mem _).resolve_left ht)
      · rwa [h1, pow_one] at h
    have heq : (𝓑.ω l * s) • KaehlerDifferential.D k K 𝓑.t =
        (𝓑.ω l * 𝓑.t⁻¹) • ((𝓑.t * s) • KaehlerDifferential.D k K 𝓑.t) := by
      rw [← mul_smul]
      congr 1
      field_simp
    rw [heq]
    exact aux_lem_24988 O hmem (aux_sym_1270 O hk)

theorem lin_indep_lem_36 {t : K} (ht : Transcendental k t) :
    LinearIndependent k ![(1 : k⟮t⟯), AdjoinSimple.gen k t] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h : aeval t (C a + C b * X) = 0 := by
    have := congrArg Subtype.val hab
    rw [IntermediateField.coe_add, IntermediateField.coe_smul, IntermediateField.coe_smul,
      IntermediateField.coe_one, AdjoinSimple.coe_gen, IntermediateField.coe_zero] at this
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, ← this, Algebra.smul_def, Algebra.smul_def, mul_one]
  have hp := transcendental_iff.1 ht _ h
  exact ⟨by simpa using congrArg (coeff · 0) hp, by simpa using congrArg (coeff · 1) hp⟩

theorem lin_indep_eq_lem (𝓑 : AuxNs143 k K) {s : K} (hs0 : s ≠ 0) :
    LinearIndependent k (Sum.elim ![s, 𝓑.t * s] fun l : {l // 𝓑.d l = 1} => 𝓑.ω l.1 * s) := by
  have aux_sym_8200 := linearIndependent_smul (R := k) (S := k⟮𝓑.t⟯) (A := K) (lin_indep_lem_36 (k := k) 𝓑.transcendental)
    (𝓑.ω.linearIndependent)
  let e : Fin 2 ⊕ {l // 𝓑.d l = 1} → Fin 2 × Fin (𝓑.m + 1) := Sum.elim (fun i => (i, 0)) fun l => (0, l.1)
  have he : Function.Injective e := by
    rintro (i | ⟨l, hl⟩) (j | ⟨l', hl'⟩) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · obtain ⟨rfl, -⟩ := h
      rfl
    · rw [← h.2, 𝓑.d_zero] at hl'
      exact absurd hl' (by norm_num)
    · rw [h.2, 𝓑.d_zero] at hl
      exact absurd hl (by norm_num)
    · obtain ⟨-, rfl⟩ := h
      rfl
  have hmul := (aux_sym_8200.comp e he).map' (LinearMap.mulRight k s)
    (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hs0))
  convert hmul using 1
  funext i
  rcases i with i | l
  · fin_cases i <;> simp [e, Algebra.smul_def, 𝓑.fld_2087]
  · simp [e, Algebra.smul_def]

theorem finset_card_le_lem_24 (𝓑 : AuxNs143 k K) :
    (Finset.univ.filter fun l => 2 ≤ 𝓑.d l).card ≤ ∑ l, (𝓑.d l - 1) := by
  rw [Finset.card_filter]
  exact Finset.sum_le_sum fun l _ => by split_ifs <;> omega

theorem finset_card_le_lem_26 (𝓑 : AuxNs143 k K) : 𝓑.m + 1 =
    1 + Fintype.card {l // 𝓑.d l = 1} + (Finset.univ.filter fun l => 2 ≤ 𝓑.d l).card := by
  rw [Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
  calc 𝓑.m + 1 = ∑ l : Fin (𝓑.m + 1), 1 := by simp
    _ = ∑ l : Fin (𝓑.m + 1), ((if l = 0 then 1 else 0) + (if 𝓑.d l = 1 then 1 else 0) +
          (if 2 ≤ 𝓑.d l then 1 else 0)) := Finset.sum_congr rfl fun l _ => by
        by_cases h : l = 0
        · subst h
          simp [𝓑.d_zero]
        · have := 𝓑.d_pos l h
          simp only [h, ite_false]
          split_ifs <;> omega
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

end AuxNs5634

open AuxNs5634 IntermediateField in
theorem aux_decl_521 : AuxNs5634 := by
  intro hSE h_step_49295 k K _ _ _ _ hK t s ht hs0 hs aux_sym_1270
  obtain ⟨𝓑, rfl, aux_sym_4595⟩ := hSE k K hK t ht
  obtain ⟨hli, h_step_26873, -, hg, -⟩ := h_step_49295 k K 𝓑
  have hg := hg aux_sym_4595
  have hfin : Module.finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hcard : Fintype.card 𝓑.AuxNs73 = ∑ l, (𝓑.d l - 1) := by simp [AuxNs3019.AuxNs6255.AuxNs143.AuxNs73, Fintype.card_sigma]
  have hreg : ∀ i, AuxNs3019.AuxNs6255.AuxNs19 k 𝓑.t
      (Sum.elim ![s, 𝓑.t * s] (fun l : {l // 𝓑.d l = 1} => 𝓑.ω l.1 * s) i) := by
    rintro (i | l)
    · fin_cases i
      · exact hs
      · exact aux_sym_1270
    · exact aux_lem_2792 𝓑 hs aux_sym_1270 l.1 l.2.le
  have hle : Submodule.span k (Set.range (Sum.elim ![s, 𝓑.t * s] fun l : {l // 𝓑.d l = 1} => 𝓑.ω l.1 * s)) ≤
      Submodule.span k (Set.range 𝓑.s) :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h_step_26873 _ (hreg i))
  have : Module.Finite k (Submodule.span k (Set.range 𝓑.s)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (lin_indep_eq_lem 𝓑 hs0), finrank_span_eq_card hli, Fintype.card_sum,
    Fintype.card_fin] at h1
  have h2 := finset_card_le_lem_24 𝓑
  have h3 := finset_card_le_lem_26 𝓑
  omega

end aux_sym_5167.aux_sym_9420
