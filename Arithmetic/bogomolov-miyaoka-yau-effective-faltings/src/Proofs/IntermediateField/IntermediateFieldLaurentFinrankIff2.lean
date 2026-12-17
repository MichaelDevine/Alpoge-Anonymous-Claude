import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs6243
open aux_sym_5167.aux_sym_7962.Field Module IntermediateField
open scoped LaurentSeries

theorem alg_hom_iff_lem_61 {k K : Type} [Field k] [Field K] [Algebra k K] (φ f : K) :
    IsIntegral (Algebra.adjoin k {φ}) f ↔
      ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → φ ∈ P → f ∈ P := by
  have key : ∀ P : ValuationSubring K, (Algebra.adjoin k {φ} : Set K) ⊆ P.toSubring ↔
      (∀ a, algebraMap k K a ∈ P) ∧ φ ∈ P := fun P =>
    ⟨fun h => ⟨fun a => h (Subalgebra.algebraMap_mem _ a), h (Algebra.subset_adjoin rfl)⟩,
      fun h x hx => by
        induction hx using Algebra.adjoin_induction with
        | mem x hx => exact hx ▸ h.2
        | algebraMap a => exact h.1 a
        | add x y _ _ hx hy => exact P.add_mem _ _ hx hy
        | mul x y _ _ hx hy => exact P.mul_mem _ _ hx hy⟩
  have h := SetLike.ext_iff.1
    (iInf_valuationSubring_superset (s := (Algebra.adjoin k {φ} : Set K))) f
  have e : Subring.closure (Algebra.adjoin k {φ} : Set K) = (Algebra.adjoin k {φ}).toSubring :=
    Subring.closure_eq (Algebra.adjoin k {φ}).toSubring
  rw [e, Subring.mem_iInf] at h
  refine Iff.trans h.symm ⟨fun H P h1 h2 => H ⟨P, (key P).2 ⟨h1, h2⟩⟩, fun H P => ?_⟩
  exact H P.1 ((key _).1 P.2).1 ((key _).1 P.2).2

theorem alg_hom_lem_58 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩)
    (a : k) : (j (algebraMap k K a)).order = 0 := by
  rw [j.commutes, aux_sym_7962.AuxNs3968.laurent_alg_hom_eq_lem_28]
  exact HahnSeries.order_C

theorem eq_of_laurent_alg_hom_lem_2 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {f h : K}
    (hf : f ≠ 0) (hh : h ≠ 0) : (j (f * h)).order = (j f).order + (j h).order := by
  rw [map_mul, HahnSeries.order_mul ((map_ne_zero j).2 hf) ((map_ne_zero j).2 hh)]

theorem eq_of_laurent_lem_23 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) :
    (j f⁻¹).order = -(j f).order := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · have := eq_of_laurent_alg_hom_lem_2 j hf (inv_ne_zero hf)
    rw [mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at this
    omega

theorem eq_of_laurent_alg_hom_lem_3 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {f y : K}
    (hf : f ≠ 0) (hy : y ≠ 0) (m : ℕ) :
    (j (f / y ^ m)).order = (j f).order - m * (j y).order := by
  have := eq_of_laurent_alg_hom_lem_2 j (div_ne_zero hf (pow_ne_zero m hy)) (pow_ne_zero m hy)
  rw [div_mul_cancel₀ _ (pow_ne_zero m hy), map_pow, HahnSeries.order_pow, nsmul_eq_mul] at this
  linarith

theorem aux_eq_lem_1433 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (a : k)
    (f : K) : j (a • f) = a • j f := by
  rw [Algebra.smul_def, map_mul, j.commutes, aux_sym_7962.AuxNs3968.laurent_alg_hom_eq_lem_5]

def submodule_aux {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (N : ℕ) :
    Submodule k K where
  carrier := {f | laurentAlgHomDef_5 j f ∧ ∀ i < -(N : ℤ), (j f).coeff i = 0}
  add_mem' := fun ha hb => ⟨fun P hP hz => add_mem (ha.1 P hP hz) (hb.1 P hP hz), fun n hn => by
    rw [map_add, HahnSeries.coeff_add, ha.2 n hn, hb.2 n hn, add_zero]⟩
  zero_mem' := ⟨fun P _ _ => zero_mem P, fun n _ => by rw [map_zero, HahnSeries.coeff_zero]⟩
  smul_mem' := fun a f hf =>
    ⟨fun P hP hz => Algebra.smul_def a f ▸ mul_mem (hP a) (hf.1 P hP hz), fun n hn => by
      rw [aux_eq_lem_1433, HahnSeries.coeff_smul, hf.2 n hn, smul_zero]⟩

theorem le_of_laurent_alg_hom_lem_7 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {N N' : ℕ}
    (h : N ≤ N') : submodule_aux j N ≤ submodule_aux j N' :=
  fun _ hf => ⟨hf.1, fun i hi => hf.2 i (by omega)⟩

theorem aux_sym_315 {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
    {y : K} (hy : laurentAlgHomDef_5 j y) (h : (j y).order < 0) (f : K) : f ∈ aux_sym_354 k y ↔ laurentAlgHomDef_5 j f := by
  change IsIntegral (Algebra.adjoin k {y}) f ↔ _
  rw [alg_hom_iff_lem_61]
  exact ⟨fun hf P hP hz => hf P hP (hy P hP hz), fun hf P hP h_step_49800 => hf P hP ⟨y, h_step_49800, h⟩⟩

theorem eq_of_laurent_alg_hom_lem_20 {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {y : K}
    {n : ℕ} {P₀ : ValuationSubring K} (h₀ : ∀ f, 0 ≤ (j f).order ↔ f ∈ P₀)
    (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
      (∀ z ∈ P, 0 ≤ (j z).order) → ∀ z, 0 ≤ (j z).order → z ∈ P)
    (hy : laurentAlgHomDef_5 j y) (hn : (j y).order = -(n : ℤ)) (h0 : 0 < n) (m : ℕ) :
    aux_sym_1962 k y m = submodule_aux j (n * m) := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, HahnSeries.order_zero] at hn
    omega
  have e : {f | IsIntegral (Algebra.adjoin k {y}) f ∧
      IsIntegral (Algebra.adjoin k {y⁻¹}) (f / y ^ m)} = (submodule_aux j (n * m) : Set K) := by
    ext f
    change _ ↔ laurentAlgHomDef_5 j f ∧ ∀ i < -((n * m : ℕ) : ℤ), (j f).coeff i = 0
    simp only [Set.mem_ofPred_eq]
    rw [alg_hom_iff_lem_61, alg_hom_iff_lem_61]
    have hoff : (∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → y ∈ P → f ∈ P) ↔
        laurentAlgHomDef_5 j f :=
      ⟨fun hf P hP hz => hf P hP (hy P hP hz), fun hf P hP h_step_49800 => hf P hP ⟨y, h_step_49800, by omega⟩⟩
    rw [hoff]
    refine and_congr_right fun hf => ?_
    rcases eq_or_ne f 0 with rfl | aux_sym_706
    · simp
    have key : (∀ i < -((n * m : ℕ) : ℤ), (j f).coeff i = 0) ↔ 0 ≤ (j (f / y ^ m)).order := by
      rw [← HahnSeries.le_order_iff_forall ((map_ne_zero j).2 aux_sym_706), eq_of_laurent_alg_hom_lem_3 j aux_sym_706 hy0, hn]
      push_cast
      constructor <;> intro H <;> linarith
    rw [key]
    constructor
    · intro H
      refine (h₀ _).2 (H P₀ (fun a => (h₀ _).1 (alg_hom_lem_58 j a).ge) ((h₀ _).1 ?_))
      rw [eq_of_laurent_lem_23]
      omega
    · intro H P hP h_step_49800
      by_cases hz : ∃ z ∈ P, (j z).order < 0
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (hf P hP hz) (pow_mem h_step_49800 m)
      · exact hp P hP (fun z h_step_7754 => not_lt.1 fun h => hz ⟨z, h_step_7754, h⟩) _ H
  change Submodule.span k _ = _
  rw [e, Submodule.span_eq]

theorem finrank_eq_of_laurent_alg_hom_lem {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (N : ℕ)
    [FiniteDimensional k (submodule_aux j (N + 1))]
    (hex : ∃ f ∈ submodule_aux j (N + 1), (j f).coeff (-((N + 1 : ℕ) : ℤ)) ≠ 0) :
    finrank k (submodule_aux j (N + 1)) = finrank k (submodule_aux j N) + 1 := by
  let L : submodule_aux j (N + 1) →ₗ[k] k :=
    { toFun := fun f => (j f.1).coeff (-((N + 1 : ℕ) : ℤ))
      map_add' := fun f g => by
        simp only [Submodule.coe_add, map_add, HahnSeries.coeff_add]
      map_smul' := fun a f => by
        simp only [Submodule.coe_smul, aux_eq_lem_1433, HahnSeries.coeff_smul, smul_eq_mul,
          RingHom.id_apply] }
  have hL : Function.Surjective L := by
    obtain ⟨f, hf, h⟩ := hex
    intro c
    refine ⟨(c / (j f).coeff (-((N + 1 : ℕ) : ℤ))) • ⟨f, hf⟩, ?_⟩
    change (j ((c / (j f).coeff (-((N + 1 : ℕ) : ℤ))) • f)).coeff _ = c
    rw [aux_eq_lem_1433, HahnSeries.coeff_smul, smul_eq_mul, div_mul_cancel₀ _ h]
  have aux_sym_5181 : LinearMap.ker L = (submodule_aux j N).comap (submodule_aux j (N + 1)).subtype := by
    ext ⟨f, hf⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro h0
      refine ⟨hf.1, fun i hi => ?_⟩
      rcases lt_or_eq_of_le (show i ≤ -((N + 1 : ℕ) : ℤ) by omega) with h' | h'
      · exact hf.2 i h'
      · subst h'
        exact h0
    · intro h
      exact h.2 _ (by omega)
  have := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hL, finrank_top, finrank_self, aux_sym_5181,
    (Submodule.comapSubtypeEquivOfLe (le_of_laurent_alg_hom_lem_7 j (Nat.le_succ N))).finrank_eq] at this
  omega

end AuxNs6243

theorem AuxNs6243 : auxDef_2012 := by
  intro b k K _ _ _ _ g j hg ⟨t, ht⟩ y n hy hn h0
  have hl := b.aux_sym_2113 k K g j hg ⟨t, ht⟩
  have aux_sym_3898 := (b.aux_sym_7455 k K g j hg ⟨t, ht⟩).1
  have hneg : (j y).order < 0 := by omega
  obtain ⟨aux_sym_6778, hfd, aux_sym_398⟩ :=
    hg.2 y fun ⟨a, e⟩ => hneg.ne (e ▸ AuxNs6243.alg_hom_lem_58 j a)
  obtain ⟨P₀, -, h₀⟩ := (b.aux_sym_1918 k K).2 j
  refine ⟨aux_sym_6778, ?_, fun f => AuxNs6243.aux_sym_315 hy hneg f⟩
  have h_step_52772 := AuxNs6243.eq_of_laurent_alg_hom_lem_20 h₀ hl.2 hy hn h0
  have hfin : ∀ N, FiniteDimensional k (AuxNs6243.submodule_aux j N) := by
    intro N
    have := (b.aux_sym_9996 k K ⟨y, aux_sym_6778, hfd⟩ y N aux_sym_6778).1
    rw [h_step_52772] at this
    exact Submodule.finiteDimensional_of_le
      (AuxNs6243.le_of_laurent_alg_hom_lem_7 j (Nat.le_mul_of_pos_left N h0))
  obtain ⟨B, hB⟩ := (Set.finite_of_encard_eq_coe aux_sym_3898.2).bddAbove
  have aux_sym_5024 : ∀ N, B ≤ N → Module.finrank k (AuxNs6243.submodule_aux j (N + 1)) =
      Module.finrank k (AuxNs6243.submodule_aux j N) + 1 := by
    intro N hN
    have := hfin (N + 1)
    apply AuxNs6243.finrank_eq_of_laurent_alg_hom_lem
    have hnot : N + 1 ∉ {i : ℕ | ∀ f ∈ regularOff_2 j, f.order ≠ -(i : ℤ)} := fun h => by
      have := hB h
      omega
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hnot
    obtain ⟨F, hF, h_step_34467⟩ := hnot
    obtain ⟨f, hf, rfl⟩ := (hl.1 F).1 hF
    have hF0 : j f ≠ 0 := fun h => by
      rw [h, HahnSeries.order_zero] at h_step_34467
      omega
    refine ⟨f, ⟨hf, fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩, ?_⟩
    exact h_step_34467 ▸ mt HahnSeries.coeff_order_eq_zero.1 hF0
  have aux_sym_1264 : ∀ N a, B ≤ N → Module.finrank k (AuxNs6243.submodule_aux j (N + a)) =
      Module.finrank k (AuxNs6243.submodule_aux j N) + a := by
    intro N a hN
    induction a with
    | zero => rfl
    | succ a ih => rw [← add_assoc, aux_sym_5024 _ (by omega), ih, add_assoc]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 aux_sym_398
  have h1 := hM (M + B + 1) (by omega)
  have h2 := hM (M + B + 1 + 1) (by omega)
  rw [h_step_52772] at h1 h2
  have h3 := aux_sym_1264 (n * (M + B + 1)) n (le_trans (by omega) (Nat.le_mul_of_pos_left _ h0))
  rw [show n * (M + B + 1 + 1) = n * (M + B + 1) + n by ring, h3, add_mul, one_mul] at h2
  omega

end aux_sym_5167.AuxNs2369
