module

public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat
public import Proofs.WittSubspace.CurvesValuesTensorLiouvilleEq

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
open Polynomial IntermediateField Module Corollaries.Curves

namespace ArtinGaloisNs1942

variable {K : Type} [Field K] [Algebra ℚ K] (ι : K →ₐ[ℚ] LaurentSeries ℚ)

theorem artin_galois_eq_zero_lem_988 {c : ℚ} (hc : c ≠ 0) (x : LaurentSeries ℚ) : (c • x).order = x.order := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← HahnSeries.C_mul_eq_smul, HahnSeries.order_mul (HahnSeries.C_ne_zero hc) hx, HahnSeries.order_C, zero_add]

theorem core_arithmetic_eq_lem_9460 (c : ℚ) : ι (algebraMap ℚ K c) = HahnSeries.C c := by
  rw [AlgHom.commutes, eq_ratCast (algebraMap ℚ (LaurentSeries ℚ)) c,
    eq_ratCast (HahnSeries.C : ℚ →+* LaurentSeries ℚ) c]

theorem artin_galois_le_lem_2184 (c : ℚ) (f : K) : ι (c • f) = c • ι f := by
  rw [Algebra.smul_def, map_mul, core_arithmetic_eq_lem_9460, HahnSeries.C_mul_eq_smul]

theorem artin_galois_ne_zero_lem_178 (c : ℚ) : 0 ≤ (ι (algebraMap ℚ K c)).order := by
  rw [core_arithmetic_eq_lem_9460, HahnSeries.order_C]

def combinatoricsGraphDef_72 (j : ℕ) : Submodule ℚ K where
  carrier := {f | IsAbelianHeightsIffPred2 ι j f}
  zero_mem' := ⟨by simp, fun O _ => .inl (zero_mem O)⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨?_, fun O hO => ?_⟩
    · rw [map_add]
      by_cases h : ι f + ι g = 0
      · rw [h, HahnSeries.order_zero]; omega
      · exact le_trans (le_min hf hg) (HahnSeries.min_order_le_order_add h)
    · rcases hf' O hO with h₁ | h₁
      · rcases hg' O hO with h₂ | h₂
        · exact .inl (add_mem h₁ h₂)
        · exact .inr h₂
      · exact .inr h₁
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨?_, fun O hO => ?_⟩
    · by_cases hc : c = 0
      · simp [hc]
      · rw [artin_galois_le_lem_2184, artin_galois_eq_zero_lem_988 hc]; exact hf
    · rcases hf' O hO with h₁ | h₁
      · exact .inl (by rw [Algebra.smul_def]; exact mul_mem (hO c) h₁)
      · exact .inr h₁

theorem artin_galois_iff_lem_740 {j : ℕ} {f : K} : f ∈ combinatoricsGraphDef_72 ι j ↔ IsAbelianHeightsIffPred2 ι j f := Iff.rfl

theorem artin_galois_mem_lem_1078 {i j : ℕ} {f : K} (hf : f ∈ combinatoricsGraphDef_72 ι i) (hij : i ≤ j) : f ∈ combinatoricsGraphDef_72 ι j :=
  ⟨by have := hf.1; omega, hf.2⟩

theorem artin_galois_mem_lem_1352 (j : ℕ) (c : ℚ) : algebraMap ℚ K c ∈ combinatoricsGraphDef_72 ι j :=
  ⟨le_trans (by omega) (artin_galois_ne_zero_lem_178 ι c), fun _ hO => .inl (hO c)⟩

theorem artin_galois_mem_lem_1292 (j : ℕ) : (1 : K) ∈ combinatoricsGraphDef_72 ι j := by
  simpa using artin_galois_mem_lem_1352 ι j 1

theorem artin_galois_eq_zero_lem_898 {i j : ℕ} {f g : K} (hf : f ∈ combinatoricsGraphDef_72 ι i) (hg : g ∈ combinatoricsGraphDef_72 ι j) : f * g ∈ combinatoricsGraphDef_72 ι (i + j) := by
  refine ⟨?_, fun O hO => ?_⟩
  · rw [map_mul]
    by_cases h₁ : ι f = 0
    · rw [h₁, zero_mul, HahnSeries.order_zero]; omega
    by_cases h₂ : ι g = 0
    · rw [h₂, mul_zero, HahnSeries.order_zero]; omega
    rw [HahnSeries.order_mul h₁ h₂]
    have := hf.1; have := hg.1; push_cast; omega
  · rcases hf.2 O hO with h₁ | h₁
    · rcases hg.2 O hO with h₂ | h₂
      · exact .inl (mul_mem h₁ h₂)
      · exact .inr h₂
    · exact .inr h₁

theorem abs_exists_lem_158 {j : ℕ} {f : K} (hf : f ∈ combinatoricsGraphDef_72 ι j) (k : ℕ) : f ^ k ∈ combinatoricsGraphDef_72 ι (k * j) := by
  induction k with
  | zero => simpa using artin_galois_mem_lem_1352 ι 0 1
  | succ k ih => rw [pow_succ, add_one_mul]; exact artin_galois_eq_zero_lem_898 ι ih hf

theorem artin_galois_eq_lem_9330 (hK : MatrixLinearNs232 ℚ K) {f : K} (hf : f ∈ combinatoricsGraphDef_72 ι 0) :
    ∃ c : ℚ, algebraMap ℚ K c = f := by
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K // Set.range (algebraMap ℚ K) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases hf.2 O (fun c => hO ⟨c, rfl⟩) with h | h
    · exact h
    · exact (h f).2 (by simpa using hf.1)
  rw [iInf_valuationSubring_superset] at hmem
  obtain ⟨p, hm, hp⟩ := (mem_integralClosure_iff _ _).1 (Subalgebra.mem_toSubring.1 hmem)
  have hlift : p.map (Subring.closure (Set.range (algebraMap ℚ K))).subtype ∈ lifts (algebraMap ℚ K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact RingHom.mem_range.1 ((Subring.closure_le.2 fun x hx => RingHom.mem_range.2 hx :
      Subring.closure (Set.range (algebraMap ℚ K)) ≤ (algebraMap ℚ K).range) (p.coeff n).2)
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift (hm.map _)
  refine hK.2 f ⟨q, hqm.ne_zero, ?_⟩
  rw [aeval_def, ← eval_map, hq, eval_map]
  exact hp

theorem artin_galois_mem_lem_432 {k : ℕ} {f : K} (hf : f ∈ combinatoricsGraphDef_72 ι (k + 1))
    (ho : (ι f).order ≠ -((k + 1 : ℕ) : ℤ)) : f ∈ combinatoricsGraphDef_72 ι k :=
  ⟨by have := hf.1; omega, hf.2⟩

theorem coeff_mem_lem_170 {k : ℕ} {f w : K} (hf : f ∈ combinatoricsGraphDef_72 ι (k + 1)) (hw : w ∈ combinatoricsGraphDef_72 ι (k + 1))
    (hwo : (ι w).order = -((k + 1 : ℕ) : ℤ)) :
    f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w ∈ combinatoricsGraphDef_72 ι k := by
  have hw0 : ι w ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at hwo; omega
  have h_step_hyp_22396 : (ι w).coeff (-((k + 1 : ℕ) : ℤ)) ≠ 0 := by
    rw [← hwo, ← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.2 hw0
  have hg : f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w ∈ combinatoricsGraphDef_72 ι (k + 1) :=
    sub_mem hf (Submodule.smul_mem _ _ hw)
  refine artin_galois_mem_lem_432 ι hg fun heq => ?_
  have hc : (ι (f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w)).coeff
      (-((k + 1 : ℕ) : ℤ)) = 0 := by
    rw [map_sub, artin_galois_le_lem_2184, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul, div_mul_cancel₀ _ h_step_hyp_22396,
      sub_self]
  have h0 : ι (f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w) ≠ 0 := by
    intro h0; rw [h0, HahnSeries.order_zero] at heq; omega
  exact HahnSeries.leadingCoeff_ne_zero.2 h0 (by rw [HahnSeries.leadingCoeff_eq, heq, hc])

theorem norm_le_lem_768 (hK : MatrixLinearNs232 ℚ K) (W : Submodule ℚ K) (hW : (1 : K) ∈ W) (m : ℕ)
    (core_arithmetic_exists_lem_630 : ∀ k < m, ∀ f ∈ combinatoricsGraphDef_72 ι (k + 1), (ι f).order = -((k + 1 : ℕ) : ℤ) →
      ∃ w ∈ W, w ∈ combinatoricsGraphDef_72 ι (k + 1) ∧ (ι w).order = -((k + 1 : ℕ) : ℤ)) : combinatoricsGraphDef_72 ι m ≤ W := by
  induction m with
  | zero =>
    intro f hf
    obtain ⟨c, rfl⟩ := artin_galois_eq_lem_9330 ι hK hf
    rw [Algebra.algebraMap_eq_smul_one]
    exact W.smul_mem c hW
  | succ m ih =>
    have ih' := ih fun k hk => core_arithmetic_exists_lem_630 k (by omega)
    intro f hf
    by_cases ho : (ι f).order = -((m + 1 : ℕ) : ℤ)
    · obtain ⟨w, h_le_hyp_4532, hw, hwo⟩ := core_arithmetic_exists_lem_630 m (by omega) f hf ho
      have := W.add_mem (ih' (coeff_mem_lem_170 ι hf hw hwo))
        (W.smul_mem ((ι f).coeff (-((m + 1 : ℕ) : ℤ)) / (ι w).coeff (-((m + 1 : ℕ) : ℤ))) h_le_hyp_4532)
      rwa [sub_add_cancel] at this
    · exact ih' (artin_galois_mem_lem_432 ι hf ho)

theorem artin_galois_mem_lem_1300 {O : ValuationSubring K} {P : Subalgebra ℚ K} (hP : ∀ x ∈ P, x ∈ O) {x : K}
    (hx : IsIntegral P x) : x ∈ O := by
  obtain ⟨p, hm, hp⟩ := hx
  let φ : P →+* Subring.closure (O : Set K) :=
    { toFun := fun a => ⟨a, Subring.subset_closure (hP a a.2)⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1 : x ∈ (integralClosure (Subring.closure (O : Set K)) K).toSubring :=
    ⟨p.map φ, hm.map φ, by rw [eval₂_map]; exact hp⟩
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  exact h1 ⟨O, subset_rfl⟩

theorem finrank_le_of_submodule_lem_20 {n : ℕ} (b : Fin n → K) {V : Submodule ℚ K}
    (h : V ≤ Submodule.span ℚ (Set.range b)) : finrank ℚ V ≤ n := by
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range b)
  exact (Submodule.finrank_mono h).trans ((finrank_range_le_card b).trans (by simp))

theorem artin_galois_eq_lem_5068 (hK : MatrixLinearNs232 ℚ K) {s : K} (hs : s ∈ combinatoricsGraphDef_72 ι 1) (hso : (ι s).order = -1) : ℚ⟮s⟯ = ⊤ := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, s ^ k ∈ combinatoricsGraphDef_72 ι k ∧ (ι (s ^ k)).order = -((k : ℕ) : ℤ) := fun k =>
    ⟨by simpa using abs_exists_lem_158 ι hs k, by rw [map_pow, HahnSeries.order_pow, hso]; simp⟩
  have hW : ∀ m, combinatoricsGraphDef_72 ι m ≤ Subalgebra.toSubmodule (Algebra.adjoin ℚ {s}) := fun m =>
    norm_le_lem_768 ι hK _ (Subalgebra.one_mem _) m fun k _ _ _ _ =>
      ⟨s ^ (k + 1), Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℚ s) _, (deriv_coeff_nat_deg_le_lem_6 (k + 1)).1,
        (deriv_coeff_nat_deg_le_lem_6 (k + 1)).2⟩
  have matrix_linear_mem_lem_1702 : Transcendental ℚ s := fun halg => by
    obtain ⟨c, hc⟩ := hK.2 s halg
    have := artin_galois_ne_zero_lem_178 ι c
    rw [hc, hso] at this
    omega
  have halg : Algebra.IsAlgebraic ℚ⟮s⟯ K := WittSubspaceValuesNs4.artin_galois_prop_lem_2 hK matrix_linear_mem_lem_1702
  refine eq_top_iff.2 fun f _ => ?_
  have hf : IsAlgebraic (Algebra.adjoin ℚ {s}) f :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (halg.isAlgebraic f)
  obtain ⟨y, hy0, hyi⟩ := hf.exists_integral_multiple
  have hgf : y • f = (y : K) * f := rfl
  have hg : y • f ∈ combinatoricsGraphDef_72 ι (-(ι (y • f)).order).toNat := by
    refine ⟨by have := Int.self_le_toNat (-(ι (y • f)).order); omega, fun O hO => ?_⟩
    rcases hs.2 O hO with h | h
    · refine .inl (artin_galois_mem_lem_1300 (fun x hx => ?_) hyi)
      let S : Subalgebra ℚ K := { O.toSubring with algebraMap_mem' := hO }
      exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 h) : Algebra.adjoin ℚ {s} ≤ S) hx
    · exact .inr h
  have hgmem : y • f ∈ ℚ⟮s⟯ := algebra_adjoin_le_adjoin ℚ _ (hW _ hg)
  have h_mem_hyp_1954 : (y : K) ∈ ℚ⟮s⟯ := algebra_adjoin_le_adjoin ℚ _ y.2
  have h_ne_zero_hyp_98 : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have : f = y • f / y := by rw [hgf, mul_div_cancel_left₀ _ h_ne_zero_hyp_98]
  rw [this]
  exact div_mem hgmem h_mem_hyp_1954

end ArtinGaloisNs1942

open ArtinGaloisNs1942 in
theorem artin_galois_exists_lem_316 : ArtinGaloisNs1942 := by
  intro K _ _ ι hK hV
  by_cases h_step_hyp_45128 : ∃ s, IsAbelianHeightsIffPred2 ι 1 s ∧ (ι s).order = -1
  · obtain ⟨s, hs, hso⟩ := h_step_hyp_45128
    exact .inl ⟨s, hs, hso, artin_galois_eq_lem_5068 ι hK hs hso⟩
  right
  push Not at h_step_hyp_45128
  have matrix_linear_le_lem_796 : ∀ f ∈ combinatoricsGraphDef_72 ι (0 + 1), (ι f).order = -((0 + 1 : ℕ) : ℤ) → False := fun f hf ho =>
    h_step_hyp_45128 f hf (by simpa using ho)
  obtain ⟨u, hu, huo⟩ : ∃ u ∈ combinatoricsGraphDef_72 ι 2, (ι u).order = -2 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨V, hVr, h_step_hyp_34172⟩ := hV 2
    have hle : V ≤ Submodule.span ℚ (Set.range ![(1 : K)]) := by
      intro f hf
      have h1 : f ∈ combinatoricsGraphDef_72 ι 1 := artin_galois_mem_lem_432 ι (k := 1) (h_step_hyp_34172 f hf) (by simpa using hnone f (h_step_hyp_34172 f hf))
      have h0 : f ∈ combinatoricsGraphDef_72 ι 0 := artin_galois_mem_lem_432 ι (k := 0) h1 (by simpa using h_step_hyp_45128 f h1)
      obtain ⟨c, rfl⟩ := artin_galois_eq_lem_9330 ι hK h0
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
    have := finrank_le_of_submodule_lem_20 _ hle
    omega
  obtain ⟨v, core_arithmetic_eq_lem_15176, hvo⟩ : ∃ v ∈ combinatoricsGraphDef_72 ι 3, (ι v).order = -3 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨V, hVr, h_step_hyp_34172⟩ := hV 3
    have h_step_hyp_26672 : combinatoricsGraphDef_72 ι 2 ≤ Submodule.span ℚ (Set.range ![(1 : K), u]) :=
      norm_le_lem_768 ι hK (Submodule.span ℚ (Set.range ![(1 : K), u])) (Submodule.subset_span ⟨0, rfl⟩) 2 fun k hk f hf ho => by
        interval_cases k
        · exact (matrix_linear_le_lem_796 f hf ho).elim
        · exact ⟨u, Submodule.subset_span ⟨1, rfl⟩, hu, by rw [huo]; norm_num⟩
    have hle : V ≤ Submodule.span ℚ (Set.range ![(1 : K), u]) := fun f hf =>
      h_step_hyp_26672 (artin_galois_mem_lem_432 ι (k := 2) (h_step_hyp_34172 f hf) (by simpa using hnone f (h_step_hyp_34172 f hf)))
    have := finrank_le_of_submodule_lem_20 _ hle
    omega
  have hu0 : ι u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at huo; omega
  have abs_sum_le_lem_246 : ι v ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at hvo; omega
  have h_step_hyp_26672 : combinatoricsGraphDef_72 ι 6 ≤ Submodule.span ℚ (Set.range ![(1 : K), u, v, u ^ 2, u * v, u ^ 3]) :=
    norm_le_lem_768 ι hK (Submodule.span ℚ (Set.range ![(1 : K), u, v, u ^ 2, u * v, u ^ 3]))
      (Submodule.subset_span ⟨0, rfl⟩) 6 fun k hk f hf ho => by
      interval_cases k
      · exact (matrix_linear_le_lem_796 f hf ho).elim
      · exact ⟨u, Submodule.subset_span ⟨1, rfl⟩, hu, by rw [huo]; norm_num⟩
      · exact ⟨v, Submodule.subset_span ⟨2, rfl⟩, core_arithmetic_eq_lem_15176, by rw [hvo]; norm_num⟩
      · exact ⟨u ^ 2, Submodule.subset_span ⟨3, rfl⟩, artin_galois_mem_lem_1078 ι (abs_exists_lem_158 ι hu 2) (by norm_num),
          by rw [map_pow, HahnSeries.order_pow, huo]; norm_num⟩
      · exact ⟨u * v, Submodule.subset_span ⟨4, rfl⟩, artin_galois_mem_lem_1078 ι (artin_galois_eq_zero_lem_898 ι hu core_arithmetic_eq_lem_15176) (by norm_num),
          by rw [map_mul, HahnSeries.order_mul hu0 abs_sum_le_lem_246, huo, hvo]; norm_num⟩
      · exact ⟨u ^ 3, Submodule.subset_span ⟨5, rfl⟩, artin_galois_mem_lem_1078 ι (abs_exists_lem_158 ι hu 3) (by norm_num),
          by rw [map_pow, HahnSeries.order_pow, huo]; norm_num⟩
  have matrix_linear_eq_lem_4296 : v ^ 2 ∈ combinatoricsGraphDef_72 ι 6 := artin_galois_mem_lem_1078 ι (abs_exists_lem_158 ι core_arithmetic_eq_lem_15176 2) (by norm_num)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h_step_hyp_26672 matrix_linear_eq_lem_4296)
  simp [Fin.sum_univ_six] at hc
  have h5 : c 5 ≠ 0 := by
    intro h5
    rw [h5, zero_smul, add_zero] at hc
    have hmem : v ^ 2 ∈ combinatoricsGraphDef_72 ι 5 := by
      rw [← hc]
      refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_ <;> refine Submodule.smul_mem _ _ ?_
      · exact artin_galois_mem_lem_1292 ι 5
      · exact artin_galois_mem_lem_1078 ι hu (by norm_num)
      · exact artin_galois_mem_lem_1078 ι core_arithmetic_eq_lem_15176 (by norm_num)
      · exact artin_galois_mem_lem_1078 ι (abs_exists_lem_158 ι hu 2) (by norm_num)
      · exact artin_galois_mem_lem_1078 ι (artin_galois_eq_zero_lem_898 ι hu core_arithmetic_eq_lem_15176) (by norm_num)
    have := hmem.1
    rw [map_pow, HahnSeries.order_pow, hvo] at this
    norm_num at this
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨u', rfl⟩ : ∃ u' : K, u' = c 5 • u := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : K, v' = c 5 • (v - (c 4 / 2) • u - (c 2 / 2) • (1 : K)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℚ[X], P = X ^ 3 + (C (c 3 + c 4 ^ 2 / 4) * X ^ 2 + C (c 5 * (c 1 + c 2 * c 4 / 2)) * X +
      C (c 5 ^ 2 * (c 0 + c 2 ^ 2 / 4))) := ⟨_, rfl⟩
  have h_mem_hyp_886 : c 5 • u ∈ combinatoricsGraphDef_72 ι 2 := Submodule.smul_mem _ _ hu
  have h_eq_hyp_5660 : (ι (c 5 • u)).order = -2 := by rw [artin_galois_le_lem_2184, artin_galois_eq_zero_lem_988 h5, huo]
  have h_mem_hyp_192 : v' ∈ combinatoricsGraphDef_72 ι 3 := by
    rw [hv']
    exact Submodule.smul_mem _ _ (sub_mem (sub_mem core_arithmetic_eq_lem_15176 (Submodule.smul_mem _ _ (artin_galois_mem_lem_1078 ι hu (by norm_num))))
      (Submodule.smul_mem _ _ (artin_galois_mem_lem_1292 ι 3)))
  have h_mem_hyp_2504 : v' ^ 2 = aeval (c 5 • u) P := by
    rw [hv', hP]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def, mul_one, map_div₀, map_ofNat]
      at hc ⊢
    linear_combination (-(algebraMap ℚ K (c 5)) ^ 2) * hc
  have IsPolyCoeffNatDegLePred6 : P.natDegree = 3 := by rw [hP]; compute_degree!
  have h_step_hyp_18768 : P.Monic := by rw [hP]; monicity!
  refine ⟨c 5 • u, v', P, h_mem_hyp_886, h_mem_hyp_192, h_eq_hyp_5660, h_step_hyp_18768, IsPolyCoeffNatDegLePred6, ?_, h_mem_hyp_2504⟩
  rw [PerfectField.separable_iff_squarefree]
  intro p hp
  by_contra hpu
  have hP0 : P ≠ 0 := h_step_hyp_18768.ne_zero
  have hp0 : p ≠ 0 := by rintro rfl; rw [mul_zero, zero_dvd_iff] at hp; exact hP0 hp
  have core_arithmetic_prop_of_abs_lem_6 : p.natDegree = 1 := by
    have h1 := natDegree_le_of_dvd hp hP0
    rw [natDegree_mul hp0 hp0, IsPolyCoeffNatDegLePred6] at h1
    have h2 : p.natDegree ≠ 0 := fun h => hpu (by
      rw [eq_C_of_natDegree_eq_zero h]
      exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun h' => hp0 (by rw [eq_C_of_natDegree_eq_zero h, h', C_0])))
    omega
  obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hp0, core_arithmetic_prop_of_abs_lem_6]; rfl)
  obtain ⟨q, hq⟩ : (X - C r) ^ 2 ∣ P := by
    rw [pow_two]; exact (mul_dvd_mul (dvd_iff_isRoot.2 hr) (dvd_iff_isRoot.2 hr)).trans hp
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hP0 hq
  have h_diff_hyp_96 : q.natDegree = 1 := by
    have := congrArg natDegree hq
    rw [IsPolyCoeffNatDegLePred6, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero r)) polynomial_rings_eq_lem_1442, natDegree_pow, natDegree_X_sub_C] at this
    omega
  have polynomial_rings_eq_lem_774 : q.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 polynomial_rings_eq_lem_1442
    rwa [leadingCoeff, h_diff_hyp_96] at this
  have hA1 : algebraMap ℚ K (q.coeff 1) ≠ 0 := (_root_.map_ne_zero _).2 polynomial_rings_eq_lem_774
  have hqf := eq_X_add_C_of_natDegree_le_one h_diff_hyp_96.le
  have complex_analytic_ne_zero_lem_68 : c 5 • u - algebraMap ℚ K r ≠ 0 := by
    intro h
    have := artin_galois_ne_zero_lem_178 ι r
    rw [← sub_eq_zero.1 h, h_eq_hyp_5660] at this
    norm_num at this
  obtain ⟨g, hg⟩ : ∃ g : K, g = v' / (c 5 • u - algebraMap ℚ K r) := ⟨_, rfl⟩
  have hg2 : g ^ 2 = algebraMap ℚ K (q.coeff 1) * (c 5 • u) + algebraMap ℚ K (q.coeff 0) := by
    have h := h_mem_hyp_2504
    rw [hq, map_mul, map_pow, map_sub, aeval_X, aeval_C, hqf] at h
    rw [hg, div_pow, h, mul_div_cancel_left₀ _ (pow_ne_zero 2 complex_analytic_ne_zero_lem_68)]
    simp only [map_add, map_mul, aeval_X, aeval_C]
  have hconst : ∀ k : ℚ, g ≠ algebraMap ℚ K k := by
    intro k hk
    rw [hk] at hg2
    have h_step_hyp_19548 : c 5 • u = algebraMap ℚ K ((k ^ 2 - q.coeff 0) / q.coeff 1) := by
      rw [map_div₀, map_sub, map_pow, eq_div_iff hA1]
      linear_combination -hg2
    have := artin_galois_ne_zero_lem_178 ι ((k ^ 2 - q.coeff 0) / q.coeff 1)
    rw [← h_step_hyp_19548, h_eq_hyp_5660] at this
    norm_num at this
  have hg0 : g ≠ 0 := by simpa using hconst 0
  have h_step_hyp_59630 : ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
      g ∈ O ∨ ∀ w, w ∈ O ↔ 0 ≤ (ι w).order := by
    intro O hO
    rcases h_mem_hyp_886.2 O hO with h₁ | h₁
    · left
      have hsq : g ^ 2 ∈ O := by rw [hg2]; exact add_mem (mul_mem (hO _) h₁) (hO _)
      rcases O.mem_or_inv_mem g with h₂ | h₂
      · exact h₂
      · have : g = g ^ 2 * g⁻¹ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hg0, mul_one]
        rw [this]; exact mul_mem hsq h₂
    · exact .inr h₁
  have hlo : -2 ≤ 2 * (ι g).order := by
    have hmem : g ^ 2 ∈ combinatoricsGraphDef_72 ι 2 := by
      rw [hg2]
      exact add_mem (by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ h_mem_hyp_886) (artin_galois_mem_lem_1352 ι 2 _)
    have := hmem.1
    rw [map_pow, HahnSeries.order_pow] at this
    simpa using this
  by_cases hnn : 0 ≤ (ι g).order
  · obtain ⟨k, hk⟩ := artin_galois_eq_lem_9330 ι hK ⟨by simpa using hnn, h_step_hyp_59630⟩
    exact hconst k hk.symm
  · exact h_step_hyp_45128 g ⟨by push_cast; omega, h_step_hyp_59630⟩ (by omega)

end Corollaries.CombinatoricsGraphNs610
