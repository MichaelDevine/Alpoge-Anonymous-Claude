import Proofs.Finset.RingHomAlgHomFinsetEq

namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V WithZero
open scoped LaurentSeries

namespace PowerSeriesLaurentNs8

theorem laurent_alg_hom_eq_lem_18 {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

section
variable {E K : Type} [Field E] [Field K] (σ : E →+* K)

theorem aux_lem_12589 : ∃ ρ : E⸨X⸩ →+* K⸨X⸩, ∀ f n, (ρ f).coeff n = σ (f.coeff n) :=
  ⟨{ toFun f := f.map σ
     map_one' := HahnSeries.map_one σ.toMonoidWithZeroHom
     map_mul' _ _ := HahnSeries.map_mul σ.toNonUnitalRingHom
     map_zero' := HahnSeries.map_zero σ.toZeroHom
     map_add' _ _ := HahnSeries.map_add σ.toAddMonoidHom }, fun _ _ => rfl⟩

theorem aux_lem_301 {f : E⸨X⸩} {g : K⸨X⸩} (h : ∀ n, g.coeff n = σ (f.coeff n)) : f.order = g.order := by
  by_cases aux_sym_1305 : f = 0
  · have : g = 0 := by ext n; simp [h, aux_sym_1305]
    simp [aux_sym_1305, this]
  have p : g.coeff f.order ≠ 0 := by rw [h, map_ne_zero]; exact mt HahnSeries.coeff_order_eq_zero.1 aux_sym_1305
  have aux_sym_6713 : g ≠ 0 := fun e => p (by simp [e])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (HahnSeries.order_le_of_coeff_ne_zero p)
  rw [← map_ne_zero σ, ← h]
  exact mt HahnSeries.coeff_order_eq_zero.1 aux_sym_6713

theorem aux_lem_16907 {g : K⸨X⸩} (h : ∀ n, g.coeff n ∈ σ.fieldRange) : ∃ f : E⸨X⸩, ∀ n, σ (f.coeff n) = g.coeff n := by
  choose c hc using h
  refine ⟨⟨c, g.isPWO_support.mono fun n m e => m (σ.injective ?_)⟩, hc⟩
  exact (hc n).trans (e.trans (map_zero σ).symm)

end

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [aux_sym_6047 K L]

theorem aux_ne_zero_lem_1124 (P : aux_sym_360 K L) {w : L} (h : P.1 w = 1) (n : ℤ) : P.ev w ≠ 0 ∧ P.ev (w ^ n) = P.ev w ^ n := by
  have aux_sym_6643 : w ≠ 0 := fun e => by simp [e] at h
  have e0 : P.ev w ≠ 0 := fun e => ((P.aux_iff_lem_914 h.le).1 e).ne h
  have s : ∀ n : ℤ, P.ev (w ^ (n + 1)) = P.ev (w ^ n) * P.ev w := fun n => by
    rw [zpow_add_one₀ aux_sym_6643, P.aux_sym_3137 (by simp [h]) h.le]
  refine ⟨e0, ?_⟩
  induction n using Int.induction_on with
  | zero => exact P.aux_sym_4299 (by simp)
  | succ n ih => rw [s, ih, zpow_add_one₀ e0]
  | pred n ih =>
    refine mul_right_cancel₀ e0 ?_
    rw [← s, ← zpow_add_one₀ e0, sub_add_cancel, ih]

omit [IsAlgClosed K] [aux_sym_6047 K L] in
theorem exp_le_lem_216 (P : aux_sym_360 K L) (w : L) : P.1 w ≤ exp (-P.aux_sym_61 w) := by
  by_cases e : P.1 w = 0
  · simp [e]
  · rw [aux_sym_360.aux_sym_61, neg_neg, exp_log e]

omit [IsAlgClosed K] [aux_sym_6047 K L] in
theorem exp_eq_lem_112 (P : aux_sym_360 K L) {w : L} (h : P.aux_sym_61 w = 1) : P.1 w = exp (-1 : ℤ) := by
  have e : P.1 w ≠ 0 := fun e => by simp [aux_sym_360.aux_sym_61, e] at h
  rw [← h, aux_sym_360.aux_sym_61, neg_neg, exp_log e]

theorem aux_lem_12708 (P : aux_sym_360 K L) {τ t : L} (hτ : P.aux_sym_61 τ = 1) (ht : P.aux_sym_61 t = 1) (w : L) : P.ev (τ / t) ≠ 0 ∧
    P.ev (w * t ^ (-P.aux_sym_61 w)) = P.ev (τ / t) ^ P.aux_sym_61 w * P.ev (w / τ ^ P.aux_sym_61 w) := by
  have u : P.1 (τ / t) = 1 := by rw [map_div₀, exp_eq_lem_112 P hτ, exp_eq_lem_112 P ht, div_self exp_ne_zero]
  have h_step_23458 : τ ≠ 0 := fun e => by simp [e] at u
  refine ⟨(aux_ne_zero_lem_1124 P u 0).1, ?_⟩
  rw [← (aux_ne_zero_lem_1124 P u _).2, ← P.aux_sym_3137 (by rw [map_zpow₀, u, one_zpow])]
  · congr 1
    have := zpow_ne_zero (P.aux_sym_61 w) h_step_23458
    rw [div_zpow, zpow_neg]
    field_simp
  · rw [map_div₀, map_zpow₀, exp_eq_lem_112 P hτ, ← exp_zsmul]
    exact div_le_one_of_le₀ (by simpa using exp_le_lem_216 P w) zero_le

omit [IsAlgClosed K] [aux_sym_6047 K L] in
theorem coeff_sum_lem {A : Type} (J : L →ₐ[K] K⸨X⸩) (w : A → L) (c : A → K) (s : Finset A) (n : ℤ) :
    (J (∑ a ∈ s, c a • w a)).coeff n = ∑ a ∈ s, c a * (J (w a)).coeff n := by
  rw [map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, map_mul, J.commutes, laurent_alg_hom_eq_lem_18, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  rfl

end PowerSeriesLaurentNs8
open PowerSeriesLaurentNs8 AuxNs1552

theorem aux_lem_19190 (h : AuxStruct200) : AuxNs4949.laurentRingHomAlgHomDef := by
  intro K L _ _ _ _ _ _ F _ _ _ _ A ψ g m x y τ t z R ap ht
  classical
  have ne : ∀ j, y j ≠ x := fun j e => ap.1 ⟨j, e⟩
  obtain ⟨s, hs⟩ := R.finite.out
  obtain ⟨J, aux_sym_5952⟩ := (h.fld_1796 K L x t).1.1 ht
  have X := (h.fld_1796 K L x t).2 J aux_sym_5952
  choose S hS using h.fld_2977 K L x t J aux_sym_5952
  have H : ∀ k : ℕ, ∃ c : A →₀ K, z k ∈ aux_sym_2217 (k • aux_sym_283 x) → (c.sum fun a e => e • ψ a) = z k := fun k => by
    by_cases p : z k ∈ aux_sym_2217 (k • aux_sym_283 x)
    · exact (Finsupp.mem_span_range_iff_exists_finsupp.1 (R.span k p)).imp fun _ e _ => e
    · exact ⟨0, fun q => (p q).elim⟩
  choose c hc using H
  refine ⟨(s.biUnion fun a => S (ψ a)) ∪ (Finset.Icc (2 * g) (4 * g)).biUnion fun k => (c k).support.image (c k),
    fun E _ _ σ χ v μ b hσ hχ hμ hb U => ?_⟩
  obtain ⟨ρ, hρ⟩ := aux_lem_12589 (σ : E →+* K)
  obtain ⟨ι, hι⟩ := aux_lem_477 (F := F) ((J : L →+* K⸨X⸩).comp ψ) ρ ρ.injective (fun a => by
      change J (ψ _) = _
      ext n
      rw [R.const, J.commutes, hρ, laurent_alg_hom_eq_lem_18, laurent_alg_hom_eq_lem_18]
      by_cases e : n = 0 <;> simp [e]) hs fun a p => by
    obtain ⟨f, e⟩ := aux_lem_16907 (σ : E →+* K) (g := J (ψ a)) fun n => Subfield.closure_le.2
      (fun r q => hσ (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, p, q⟩)))) (hS (ψ a) n)
    exact ⟨f, by ext n; exact (hρ f n).trans (e n)⟩
  replace hι : ∀ a n, (J (ψ a)).coeff n = σ ((ι a).coeff n) := fun a n => by
    refine Eq.trans ?_ (hρ _ n); rw [hι]; rfl
  refine ⟨ι, fun e => (aux_lem_12708 x R.param ht 0).1 (by rw [← hμ, e, map_zero]), fun a => ?_, fun k mk => ?_⟩
  · have o : (ι a).order = x.aux_sym_61 (ψ a) := (aux_lem_301 (σ : E →+* K) (hι a)).trans (aux_sym_5952.2 _)
    refine ⟨o.trans (R.lead a).1, σ.injective ?_⟩
    have := (X (ψ a)).2.1 _ (exp_le_lem_216 x (ψ a))
    rw [neg_neg, (aux_lem_12708 x R.param ht _).2, hι, ← hμ] at this
    change σ _ = σ _
    rw [HahnSeries.leadingCoeff_eq, o, this, map_mul, map_zpow₀, σ.commutes, ← (R.lead a).2, (R.lead a).1]
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603⟩ := U J aux_sym_5952 k mk
  have H : ∀ a, ∃ e, σ e = c k a := fun a => by
    by_cases p : a ∈ (c k).support
    · exact hσ (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨k, Finset.mem_Icc.2 mk, Finset.mem_image_of_mem _ p⟩)))
    · exact ⟨0, by rw [map_zero, Finsupp.notMem_support_iff.1 p]⟩
  choose e he using H
  have q : ∀ n, (J (z k)).coeff n = σ ((∑ a ∈ (c k).support, e a • ι a).coeff n) := fun n => by
    rw [← hc k aux_sym_7014, Finsupp.sum, PowerSeriesLaurentNs8.coeff_sum_lem, HahnSeries.coeff_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, map_mul, he, hι]
  have o : (∑ a ∈ (c k).support, e a • ι a).order = -(k : ℤ) := by
    rw [aux_lem_301 (σ : E →+* K) q]
    have z0 : J (z k) ≠ 0 := fun r => by simp [r] at aux_sym_619
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (aux_sym_619.trans_ne one_ne_zero)) (not_lt.1 fun l => ?_)
    exact z0 (HahnSeries.coeff_order_eq_zero.1 (((X (z k)).1 k).1 (by simpa using exp_iff_lem_10.1 aux_sym_7014 x) _ l))
  refine ⟨⟨(c k).support, e, fun a => by rw [Finsupp.mem_support_iff, ← he, map_ne_zero]⟩, _, rfl, o,
    σ.injective ?_, fun n => hb _ ?_, fun i => hb _ ?_⟩
  · change σ (∑ a ∈ (c k).support, e a • ι a).leadingCoeff = σ 1
    rw [HahnSeries.leadingCoeff_eq, o, ← q, aux_sym_619, map_one]
  · exact Set.mem_of_eq_of_mem (q n).symm (aux_sym_2634 n)
  · refine Set.mem_of_eq_of_mem ?_ (aux_sym_6603 i)
    change σ (∑ a ∈ (c k).support, e a * χ i a) = _
    rw [← hc k aux_sym_7014, Finsupp.sum, (aux_lem_26996 (y i) ψ (fun a => R.reg a _ (ne i)) _ _).2, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, he, hχ]

end aux_sym_5167.AuxNs99.AuxNs4949
