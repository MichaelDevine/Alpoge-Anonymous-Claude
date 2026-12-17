import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116.AuxNs3344.AuxNs4099.AuxNs4083
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private theorem aux_lem_9683 {n : ℕ} {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X n} {f g : X → ℂ} (hf : U.aux_sym_8435 f)
    (hg : U.aux_sym_8435 g) : U.aux_sym_8435 (fun x => f x + g x) :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private theorem aux_sym_8660 {n : ℕ} {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X n} {f g : X → ℂ} (hf : U.aux_sym_8435 f)
    (hg : U.aux_sym_8435 g) : U.aux_sym_8435 (fun x => f x * g x) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private theorem of_complex_lem_225 {n : ℕ} {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X n} (t : ℂ) :
    U.aux_sym_8435 (fun _ => t) :=
  fun _ _ _ => differentiableOn_const t

private theorem of_complex_lem_818 {n : ℕ} {X ι : Type} [TopologicalSpace X] {U : aux_sym_2191 X n} (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, U.aux_sym_8435 (f i)) : U.aux_sym_8435 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_complex_lem_225 (U := U) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact aux_lem_9683 (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem aux_lem_20523 {n : ℕ} {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X (n + 1)} (a : AuxStruct22 (n + 1)) :
    U.aux_sym_8435 (U.aux_sym_198 a) := by
  intro O σ hσ
  have hd : Differentiable ℂ (fun ξ : AuxStruct22 (n + 1) => ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) := by
    fun_prop
  refine hd.differentiableOn.congr fun ξ hξ => ?_
  simp only [Function.comp, aux_sym_2191.aux_sym_198, (hσ.2.2 ξ hξ).2]

private def aux_sym_113 {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) : ℂ := ∑ i, c i * W i x

private theorem of_complex_lem_502 {n r : ℕ} {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X n} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.aux_sym_8435 (W i)) (c : Fin r → ℂ) : U.aux_sym_8435 (aux_sym_113 W c) :=
  of_complex_lem_818 Finset.univ fun i _ => aux_sym_8660 (of_complex_lem_225 (c i)) (hW i)

private theorem sum_of_finset_lem_10 {X ι : Type} {r : ℕ} (W : Fin r → X → ℂ) (s : Finset ι) (t : ι → ℂ)
    (v : ι → Fin r → ℂ) (x : X) : aux_sym_113 W (∑ j ∈ s, t j • v j) x = ∑ j ∈ s, t j * aux_sym_113 W (v j) x := by
  simp only [aux_sym_113, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem norm_sum_le_of_complex_lem_14 {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) :
    ‖aux_sym_113 W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * aux_sym_273 W x := by
  have h1 : ‖aux_sym_113 W c x‖ ≤ ∑ i, ‖c i‖ * ‖W i x‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c i‖) (fun i => ‖W i x‖)
  calc ‖aux_sym_113 W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ * ‖W i x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

private def submoduleComplexFinsetDef_3 {n r : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (W : Fin r → X → ℂ)
    (a : AuxStruct22 (n + 1)) (u : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {y | ∃ g, U.aux_sym_8435 g ∧ ∀ x ∈ U.Ω, aux_sym_113 W y x = U.aux_sym_198 a x ^ u * g x}
  add_mem' := by
    rintro y y' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    refine ⟨fun x => g x + g' x, aux_lem_9683 hg hg', fun x hx => ?_⟩
    have e : aux_sym_113 W (y + y') x = aux_sym_113 W y x + aux_sym_113 W y' x := by
      simp [aux_sym_113, add_mul, Finset.sum_add_distrib]
    rw [e, h x hx, h' x hx]
    ring
  zero_mem' := ⟨fun _ => 0, of_complex_lem_225 0, fun x _ => by simp [aux_sym_113]⟩
  smul_mem' := by
    rintro t y ⟨g, hg, h⟩
    refine ⟨fun x => t * g x, aux_sym_8660 (of_complex_lem_225 t) hg, fun x hx => ?_⟩
    have e : aux_sym_113 W (t • y) x = t * aux_sym_113 W y x := by simp [aux_sym_113, Finset.mul_sum, mul_assoc]
    rw [e, h x hx]
    ring

private theorem iff_of_complex_lem_37 {n r : ℕ} {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X (n + 1)}
    {W : Fin r → X → ℂ} {a : AuxStruct22 (n + 1)} {u : ℕ} {y : Fin r → ℂ} :
    y ∈ submoduleComplexFinsetDef_3 U W a u ↔ ∃ g, U.aux_sym_8435 g ∧ ∀ x ∈ U.Ω, aux_sym_113 W y x = U.aux_sym_198 a x ^ u * g x :=
  Iff.rfl

private theorem aux_le_lem_2951 {k : ℕ} (hk : 0 < k) (u : ℕ) :
    u ≤ k * ((u + k - 1) / k) ∧ k * ((u + k - 1) / k) < u + k := by
  have h1 := Nat.div_add_mod (u + k - 1) k
  have h2 := Nat.mod_lt (u + k - 1) hk
  generalize k * ((u + k - 1) / k) = t at *
  generalize (u + k - 1) % k = q at *
  omega

private theorem aux_eq_lem_10360 {k u u' : ℕ} (hk : 0 < k) (aux_sym_3024 : u % k = u' % k)
    (hw : (u + k - 1) / k = (u' + k - 1) / k) : u = u' := by
  have hle : ∀ {x y : ℕ}, x % k = y % k → x < y + k → x / k ≤ y / k := by
    intro x y hxy h
    have ex := Nat.div_add_mod x k
    have aux_sym_5223 := Nat.div_add_mod y k
    have hlt : k * (x / k) < k * (y / k + 1) := by
      rw [mul_add, mul_one]
      generalize k * (x / k) = s at *
      generalize k * (y / k) = s' at *
      omega
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left hlt)
  obtain ⟨h1, h2⟩ := aux_le_lem_2951 hk u
  obtain ⟨h_step_48525, h2'⟩ := aux_le_lem_2951 hk u'
  rw [hw] at h1 h2
  have hq : u / k = u' / k := le_antisymm (hle aux_sym_3024 (by omega)) (hle aux_sym_3024.symm (by omega))
  rw [← Nat.div_add_mod u k, ← Nat.div_add_mod u' k, hq, aux_sym_3024]

theorem lin_indep_complex_le_lem (c : AuxNs4497) {n k r : ℕ} {X : Type} [TopologicalSpace X]
    {U : aux_sym_2191 X (n + 1)} {W : Fin r → X → ℂ} {a : AuxStruct22 (n + 1)} (hU : U.mvpolyEvalDef_9) (ha : (U.slice a).Δ ≠ 0)
    (hk : 0 < k) (hW : ∀ i, U.aux_sym_8435 (W i)) (hind : LinearIndependent ℂ (fun i => U.Ω.indicator (W i))) :
    ∃ (N : ℕ) (w u m : Fin N → ℕ) (g : ∀ i, Fin (m i) → X → ℂ) (C : ℝ), Function.Injective w ∧
      (∀ i, u i ≤ k * w i ∧ k * w i < u i + k) ∧ (∀ i j, U.aux_sym_8435 (g i j)) ∧
      (∀ i, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (g i j))) ∧
      (∀ i, ∀ x ∈ U.Ω, ‖U.aux_sym_198 a x‖ ^ (2 * u i) * aux_sym_273 (g i) x ≤ C * aux_sym_273 W x) ∧ r ≤ k * ∑ i, m i := by
  classical
  set A := submoduleComplexFinsetDef_3 U W a
  have hmono : ∀ u, A (u + 1) ≤ A u := by
    rintro u y ⟨g, hg, h⟩
    exact ⟨fun x => U.aux_sym_198 a x * g x, aux_sym_8660 (aux_lem_20523 a) hg, fun x hx => by rw [h x hx]; ring⟩
  have hanti : Antitone A := antitone_nat_of_succ_le hmono
  have aux_sym_6647 : ∀ y : Fin r → ℂ, (∀ x ∈ U.Ω, aux_sym_113 W y x = 0) → y = 0 := by
    intro y hy
    refine funext ((Fintype.linearIndependent_iff.1 hind) y ?_)
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hx : x ∈ U.Ω
    · simpa [Set.indicator_of_mem hx, aux_sym_113] using hy x hx
    · simp [Set.indicator_of_notMem hx]
  obtain ⟨N, hN⟩ : ∃ N, ∀ u, Module.finrank ℂ (A N) ≤ Module.finrank ℂ (A u) := by
    have hex : ∃ m, ∃ u, Module.finrank ℂ (A u) = m := ⟨_, 0, rfl⟩
    obtain ⟨N, h_step_10881⟩ := Nat.find_spec hex
    exact ⟨N, fun u => h_step_10881 ▸ Nat.find_min' hex ⟨u, rfl⟩⟩
  have hbot : A N = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have aux_sym_3246 : ∀ u, y ∈ A u := by
      intro u
      rcases le_total u N with h | h
      · exact hanti h hy
      · rw [Submodule.eq_of_le_of_finrank_le (hanti h) (hN u)]
        exact hy
    rw [Submodule.mem_bot]
    exact aux_sym_6647 y ((c.aux_sym_1557 n X U a (aux_sym_113 W y) hU (of_complex_lem_502 hW y)).2.2 ha fun u => aux_sym_3246 u)
  have hQ : ∀ u, ∃ Q : Submodule ℂ (Fin r → ℂ), Q ≤ A u ∧ Disjoint Q (A (u + 1)) ∧
      Module.finrank ℂ Q + Module.finrank ℂ (A (u + 1)) = Module.finrank ℂ (A u) := by
    intro u
    obtain ⟨Q₀, h_step_38679⟩ := Submodule.exists_isCompl (A (u + 1))
    have hdis : Disjoint (Q₀ ⊓ A u) (A (u + 1)) := Disjoint.mono_left inf_le_left h_step_38679.disjoint.symm
    refine ⟨Q₀ ⊓ A u, inf_le_right, hdis, ?_⟩
    have hsup : Q₀ ⊓ A u ⊔ A (u + 1) = A u := by
      rw [sup_comm, ← sup_inf_assoc_of_le Q₀ (hmono u), h_step_38679.sup_eq_top, top_inf_eq]
    have := Submodule.finrank_sup_add_finrank_inf_eq (Q₀ ⊓ A u) (A (u + 1))
    rw [hsup, hdis.eq_bot, finrank_bot, add_zero] at this
    exact this.symm
  choose Q h_step_12739 h_step_52566 h_step_11533 using hQ
  have hg : ∀ u (j : Fin (Module.finrank ℂ (Q u))), ∃ g, U.aux_sym_8435 g ∧
      ∀ x ∈ U.Ω, aux_sym_113 W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x = U.aux_sym_198 a x ^ u * g x :=
    fun u j => iff_of_complex_lem_37.1 (h_step_12739 u (Module.finBasis ℂ (Q u) j).2)
  choose aux_sym_4045 hgf h_step_54604 using hg
  have h_step_5480 : ∀ u, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (aux_sym_4045 u j)) := by
    intro u
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have hh : ∀ x ∈ (U.slice a).Ω, (fun x => ∑ j, t j * aux_sym_4045 u j x) x = 0 := by
      intro x hx
      have := congr_fun ht x
      simpa [Finset.sum_apply, Set.indicator_of_mem hx] using this
    obtain ⟨g', hg', h_step_29393⟩ := (c.aux_sym_1557 n X U a _ hU
      (of_complex_lem_818 Finset.univ fun j _ => aux_sym_8660 (of_complex_lem_225 (t j)) (hgf u j))).2.1 hh
    set y : Fin r → ℂ := ∑ j, t j • (Module.finBasis ℂ (Q u) j : Fin r → ℂ) with hy
    have hyA : y ∈ A (u + 1) := by
      refine ⟨g', hg', fun x hx => ?_⟩
      have e := h_step_29393 x hx
      rw [hy, sum_of_finset_lem_10]
      simp_rw [h_step_54604 u _ x hx]
      rw [show ∑ j, t j * (U.aux_sym_198 a x ^ u * aux_sym_4045 u j x) = U.aux_sym_198 a x ^ u * ∑ j, t j * aux_sym_4045 u j x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, e]
      ring
    have h_step_49566 : y ∈ Q u := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Module.finBasis ℂ (Q u) j).2
    have hy0 : y = 0 := Submodule.disjoint_def.1 (h_step_52566 u) y h_step_49566 hyA
    have hsum : ∑ j, t j • Module.finBasis ℂ (Q u) j = 0 := by
      apply Subtype.ext
      simpa [hy] using hy0
    exact Fintype.linearIndependent_iff.1 (Module.finBasis ℂ (Q u)).linearIndependent t hsum
  have hbound : ∀ u, ∀ x ∈ U.Ω, ‖U.aux_sym_198 a x‖ ^ (2 * u) * aux_sym_7962.aux_sym_273 (aux_sym_4045 u) x ≤
      (∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2) * aux_sym_7962.aux_sym_273 W x := by
    intro u x hx
    have e : ‖U.aux_sym_198 a x‖ ^ (2 * u) * aux_sym_7962.aux_sym_273 (aux_sym_4045 u) x =
        ∑ j, ‖aux_sym_113 W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x‖ ^ 2 := by
      simp only [aux_sym_7962.aux_sym_273, aux_sym_1914, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_step_54604 u j x hx, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring
    rw [e, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => norm_sum_le_of_complex_lem_14 W _ x
  have h_step_24092 : ∀ M, ∑ u ∈ Finset.range M, Module.finrank ℂ (Q u) + Module.finrank ℂ (A M) = r := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      have htop : A 0 = ⊤ := by
        rw [eq_top_iff]
        intro y _
        exact ⟨aux_sym_113 W y, of_complex_lem_502 hW y, fun x _ => by simp⟩
      rw [htop, finrank_top, Module.finrank_fin_fun]
    | succ M ih => rw [Finset.sum_range_succ, add_assoc, h_step_11533 M, ih]
  have h_step_22641 : ∑ u ∈ Finset.range N, Module.finrank ℂ (Q u) = r := by
    have := h_step_24092 N
    rw [hbot, finrank_bot, add_zero] at this
    exact this
  set mm : ℕ → ℕ := fun u => Module.finrank ℂ (Q u)
  have h_step_23817 : ∑ ρ ∈ Finset.range k, ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u = r := by
    rw [Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_range.2 (Nat.mod_lt u hk))]
    exact h_step_22641
  obtain ⟨ρ, -, hρr⟩ : ∃ ρ ∈ Finset.range k,
      r ≤ k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u := by
    refine Finset.exists_le_of_sum_le (f := fun _ => r)
      (g := fun ρ => k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u)
      (Finset.nonempty_range_iff.2 hk.ne') ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, h_step_23817]
  set T := (Finset.range N).filter (fun u => u % k = ρ)
  set aux_sym_9538 : ℕ → ℝ := fun u => ∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2
  have h_step_46653 : ∀ i : Fin T.card, (T.equivFin.symm i : ℕ) % k = ρ := fun i =>
    (Finset.mem_filter.1 (T.equivFin.symm i).2).2
  refine ⟨T.card, fun i => ((T.equivFin.symm i : ℕ) + k - 1) / k, fun i => T.equivFin.symm i,
    fun i => mm (T.equivFin.symm i), fun i => aux_sym_4045 (T.equivFin.symm i), ∑ u ∈ T, aux_sym_9538 u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' h
    have := aux_eq_lem_10360 hk ((h_step_46653 i).trans (h_step_46653 i').symm) h
    exact T.equivFin.symm.injective (Subtype.ext this)
  · exact fun i => aux_le_lem_2951 hk _
  · exact fun i j => hgf _ j
  · exact fun i => h_step_5480 _
  · intro i x hx
    refine (hbound _ x hx).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact Finset.single_le_sum (f := aux_sym_9538) (fun u _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun i _ => sq_nonneg _) (T.equivFin.symm i).2
    · simp only [aux_sym_7962.aux_sym_273, aux_sym_1914]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · calc r ≤ k * ∑ u ∈ T, mm u := hρr
      _ = k * ∑ i : Fin T.card, mm (T.equivFin.symm i) := by
        rw [Equiv.sum_comp T.equivFin.symm (fun x : T => mm x), Finset.sum_coe_sort T mm]

end aux_sym_5167.aux_sym_7962.aux_sym_116.AuxNs3344.AuxNs4099.AuxNs4083
