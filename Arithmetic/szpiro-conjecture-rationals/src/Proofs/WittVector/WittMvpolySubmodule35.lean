module
public import Proofs.WittVector.WittMvpolyMatrix6
public import Proofs.MvPolynomial.MvpolySubmodulePrimeLe6
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309 aux_sym_5167.aux_sym_10678.AuxNs2143

namespace AuxNs3023

section aux_sym_6286
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def auxDef_8091 (m : ℕ) (l : ι) : aux_sym_384 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_eq_lem_18 (m : ℕ) (l : ι) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 = X (auxDef_8091 m l) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem aux_eq_lem_1574 (m : ℕ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) = X (auxDef_8091 m l) ^ p ^ m := by
  rw [aux_sym_2528, aeval_X, coeff_eq_lem_18, Nat.add_sub_cancel]
  try rfl

theorem aux_eq_lem_5212 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * aux_sym_3308 p (auxDef_8091 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, auxDef_8091, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem mvpoly_mem_lem_6 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    aux_sym_2528 p (fun _ : ι => m + 1) K F ∈ submoduleDef_45 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine aux_sym_6919.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := aux_sym_9444.aux_lem_6521
    (f := fun l => (auxDef_8091 m l)) (e := fun _ => p ^ m)
    (fun l => aux_eq_lem_1574 m l) hb
  have hw : aux_sym_377 p τ (aux_sym_9444.up (fun l => (auxDef_8091 m l))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    aux_sym_9444.finsupp_eq_lem_128 (fun l => aux_eq_lem_5212 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end aux_sym_6286

section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittRingHomDef_5 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_30 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittRingHomDef_5 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem witt_eval_of_mvpoly_lem_4 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittRingHomDef_5 (AuxStruct4 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => m + 1) K (y l)) P) =
      aux_sym_2528 p (fun _ : ι => m + 1) K (rename y (map (wittRingHomDef_5 K m) P)) := by
  have h : (wittRingHomDef_5 (AuxStruct4 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aux_sym_3790 p (fun _ : ι => m + 1) K (y l)) =
      (aux_sym_2528 p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (wittRingHomDef_5 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, coeff_eq_of_witt_lem_30, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, aux_sym_2528, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', coeff_eq_of_witt_lem_30, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, aux_sym_2528, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem of_witt_mvpoly_lem_10 {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    aux_sym_5221 p K (m + 1) (β := β) den = aux_sym_2528 p _ K (rename Sum.inl (map (wittRingHomDef_5 K m) den)) := by
  rw [← witt_eval_of_mvpoly_lem_4 m Sum.inl den, coeff_eq_of_witt_lem_30, aux_sym_5221, wittMvpolyRingHomDef, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem aux_lem_9284 {α β : Type} (n : ℕ) (a : α) : coeffDef_24 p K n (β := β) a = aux_sym_2528 p _ K (X (.inl a)) := by
  rw [coeffDef_24, aux_sym_2528, aeval_X]

theorem mvpoly_le_of_ring_hom_lem_4 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem aux_mem_lem_2213 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) ∈ submoduleDef_45 p _ K τ (τ l) := by
  have h := mvpoly_mem_lem_6 (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius


section aux_sym_10970
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prod_mem_lem_31 {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → AuxStruct4 K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (b i)) : ∏ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact aux_mem_lem_2416 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact aux_sym_3570 (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem aux_mem_lem_1730 {M : Submodule K (AuxStruct4 K dep)} {x y : AuxStruct4 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ submoduleDef_45 p dep K 1 c)
    (hy : y ∈ submoduleDef_45 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * submoduleDef_45 p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ submoduleDef_45 p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine aux_le_lem_9650 ?_ (aux_sym_3570 (aux_mem_lem_1507 hx i) (aux_mem_lem_1507 hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem prod_eq_lem_8 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → AuxStruct4 K dep) (j : ι') (y : AuxStruct4 K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Function.update_self, Function.update_self]
  have h_step_12352 : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
      ∏ i ∈ Finset.univ.erase j, g i * z i :=
    fun w => Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h_step_12352, h_step_12352]
  ring

theorem card_prod_mem_of_submodule_lem_3 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (AuxStruct4 K dep))
    (N Z : Submodule K (AuxStruct4 K dep)) (g : ι' → AuxStruct4 K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ submoduleDef_45 p dep K 1 c₁) (hg : ∀ i, g i ∈ submoduleDef_45 p dep K 1 c₂)
    (aux_sym_5944 : ∀ q : ι' → AuxStruct4 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → AuxStruct4 K dep, (∀ i, z i ∈ submoduleDef_45 p dep K 1 c₁) → (∀ i ∈ S, z i ∈ (V i ⊔ N) * submoduleDef_45 p dep K 1 c) →
      (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈ (Z ⊔ N) * submoduleDef_45 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    refine mem_of_submodule_lem_53 (by simpa using hA) (Submodule.mem_sup_left (aux_sym_5944 z fun i => hz i ?_))
    exact Finset.notMem_empty i
  | insert j S hj ih =>
    intro z hz₁ h_step_3067 hzV
    have hφ : ∏ i, g i * Function.update z j 1 i ∈ submoduleDef_45 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := prod_mem_lem_31 Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
        refine aux_sym_3570 (hg i) ?_
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact aux_mem_lem_2416 hc₁
        · rw [Function.update_of_ne hij]
          exact hz₁ i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rwa [add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have key : z j * ∏ i, g i * Function.update z j 1 i ∈
        (Z ⊔ N) * submoduleDef_45 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)) := by
      refine Submodule.mul_induction_on (C := fun y => y * ∏ i, g i * Function.update z j 1 i ∈
          (Z ⊔ N) * submoduleDef_45 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
        (h_step_3067 j (Finset.mem_insert_self j S)) (fun v aux_sym_6589 b hb => ?_) (fun x y hx hy => ?_)
      · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 aux_sym_6589
        have e : (v₁ + n₁) * b * ∏ i, g i * Function.update z j 1 i =
            (v₁ * ∏ i, g i * Function.update z j 1 i) * b + (n₁ * ∏ i, g i * Function.update z j 1 i) * b := by
          ring
        rw [e]
        refine add_mem ?_ ?_
        · have h1 : v₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * submoduleDef_45 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
            rw [← prod_eq_lem_8]
            refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hV i hv₁
              · rw [Function.update_of_ne hij]
                exact hz₁ i
            · have hij : i ≠ j := fun h => hj (h ▸ hi)
              rw [Function.update_of_ne hij]
              exact h_step_3067 i (Finset.mem_insert_of_mem hi)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hv₁
              · rw [Function.update_of_ne hij]
                exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
          refine mem_of_submodule_lem_71 le_rfl ?_ (mem_of_submodule_lem_61 h1 hb)
          rw [hcard]
          linarith
        · have h2 : n₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * submoduleDef_45 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
            mem_of_submodule_lem_71 le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
          refine mem_of_submodule_lem_71 le_rfl ?_ (mem_of_submodule_lem_61 h2 hb)
          rw [hcard]
          linarith
      · rw [add_mul]
        exact add_mem hx hy
    have e : ∏ i, g i * z i = z j * ∏ i, g i * Function.update z j 1 i := by
      rw [← prod_eq_lem_8, Function.update_eq_self]
    rw [e]
    exact key

theorem card_prod_mem_of_submodule_lem_2 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (AuxStruct4 K dep))
    (N Z : Submodule K (AuxStruct4 K dep)) (g z : ι' → AuxStruct4 K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ submoduleDef_45 p dep K 1 c₁) (hg : ∀ i, g i ∈ submoduleDef_45 p dep K 1 c₂)
    (aux_sym_5944 : ∀ q : ι' → AuxStruct4 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * submoduleDef_45 p dep K 1 c) (hz₁ : ∀ i, z i ∈ submoduleDef_45 p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * submoduleDef_45 p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := card_prod_mem_of_submodule_lem_3 V N Z g hc hc₁ hc₂ hV hg aux_sym_5944 Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine mem_of_submodule_lem_71 le_rfl (le_of_eq ?_) h
  ring
end aux_sym_10970


end AuxNs3023

open AuxNs3023 in
theorem aux_lem_5581 : auxDef_9278 := by
  intro aux_sym_6476 aux_sym_6286 d N n k a a' κ E hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _
    den num e u mon τ γ' t γ G hden hτ h_step_12634 h_step_29846 => ?_⟩
  have hc : ((d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 : ℕ) : ℝ) ≤ k' :=
    Nat.cast_le.2 hk'
  push_cast at hc
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_4308 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h_step_29946 : (0 : ℝ) ≤ E * N := by positivity
  have h_step_55740 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
  have h_step_39699 : (0 : ℝ) ≤ a' * κ := by positivity
  have hbound : ∀ x : ℝ, x ≤ 2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ →
      (d : ℝ) * x ≤ d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_left hx aux_sym_6653]
  have aux_sym_6640 : 1 ≤ k' := le_trans (Nat.le_add_left 1 _) hk'
  have h_step_3248 : k ≤ k' := le_trans (by omega) hk'
  have hb := aux_sym_6286 p K α β σ μ (m + 1) d k' a E den num e u mon (Nat.succ_pos m) aux_sym_6640
  have pf := fun i : Fin d => (aux_sym_6476 p K (m + 1)).2.2.2.1 (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))
    fun x y hxy => Sum.inl_injective (Prod.ext_iff.1 hxy).1
  choose 𝒳 h_step_6856 h_step_2296 h_step_22763 h aux_sym_8602 hhom h_step_26537 using h_step_12634
  have h_step_49432 : ∀ i : Fin d, ∀ x ∈ aux_sym_8787 p K (m + 1) k (rel p K (m + 1) (den i) (num i)) * submoduleDef_45 p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i)) x ∈
        aux_sym_8787 p K (m + 1) k' (wittMvpolyEvalDef_2 p K (m + 1) den num e u a E mon) * submoduleDef_45 p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul] at h1
    have hdl : (submoduleDef_45 p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))).toLinearMap ≤ submoduleDef_45 p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul ((hb i).2.2.2 k h_step_3248 ha) (hdl hb')) h1
  have h_step_21989 : ∀ i : Fin d, ∀ x ∈ (𝒳 i ⊔ aux_sym_8787 p K (m + 1) k (rel p K (m + 1) (den i) (num i))) * submoduleDef_45 p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i)) x ∈
        ((𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))).toLinearMap ⊔
          aux_sym_8787 p K (m + 1) k' (wittMvpolyEvalDef_2 p K (m + 1) den num e u a E mon)) * submoduleDef_45 p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul, Submodule.map_sup] at h1
    have hdl : (submoduleDef_45 p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))).toLinearMap ≤ submoduleDef_45 p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul (sup_le_sup le_rfl ((hb i).2.2.2 k h_step_3248) ha) (hdl hb')) h1
  have h_step_14206 : ∀ i : Fin d, wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K (m + 1) den i =
      aux_sym_2528 p _ K (rename (fun l => ((.inl (.inl l) : auxDef_117 α β μ), i)) (map (wittRingHomDef_5 K m) (den i))) := by
    intro i
    rw [← witt_eval_of_mvpoly_lem_4, wittMvpolyCoeffDef_4, Nat.add_sub_cancel]
    rfl
  have h_step_50996 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))
      (aux_sym_5221 p K (m + 1) (β := β) (den i)) = wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K (m + 1) den i := by
    intro i
    rw [of_witt_mvpoly_lem_10, (pf i).2.2.2.1, rename_rename, h_step_14206]
    rfl
  have h_step_15864 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))
      (coeffDef_24 p K (m + 1) (β := β) u) = aux_sym_2528 p _ K (X ((.inl (.inl u) : auxDef_117 α β μ), i)) := by
    intro i
    rw [aux_lem_9284, (pf i).2.2.2.1, rename_X]
  have aux_sym_10127 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))
      (aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) (h i))) = mvpolyDef_312 (β := β) (μ := μ) p K (m + 1) e (h i) i := by
    intro i
    rw [(pf i).2.2.2.1, rename_rename]
    rfl
  have h_step_24205 : ∀ l : auxDef_117 α β μ × Fin d, aux_sym_2528 p (fun _ : auxDef_117 α β μ × Fin d => m + 1) K (X l) ∈
      submoduleDef_45 p _ K 1 1 := fun l => aux_mem_lem_2213 m 1 l zero_le_one
  have hδ : ∀ i : Fin d, wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K (m + 1) den i ∈ submoduleDef_45 p _ K 1 N := by
    intro i
    rw [h_step_14206]
    refine aux_le_lem_9650 ?_ (mvpoly_mem_lem_6 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((mvpoly_le_of_ring_hom_lem_4 _ _).trans (hden i))
  have hf : ∀ i : Fin d, mvpolyDef_312 (β := β) (μ := μ) p K (m + 1) e (h i) i ∈ submoduleDef_45 p _ K 1 κ := by
    intro i
    refine aux_le_lem_9650 ?_ (mvpoly_mem_lem_6 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((hhom i).totalDegree_le)
  have hcong : ∀ (i : Fin d), ∀ q ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))).toLinearMap,
      auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q ∈
        (Submodule.span K {auxDef_7583 (β := β) (μ := μ) p K (m + 1) 2 i} ⊔
          aux_sym_8787 p K (m + 1) k' (wittMvpolyEvalDef_2 p K (m + 1) den num e u a E mon)) *
          submoduleDef_45 p _ K 1 (2 * E * (N + 1) + a + E + k : ℝ) := by
    intro i q hq
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hq
    obtain ⟨B, hB, h_step_16276⟩ := h_step_22763 i Q hQ
    have h_step_16924 := h_step_49432 i _ h_step_16276
    rw [map_mul, map_pow, map_sub, map_mul, map_pow, h_step_50996, h_step_15864] at h_step_16924
    have hq' := (pf i).1 1 k Q (h_step_6856 i hQ)
    have hB' := (pf i).1 1 k B hB
    have hg : auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ∈ submoduleDef_45 p _ K 1 (N + 1 : ℝ) :=
      aux_le_lem_9650 (by linarith) (h_step_24205 _)
    have h_step_42960 : auxDef_7583 (β := β) (μ := μ) p K (m + 1) 0 i * wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K (m + 1) den i ∈
        submoduleDef_45 p _ K 1 (N + 1 : ℝ) := aux_le_lem_9650 (le_of_eq (by ring)) (aux_sym_3570 (h_step_24205 _) (hδ i))
    have h1 := aux_mem_lem_1730 (by linarith) hg h_step_42960 (hb i).1 E
    have hU := (hb i).2.1
    have e1 : auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E *
          pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i)) Q =
        auxDef_7583 (β := β) (μ := μ) p K (m + 1) 2 i *
            pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i)) B +
          ((auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
              (auxDef_7583 (β := β) (μ := μ) p K (m + 1) 0 i * wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i)) Q +
            wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K (m + 1) den i ^ E *
                (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i)) Q -
                  aux_sym_2528 p _ K (X ((.inl (.inl u) : auxDef_117 α β μ), i)) ^ a *
                    pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i)) B) *
              auxDef_7583 (β := β) (μ := μ) p K (m + 1) 0 i ^ E +
            -(auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
                (auxDef_7583 (β := β) (μ := μ) p K (m + 1) 0 i * wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              (aux_sym_2528 p _ K (X ((.inl (.inl u) : auxDef_117 α β μ), i)) ^ a *
                pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i)) B) +
            -(auxDef_7583 (β := β) (μ := μ) p K (m + 1) 2 i -
                aux_sym_2528 p _ K (X ((.inl (.inl u) : auxDef_117 α β μ), i)) ^ a *
                  auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i)) B) := by
      ring
    rw [AlgHom.toLinearMap_apply, e1]
    refine add_mem (mem_of_submodule_lem_71 le_sup_left (by linarith)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hB')) (mem_of_submodule_lem_71 le_sup_right le_rfl ?_)
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact mem_of_submodule_lem_71 le_rfl (by linarith) (mem_of_submodule_lem_61 h1 hq')
    · exact mem_of_submodule_lem_71 le_rfl (by linarith) (mem_of_submodule_lem_61 h_step_16924 (aux_mem_lem_1507 (h_step_24205 _) E))
    · exact mem_of_submodule_lem_71 le_rfl (by linarith)
        (mem_of_submodule_lem_61 (neg_mem h1) (aux_sym_3570 (aux_mem_lem_1507 (h_step_24205 _) a) hB'))
    · exact mem_of_submodule_lem_71 le_rfl (by linarith)
        (mem_of_submodule_lem_61 (mem_of_submodule_lem_53 le_rfl (neg_mem hU)) hB')
  have aux_sym_5944 : ∀ q : Fin d → AuxNs536 K (m + 1) (auxDef_117 α β μ × Fin d), (∀ i, q i ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))).toLinearMap) →
      ∏ i, auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        aux_sym_8607 p K (m + 1) k' den num e u a E mon τ γ G 1 := by
    intro q hq
    have h_step_51432 : ∀ i, q i ∈ submoduleDef_45 p _ K 1 k := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 1 k Q (h_step_6856 i hQ)
    have h_step_31389 : ∀ i, q i ∈ submoduleDef_45 p _ K (fun l : auxDef_117 α β μ × Fin d => τ l.1) γ' := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 _ γ' Q (h_step_2296 i hQ)
    have h1 : ∏ i, auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈ submoduleDef_45 p _ K 1 k' := by
      have := prod_mem_lem_31 Finset.univ (fun i => auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * 1 + k : ℝ)) fun i _ => aux_sym_3570 (aux_mem_lem_1507 (h_step_24205 _) E) (h_step_51432 i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact aux_le_lem_9650 (by linarith [hbound (E * 1 + k) (by linarith)]) this
    have h2 : ∏ i, auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        submoduleDef_45 p _ K (fun l : auxDef_117 α β μ × Fin d => τ l.1) (γ 0) := by
      have := prod_mem_lem_31 Finset.univ (fun i => auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * τ (.inr (.inl 1)) + γ' : ℝ)) fun i _ => aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2213 m
          (fun l : auxDef_117 α β μ × Fin d => τ l.1) ((.inr (.inl 1) : auxDef_117 α β μ), i) (hτ _).1) E) (h_step_31389 i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      refine aux_le_lem_9650 ?_ this
      linarith [h_step_29846, show (d : ℝ) * (E * τ (.inr (.inl 1)) + γ') = d * (γ' + E * τ (.inr (.inl 1))) by ring]
    have hZ' : ∀ q' : Fin d → AuxNs536 K (m + 1) (auxDef_117 α β μ × Fin d),
        (∀ i, q' i ∈ Submodule.span K {auxDef_7583 (β := β) (μ := μ) p K (m + 1) 2 i}) →
        ∏ i, (fun _ => (1 : AuxNs536 K (m + 1) (auxDef_117 α β μ × Fin d))) i * q' i ∈
          Submodule.span K {∏ i, auxDef_7583 (β := β) (μ := μ) p K (m + 1) 2 i} := by
      intro q' hq'
      choose c hc' using fun i => Submodule.mem_span_singleton.1 (hq' i)
      refine Submodule.mem_span_singleton.2 ⟨∏ i, c i, ?_⟩
      simp only [one_mul, ← hc', smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    have h3 := card_prod_mem_of_submodule_lem_2 (fun i => Submodule.span K {auxDef_7583 (β := β) (μ := μ) p K (m + 1) 2 i})
      (aux_sym_8787 p K (m + 1) k' (wittMvpolyEvalDef_2 p K (m + 1) den num e u a E mon))
      (Submodule.span K {∏ i, auxDef_7583 (β := β) (μ := μ) p K (m + 1) 2 i}) (fun _ => 1)
      (fun i => auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
      (c := 2 * E * (N + 1) + a + E + k) (c₁ := E + k + 1) (c₂ := 0) (by linarith) (by linarith) le_rfl
      (fun i => (Submodule.span_singleton_le_iff_mem _ _).2 (aux_le_lem_9650 (by linarith) (h_step_24205 _)))
      (fun _ => aux_mem_lem_2416 le_rfl) hZ' (fun i => hcong i (q i) (hq i))
      (fun i => aux_le_lem_9650 (by linarith) (aux_sym_3570 (aux_mem_lem_1507 (h_step_24205 _) E) (h_step_51432 i)))
    simp only [one_mul, Fintype.card_fin] at h3
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simp only [aux_sym_195, ite_true, pow_one]
    exact mem_of_submodule_lem_71 le_sup_left
      (by linarith [hbound (2 * E * (N + 1) + a + E + k + (E + k + 1) + 0) (by linarith)]) h3
  have h_step_16529 := card_prod_mem_of_submodule_lem_2
    (fun i => (𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))).toLinearMap)
    (aux_sym_8787 p K (m + 1) k' (wittMvpolyEvalDef_2 p K (m + 1) den num e u a E mon))
    (aux_sym_8607 p K (m + 1) k' den num e u a E mon τ γ G 1)
    (fun i => auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E)
    (fun i => wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K (m + 1) den i ^ E *
      mvpolyDef_312 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a')
    (c := k) (c₁ := E * N + a' * κ + k) (c₂ := E) aux_sym_6142 (by positivity) h_step_4308
    (fun i => by
      rintro _ ⟨Q, hQ, rfl⟩
      exact aux_le_lem_9650 (by linarith) ((pf i).1 1 k Q (h_step_6856 i hQ)))
    (fun i => aux_le_lem_9650 (le_of_eq (mul_one _)) (aux_mem_lem_1507 (h_step_24205 _) E)) aux_sym_5944
    (fun i => by
      have := h_step_21989 i _ (h_step_26537 i)
      rwa [map_mul, map_pow, map_pow, h_step_50996, aux_sym_10127] at this)
    (fun i => aux_le_lem_9650 (by linarith) (aux_sym_3570 (aux_mem_lem_1507 (hδ i) E) (aux_mem_lem_1507 (hf i) a')))
  refine ⟨h, fun i => ⟨aux_sym_8602 i, hhom i⟩, ?_⟩
  have heq : wittMvpolyProdDef (β := β) (μ := μ) p K (m + 1) den E *
      ∏ i, mvpolyDef_312 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' =
      ∏ i, auxDef_7583 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * (wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K (m + 1) den i ^ E *
        mvpolyDef_312 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a') := by
    rw [wittMvpolyProdDef, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [heq]
  rw [Fintype.card_fin] at h_step_16529
  refine mem_of_submodule_lem_71 le_rfl ?_ h_step_16529
  push_cast
  linarith [hbound (k + (E * N + a' * κ + k) + E) (by linarith)]

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
