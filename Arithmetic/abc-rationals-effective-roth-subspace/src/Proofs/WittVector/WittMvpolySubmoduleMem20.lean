import Proofs.WittVector.WittMvpolySubmodule80
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe17
import Proofs.WittVector.WittNumberFieldPlace18
import Proofs.WittVector.WittMvpolyRingHom30
import Proofs.Prime.PrimeMod15

noncomputable section

namespace aux_sym_4781.aux_sym_5681.aux_sym_309

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_8528

section aux_sym_6286
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem mvpoly_mem_lem_6 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    aux_sym_2528 p (fun _ : ι => m + 1) K F ∈ submoduleDef_45 p _ K τ (t₀ * F.totalDegree) :=
  aux_sym_4781.aux_sym_6479.mvpoly_mem_lem_6 m F τ t₀ ht hτ

theorem aux_mem_lem_2213 (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) ∈ submoduleDef_45 p _ K τ (τ l) := by
  simpa using mvpoly_mem_lem_6 (p := p) (K := K) m (X l) τ (τ l) hl
    fun l' hl' => by rw [vars_X, Finset.mem_singleton] at hl'; rw [hl']

end aux_sym_6286

section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittRingHomDef_8 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_33 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittRingHomDef_8 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem witt_eval_of_mvpoly_lem_9 {ι γ : Type} (m : ℕ) (y : γ → ι)
    (P : MvPolynomial γ (WittVector p K)) :
    wittRingHomDef_8 (AuxStruct4 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => m + 1) K (y l)) P) =
      aux_sym_2528 p (fun _ : ι => m + 1) K (rename y (map (wittRingHomDef_8 K m) P)) := by
  have h : (wittRingHomDef_8 (AuxStruct4 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aux_sym_3790 p (fun _ : ι => m + 1) K (y l)) =
      (aux_sym_2528 p (fun _ : ι => m + 1) K).toRingHom.comp
        ((rename y).toRingHom.comp (map (wittRingHomDef_8 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, coeff_eq_of_witt_lem_33,
        WittVector.map_coeff, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, aux_sym_2528,
        aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', coeff_eq_of_witt_lem_33, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, aux_sym_2528, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

end frobenius

section aux_sym_10970
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prod_mem_lem_31 {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → AuxStruct4 K dep)
    (b : ι' → ℝ) (h : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (b i)) :
    ∏ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1488 (p := p) (dep := dep) (K := K) (ω := ω) le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact aux_sym_3570 (h j (Finset.mem_insert_self j S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem aux_mem_lem_1730 {M : Submodule K (AuxStruct4 K dep)} {x y : AuxStruct4 K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ submoduleDef_45 p dep K 1 c) (hy : y ∈ submoduleDef_45 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
    x ^ E - y ^ E ∈ M * submoduleDef_45 p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ submoduleDef_45 p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine aux_le_lem_3956 ?_ (aux_sym_3570 (aux_mem_lem_1507 hx i) (aux_mem_lem_1507 hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem prod_mem_lem_6 {ι' : Type} {M : Submodule K (AuxStruct4 K dep)} (S : Finset ι')
    (f g : ι' → AuxStruct4 K dep) {c s : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K 1 c)
    (hg : ∀ i ∈ S, g i ∈ submoduleDef_45 p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * submoduleDef_45 p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * submoduleDef_45 p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have h_step_2469 : ∏ i ∈ S, g i ∈ submoduleDef_45 p dep K 1 (S.card * c) := by
      have := prod_mem_lem_31 S g (fun _ => c) fun i hi => hg i (Finset.mem_insert_of_mem hi)
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    rw [show f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i by ring]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem (mem_of_submodule_lem_81 le_rfl ?_ (mem_of_submodule_lem_10
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (hf j (Finset.mem_insert_self j S))))
      (mem_of_submodule_lem_81 le_rfl ?_
        (mem_of_submodule_lem_10 (hfg j (Finset.mem_insert_self j S)) h_step_2469)) <;>
      · push_cast
        linarith

theorem submodule_le_lem_18 {M : Submodule K (AuxStruct4 K dep)} {y : AuxStruct4 K dep} {s t : ℝ}
    (hy : y ∈ M * submoduleDef_45 p dep K 1 s) :
    Submodule.span K {y} * submoduleDef_45 p dep K 1 t ≤ M * submoduleDef_45 p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mem_of_submodule_lem_10 hy hb)

private theorem card_prod_mem_of_submodule_lem_3 {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (AuxStruct4 K dep)) (N Z : Submodule K (AuxStruct4 K dep)) (g : ι' → AuxStruct4 K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ submoduleDef_45 p dep K 1 c₁) (hg : ∀ i, g i ∈ submoduleDef_45 p dep K 1 c₂)
    (aux_sym_5944 : ∀ q : ι' → AuxStruct4 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → AuxStruct4 K dep, (∀ i, z i ∈ submoduleDef_45 p dep K 1 c₁) →
      (∀ i ∈ S, z i ∈ (V i ⊔ N) * submoduleDef_45 p dep K 1 c) → (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈
        (Z ⊔ N) * submoduleDef_45 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  classical
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    exact mem_of_submodule_lem_17 (by simpa using hA)
      (Submodule.mem_sup_left (aux_sym_5944 z fun i => hz i (Finset.notMem_empty i)))
  | insert j S hj ih =>
    intro z hz₁ h_step_3067 hzV
    let aux_sym_5108 : AuxStruct4 K dep → AuxStruct4 K dep := fun y => ∏ i, g i * Function.update z j y i
    have h_step_12352 : ∀ y, aux_sym_5108 y = y * aux_sym_5108 1 := by
      have h : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
          ∏ i ∈ Finset.univ.erase j, g i * z i := fun w =>
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      intro y
      simp only [aux_sym_5108, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, h]
      ring
    have hφ : aux_sym_5108 1 ∈ submoduleDef_45 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := prod_mem_lem_31 Finset.univ (fun i => g i * Function.update z j 1 i)
        (fun _ => c₂ + c₁) fun i _ => aux_sym_3570 (hg i) (by
          rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact aux_mem_lem_1488 hc₁
          · rw [Function.update_of_ne hij]; exact hz₁ i)
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]; push_cast; ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have hz : ∏ i, g i * z i = z j * aux_sym_5108 1 := by
      rw [← h_step_12352]; simp only [aux_sym_5108, Function.update_eq_self]
    rw [hz]
    refine Submodule.mul_induction_on (C := fun y => y * aux_sym_5108 1 ∈
        (Z ⊔ N) * submoduleDef_45 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
      (h_step_3067 j (Finset.mem_insert_self j S)) (fun v aux_sym_6589 b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 aux_sym_6589
      have h1 : v₁ * aux_sym_5108 1 ∈
          (Z ⊔ N) * submoduleDef_45 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
        rw [← h_step_12352]
        refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hV i hv₁
          · rw [Function.update_of_ne hij]; exact hz₁ i
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
          exact h_step_3067 i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hv₁
          · rw [Function.update_of_ne hij]
            exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
      have h2 : n₁ * aux_sym_5108 1 ∈ (Z ⊔ N) * submoduleDef_45 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
        mem_of_submodule_lem_81 le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
      rw [show (v₁ + n₁) * b * aux_sym_5108 1 = v₁ * aux_sym_5108 1 * b + n₁ * aux_sym_5108 1 * b by ring]
      refine add_mem (mem_of_submodule_lem_81 le_rfl ?_ (mem_of_submodule_lem_10 h1 hb))
        (mem_of_submodule_lem_81 le_rfl ?_ (mem_of_submodule_lem_10 h2 hb)) <;>
        rw [hcard] <;> linarith
    · rw [add_mul]
      exact add_mem hx hy

theorem card_prod_mem_of_submodule_lem_2 {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (AuxStruct4 K dep)) (N Z : Submodule K (AuxStruct4 K dep)) (g z : ι' → AuxStruct4 K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ submoduleDef_45 p dep K 1 c₁) (hg : ∀ i, g i ∈ submoduleDef_45 p dep K 1 c₂)
    (aux_sym_5944 : ∀ q : ι' → AuxStruct4 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * submoduleDef_45 p dep K 1 c) (hz₁ : ∀ i, z i ∈ submoduleDef_45 p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * submoduleDef_45 p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := card_prod_mem_of_submodule_lem_3 V N Z g hc hc₁ hc₂ hV hg aux_sym_5944 Finset.univ z hz₁
    (fun i _ => hz i) (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  exact mem_of_submodule_lem_81 le_rfl (le_of_eq (by ring)) h

end aux_sym_10970

section h_step_1834
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem of_witt_mvpoly_lem_10 {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    coeffDef_10 p K (m + 1) (β := β) den =
      aux_sym_2528 p _ K (rename Sum.inl (map (wittRingHomDef_8 K m) den)) := by
  rw [← witt_eval_of_mvpoly_lem_9 m Sum.inl den, coeff_eq_of_witt_lem_33, coeffDef_10, wittMvpolyRingHomDef,
    MvPolynomial.algebraMap_eq, Nat.add_sub_cancel, coe_eval₂Hom]

omit [Fact p.Prime] [CharP K p] in
theorem aux_lem_9284 {α β : Type} (n : ℕ) (a : α) :
    coeffDef_7 p K n (β := β) a = aux_sym_2528 p _ K (X (.inl a)) := by
  rw [coeffDef_7, aux_sym_2528, aeval_X]

end h_step_1834

theorem mvpoly_le_of_ring_hom_lem_4 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

end aux_sym_4781.aux_sym_5681.aux_sym_309
