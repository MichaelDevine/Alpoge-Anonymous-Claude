module
public import Proofs.WittVector.WittNumberFieldPlace2
public import Proofs.MvPolynomial.MvpolySubmodulePrimeLe6
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq15
public import Proofs.WittVector.WittDerivationMvpolyEq9

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.V.aux_sym_309.AuxNs3557
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.AuxNs2143

section aux_sym_6286
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def auxDef_4545 (m : ℕ) (l : ι) : aux_sym_384 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_eq_lem_18 (m : ℕ) (l : ι) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 = X (auxDef_4545 m l) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem aux_eq_lem_1574 (m : ℕ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) = X (auxDef_4545 m l) ^ p ^ m := by
  rw [aux_sym_2528, aeval_X, coeff_eq_lem_18, Nat.add_sub_cancel]

theorem aux_eq_lem_5212 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * aux_sym_3308 p (auxDef_4545 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, auxDef_4545, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeff_mem_lem_10 (m : ℕ) {κ : Type} (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ aux_sym_8787 p K (m + 1) k r := by
  have hd : aux_sym_377 p (1 : κ → ℝ)
      (Finsupp.single (auxDef_4545 m i) (p ^ m)) = 1 := by
    rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
    exact aux_eq_lem_5212 m 1 i
  have hs : ∀ a ∈ (X (auxDef_4545 m i) ^ p ^ m :
      AuxStruct4 K fun _ : κ => m + 1).support, a = Finsupp.single (auxDef_4545 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (auxDef_4545 m i) ^ p ^ m, Submodule.mem_inf.2 ⟨aux_iff_lem_1923.2 fun a ha => ?_, aux_sym_6919.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (auxDef_4545 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem mvpoly_mem_lem_6 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    aux_sym_2528 p (fun _ : ι => m + 1) K F ∈ submoduleDef_45 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine aux_sym_6919.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := aux_sym_9444.aux_lem_6521
    (f := fun l => auxDef_4545 m l) (e := fun _ => p ^ m)
    (fun l => aux_eq_lem_1574 m l) hb
  have hw : aux_sym_377 p τ (aux_sym_9444.up (fun l => auxDef_4545 m l)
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

theorem witt_eval_mem_of_mvpoly_lem_2 {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k) (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (rename (y q) (map (wittRingHomDef_5 K m) (Rel q))) ∈
      aux_sym_8787 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => m + 1) K (y q l)) (Rel q)) := by
  rw [← witt_eval_of_mvpoly_lem_4, coeff_eq_of_witt_lem_30]
  exact coeff_mem_lem_10 m _ k q hk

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

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem aux_eq_lem_12635 {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem witt_lem_44 {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (aux_sym_3790 p (fun _ : σ => n) K l) = aux_sym_3790 p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (aux_sym_3790 p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aux_sym_3790, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact aux_lem_23598 _ _
  · simp only [aux_sym_3790, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem witt_eval_of_mvpoly_lem {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ) (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aux_eq_lem_12635]
  · funext l
    exact witt_lem_44 n e (y l)
end pull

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

theorem prod_mem_lem_6 {ι' : Type} {M : Submodule K (AuxStruct4 K dep)} (S : Finset ι') (f g : ι' → AuxStruct4 K dep) {c s : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K 1 c) (hg : ∀ i ∈ S, g i ∈ submoduleDef_45 p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * submoduleDef_45 p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * submoduleDef_45 p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hf' : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K 1 c := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ S, g i ∈ submoduleDef_45 p dep K 1 c := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ S, f i - g i ∈ M * submoduleDef_45 p dep K 1 s := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have h_step_2469 : ∏ i ∈ S, g i ∈ submoduleDef_45 p dep K 1 (S.card * c) := by
      have := prod_mem_lem_31 S g (fun _ => c) hg'
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have e : f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i := by ring
    rw [e]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem ?_ ?_
    · refine mem_of_submodule_lem_71 le_rfl ?_ (mem_of_submodule_lem_61 (ih hf' hg' hfg') (hf j (Finset.mem_insert_self j S)))
      push_cast
      linarith
    · refine mem_of_submodule_lem_71 le_rfl ?_ (mem_of_submodule_lem_61 (hfg j (Finset.mem_insert_self j S)) h_step_2469)
      push_cast
      linarith

theorem aux_mem_lem_1730 {M : Submodule K (AuxStruct4 K dep)} {x y : AuxStruct4 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ submoduleDef_45 p dep K 1 c)
    (hy : y ∈ submoduleDef_45 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * submoduleDef_45 p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine aux_le_lem_9650 ?_ (aux_sym_3570 (aux_mem_lem_1507 hx i) (aux_mem_lem_1507 hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

theorem submodule_le_lem_18 {M : Submodule K (AuxStruct4 K dep)} {y : AuxStruct4 K dep} {s t : ℝ} (hy : y ∈ M * submoduleDef_45 p dep K 1 s) :
    Submodule.span K {y} * submoduleDef_45 p dep K 1 t ≤ M * submoduleDef_45 p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mem_of_submodule_lem_61 hy hb)

theorem prod_eq_lem_8 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → AuxStruct4 K dep) (j : ι') (y : AuxStruct4 K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  have h1 : ∀ y' : AuxStruct4 K dep,
      ∏ i, g i * Function.update z j y' i = g j * y' * ∏ i ∈ Finset.univ.erase j, g i * z i := by
    intro y'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1 y, h1 1]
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

end aux_sym_5167.V.aux_sym_309.AuxNs3557
