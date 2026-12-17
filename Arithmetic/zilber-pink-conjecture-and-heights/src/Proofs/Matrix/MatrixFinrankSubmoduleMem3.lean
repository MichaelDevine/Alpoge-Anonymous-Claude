import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet119

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H.AuxNs3264

open Finset

noncomputable section

variable {n : ℕ} (τ : ℂ → Fin n → ℂ) (aux_sym_4990 : Finset ℂ) (x : ℂ → Fin 8 → ℤ)

theorem aux_lem_27281 {D E : ℕ} {S' : Finset (Fin n)} (β : Fin 8 → ℕ)
    (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) (a : Fin n → ℕ) (ha : ∀ k, k ∉ S' → a k = 0)
    (hE : ∀ k, a k ≤ E) : (fun u : aux_sym_4990 => mono τ x β a (u : ℂ)) ∈ submoduleComplexFinsetDef τ aux_sym_4990 x D E S' :=
  Submodule.subset_span ⟨β, hβ, a, ha, hE, rfl⟩

theorem mem_of_complex_finset_lem_6 {D E D' E' : ℕ} {S' : Finset (Fin n)} {f : aux_sym_4990 → ℂ}
    (h : f ∈ submoduleComplexFinsetDef τ aux_sym_4990 x D E S') (hD : D = D') (hE : E = E') : f ∈ submoduleComplexFinsetDef τ aux_sym_4990 x D' E' S' :=
  hD ▸ hE ▸ h

theorem aux_lem_6056 (β β' : Fin 8 → ℕ) (a a' : Fin n → ℕ) (u : ℂ) :
    mono τ x β a u * mono τ x β' a' u = mono τ x (β + β') (a + a') u := by
  simp only [mono, aux_decl_790, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem mem_of_complex_finset_lem_5 {D E D' E' : ℕ} {S' : Finset (Fin n)} {f g : aux_sym_4990 → ℂ}
    (hf : f ∈ submoduleComplexFinsetDef τ aux_sym_4990 x D E S') (hg : g ∈ submoduleComplexFinsetDef τ aux_sym_4990 x D' E' S') :
    f * g ∈ submoduleComplexFinsetDef τ aux_sym_4990 x (D + D') (E + E') S' := by
  have key : submoduleComplexFinsetDef τ aux_sym_4990 x D E S' * submoduleComplexFinsetDef τ aux_sym_4990 x D' E' S' ≤ submoduleComplexFinsetDef τ aux_sym_4990 x (D + D') (E + E') S' := by
    unfold submoduleComplexFinsetDef
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.2
    rintro _ ⟨f, ⟨β, hβ, a, ha, h_step_52434, rfl⟩, g, ⟨β', hβ', a', ha', h_step_17948, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨β + β', ?_, a + a', ?_, ?_, ?_⟩
    · rw [Finset.Nat.mem_antidiagonalTuple] at hβ hβ' ⊢
      simp [Finset.sum_add_distrib, hβ, hβ']
    · intro k hk
      simp [ha k hk, ha' k hk]
    · intro k
      exact Nat.add_le_add (h_step_52434 k) (h_step_17948 k)
    · funext u
      exact aux_lem_6056 τ x β β' a a' u
  exact key (Submodule.mul_mem_mul hf hg)

theorem aux_lem_523 {S' : Finset (Fin n)} : (1 : aux_sym_4990 → ℂ) ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 0 0 S' := by
  have h := aux_lem_27281 τ aux_sym_4990 x (S' := S') (D := 0) (E := 0) (0 : Fin 8 → ℕ) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => le_refl _)
  convert h using 1
  funext u
  simp [mono, aux_decl_790]

theorem aux_lem_26 {S' : Finset (Fin n)} {p : aux_sym_4990 → ℂ} (hp : p ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 1 S') (m : ℕ) :
    p ^ m ∈ submoduleComplexFinsetDef τ aux_sym_4990 x m m S' := by
  induction m with
  | zero => simpa using aux_lem_523 τ aux_sym_4990 x
  | succ m ih =>
    rw [pow_succ]
    exact mem_of_complex_finset_lem_5 τ aux_sym_4990 x ih hp

theorem aux_sym_6316 {E : ℕ} {S' : Finset (Fin n)} (j : Fin 8) :
    (fun u : aux_sym_4990 => ((x u j : ℤ) : ℂ)) ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 E S' := by
  have h := aux_lem_27281 τ aux_sym_4990 x (S' := S') (D := 1) (E := E) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => Nat.zero_le _)
  convert h using 1
  funext u
  simp [mono, aux_decl_790, Pi.single_apply]

theorem aux_mem_lem_1173 {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n) (hk : k ∈ S') :
    (fun u : aux_sym_4990 => ((x u j : ℤ) : ℂ) * τ u k) ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 1 S' := by
  have h := aux_lem_27281 τ aux_sym_4990 x (S' := S') (D := 1) (E := 1) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) (Pi.single k 1)
    (fun l hl => by
      have : l ≠ k := fun h => hl (h ▸ hk)
      simp [this])
    (fun l => by
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl])
  convert h using 1
  funext u
  simp [mono, aux_decl_790, Pi.single_apply]

theorem complex_mem_of_finset_lem_3 {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n)
    (hk : k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ aux_sym_4990, τ u k = w) :
    (fun u : aux_sym_4990 => ((x u j : ℤ) : ℂ) * τ u k) ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 1 S' := by
  rcases hk with hk | ⟨w, hw⟩
  · exact aux_mem_lem_1173 τ aux_sym_4990 x j k hk
  · have h := Submodule.smul_mem _ w (aux_sym_6316 τ aux_sym_4990 x (E := 1) (S' := S') j)
    convert h using 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hw u u.2, mul_comm]

theorem aux_eq_lem_12215 (β : Fin 8 → ℕ) (a : Fin n → ℕ) (v : Fin n) (u : ℂ) :
    mono τ x β a u = mono τ x β (Function.update a v 0) u * τ u v ^ (a v) := by
  unfold mono
  rw [Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ a k),
    Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ Function.update a v 0 k)]
  have h : ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ Function.update a v 0 k =
      ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ a k := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (by simpa using hk)]
  rw [h]
  simp only [Function.update_self, pow_zero, one_mul]
  ring

theorem aux_eq_lem_15877 {S' : Finset (Fin n)} (v : Fin n) {p p' p'' : aux_sym_4990 → ℂ}
    (hp : p ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 1 S') (hp' : p' ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 1 S') (hp'' : p'' ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 1 S')
    (hrel : ∀ u : aux_sym_4990, p u * τ u v ^ 2 = p' u * τ u v + p'' u) (m : ℕ) :
    ∃ A ∈ submoduleComplexFinsetDef τ aux_sym_4990 x m m S', ∃ B ∈ submoduleComplexFinsetDef τ aux_sym_4990 x m m S',
      ∀ u : aux_sym_4990, p u ^ m * τ u v ^ m = A u + B u * τ u v := by
  induction m with
  | zero =>
    refine ⟨1, aux_lem_523 τ aux_sym_4990 x, 0, Submodule.zero_mem _, fun u => ?_⟩
    simp
  | succ m ih =>
    obtain ⟨A, hA, B, hB, hAB⟩ := ih
    refine ⟨B * p'', mem_of_complex_finset_lem_5 τ aux_sym_4990 x hB hp'', A * p + B * p',
      Submodule.add_mem _ (mem_of_complex_finset_lem_5 τ aux_sym_4990 x hA hp) (mem_of_complex_finset_lem_5 τ aux_sym_4990 x hB hp'), fun u => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply]
    linear_combination (p u * τ u v) * hAB u + B u * hrel u

theorem finrank_complex_le_of_submodule_lem_2 (V W : Submodule ℂ (aux_sym_4990 → ℂ)) (c aux_sym_4658 : aux_sym_4990 → ℂ) (hc : ∀ u, c u ≠ 0)
    (h : V.map (LinearMap.mulLeft ℂ c) ≤ W ⊔ W.map (LinearMap.mulLeft ℂ aux_sym_4658)) :
    Module.finrank ℂ V ≤ 2 * Module.finrank ℂ W := by
  have hinj : Function.Injective (LinearMap.mulLeft ℂ c) := by
    intro f g hfg
    funext u
    have := congrFun hfg u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply] at this
    exact mul_left_cancel₀ (hc u) this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj V)]
  calc Module.finrank ℂ (V.map (LinearMap.mulLeft ℂ c))
      ≤ Module.finrank ℂ ↥(W ⊔ W.map (LinearMap.mulLeft ℂ aux_sym_4658)) := Submodule.finrank_mono h
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ aux_sym_4658)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ W :=
        Nat.add_le_add_left (Submodule.finrank_map_le _ _) _
    _ = 2 * Module.finrank ℂ W := by ring

theorem finrank_submodule_le_of_finset_lem {ι : Type} [DecidableEq ι] (s : Finset ι) (N : ι → Submodule ℂ (aux_sym_4990 → ℂ)) :
    ∀ V : Submodule ℂ (aux_sym_4990 → ℂ), V ≤ ⨆ i ∈ s, N i →
      Module.finrank ℂ V ≤ ∑ i ∈ s, Module.finrank ℂ (N i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro V hV
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, le_bot_iff] at hV
    subst hV
    simp
  | insert a s ha ih =>
    intro V hV
    rw [Finset.iSup_insert] at hV
    rw [Finset.sum_insert ha]
    calc Module.finrank ℂ V ≤ Module.finrank ℂ ↥(N a ⊔ ⨆ i ∈ s, N i) := Submodule.finrank_mono hV
      _ ≤ Module.finrank ℂ (N a) + Module.finrank ℂ ↥(⨆ i ∈ s, N i) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ _ := Nat.add_le_add_left (ih _ le_rfl) _

theorem finrank_complex_le_of_finset_lem (D E : ℕ) (S' : Finset (Fin n)) :
    Module.finrank ℂ (submoduleComplexFinsetDef τ aux_sym_4990 x D E S') ≤
      (E + 1) ^ S'.card * Module.finrank ℂ (submoduleComplexFinsetDef τ aux_sym_4990 x D 0 ∅) := by
  classical
  let A : Finset (Fin n → ℕ) :=
    Fintype.piFinset (fun k => if k ∈ S' then Finset.range (E + 1) else {0})
  let N : (Fin n → ℕ) → Submodule ℂ (aux_sym_4990 → ℂ) := fun a =>
    (submoduleComplexFinsetDef τ aux_sym_4990 x D 0 ∅).map (LinearMap.mulLeft ℂ (fun u : aux_sym_4990 => ∏ k, τ u k ^ a k))
  have hle : submoduleComplexFinsetDef τ aux_sym_4990 x D E S' ≤ ⨆ a ∈ A, N a := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, hβ, a, ha, h_step_52434, rfl⟩
    have h_step_43564 : a ∈ A := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases hk : k ∈ S'
      · simp only [hk, if_true, Finset.mem_range]
        exact Nat.lt_succ_of_le (h_step_52434 k)
      · simp only [hk, if_false, Finset.mem_singleton]
        exact ha k hk
    refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem h_step_43564 ?_)
    refine ⟨fun u : aux_sym_4990 => mono τ x β 0 (u : ℂ),
      aux_lem_27281 τ aux_sym_4990 x β hβ 0 (fun _ _ => rfl) (fun _ => le_refl _), ?_⟩
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, mono, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, mul_one]
    ring
  calc Module.finrank ℂ (submoduleComplexFinsetDef τ aux_sym_4990 x D E S') ≤ ∑ a ∈ A, Module.finrank ℂ (N a) :=
        finrank_submodule_le_of_finset_lem aux_sym_4990 A N _ hle
    _ ≤ ∑ _a ∈ A, Module.finrank ℂ (submoduleComplexFinsetDef τ aux_sym_4990 x D 0 ∅) :=
        Finset.sum_le_sum (fun a _ => Submodule.finrank_map_le _ _)
    _ = A.card * Module.finrank ℂ (submoduleComplexFinsetDef τ aux_sym_4990 x D 0 ∅) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (E + 1) ^ S'.card * Module.finrank ℂ (submoduleComplexFinsetDef τ aux_sym_4990 x D 0 ∅) := by
        congr 1
        rw [Fintype.card_piFinset]
        have hc : ∀ k, (if k ∈ S' then Finset.range (E + 1) else ({0} : Finset ℕ)).card =
            if k ∈ S' then E + 1 else 1 := by
          intro k
          split_ifs <;> simp
        simp only [hc]
        rw [Fintype.prod_ite_mem, Finset.prod_const]

theorem aux_lem_11381 (a b : ℤ) (t : ℂ) (ht : 0 < t.im) (h : (a : ℂ) * t + b = 0) : a = 0 ∧ b = 0 := by
  have aux_sym_6739 : (a : ℝ) * t.im = 0 := by simpa using congrArg Complex.im h
  have ha : a = 0 := by
    rcases mul_eq_zero.1 aux_sym_6739 with h1 | h1
    · exact_mod_cast h1
    · linarith
  subst ha
  refine ⟨rfl, ?_⟩
  simpa using h

end

end aux_sym_1422.H.AuxNs3264

namespace aux_sym_1422.H

open aux_sym_1422.H.AuxNs3264

theorem aux_lem_2646 : finrankComplexFinsetDef_4 := by
  intro n τ aux_sym_4990 x S' v D E hq
  obtain ⟨p, p', p'', hp, hp', hp'', aux_sym_8036, hrel⟩ := hq
  refine finrank_complex_le_of_submodule_lem_2 aux_sym_4990 _ (submoduleComplexFinsetDef τ aux_sym_4990 x (D + E) (2 * E) S') (p ^ E) (fun u : aux_sym_4990 => τ u v)
    (fun u => pow_ne_zero _ (aux_sym_8036 u)) ?_
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨β, hβ, a, ha, h_step_52434, rfl⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := aux_eq_lem_15877 τ aux_sym_4990 x v hp hp' hp'' hrel (a v)
  have hm : a v ≤ E := h_step_52434 v
  set g' : aux_sym_4990 → ℂ := fun u => mono τ x β (Function.update a v 0) (u : ℂ) with hg'
  have h_step_9082 : g' ∈ submoduleComplexFinsetDef τ aux_sym_4990 x D E S' := by
    refine aux_lem_27281 τ aux_sym_4990 x β hβ _ (fun k hk => ?_) (fun k => ?_)
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]
        exact ha k (by simp [hkv, hk])
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]; exact h_step_52434 k
  have h_step_43532 := aux_lem_26 τ aux_sym_4990 x hp (E - a v)
  have h1 : g' * p ^ (E - a v) * A ∈ submoduleComplexFinsetDef τ aux_sym_4990 x (D + E) (2 * E) S' :=
    mem_of_complex_finset_lem_6 τ aux_sym_4990 x (mem_of_complex_finset_lem_5 τ aux_sym_4990 x (mem_of_complex_finset_lem_5 τ aux_sym_4990 x h_step_9082 h_step_43532) hA) (by omega) (by omega)
  have h2 : g' * p ^ (E - a v) * B ∈ submoduleComplexFinsetDef τ aux_sym_4990 x (D + E) (2 * E) S' :=
    mem_of_complex_finset_lem_6 τ aux_sym_4990 x (mem_of_complex_finset_lem_5 τ aux_sym_4990 x (mem_of_complex_finset_lem_5 τ aux_sym_4990 x h_step_9082 h_step_43532) hB) (by omega) (by omega)
  have heq : (LinearMap.mulLeft ℂ (p ^ E)) (fun u : aux_sym_4990 => mono τ x β a (u : ℂ)) =
      g' * p ^ (E - a v) * A + (LinearMap.mulLeft ℂ (fun u : aux_sym_4990 => τ u v)) (g' * p ^ (E - a v) * B) := by
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, hg']
    rw [aux_eq_lem_12215 τ x β a v]
    have aux_sym_5406 : p u ^ E = p u ^ (E - a v) * p u ^ a v := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [aux_sym_5406]
    linear_combination (mono τ x β (Function.update a v 0) (u : ℂ) * p u ^ (E - a v)) * hAB u
  rw [SetLike.mem_coe, Submodule.mem_comap, heq]
  exact Submodule.add_mem_sup h1 (Submodule.mem_map_of_mem h2)

theorem aux_lem_14793 : complexFinsetDef_10 := by
  intro n τ aux_sym_4990 x s i k v S' aux_sym_6589 aux_sym_6739 hrel aux_sym_9897 hk hi
  have aux_sym_6188 : ∀ a b : Fin 2, (fun u : aux_sym_4990 => ((matrixDef_264 s (x u) a b : ℤ) : ℂ)) ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 1 S' :=
    fun a b => aux_sym_6316 τ aux_sym_4990 x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩
  have h_step_35551 : ∀ (a b : Fin 2) (w : Fin n), (w ∈ S' ∨ ∃ c : ℂ, ∀ u ∈ aux_sym_4990, τ u w = c) →
      (fun u : aux_sym_4990 => ((matrixDef_264 s (x u) a b : ℤ) : ℂ) * τ u w) ∈ submoduleComplexFinsetDef τ aux_sym_4990 x 1 1 S' :=
    fun a b w hw => complex_mem_of_finset_lem_3 τ aux_sym_4990 x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩ w hw
  by_cases hik : i = k
  ·
    subst hik
    have h_step_41242 : v = i := by rcases aux_sym_6589 with h | h <;> exact h
    subst h_step_41242
    refine ⟨fun u : aux_sym_4990 => ((matrixDef_264 s (x u) 1 0 : ℤ) : ℂ),
      fun u : aux_sym_4990 => ((matrixDef_264 s (x u) 0 0 : ℤ) : ℂ) - ((matrixDef_264 s (x u) 1 1 : ℤ) : ℂ),
      fun u : aux_sym_4990 => ((matrixDef_264 s (x u) 0 1 : ℤ) : ℂ), aux_sym_6188 1 0, Submodule.sub_mem _ (aux_sym_6188 0 0) (aux_sym_6188 1 1),
      aux_sym_6188 0 1, ?_, ?_⟩
    · intro u h0
      have hr := (hrel u u.2).2
      have h_step_51736 : ((matrixDef_264 s (x u) 1 0 : ℤ) : ℂ) = 0 := h0
      have hc : matrixDef_264 s (x u) 1 0 = 0 := by exact_mod_cast h_step_51736
      rw [h_step_51736] at hr
      have h' : ((matrixDef_264 s (x u) 0 0 - matrixDef_264 s (x u) 1 1 : ℤ) : ℂ) * τ u v + ((matrixDef_264 s (x u) 0 1 : ℤ) : ℂ) = 0 := by
        push_cast
        linear_combination hr
      obtain ⟨aux_sym_5150, hb⟩ := aux_lem_11381 _ _ _ (aux_sym_6739 u u.2).1 h'
      apply aux_sym_9897 rfl u u.2
      refine ⟨matrixDef_264 s (x u) 0 0, ?_⟩
      rw [Matrix.scalar_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hc, hb]
      omega
    · intro u
      have hr := (hrel u u.2).2
      simp only
      linear_combination -hr
  · rcases aux_sym_6589 with rfl | rfl
    ·
      have h_step_48542 := hi hik rfl
      refine ⟨(fun u : aux_sym_4990 => ((matrixDef_264 s (x u) 0 0 : ℤ) : ℂ)) - (fun u : aux_sym_4990 => ((matrixDef_264 s (x u) 1 0 : ℤ) : ℂ) * τ u k),
        (fun u : aux_sym_4990 => ((matrixDef_264 s (x u) 1 1 : ℤ) : ℂ) * τ u k) - (fun u : aux_sym_4990 => ((matrixDef_264 s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.sub_mem _ (aux_sym_6188 0 0) (h_step_35551 1 0 k h_step_48542),
        Submodule.sub_mem _ (h_step_35551 1 1 k h_step_48542) (aux_sym_6188 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.sub_apply] at h0
        have h' : ((-matrixDef_264 s (x u) 1 0 : ℤ) : ℂ) * τ u k + ((matrixDef_264 s (x u) 0 0 : ℤ) : ℂ) = 0 := by
          push_cast
          linear_combination h0
        obtain ⟨hc, ha⟩ := aux_lem_11381 _ _ _ (aux_sym_6739 u u.2).2 h'
        have aux_sym_6395 := (hrel u u.2).1
        rw [Matrix.det_fin_two] at aux_sym_6395
        have hc' : matrixDef_264 s (x u) 1 0 = 0 := by omega
        rw [ha, hc'] at aux_sym_6395
        simp at aux_sym_6395
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.sub_apply, Pi.zero_apply, add_zero]
        linear_combination τ u v * hr
    ·
      have hic := hk hik rfl
      refine ⟨(fun u : aux_sym_4990 => ((matrixDef_264 s (x u) 1 0 : ℤ) : ℂ) * τ u i) + (fun u : aux_sym_4990 => ((matrixDef_264 s (x u) 1 1 : ℤ) : ℂ)),
        (fun u : aux_sym_4990 => ((matrixDef_264 s (x u) 0 0 : ℤ) : ℂ) * τ u i) + (fun u : aux_sym_4990 => ((matrixDef_264 s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.add_mem _ (h_step_35551 1 0 i hic) (aux_sym_6188 1 1),
        Submodule.add_mem _ (h_step_35551 0 0 i hic) (aux_sym_6188 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.add_apply] at h0
        obtain ⟨hc, hd⟩ := aux_lem_11381 _ _ _ (aux_sym_6739 u u.2).1 h0
        have aux_sym_6395 := (hrel u u.2).1
        rw [Matrix.det_fin_two, hc, hd] at aux_sym_6395
        simp at aux_sym_6395
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.add_apply, Pi.zero_apply, add_zero]
        linear_combination -(τ u v) * hr

end aux_sym_1422.H
