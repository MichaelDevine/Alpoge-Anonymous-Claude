import Mathlib
import Proofs.MatrixLinear.HProd94

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H.MatrixLinearNs1294

open Finset

noncomputable section

variable {n : ℕ} (τ : ℂ → Fin n → ℂ) (MatrixLinearNs1282 : Finset ℂ) (x : ℂ → Fin 8 → ℤ)

theorem matrix_linear_eventually_of_ideal_lem {D E : ℕ} {S' : Finset (Fin n)} (β : Fin 8 → ℕ)
    (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) (a : Fin n → ℕ) (ha : ∀ k, k ∉ S' → a k = 0)
    (hE : ∀ k, a k ≤ E) : (fun u : MatrixLinearNs1282 => mono τ x β a (u : ℂ)) ∈ submoduleDef_58 τ MatrixLinearNs1282 x D E S' :=
  Submodule.subset_span ⟨β, hβ, a, ha, hE, rfl⟩

theorem matrix_linear_mem_lem_1020 {D E D' E' : ℕ} {S' : Finset (Fin n)} {f : MatrixLinearNs1282 → ℂ}
    (h : f ∈ submoduleDef_58 τ MatrixLinearNs1282 x D E S') (hD : D = D') (hE : E = E') : f ∈ submoduleDef_58 τ MatrixLinearNs1282 x D' E' S' :=
  hD ▸ hE ▸ h

theorem matrix_linear_eq_lem_2530 (β β' : Fin 8 → ℕ) (a a' : Fin n → ℕ) (u : ℂ) :
    mono τ x β a u * mono τ x β' a' u = mono τ x (β + β') (a + a') u := by
  simp only [mono, prodDef_94, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem matrix_linear_mem_lem_938 {D E D' E' : ℕ} {S' : Finset (Fin n)} {f g : MatrixLinearNs1282 → ℂ}
    (hf : f ∈ submoduleDef_58 τ MatrixLinearNs1282 x D E S') (hg : g ∈ submoduleDef_58 τ MatrixLinearNs1282 x D' E' S') :
    f * g ∈ submoduleDef_58 τ MatrixLinearNs1282 x (D + D') (E + E') S' := by
  have key : submoduleDef_58 τ MatrixLinearNs1282 x D E S' * submoduleDef_58 τ MatrixLinearNs1282 x D' E' S' ≤ submoduleDef_58 τ MatrixLinearNs1282 x (D + D') (E + E') S' := by
    unfold submoduleDef_58
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.2
    rintro _ ⟨f, ⟨β, hβ, a, ha, h_mem_hyp_4078, rfl⟩, g, ⟨β', hβ', a', ha', h_le_hyp_4996, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨β + β', ?_, a + a', ?_, ?_, ?_⟩
    · rw [Finset.Nat.mem_antidiagonalTuple] at hβ hβ' ⊢
      simp [Finset.sum_add_distrib, hβ, hβ']
    · intro k hk
      simp [ha k hk, ha' k hk]
    · intro k
      exact Nat.add_le_add (h_mem_hyp_4078 k) (h_le_hyp_4996 k)
    · funext u
      exact matrix_linear_eq_lem_2530 τ x β β' a a' u
  exact key (Submodule.mul_mem_mul hf hg)

theorem matrix_zmod_mem_lem {S' : Finset (Fin n)} : (1 : MatrixLinearNs1282 → ℂ) ∈ submoduleDef_58 τ MatrixLinearNs1282 x 0 0 S' := by
  have h := matrix_linear_eventually_of_ideal_lem τ MatrixLinearNs1282 x (S' := S') (D := 0) (E := 0) (0 : Fin 8 → ℕ) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => le_refl _)
  convert h using 1
  funext u
  simp [mono, prodDef_94]

theorem witt_subspace_mem_of_witt_lem {S' : Finset (Fin n)} {p : MatrixLinearNs1282 → ℂ} (hp : p ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 1 S') (m : ℕ) :
    p ^ m ∈ submoduleDef_58 τ MatrixLinearNs1282 x m m S' := by
  induction m with
  | zero => simpa using matrix_zmod_mem_lem τ MatrixLinearNs1282 x
  | succ m ih =>
    rw [pow_succ]
    exact matrix_linear_mem_lem_938 τ MatrixLinearNs1282 x ih hp

theorem matrix_linear_mem_lem_1556 {E : ℕ} {S' : Finset (Fin n)} (j : Fin 8) :
    (fun u : MatrixLinearNs1282 => ((x u j : ℤ) : ℂ)) ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 E S' := by
  have h := matrix_linear_eventually_of_ideal_lem τ MatrixLinearNs1282 x (S' := S') (D := 1) (E := E) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => Nat.zero_le _)
  convert h using 1
  funext u
  simp [mono, prodDef_94, Pi.single_apply]

theorem matrix_linear_mem_lem_1170 {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n) (hk : k ∈ S') :
    (fun u : MatrixLinearNs1282 => ((x u j : ℤ) : ℂ) * τ u k) ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 1 S' := by
  have h := matrix_linear_eventually_of_ideal_lem τ MatrixLinearNs1282 x (S' := S') (D := 1) (E := 1) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) (Pi.single k 1)
    (fun l hl => by
      have : l ≠ k := fun h => hl (h ▸ hk)
      simp [this])
    (fun l => by
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl])
  convert h using 1
  funext u
  simp [mono, prodDef_94, Pi.single_apply]

theorem matrix_linear_mem_lem_2542 {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n)
    (hk : k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ MatrixLinearNs1282, τ u k = w) :
    (fun u : MatrixLinearNs1282 => ((x u j : ℤ) : ℂ) * τ u k) ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 1 S' := by
  rcases hk with hk | ⟨w, hw⟩
  · exact matrix_linear_mem_lem_1170 τ MatrixLinearNs1282 x j k hk
  · have h := Submodule.smul_mem _ w (matrix_linear_mem_lem_1556 τ MatrixLinearNs1282 x (E := 1) (S' := S') j)
    convert h using 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hw u u.2, mul_comm]

theorem abs_lt_lem_388 (β : Fin 8 → ℕ) (a : Fin n → ℕ) (v : Fin n) (u : ℂ) :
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

theorem matrix_linear_eq_lem_13414 {S' : Finset (Fin n)} (v : Fin n) {p p' p'' : MatrixLinearNs1282 → ℂ}
    (hp : p ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 1 S') (hp' : p' ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 1 S') (hp'' : p'' ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 1 S')
    (hrel : ∀ u : MatrixLinearNs1282, p u * τ u v ^ 2 = p' u * τ u v + p'' u) (m : ℕ) :
    ∃ A ∈ submoduleDef_58 τ MatrixLinearNs1282 x m m S', ∃ B ∈ submoduleDef_58 τ MatrixLinearNs1282 x m m S',
      ∀ u : MatrixLinearNs1282, p u ^ m * τ u v ^ m = A u + B u * τ u v := by
  induction m with
  | zero =>
    refine ⟨1, matrix_zmod_mem_lem τ MatrixLinearNs1282 x, 0, Submodule.zero_mem _, fun u => ?_⟩
    simp
  | succ m ih =>
    obtain ⟨A, hA, B, hB, hAB⟩ := ih
    refine ⟨B * p'', matrix_linear_mem_lem_938 τ MatrixLinearNs1282 x hB hp'', A * p + B * p',
      Submodule.add_mem _ (matrix_linear_mem_lem_938 τ MatrixLinearNs1282 x hA hp) (matrix_linear_mem_lem_938 τ MatrixLinearNs1282 x hB hp'), fun u => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply]
    linear_combination (p u * τ u v) * hAB u + B u * hrel u

theorem finrank_le_of_submodule_lem_18 (V W : Submodule ℂ (MatrixLinearNs1282 → ℂ)) (c val_le_lem_110 : MatrixLinearNs1282 → ℂ) (hc : ∀ u, c u ≠ 0)
    (h : V.map (LinearMap.mulLeft ℂ c) ≤ W ⊔ W.map (LinearMap.mulLeft ℂ val_le_lem_110)) :
    Module.finrank ℂ V ≤ 2 * Module.finrank ℂ W := by
  have hinj : Function.Injective (LinearMap.mulLeft ℂ c) := by
    intro f g hfg
    funext u
    have := congrFun hfg u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply] at this
    exact mul_left_cancel₀ (hc u) this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj V)]
  calc Module.finrank ℂ (V.map (LinearMap.mulLeft ℂ c))
      ≤ Module.finrank ℂ ↥(W ⊔ W.map (LinearMap.mulLeft ℂ val_le_lem_110)) := Submodule.finrank_mono h
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ val_le_lem_110)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ W :=
        Nat.add_le_add_left (Submodule.finrank_map_le _ _) _
    _ = 2 * Module.finrank ℂ W := by ring

theorem finrank_submodule_sum_le_lem {ι : Type} [DecidableEq ι] (s : Finset ι) (N : ι → Submodule ℂ (MatrixLinearNs1282 → ℂ)) :
    ∀ V : Submodule ℂ (MatrixLinearNs1282 → ℂ), V ≤ ⨆ i ∈ s, N i →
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

theorem finrank_card_le_lem_46 (D E : ℕ) (S' : Finset (Fin n)) :
    Module.finrank ℂ (submoduleDef_58 τ MatrixLinearNs1282 x D E S') ≤
      (E + 1) ^ S'.card * Module.finrank ℂ (submoduleDef_58 τ MatrixLinearNs1282 x D 0 ∅) := by
  classical
  let A : Finset (Fin n → ℕ) :=
    Fintype.piFinset (fun k => if k ∈ S' then Finset.range (E + 1) else {0})
  let N : (Fin n → ℕ) → Submodule ℂ (MatrixLinearNs1282 → ℂ) := fun a =>
    (submoduleDef_58 τ MatrixLinearNs1282 x D 0 ∅).map (LinearMap.mulLeft ℂ (fun u : MatrixLinearNs1282 => ∏ k, τ u k ^ a k))
  have hle : submoduleDef_58 τ MatrixLinearNs1282 x D E S' ≤ ⨆ a ∈ A, N a := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, hβ, a, ha, h_mem_hyp_4078, rfl⟩
    have h_le_hyp_12114 : a ∈ A := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases hk : k ∈ S'
      · simp only [hk, if_true, Finset.mem_range]
        exact Nat.lt_succ_of_le (h_mem_hyp_4078 k)
      · simp only [hk, if_false, Finset.mem_singleton]
        exact ha k hk
    refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem h_le_hyp_12114 ?_)
    refine ⟨fun u : MatrixLinearNs1282 => mono τ x β 0 (u : ℂ),
      matrix_linear_eventually_of_ideal_lem τ MatrixLinearNs1282 x β hβ 0 (fun _ _ => rfl) (fun _ => le_refl _), ?_⟩
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, mono, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, mul_one]
    ring
  calc Module.finrank ℂ (submoduleDef_58 τ MatrixLinearNs1282 x D E S') ≤ ∑ a ∈ A, Module.finrank ℂ (N a) :=
        finrank_submodule_sum_le_lem MatrixLinearNs1282 A N _ hle
    _ ≤ ∑ _a ∈ A, Module.finrank ℂ (submoduleDef_58 τ MatrixLinearNs1282 x D 0 ∅) :=
        Finset.sum_le_sum (fun a _ => Submodule.finrank_map_le _ _)
    _ = A.card * Module.finrank ℂ (submoduleDef_58 τ MatrixLinearNs1282 x D 0 ∅) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (E + 1) ^ S'.card * Module.finrank ℂ (submoduleDef_58 τ MatrixLinearNs1282 x D 0 ∅) := by
        congr 1
        rw [Fintype.card_piFinset]
        have hc : ∀ k, (if k ∈ S' then Finset.range (E + 1) else ({0} : Finset ℕ)).card =
            if k ∈ S' then E + 1 else 1 := by
          intro k
          split_ifs <;> simp
        simp only [hc]
        rw [Fintype.prod_ite_mem, Finset.prod_const]

theorem schemes_curves_eq_zero_of_submodule_lem (a b : ℤ) (t : ℂ) (ht : 0 < t.im) (h : (a : ℂ) * t + b = 0) : a = 0 ∧ b = 0 := by
  have core_arithmetic_eq_of_has_deriv_lem : (a : ℝ) * t.im = 0 := by simpa using congrArg Complex.im h
  have ha : a = 0 := by
    rcases mul_eq_zero.1 core_arithmetic_eq_of_has_deriv_lem with h1 | h1
    · exact_mod_cast h1
    · linarith
  subst ha
  refine ⟨rfl, ?_⟩
  simpa using h

end

end PolynomialRingsNs360.H.MatrixLinearNs1294

namespace PolynomialRingsNs360.H

open PolynomialRingsNs360.H.MatrixLinearNs1294

theorem matrix_linear_eq_lem_1094 : IsFinrankLePred62 := by
  intro n τ MatrixLinearNs1282 x S' v D E hq
  obtain ⟨p, p', p'', hp, hp', hp'', coeff_ne_zero_of_val_lem, hrel⟩ := hq
  refine finrank_le_of_submodule_lem_18 MatrixLinearNs1282 _ (submoduleDef_58 τ MatrixLinearNs1282 x (D + E) (2 * E) S') (p ^ E) (fun u : MatrixLinearNs1282 => τ u v)
    (fun u => pow_ne_zero _ (coeff_ne_zero_of_val_lem u)) ?_
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨β, hβ, a, ha, h_mem_hyp_4078, rfl⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := matrix_linear_eq_lem_13414 τ MatrixLinearNs1282 x v hp hp' hp'' hrel (a v)
  have hm : a v ≤ E := h_mem_hyp_4078 v
  set g' : MatrixLinearNs1282 → ℂ := fun u => mono τ x β (Function.update a v 0) (u : ℂ) with hg'
  have h_mem_hyp_730 : g' ∈ submoduleDef_58 τ MatrixLinearNs1282 x D E S' := by
    refine matrix_linear_eventually_of_ideal_lem τ MatrixLinearNs1282 x β hβ _ (fun k hk => ?_) (fun k => ?_)
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]
        exact ha k (by simp [hkv, hk])
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]; exact h_mem_hyp_4078 k
  have h_step_hyp_49208 := witt_subspace_mem_of_witt_lem τ MatrixLinearNs1282 x hp (E - a v)
  have h1 : g' * p ^ (E - a v) * A ∈ submoduleDef_58 τ MatrixLinearNs1282 x (D + E) (2 * E) S' :=
    matrix_linear_mem_lem_1020 τ MatrixLinearNs1282 x (matrix_linear_mem_lem_938 τ MatrixLinearNs1282 x (matrix_linear_mem_lem_938 τ MatrixLinearNs1282 x h_mem_hyp_730 h_step_hyp_49208) hA) (by omega) (by omega)
  have h2 : g' * p ^ (E - a v) * B ∈ submoduleDef_58 τ MatrixLinearNs1282 x (D + E) (2 * E) S' :=
    matrix_linear_mem_lem_1020 τ MatrixLinearNs1282 x (matrix_linear_mem_lem_938 τ MatrixLinearNs1282 x (matrix_linear_mem_lem_938 τ MatrixLinearNs1282 x h_mem_hyp_730 h_step_hyp_49208) hB) (by omega) (by omega)
  have heq : (LinearMap.mulLeft ℂ (p ^ E)) (fun u : MatrixLinearNs1282 => mono τ x β a (u : ℂ)) =
      g' * p ^ (E - a v) * A + (LinearMap.mulLeft ℂ (fun u : MatrixLinearNs1282 => τ u v)) (g' * p ^ (E - a v) * B) := by
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, hg']
    rw [abs_lt_lem_388 τ x β a v]
    have deriv_coeff_nat_deg_le_lem_6 : p u ^ E = p u ^ (E - a v) * p u ^ a v := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [deriv_coeff_nat_deg_le_lem_6]
    linear_combination (mono τ x β (Function.update a v 0) (u : ℂ) * p u ^ (E - a v)) * hAB u
  rw [SetLike.mem_coe, Submodule.mem_comap, heq]
  exact Submodule.add_mem_sup h1 (Submodule.mem_map_of_mem h2)

theorem matrix_linear_mem_lem_1214 : IsMatrixLinearExistsPred386 := by
  intro n τ MatrixLinearNs1282 x s i k v S' core_arithmetic_eq_lem_15176 core_arithmetic_eq_of_has_deriv_lem hrel mvpoly_poly_supp_mem_lem_114 hk hi
  have artinGaloisDef_934 : ∀ a b : Fin 2, (fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) a b : ℤ) : ℂ)) ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 1 S' :=
    fun a b => matrix_linear_mem_lem_1556 τ MatrixLinearNs1282 x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩
  have h_step_hyp_40270 : ∀ (a b : Fin 2) (w : Fin n), (w ∈ S' ∨ ∃ c : ℂ, ∀ u ∈ MatrixLinearNs1282, τ u w = c) →
      (fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) a b : ℤ) : ℂ) * τ u w) ∈ submoduleDef_58 τ MatrixLinearNs1282 x 1 1 S' :=
    fun a b w hw => matrix_linear_mem_lem_2542 τ MatrixLinearNs1282 x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩ w hw
  by_cases hik : i = k
  ·
    subst hik
    have h_eq_hyp_7176 : v = i := by rcases core_arithmetic_eq_lem_15176 with h | h <;> exact h
    subst h_eq_hyp_7176
    refine ⟨fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) 1 0 : ℤ) : ℂ),
      fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) 0 0 : ℤ) : ℂ) - ((matrixDef_700 s (x u) 1 1 : ℤ) : ℂ),
      fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) 0 1 : ℤ) : ℂ), artinGaloisDef_934 1 0, Submodule.sub_mem _ (artinGaloisDef_934 0 0) (artinGaloisDef_934 1 1),
      artinGaloisDef_934 0 1, ?_, ?_⟩
    · intro u h0
      have hr := (hrel u u.2).2
      have h_deriv_hyp_28 : ((matrixDef_700 s (x u) 1 0 : ℤ) : ℂ) = 0 := h0
      have hc : matrixDef_700 s (x u) 1 0 = 0 := by exact_mod_cast h_deriv_hyp_28
      rw [h_deriv_hyp_28] at hr
      have h' : ((matrixDef_700 s (x u) 0 0 - matrixDef_700 s (x u) 1 1 : ℤ) : ℂ) * τ u v + ((matrixDef_700 s (x u) 0 1 : ℤ) : ℂ) = 0 := by
        push_cast
        linear_combination hr
      obtain ⟨matrix_det_le_of_cont_lem, hb⟩ := schemes_curves_eq_zero_of_submodule_lem _ _ _ (core_arithmetic_eq_of_has_deriv_lem u u.2).1 h'
      apply mvpoly_poly_supp_mem_lem_114 rfl u u.2
      refine ⟨matrixDef_700 s (x u) 0 0, ?_⟩
      rw [Matrix.scalar_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hc, hb]
      omega
    · intro u
      have hr := (hrel u u.2).2
      simp only
      linear_combination -hr
  · rcases core_arithmetic_eq_lem_15176 with rfl | rfl
    ·
      have h_cont_hyp_248 := hi hik rfl
      refine ⟨(fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) 0 0 : ℤ) : ℂ)) - (fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) 1 0 : ℤ) : ℂ) * τ u k),
        (fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) 1 1 : ℤ) : ℂ) * τ u k) - (fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.sub_mem _ (artinGaloisDef_934 0 0) (h_step_hyp_40270 1 0 k h_cont_hyp_248),
        Submodule.sub_mem _ (h_step_hyp_40270 1 1 k h_cont_hyp_248) (artinGaloisDef_934 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.sub_apply] at h0
        have h' : ((-matrixDef_700 s (x u) 1 0 : ℤ) : ℂ) * τ u k + ((matrixDef_700 s (x u) 0 0 : ℤ) : ℂ) = 0 := by
          push_cast
          linear_combination h0
        obtain ⟨hc, ha⟩ := schemes_curves_eq_zero_of_submodule_lem _ _ _ (core_arithmetic_eq_of_has_deriv_lem u u.2).2 h'
        have diff_det_eq_of_matrix_lem_6 := (hrel u u.2).1
        rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
        have hc' : matrixDef_700 s (x u) 1 0 = 0 := by omega
        rw [ha, hc'] at diff_det_eq_of_matrix_lem_6
        simp at diff_det_eq_of_matrix_lem_6
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.sub_apply, Pi.zero_apply, add_zero]
        linear_combination τ u v * hr
    ·
      have hic := hk hik rfl
      refine ⟨(fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) 1 0 : ℤ) : ℂ) * τ u i) + (fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) 1 1 : ℤ) : ℂ)),
        (fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) 0 0 : ℤ) : ℂ) * τ u i) + (fun u : MatrixLinearNs1282 => ((matrixDef_700 s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.add_mem _ (h_step_hyp_40270 1 0 i hic) (artinGaloisDef_934 1 1),
        Submodule.add_mem _ (h_step_hyp_40270 0 0 i hic) (artinGaloisDef_934 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.add_apply] at h0
        obtain ⟨hc, hd⟩ := schemes_curves_eq_zero_of_submodule_lem _ _ _ (core_arithmetic_eq_of_has_deriv_lem u u.2).1 h0
        have diff_det_eq_of_matrix_lem_6 := (hrel u u.2).1
        rw [Matrix.det_fin_two, hc, hd] at diff_det_eq_of_matrix_lem_6
        simp at diff_det_eq_of_matrix_lem_6
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.add_apply, Pi.zero_apply, add_zero]
        linear_combination -(τ u v) * hr

end PolynomialRingsNs360.H
