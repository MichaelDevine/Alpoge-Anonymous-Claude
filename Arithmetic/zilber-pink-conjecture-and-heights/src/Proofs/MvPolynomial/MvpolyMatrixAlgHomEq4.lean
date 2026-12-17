import Proofs.Derivation.DerivationMvpolyMatrix88
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2880
open Matrix Complex aux_sym_9078 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

theorem aux_lem_9281 {e w w' a b c : ℂ} (h : a - b = w) (h' : w' = w) : e * w' + e * (b + c) = e * (a + c) := by
  rw [h', ← h]; ring
abbrev AuxNs4034 (g r M : ℕ) (X : Type) := (aux_sym_6554 r × Bool × Option (Fin 4 × aux_sym_6119 g M)) ⊕ X ⊕ X ⊕ X
section
variable (c₀ : aux_sym_6554 r → aux_sym_6119 g M) (e : X → aux_sym_6554 r → ℤ)
def aux_sym_3836 (T Δ : aux_sym_3628 (g + r)) (S : aux_sym_3628 r) (s : ℂ) : AuxNs4034 g r M X → ℂ :=
  Sum.elim (fun p => aux_sym_5827 (aux_sym_9820 M) (aux_sym_177 M (c₀ none) (aux_sym_358 T)) (cond p.2.1 (aux_decl_452 M (aux_sym_358 T) (c₀ none) 0 (aux_sym_2814 Δ p.1)) 0)
      (fun c => aux_sym_3795 M (aux_sym_358 T) c (aux_sym_2814 T p.1 + s • aux_sym_2814 Δ p.1) / aux_sym_3795 M (aux_sym_358 T) (c₀ p.1) (aux_sym_2814 T p.1 + s • aux_sym_2814 Δ p.1)) p.2.2)
    (Sum.elim (fun χ => aux_sym_10007 c₀ e (aux_sym_8474 T Δ S s) (.inr χ)) (Sum.elim (fun χ => ∑ o, e χ o * aux_sym_2217 M T Δ (c₀ o) o (aux_sym_154 S o) s)
      fun χ => ∑ o, e χ o * (aux_decl_328 M (aux_sym_358 T) (c₀ none) 0 (aux_sym_2814 Δ o) + 2 * Real.pi * I * (2 * aux_sym_154 S o))))
def aux_decl_311 (𝒟 : aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_8800 g M) (W : aux_sym_6119 g M → aux_sym_8800 g M) : AuxNs4034 g r M X → MvPolynomial (AuxNs4034 g r M X) ℚ :=
  Sum.elim (fun p => p.2.2.elim 0 fun i => ![0, 0, 0, ∑ b, MvPolynomial.rename (fun j => .inl (p.1, false, j))
      (𝒟 (c₀ p.1) i.2 b) * MvPolynomial.X (.inl (p.1, true, some (2, b)))] i.1)
    (Sum.elim (fun χ => MvPolynomial.X (.inr (.inl χ)) * MvPolynomial.X (.inr (.inr (.inl χ))))
      (Sum.elim (fun χ => ∑ o, e χ o * MvPolynomial.rename (fun j => .inl (o, true, j)) (W (c₀ o)) +
        MvPolynomial.X (.inr (.inr (.inr χ)))) fun _ => 0))
def aux_sym_1850 : aux_sym_3063 g r M ⊕ X → AuxNs4034 g r M X := Sum.elim (fun p => .inl (p.1, true, some (3, p.2))) fun χ => .inr (.inl χ)
variable {T Δ : aux_sym_3628 (g + r)} {S : aux_sym_3628 r} (hT : T ∈ aux_sym_10858 g r) (hΔ : Δ.IsSymm ∧ aux_sym_358 Δ = 0) (hS : S.IsSymm)
include hT hΔ hS
omit [Fintype X] in
theorem eq_of_complex_lem_130 (s : ℂ) : aux_sym_3836 c₀ e T Δ S s ∘ aux_sym_1850 = aux_sym_10007 c₀ e (aux_sym_8474 T Δ S s) := by
  funext j
  rcases j with ⟨o, c⟩ | χ
  · exact (of_complex_lem_960 hT hΔ hS s o c _).symm
  · rfl
omit [Fintype X] hΔ hS in
theorem deriv_of_complex_lem_14 {s : ℂ} {o : aux_sym_6554 r} {c : aux_sym_6119 g M} (h : aux_sym_3795 M (aux_sym_358 T) c (aux_sym_2814 T o + s • aux_sym_2814 Δ o) ≠ 0) (a : ℂ) :
    HasDerivAt (aux_sym_2217 M T Δ c o a) (aux_decl_328 M (aux_sym_358 T) c (aux_sym_2814 T o + s • aux_sym_2814 Δ o) (aux_sym_2814 Δ o) + 2 * Real.pi * I * (2 * a)) s :=
  (deriv_of_complex_lem_34 hT.2 _ _ h).add ((((((hasDerivAt_id s).const_mul 2).mul_const a).const_add _).const_mul _).congr_deriv
    (by rw [mul_one]))
omit [Fintype X] in
theorem deriv_sum_of_complex_lem {s : ℂ} (h : ∀ o, aux_sym_3795 M (aux_sym_358 T) (c₀ o) (aux_sym_2814 T o + s • aux_sym_2814 Δ o) ≠ 0) (χ : X) :
    HasDerivAt (fun s => aux_sym_10007 c₀ e (aux_sym_8474 T Δ S s) (.inr χ))
      (aux_sym_10007 c₀ e (aux_sym_8474 T Δ S s) (.inr χ) * ∑ o, e χ o * aux_sym_2217 M T Δ (c₀ o) o (aux_sym_154 S o) s) s :=
  deriv_sum_mem_of_complex_lem_2 Finset.univ (fun o s => aux_sym_2832.co M (aux_sym_8474 T Δ S s) (o, c₀ o)) (e χ) _
    (fun o => by rw [(aux_lem_11520 hT hΔ.1 hΔ.2 hS s).2]; exact mul_ne_zero (h o) (AuxNs6879.aux_ne_zero_lem_866 _)) fun o => deriv_of_complex_lem_18 hT hΔ hS (h o)
omit [Fintype X] in
theorem aux_sym_1089 {𝒟 W} (aux_sym_7230 : aux_sym_7179 (aux_sym_358 T) (c₀ none) 𝒟 W) {s : ℂ} (h : ∀ o, aux_sym_3795 M (aux_sym_358 T) (c₀ o) (aux_sym_2814 T o + s • aux_sym_2814 Δ o) ≠ 0) (j) :
    HasDerivAt (fun s => aux_sym_3836 c₀ e T Δ S s j) (aeval (aux_sym_3836 c₀ e T Δ S s) (aux_decl_311 c₀ e 𝒟 W j)) s := by
  have z := (map_zero (aeval (R := ℚ) (aux_sym_3836 c₀ e T Δ S s))).symm
  rcases j with ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ
  · exact (hasDerivAt_const s _).congr_deriv z
  · fin_cases i
    iterate 3 exact (hasDerivAt_const s _).congr_deriv z
    refine (complex_deriv_lem_172 hT.2 _ _ (h o) c).congr_deriv (((aux_sym_7230 _ _ _ (h o)).1 c).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun b _ => ?_)).symm)
    rw [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
    rfl
  · refine (deriv_sum_of_complex_lem c₀ e hT hΔ hS h χ).congr_deriv ((map_mul _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  · refine (HasDerivAt.fun_sum fun o _ => (deriv_of_complex_lem_14 hT (h o) _).const_mul _).congr_deriv ((map_add _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename]
    exact aux_lem_9281 (aux_sym_7230 _ _ (aux_sym_2814 Δ o) (h o)).2 (congrArg (fun x => aeval x (W (c₀ o))) (funext fun _ => rfl))
  · exact (hasDerivAt_const s _).congr_deriv z
end

variable {S : AuxNs2700} {D : AuxStruct249 S (aux_sym_6554 r) (aux_sym_6119 g M) X} {T : ℕ → aux_sym_3628 (g + r)} {𝒟 : aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_8800 g M}
  {δ : D.aux_sym_1806} {Δ : ℕ → aux_sym_3628 (g + r)}
theorem aux_sym_6097.aux_sym_752 (L : aux_sym_6097 D T 𝒟) (G : aux_sym_3127 T δ Δ) (h1 : ∀ o b, δ (D.aux_sym_1797 δ o b) = 0) (h2 : ∀ χ, δ (D.aux_decl_181 δ χ) = 0) :
    ∃ Z : ℕ → aux_sym_3628 r, (∀ m, (Z m).IsSymm) ∧ ∀ j, (fun s m => aux_sym_3836 D.c₀ D.e (T m) (Δ m) (Z m) s j) ∈ aux_sym_1065 δ := by
  have k : ∀ o, ∃ a : ℕ → ℂ, (o = none → a = 0) ∧
      δ (aux_sym_157 S.𝒰 fun m => aux_sym_2217 M (T m) (Δ m) (D.c₀ o) o 0 0 - aux_sym_2217 M (T m) (Δ m) (D.c₀ none) none 0 0) = aux_sym_157 S.𝒰 fun m =>
        aux_decl_328 M (aux_sym_358 (T m)) (D.c₀ o) (aux_sym_2814 (T m) o) (aux_sym_2814 (Δ m) o) + 2 * Real.pi * I * (2 * a m) -
          aux_decl_328 M (aux_sym_358 (T m)) (D.c₀ none) (aux_sym_2814 (T m) none) (aux_sym_2814 (Δ m) none) := fun o => by
    by_cases e : o = none
    · subst e
      refine ⟨0, fun _ => rfl, ?_⟩
      simp only [Pi.zero_apply, mul_zero, add_zero, sub_self]
      exact map_zero δ
    · obtain ⟨κ, hκ⟩ := Quot.exists_rep
        (δ (aux_sym_157 S.𝒰 fun m => aux_sym_2217 M (T m) (Δ m) (D.c₀ o) o 0 0 - aux_sym_2217 M (T m) (Δ m) (D.c₀ none) none 0 0))
      refine ⟨fun m => (2 * Real.pi * I)⁻¹ * (κ m - aux_decl_328 M (aux_sym_358 (T m)) (D.c₀ o) (aux_sym_2814 (T m) o) (aux_sym_2814 (Δ m) o) +
        aux_decl_328 M (aux_sym_358 (T m)) (D.c₀ none) (aux_sym_2814 (T m) none) (aux_sym_2814 (Δ m) none)) / 2, fun h => absurd h e,
        hκ.symm.trans (congrArg (aux_sym_157 S.𝒰) (funext fun m => ?_))⟩
      rw [mul_div_cancel₀ _ two_ne_zero, mul_inv_cancel_left₀ two_pi_I_ne_zero]
      ring
  choose a a0 ha using k
  choose Z aux_sym_5944 hq using fun m => eq_of_complex_lem_194 (a · m) (congrFun (a0 none rfl) m)
  have z : ∀ m o, aux_sym_3795 M (aux_sym_358 (T m)) (D.c₀ o) (aux_sym_2814 (T m) o + (0 : ℂ) • aux_sym_2814 (Δ m) o) ≠ 0 :=
    fun m o => by rw [zero_smul, add_zero]; exact L.aux_lem_10015.2 (L.ne m o)
  have aux_sym_849 : ∀ χ, aux_sym_157 S.𝒰 (fun m => ∑ o, D.e χ o * aux_sym_2217 M (T m) (Δ m) (D.c₀ o) o (aux_sym_154 (Z m) o) 0) = D.aux_decl_102 δ (D.l χ) := fun χ => by
    rw [L.aux_decl_102 G, ← sum_eq_of_complex_lem_35]
    refine congrArg _ (funext fun m => ?_)
    rw [sum_eq_lem_3 _ (L.sum χ)]
    simp only [aux_sym_2217, mul_zero, zero_mul]
  have aux_sym_5369 : ∀ χ, δ (D.aux_decl_102 δ (D.l χ)) = aux_sym_157 S.𝒰 fun m => ∑ o, D.e χ o *
      (aux_decl_328 M (aux_sym_358 (T m)) (D.c₀ o) (aux_sym_2814 (T m) o) (aux_sym_2814 (Δ m) o) + 2 * Real.pi * I * (2 * aux_sym_154 (Z m) o)) := fun χ => by
    rw [L.aux_decl_102 G, map_sum]
    simp only [AuxStruct249.aux_sym_8893, ha, hq]
    rw [← sum_eq_of_complex_lem_35]
    exact congrArg _ (funext fun m => sum_eq_lem_3 _ (L.sum χ) _ _)
  refine ⟨Z, aux_sym_5944, ?_⟩
  rintro (⟨o, b, i⟩ | χ | χ | χ)
  · refine L.mem_of_complex_lem_190 G o (fun m => cond b (aux_decl_452 M (aux_sym_358 (T m)) (D.c₀ none) 0 (aux_sym_2814 (Δ m) o)) 0) (fun c => ?_) i
    cases b
    · exact map_zero δ
    · exact (congrArg δ (L.aux_sym_165 G o c)).symm.trans (h1 o c)
  · have e : aux_sym_8122 S (D.l χ) = aux_sym_157 S.𝒰 fun m => aux_sym_10007 D.c₀ D.e (aux_sym_8474 (T m) (Δ m) (Z m) 0) (.inr χ) :=
      aux_sym_3134 fun m => by rw [aux_eq_lem_8306]; exact L.l χ m
    have n : aux_sym_8122 S (D.l χ) ≠ 0 := (aux_sym_3134 (L.l χ)).trans_ne
      (ne_zero_of_complex_lem_71 fun m => Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (L.ne m o))
    refine ⟨_, (congrArg δ e).symm.trans ?_, .of_forall fun m => deriv_sum_of_complex_lem _ _ (L.mem m) (G.1 m) (aux_sym_5944 m) (z m) χ⟩
    refine Eq.trans ?_ (map_mul (aux_sym_157 S.𝒰) _ _).symm
    rw [← e, aux_sym_849, AuxStruct249.aux_decl_102, mul_inv_cancel_left₀ n]
  · refine ⟨_, (congrArg δ (aux_sym_849 χ)).trans (aux_sym_5369 χ), .of_forall fun m =>
      (HasDerivAt.fun_sum fun o _ => (deriv_of_complex_lem_14 (L.mem m) (z m o) _).const_mul _).congr_deriv ?_⟩
    simp only [zero_smul, add_zero]
  · suffices e : aux_sym_157 S.𝒰 (fun m => ∑ o, D.e χ o * (aux_decl_328 M (aux_sym_358 (T m)) (D.c₀ none) 0 (aux_sym_2814 (Δ m) o) +
        2 * Real.pi * I * (2 * aux_sym_154 (Z m) o))) = D.aux_decl_181 δ χ from
      ⟨0, ((congrArg δ e).trans (h2 χ)).trans (map_zero _).symm, .of_forall fun m => hasDerivAt_const _ _⟩
    rw [AuxStruct249.aux_decl_181, aux_sym_5369]
    simp only [fun o => L.aux_decl_339 G o (L.ne · o)]
    rw [← sum_eq_of_complex_lem_35, ← map_sub]
    refine congrArg _ (funext fun m => ?_)
    rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring

theorem aux_sym_6097.aux_decl_104 (L : aux_sym_6097 D T 𝒟) (G : aux_sym_3127 T δ Δ) (flow : derivDef_6) (K : Subfield ℂ) (hK : ∀ a ∈ K, aux_sym_157 S.𝒰 (fun _ => a) ∈ D.k₀)
    (h1 : ∀ o b, δ (D.aux_sym_1797 δ o b) = 0) (h2 : ∀ χ, δ (D.aux_decl_181 δ χ) = 0) : ∃ Z : ℕ → aux_sym_3628 r, (∀ m, (Z m).IsSymm) ∧
      (∀ j, (fun s m => aux_sym_10007 D.c₀ D.e (aux_sym_8474 (T m) (Δ m) (Z m) s) j) ∈ aux_sym_1065 δ) ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ),
        ∀ f : MvPolynomial (aux_sym_3063 g r M ⊕ X) K, (∀ m, aeval (aux_sym_10007 D.c₀ D.e (T m)) f = 0) →
          ∀ᶠ s in 𝓝 (0 : ℂ), aeval (aux_sym_10007 D.c₀ D.e (aux_sym_8474 (T m) (Δ m) (Z m) s)) f = 0 := by
  obtain ⟨Z, aux_sym_5944, tr⟩ := L.aux_sym_752 G h1 h2
  have ci := fun m => eq_of_complex_lem_130 D.c₀ D.e (L.mem m) (G.1 m) (aux_sym_5944 m)
  have aux_sym_9748 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (aux_sym_3836 D.c₀ D.e (T m) (Δ m) (Z m)) (fun j =>
      aeval (aux_sym_3836 D.c₀ D.e (T m) (Δ m) (Z m) s) (MvPolynomial.map (algebraMap ℚ K) (aux_decl_311 D.c₀ D.e 𝒟 D.W j))) s := fun m =>
    (eventually_all.2 fun o => aux_lem_19921 (L.mem m).2 _ (aux_sym_2814 (Δ m) o) (L.aux_lem_10015.2 (L.ne m o))).mono fun s hs =>
      hasDerivAt_pi.2 fun j => (aux_sym_1089 _ _ (L.mem m) (G.1 m) (aux_sym_5944 m) (L.aux_sym_7230 m) hs j).congr_deriv
        (MvPolynomial.aeval_map_algebraMap K _ _).symm
  refine ⟨Z, aux_sym_5944, fun j => ?_, (flow S.𝒰 K _ (fun m => aux_sym_3836 D.c₀ D.e (T m) (Δ m) (Z m) 0) _ (δ.restrictScalars ℤ)
    {f | ∀ m, aeval (aux_sym_3836 D.c₀ D.e (T m) (Δ m) (Z m) 0) f = 0} (fun a ha => AuxStruct249.aux_sym_5653 δ (hK a ha))
    (fun j => eq_of_complex_deriv_lem_5 (tr j) (.of_forall fun m => hasDerivAt_pi.1 (aux_sym_9748 m).self_of_nhds j)) fun _ h => h).mono
      fun m hm f hf => ?_⟩
  · simp only [← ci]
    exact tr (aux_sym_1850 j)
  · refine (hm _ (analyticAt_iff_eventually_differentiableAt.2 ((aux_sym_9748 m).mono fun s h => h.differentiableAt)) rfl (aux_sym_9748 m)
      (MvPolynomial.rename aux_sym_1850 f) fun m => ?_).mono fun s h => ?_
    · rw [MvPolynomial.aeval_rename, ci, aux_eq_lem_8306, hf]
    · rwa [MvPolynomial.aeval_rename, ci] at h

end aux_sym_2832.aux_sym_7288.aux_sym_2880
