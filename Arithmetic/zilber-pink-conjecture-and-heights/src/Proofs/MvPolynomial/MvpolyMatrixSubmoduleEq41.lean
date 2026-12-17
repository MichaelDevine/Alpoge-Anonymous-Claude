import Proofs.MvPolynomial.MvpolyMatrixAlgHom19

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace AuxNs893.AuxNs643
open Matrix Complex aux_sym_9078 aux_sym_2832 Filter Topology
open MvPolynomial (aeval)
open aux_sym_3620 (aux_sym_6058 aux_sym_8248)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_9930 aux_sym_3795 aux_decl_452 aux_decl_328)
open aux_sym_2832.aux_sym_7288.aux_sym_2880
open AuxNs893.H (aux_sym_6415 aux_sym_135)

theorem aux_sym_6463.add {ι : Type} {y : ℂ → ι → ℂ} {Y : ℕ} {h h' : ℂ → ℂ} (a : aux_sym_6463 y Y h) (b : aux_sym_6463 y Y h') :
    aux_sym_6463 y (Y + 1) fun s => h s + h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, aux_sym_4958.mono (aux_sym_4958.add p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_add, e, e']⟩

section
variable {g r M N : ℕ} {k : AuxStruct297} {X α : Type} [Fintype X] [Fintype α] {D : AuxStruct232 g r M k X α} {δ : D.aux_sym_7350 → k} {Δ : aux_sym_3628 (g + r)}

theorem AuxStruct232.AuxNs149.sum_eq_lem_713 (ok : D.AuxNs149 N) (t : D.aux_sym_6854 δ Δ) (φ : D.Φ → k) (c : aux_sym_2711 M D.T) (χ : X) : (D.aux_decl_181 δ φ c χ : ℂ) = φ (c, χ) -
    ∑ o, D.e χ o * (aux_decl_328 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o) (aux_sym_2814 Δ o) - aux_decl_328 M (aux_sym_358 D.T) (D.c₀.1 none) 0 (aux_sym_2814 Δ o)) := by
  refine congrArg ((φ (c, χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
  rw [map_mul, map_intCast, (ok.aux_sym_7230 _ _ (aux_sym_2814 Δ o) (ok.aux_lem_10015 c o)).2, ← funext (ok.aux_eq_lem_14182 t o), ← funext (ok.aux_sym_8284 c o),
    ← ok.complex_lem_199, ← MvPolynomial.aeval_algebraMap_apply]
  rfl

theorem AuxStruct232.AuxNs149.complex_eq_lem_238 (ok : D.AuxNs149 N) (δ : D.aux_sym_7350 → k) (c : aux_sym_2711 M D.T) (χ : X) :
    (D.x (c, .inr χ) : ℂ) * D.aux_sym_5926 δ (c, χ) = δ (c, .inr χ) := mul_inv_cancel_left₀ (ok.aux_lem_364 c χ) _

theorem AuxStruct232.AuxNs149.aux_lem_98 (ok : D.AuxNs149 N) (t : D.aux_sym_6854 δ Δ) (h : ∀ j, (δ (D.c₀, j) : ℂ) = 0) : δ = 0 := by
  have z0 : ∀ o, aux_sym_2814 D.T o + (0 : ℂ) • aux_sym_2814 Δ o = aux_sym_2814 D.T o := fun o => by rw [zero_smul, add_zero]
  have a : ∀ o b, aux_decl_452 M (aux_sym_358 D.T) (D.c₀.1 o) (aux_sym_2814 D.T o) (aux_sym_2814 Δ o) b = 0 := fun o b => ((t.2.2 D.c₀).1 (o, b)).symm.trans (h _)
  funext ⟨c, j⟩
  refine Subtype.ext (show (δ (c, j) : ℂ) = 0 from ?_)
  rcases j with ⟨o, b⟩ | χ
  · rw [(t.2.2 c).1, (ok.aux_sym_7230 _ _ (aux_sym_2814 Δ o) (ok.aux_lem_10015 c o)).1]
    simp only [ok.A o, a, mul_zero, Finset.sum_const_zero]
  · have b := (mul_eq_zero.1 ((ok.complex_eq_lem_238 δ D.c₀ χ).trans (h _))).resolve_left (ok.aux_lem_364 _ χ)
    rw [(t.2.2 _).2] at b
    rw [← ok.complex_eq_lem_238, (t.2.2 c).2, Eq.trans (Finset.sum_congr rfl fun o _ => ?_) b, mul_zero]
    have := eq_of_complex_lem_15 (τ := aux_sym_358 D.T) ok.mem.2 _ _ ((z0 o).symm ▸ ok.aux_lem_10015 D.c₀ o) ((z0 o).symm ▸ ok.aux_lem_10015 c o)
    rw [z0, a, mul_zero] at this
    rw [aux_sym_2217, aux_sym_2217, sub_eq_zero.1 this.symm]
end

theorem aux_lem_5131 (flow : mvpolyComplexDerivDef_2) : auxDef_11421 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ Z Y δ Δ φ aux_sym_5944 st t hκ' hφ
  have τ : aux_sym_358 D.T ∈ aux_sym_5808 g := ok.mem.2
  have aux_sym_8675 : 65536 ≤ N := ok.aux_sym_7269
  have h_step_42461 := ok.aux_le_lem_4993.2.2
  have hY : ∀ {a}, a ≤ 99 * N → a ≤ Y := fun l => (aux_le_lem_422 ok.aux_sym_7269 l).trans (aux_sym_5944.trans ((aux_sym_3620.aux_le_lem_8309 4 Z).trans st.le))
  obtain ⟨S, s1, s2⟩ := aux_lem_14752 g r M k X α γ D N κ ok hκ δ Δ φ t (Set.subset_union_left.trans hκ')
    (aux_iff_lem_1940.2 (aux_le_lem_8982 (aux_sym_5944.trans (aux_sym_3620.aux_le_lem_8309 4 Z)) (aux_iff_lem_1940.1 hφ)))
  have hΔ : Δ.IsSymm ∧ aux_sym_358 Δ = 0 := ⟨t.1, t.2.1⟩
  have z0 : ∀ o, aux_sym_2814 D.T o + (0 : ℂ) • aux_sym_2814 Δ o = aux_sym_2814 D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ o, aux_sym_3795 M (aux_sym_358 D.T) (D.c₀.1 o) (aux_sym_2814 D.T o + (0 : ℂ) • aux_sym_2814 Δ o) ≠ 0 := fun o => (z0 o).symm ▸ ok.aux_lem_10015 D.c₀ o
  have ci := eq_of_complex_lem_130 D.c₀.1 D.e ok.mem hΔ s1
  let y : ℂ → α ⊕ AuxNs4034 g r M X → ℂ := fun s => Sum.elim (aux_sym_135 D.a) (aux_sym_3836 D.c₀.1 D.e D.T Δ S s)
  have aux_sym_1305 : ∀ χ, ∑ o, D.e χ o * aux_sym_2217 M D.T Δ (D.c₀.1 o) o (aux_sym_154 S o) 0 = D.aux_sym_5926 δ (D.c₀, χ) := fun χ => by
    simp only [(t.2.2 _).2, aux_sym_2217, mul_zero, zero_mul]
  have aux_sym_3501 : ∀ j, y 0 (.inr (aux_sym_1850 j)) = D.x (D.c₀, j) ∧ HasDerivAt (y · (.inr (aux_sym_1850 j))) (δ (D.c₀, j)) 0 := fun j => by
    have a : aux_sym_10007 D.c₀.1 D.e (aux_sym_8474 D.T Δ S 0) j = D.x (D.c₀, j) := by rw [aux_eq_lem_8306, ok.x]
    refine ⟨(congrFun (ci 0) j).trans a, ?_⟩
    rcases j with ⟨o, b⟩ | χ
    · exact (complex_deriv_lem_172 τ _ _ (n0 o) b).congr_deriv (by rw [z0]; exact ((t.2.2 _).1 (o, b)).symm)
    · exact (deriv_sum_of_complex_lem _ _ ok.mem hΔ s1 n0 χ).congr_deriv (by rw [a, aux_sym_1305, ok.complex_eq_lem_238])
  have aux_sym_1839 := congrFun (ok.complex_lem_199 0 0)
  have aux_sym_2745 : ∀ {j} {a : k}, a ∈ Set.range κ → (∀ s, y s j = a) → ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.aux_sym_5926 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := fun ⟨i, e⟩ h =>
    ⟨.inl i, (h 0).trans (congrArg Subtype.val e).symm, by rw [funext h]; exact hasDerivAt_const _ _⟩
  have E : ∀ j, ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.aux_sym_5926 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := by
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact aux_sym_2745 (hκ ⟨.inl a, rfl⟩) fun _ => rfl
    · exact aux_sym_2745 (hκ ⟨.inr none, rfl⟩) fun _ => (aux_sym_1839 none).symm
    · fin_cases i
      · exact aux_sym_2745 (hκ ⟨.inr (some (0, c)), rfl⟩) fun _ => (aux_sym_1839 (some (0, c))).symm
      · exact aux_sym_2745 (hκ ⟨.inr (some (1, c)), rfl⟩) fun _ => (aux_sym_1839 (some (1, c))).symm
      · cases b
        · exact aux_sym_2745 (hκ ⟨.inr (some (2, c)), rfl⟩) fun _ => rfl
        · exact aux_sym_2745 (hκ' (.inl ⟨(o, c), rfl⟩)) fun _ => (ok.aux_eq_lem_14182 t o c).symm
      · exact ⟨.inr (.inl (D.c₀, .inl (o, c))), aux_sym_3501 (.inl (o, c))⟩
    · exact ⟨.inr (.inl (D.c₀, .inr χ)), aux_sym_3501 (.inr χ)⟩
    · refine ⟨.inr (.inr (D.c₀, χ)), aux_sym_1305 χ, (HasDerivAt.fun_sum fun o _ => (deriv_of_complex_lem_14 ok.mem (n0 o) _).const_mul _).congr_deriv ?_⟩
      have a := (ok.sum_eq_lem_713 t φ D.c₀ χ).symm.trans (s2 _ χ)
      simp only [z0, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Sum.elim_inr] at a ⊢
      linear_combination -a
    · exact aux_sym_2745 (hκ' (.inr ⟨χ, rfl⟩)) fun _ => (s2 _ χ).symm
  have p2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have V : ∀ j, aux_sym_6463 y 1 (y · j) := fun j => aux_sym_6463.aux_sym_353 ⟨j, fun _ => rfl⟩
  have F : ∀ j, ∃ h, aux_sym_6463 y Y h ∧ ∀ s, (∀ o, aux_sym_3795 M (aux_sym_358 D.T) (D.c₀.1 o) (aux_sym_2814 D.T o + s • aux_sym_2814 Δ o) ≠ 0) →
      HasDerivAt (y · j) ((2 ^ N)⁻¹ * h s) s := by
    have c0 : ∀ a : ℂ, ∃ h, aux_sym_6463 y Y h ∧ ∀ s, (∀ o, aux_sym_3795 M (aux_sym_358 D.T) (D.c₀.1 o) (aux_sym_2814 D.T o + s • aux_sym_2814 Δ o) ≠ 0) →
        HasDerivAt (fun _ => a) ((2 ^ N)⁻¹ * h s) s := fun a =>
      ⟨_, aux_sym_6463.aux_sym_3811 (n := 0) (Nat.zero_le _), fun s _ => (hasDerivAt_const s a).congr_deriv (by simp)⟩
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact c0 _
    · exact c0 _
    · fin_cases i
      iterate 3 exact c0 _
      obtain ⟨h, a1, a2⟩ := ok.aux_sym_3864 t (y := y) (by
          rintro (a | _ | ⟨i, c⟩)
          · exact ⟨.inl a, fun _ => rfl⟩
          · exact ⟨.inr (.inl (none, false, none)), fun _ => (aux_sym_1839 none).symm⟩
          · fin_cases i
            exacts [⟨.inr (.inl (none, false, some (0, c))), fun _ => (aux_sym_1839 (some (0, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (1, c))), fun _ => (aux_sym_1839 (some (1, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩, ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩])
        (fun p => ⟨.inr (.inl (p.1, true, some (2, p.2))), fun _ => (ok.aux_eq_lem_14182 t p.1 p.2).symm⟩) o (D.c₀.1 o) c
        (z := fun s => aux_sym_2814 D.T o + s • aux_sym_2814 Δ o) fun e => ⟨.inr (.inl (o, false, some (3, e))), fun _ => rfl⟩
      exact ⟨h, a1.mono (hY (by omega)), fun s hs => (complex_deriv_lem_172 τ _ _ (hs o) c).congr_deriv (by
        rw [a2 s (hs o), inv_mul_cancel_left₀ p2])⟩
    · exact ⟨_, ((aux_sym_6463.aux_sym_105 (Y := N)).mul ((V (.inr (.inr (.inl χ)))).mul (V (.inr (.inr (.inr (.inl χ))))))).mono (hY (by omega)),
        fun s hs => (deriv_sum_of_complex_lem _ _ ok.mem hΔ s1 hs χ).congr_deriv (inv_mul_cancel_left₀ p2 _).symm⟩
    · refine ⟨_, (((aux_sym_6463.aux_sym_39 Finset.univ fun o => (aux_sym_6463.aux_sym_3811 ((ok.e χ).2 o)).mul (aux_sym_6463.aux_sym_273 (y := y)
        (w := fun s j => y s (.inr (.inl (o, true, j)))) (fun i => ⟨_, fun _ => rfl⟩) (ok.sq (D.c₀.1 o)).1)).mono
          (show _ ≤ 9 * N by rw [Finset.card_univ]; omega)).add
        (((aux_sym_6463.aux_sym_105 (Y := N)).mul (V (.inr (.inr (.inr (.inr χ)))))).mono (by omega))).mono (hY (by omega)),
        fun s hs => (aux_sym_1089 _ _ ok.mem hΔ s1 ok.aux_sym_7230 hs (.inr (.inr (.inl χ)))).congr_deriv ?_⟩
      simp only [mul_left_comm _ ((2 : ℂ) ^ N), ← Finset.mul_sum, ← mul_add]
      rw [mul_inv_cancel_left₀ p2]
      refine (map_add _ _ _).trans ?_
      rw [MvPolynomial.aeval_X, map_sum]
      simp only [map_mul, map_intCast, MvPolynomial.aeval_rename]
      rfl
    · exact c0 _
  choose e e1 e2 using E
  choose h h1 h2 using F
  choose P p1 aux_sym_838 using h1
  have aux_sym_3129 : y 0 = algebraMap k ℂ ∘ (Sum.elim κ (Sum.elim D.x (D.aux_sym_5926 δ)) ∘ e) := funext e1
  have ev : ∀ f, algebraMap k ℂ (aeval (Sum.elim κ (Sum.elim D.x (D.aux_sym_5926 δ)) ∘ e) f) = aeval (y 0) f := fun f =>
    aux_sym_3129 ▸ (aeval_eq_of_mvpoly_ring_hom_lem_30 (v := 0) (algebraMap k ℂ) f).1
  have K := flow _ k Z Y _ P (2 ^ N)⁻¹ (st.comp e ((Nat.le_add_left _ _).trans (ok.card.trans ((aux_sym_3620.aux_le_lem_8309 9 N).trans aux_sym_5944)))) p1
    (Set.mem_of_eq_of_mem (funext fun j => (algebraMap k ℂ).injective (by
      rw [ev, aux_sym_838, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
      exact (mul_inv_cancel_left₀ p2 _).symm.trans (congrArg _ ((h2 j 0 n0).unique (e2 j)))))
      (Submodule.smul_mem _ ((2 : k) ^ N) (aux_mem_lem_1408 (aux_iff_lem_1940.1 hφ) e))) y aux_sym_3129
    ((eventually_all.2 fun o => aux_lem_19921 τ _ (aux_sym_2814 Δ o) (ok.aux_lem_10015 D.c₀ o)).mono fun s hs => hasDerivAt_pi.2 fun j => by
      simp only [aux_sym_838]; exact h2 j s hs)
  have aux_sym_1009 : ∀ s f, aeval (y s) (MvPolynomial.rename (Sum.map id aux_sym_1850) f) =
      aeval (R := ℤ) (Sum.elim (aux_sym_135 D.a) (aux_sym_10007 D.c₀.1 D.e (aux_sym_8474 D.T Δ S s))) f := fun s f => by
    rw [MvPolynomial.aeval_rename, ← ci]
    exact congrArg (aeval · f) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  have Q := ok.par Δ S t.1 t.2.1 s1 fun f sf aux_sym_1305 => by
    simp only [← aux_sym_1009]
    exact K _ (aux_sym_10453.mono (of_mvpoly_lem_49 sf _) (hY (by omega))) ((map_eq_zero _).1 ((ev _).trans (by rw [aux_sym_1009, aux_eq_lem_8306, aux_sym_1305])))
  exact ok.aux_lem_98 t fun j => (aux_sym_3501 j).2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((Q j).mono fun s hs => (congrFun (ci s) j).trans hs))

end AuxNs893.AuxNs643
