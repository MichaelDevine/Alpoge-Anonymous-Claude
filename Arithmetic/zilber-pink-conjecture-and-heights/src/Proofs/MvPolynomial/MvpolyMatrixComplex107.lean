import Proofs.Matrix.MatrixDetLinearMap27
import Proofs.MvPolynomial.MvpolyMatrixSubmodule90
import Proofs.NumberField.NumberFieldMvpolyMatrix119
set_option autoImplicit false
noncomputable section
namespace AuxNs893.AuxNs643
open Matrix Complex Filter Topology aux_sym_9078 aux_sym_2832
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184)
open MvPolynomial (X aeval rename)
open aux_sym_3620 (aux_sym_6058 E)
open aux_sym_2832.aux_sym_7288 (aux_lem_5282 aux_eq_lem_3622 aux_mem_lem_1515)
open aux_sym_2832.aux_sym_7288.aux_sym_2880

theorem aux_lem_9371 (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (ci : aux_sym_5475.complexAnalyticDerivDef_5) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_8407 : aux_sym_10729) (aux_sym_9404 : aux_sym_7922)
    (good : auxDef_9242) (aux_sym_6174 : mvpolyComplexFinsetDef_9) : auxDef_1285 := by
  rintro g M lv r R aux_sym_8806 T₀ hT₀ c₀ aux_sym_8036 v ⟨y, aux_sym_2778, aux_sym_3129, y2, h_step_28263⟩
  have h_step_39146 : AuxNs34 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (aux_sym_3620.aux_le_lem_9176 (by norm_num) _)).trans lv.2⟩
  have aux_sym_1573 := (good g M h_step_39146).good
  have b := aux_sym_9404 g r M _ _ aux_sym_1573
  have U := aux_sym_1874.aux_sym_3790 aux_sym_1247 aux_sym_4350 aux_sym_725 aux_sym_1112 aux_sym_9946 aux_sym_8407 b
  obtain ⟨𝓔, aux_sym_10280, E2⟩ := aux_sym_6174 g M h_step_39146 r R aux_sym_8806 (none, c₀ none)
  have one : 1 ≤ E 10 R := aux_sym_3620.aux_sym_8093 10 ((aux_sym_3620.aux_sym_8093 95 lv.1).trans aux_sym_8806.1)
  have two : E 9 R ≤ E 10 R := aux_sym_3620.aux_le_lem_9176 (by norm_num) R
  generalize E 9 R = N' at aux_sym_10280 two
  generalize E 10 R = N at h_step_28263 one two
  clear lv h_step_39146 aux_sym_8806
  obtain ⟨S, s1, s2⟩ := eq_of_complex_lem_194 (fun o => log (aux_sym_2832.co M T₀ (none, c₀ none) / aux_sym_2832.co M T₀ (o, c₀ o)) / (2 * Real.pi * I))
    (by rw [div_self (aux_sym_8036 none), log_one, zero_div])
  obtain ⟨T, eT⟩ : ∃ T, T = T₀ + aux_sym_161 g S := ⟨_, rfl⟩
  have hT : T ∈ aux_sym_10858 g r := eT ▸ aux_mem_lem_1515 hT₀ s1
  have aux_sym_6521 : aux_sym_358 T = aux_sym_358 T₀ := eT ▸ aux_eq_lem_3622 _ _
  have aux_sym_4812 : ∀ o, aux_sym_2814 T o = aux_sym_2814 T₀ o := fun o => congrArg (· *ᵥ aux_sym_5049 o) (by rw [eT]; ext i j; simp [aux_sym_5578])
  have aux_sym_10075 : ∀ p : aux_sym_3063 g r M, aux_sym_2832.co M T p = y 0 p * aux_sym_2832.co M T₀ (none, c₀ none) := fun ⟨o, c⟩ => by
    have a1 : aux_sym_2832.co M T (o, c) = aux_sym_2832.co M T₀ (o, c) * ex (aux_sym_154 S o) := by
      rw [eT, ← aux_eq_lem_8494, (aux_lem_11520 hT₀ isSymm_zero rfl s1 1).2, aux_sym_2649 hT₀.1, mul_assoc, ← AuxNs6879.aux_lem_32162]
      simp [aux_sym_2814, aux_decl_238, aux_sym_5578, aux_sym_154]
    rw [a1, s2, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (aux_sym_8036 none) (aux_sym_8036 o)), aux_sym_3129]
    ring
  have u0 : ∀ o, y 0 (o, c₀ o) = 1 := fun o => by rw [aux_sym_3129]; exact div_self (aux_sym_8036 o)
  have n1 : ∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0 := fun o => by rw [aux_sym_10075, u0, one_mul]; exact aux_sym_8036 none
  have n0 := n1 none
  have ye : ∀ k, y 0 k = aux_sym_2832.co M T k / aux_sym_2832.co M T (none, c₀ none) := fun k => by
    rw [aux_sym_10075, aux_sym_10075, u0, one_mul, mul_div_cancel_right₀ _ (aux_sym_8036 none)]
  have aux_sym_2745 : ∀ p c, y 0 p = aux_sym_177 M (c₀ none) (aux_sym_358 T₀) c → v p = 0 := fun p c e =>
    (hasDerivAt_pi.1 y2 p).unique ((hasDerivAt_const _ (aux_sym_177 M (c₀ none) (aux_sym_358 T₀) c)).congr_of_eventuallyEq
      ((h_step_28263 (X (.inr p) - X (.inl (some c))) ((aux_lem_27073 _ _).mono one) (by rw [← aux_sym_3129]; simpa [sub_eq_zero] using e)).mono
        fun s h => by simpa [sub_eq_zero] using h))
  have cn : ∀ c, y 0 (none, c) = aux_sym_177 M (c₀ none) (aux_sym_358 T₀) c := fun c => by
    rw [aux_sym_3129, aux_sym_177, ← aux_eq_lem_8891 hT₀.1, ← aux_eq_lem_8891 hT₀.1]
  rw [← aux_sym_3129] at h_step_28263
  have h_step_34083 : sym (aux_sym_1184 T) = T := aux_sym_10572.aux_eq_lem_13595 hT.1
  have v0 : aux_sym_1184 T ∈ {v : complexDef_360 (g + r) | sym v ∈ aux_sym_10858 g r} := show sym _ ∈ aux_sym_10858 g r by rwa [h_step_34083]
  have xa := analyticAt_pi_iff.1 aux_sym_2778
  have on : aux_sym_1874.aux_sym_7508 {v : complexDef_360 (g + r) | sym v ∈ aux_sym_10858 g r} (fun v => aux_sym_2832.co M (sym v)) (none, c₀ none) (aux_sym_1184 T) (y 0) :=
    ⟨v0, by simpa only [h_step_34083] using n0, funext fun k => by simp only [F.aux_sym_138, h_step_34083, ye]⟩
  obtain ⟨ψ, aux_sym_11010, aux_sym_7854, aux_sym_6728⟩ := U.lift ci h_step_14905 on
  have aux_sym_2052 : ψ (y 0) = aux_sym_1184 T := on.2.2 ▸ aux_sym_7854.self_of_nhds
  have ne : ∀ k, aux_sym_2832.co M T k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((ye k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, aux_sym_10349 (aux_sym_1465 g M) (y s) := by
    obtain ⟨⟨V, hV, a1⟩, -⟩ := b.off _ hT
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (n1 o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c₀ o, s2 o⟩⟩
  have aux_sym_1009 : ∀ (x : aux_sym_3063 g r M → ℂ) (f : MvPolynomial (Option (aux_sym_3063 g r M)) ℤ), aeval (Sum.elim (fun o : Option (aux_sym_6119 g M) =>
      o.elim (aux_sym_7288.aux_sym_9820 M) (aux_sym_177 M (c₀ none) (aux_sym_358 T₀))) x) (rename (fun o => o.elim (.inl none) .inr) f) =
      aeval (fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) x) f := fun x f => by
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext o; cases o <;> rfl
  have aux_sym_2835 : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) (y s)) f = 0 :=
    𝓔.eventually_all.2 fun f hf => (h_step_28263 _ (aux_sym_10453.mono (of_mvpoly_lem_49 (aux_sym_10280 f hf).1 _) two)
      (by rw [aux_sym_1009, funext ye]; exact (aux_sym_10280 f hf).2 T hT n0)).mono fun s h => (aux_sym_1009 _ f).symm.trans h
  have aux_sym_4565 : ∀ᶠ s in 𝓝 0, aux_sym_1874.aux_sym_7508 {v : complexDef_360 (g + r) | sym v ∈ aux_sym_10858 g r} (fun v => aux_sym_2832.co M (sym v)) (none, c₀ none)
      (ψ (y s)) (y s) := by
    filter_upwards [off, aux_sym_2835, aux_sym_2778.continuousAt.eventually aux_sym_6728] with s s1 s2 aux_sym_9858
    obtain ⟨τ, t1, t2, aux_sym_9222⟩ := E2 (y s) s2 s1
    have := aux_sym_10572.aux_eq_lem_13595 t1.1
    exact aux_sym_9858 ⟨aux_sym_1184 τ, show sym _ ∈ aux_sym_10858 g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.aux_sym_138, this] using congrFun aux_sym_9222 k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (aux_sym_11010.comp aux_sym_2778).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => aux_sym_1184 T + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (aux_sym_1184 T)
  have sl : ∀ s : ℂ, sym (aux_sym_1184 T + s • w) = T + s • sym w := fun s =>
    ((aux_sym_10572.linearMapDef_78 _).map_add _ _).trans (congrArg₂ (· + ·) h_step_34083 ((aux_sym_10572.linearMapDef_78 _).map_smul _ _))
  have aux_sym_741 := analyticAt_pi_iff.1 (U.aux_sym_5420 _ v0)
  have main : ∀ p : aux_sym_3063 g r M, HasDerivAt
      (fun s : ℂ => aux_sym_2832.co M (T + s • sym w) p / aux_sym_2832.co M (T + s • sym w) (none, c₀ none)) (v p) 0 := fun p => by
    have a1 := ((aux_sym_741 p).fun_div (aux_sym_741 (none, c₀ none)) (by simpa only [h_step_34083] using n0)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw aux_sym_2052.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    rw [← (a2.congr_of_eventuallyEq (aux_sym_4565.mono fun s s1 => (congrFun s1.2.2 p).symm)).unique (hasDerivAt_pi.1 y2 p)]
    simp only [Function.comp_def, sl] at a3
    exact a3
  have d0 := (aux_sym_741 (none, c₀ none)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => aux_sym_2832.co M (sym v) (none, c₀ none)) (aux_sym_1184 T) w = D at d0
  have d1 := d0.continuousAt.eventually_ne (y := 0) (by simpa using n0)
  have t0 : aux_sym_358 (sym w : aux_sym_3628 (g + r)) = 0 := by
    refine aux_sym_1573.base.aux_sym_8220 (aux_sym_358 T) hT.2 _ (D / aux_sym_2832.co M T (none, c₀ none)) ((aux_lem_5282 w).submatrix _) fun i => ?_
    have a1 := (main (none, i)).fun_mul d0
    rw [aux_sym_2745 _ _ (cn i), zero_mul, zero_add, zero_smul, add_zero] at a1
    rw [← aux_eq_lem_8891 hT.1, div_mul_comm]
    refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
    filter_upwards [d1] with s s2
    rw [div_mul_cancel₀ _ s2, aux_eq_lem_8891 (hT.1.add ((aux_lem_5282 w).smul s))]
    rfl
  refine ⟨sym w, aux_lem_5282 w, t0, fun ⟨o, c⟩ => ?_⟩
  have a1 := (main (o, c)).fun_div (main (o, c₀ o)) (by simpa using ⟨n1 o, n0⟩)
  rw [aux_sym_2745 (o, c₀ o) _ ((u0 o).trans ((u0 none).symm.trans (cn _))), zero_smul, add_zero, ← ye (o, c₀ o), u0, mul_zero,
    sub_zero, mul_one, one_pow, div_one] at a1
  have a2 := complex_deriv_lem_172 (τ := aux_sym_358 T) hT.2 (aux_sym_2814 T o) (aux_sym_2814 (sym w) o) (s := 0) (c₁ := c₀ o) (by
    rw [zero_smul, add_zero]; exact left_ne_zero_of_mul (aux_sym_2649 (M := M) hT.1 o _ ▸ n1 o)) c
  rw [← aux_sym_6521, ← aux_sym_4812]
  refine (a1.unique (a2.congr_of_eventuallyEq ?_)).trans (by rw [zero_smul, add_zero])
  filter_upwards [d1] with s s2
  rw [div_div_div_cancel_right₀ s2, ← eq_of_complex_lem_693, of_complex_lem_960 hT ⟨aux_lem_5282 w, t0⟩ isSymm_zero]

end AuxNs893.AuxNs643
