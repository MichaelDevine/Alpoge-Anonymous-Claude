import Proofs.MvPolynomial.MvpolyMatrixComplexEq14
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g : ℕ}

theorem complex_lem_244 {d : Type} [Fintype d] (r : ℝ) (y : d → ℂ) (D : Set ℂ) : AnalyticOnNhd ℂ (aux_sym_7026 r y) D := by
  refine analyticOnNhd_pi_iff.2 ?_
  rintro (_ | i)
  · exact analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  · exact analyticOnNhd_const

theorem eq_of_complex_lem_21 {d : Type} (r : ℝ) (y : d → ℂ) (u : ℂ) (m : ℕ) : aux_sym_7026 r y (u + m) = aux_sym_7026 r y u := by
  funext i
  rcases i with _ | i
  · change (r : ℂ) * ex (u + m) = r * ex u
    unfold ex
    rw [mul_add, Complex.exp_add, mul_comm _ (m : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · rfl

theorem aux_eq_lem_9531 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) {e : Type} (γ δ : aux_sym_5458 g) (q : AuxNs473 g e) (hq : q.1 ∈ aux_sym_7103 g) :
    aux_sym_5466 (γ * δ) q = aux_sym_5466 γ (aux_sym_5466 δ q) := Prod.ext (((aux_sym_4350 g).2.2.2 δ _ hq).2.2.2 γ) rfl

theorem aux_eq_lem_6990 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) {e : Type} (γ : aux_sym_5458 g) (q : AuxNs473 g e) (hq : q.1 ∈ aux_sym_7103 g) : aux_sym_5466 γ⁻¹ (aux_sym_5466 γ q) = q := by
  rw [← aux_eq_lem_9531 aux_sym_4350 _ _ _ hq, inv_mul_cancel]
  exact Prod.ext ((aux_sym_4350 g).2.2.1 _ hq) rfl

theorem mem_of_complex_lem_128 (u : ℂ) (hu : u ∈ AuxNs14) (m : ℕ) : u + m ∈ AuxNs14 := by simpa [AuxNs14] using hu
theorem aux_mem_lem_199 : I ∈ AuxNs14 := by simp [AuxNs14]

theorem complex_lem_293 {e : Type} [Fintype e] {β : ℂ → AuxNs473 g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem aux_sym_1028 : auxDef_2790 := by
  classical
  intro aux_sym_4350 aux_sym_725 aux_sym_7749 uniq g d e _ _ h S Γ X r y hS hH hO aux_sym_8036
  have hact : ∀ β, AuxNs364 S r y β → ∀ γ ∈ Γ, AuxNs364 S r y fun u => aux_sym_5466 γ (β u) := fun β hβ γ hγ =>
    ⟨(((aux_sym_725 g).2.2 γ).1.comp (complex_lem_293 hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.aux_sym_940 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', AuxNs364 S r y β → AuxNs364 S r y β' → ∀ u ∈ AuxNs14, β u = β' u → Set.EqOn β β' AuxNs14 :=
    fun β β' h1 h2 => uniq g _ e h S Γ hS ℂ AuxNs14 (aux_sym_7026 r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (complex_lem_244 r y AuxNs14).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I aux_mem_lem_199 e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := aux_sym_7749 g _ e h S Γ hS _ (complex_lem_244 r y AuxNs14) aux_sym_8036 u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, aux_sym_3246⟩ := hO (aux_sym_7026 r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, aux_sym_5466 γ (β (I + j)) ∈ T := fun j =>
    aux_sym_3246 _ (by rw [← eq_of_complex_lem_21 r y I j]; exact hβ.2 _ (mem_of_complex_lem_128 _ aux_mem_lem_199 j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, aux_sym_5466 (γ j) (β (I + j)) = aux_sym_5466 (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ AuxNs14, β (u + m) = aux_sym_5466 ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => mem_of_complex_lem_128 u hu m,
      fun u hu => by rw [← eq_of_complex_lem_21 r y u m]; exact hβ.2 _ (mem_of_complex_lem_128 u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (mem_of_complex_lem_128 _ aux_mem_lem_199 j) ?_
    rw [aux_eq_lem_9531 aux_sym_4350 _ _ _ (hH _ (hβ.2 _ (mem_of_complex_lem_128 _ aux_mem_lem_199 j))), e0, aux_eq_lem_6990 aux_sym_4350 _ _ (hH _ (hβ.2 _ (mem_of_complex_lem_128 _ aux_mem_lem_199 _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → aux_sym_5466 (γ j) (β (I + j)) = aux_sym_5466 (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ AuxNs14, β (u + m) = aux_sym_5466 T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => aux_sym_5466 (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

theorem aux_sym_3679 : auxDef_1195 := by
  intro _ aux_sym_725 aux_sym_2090 _ g d e _ _ h S Γ b hS hH hb
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hS.loc b hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e0⟩ := h2 _ hq (ball_subset_ball (by linarith) hw)
  obtain ⟨han, aux_sym_7472⟩ := h1 σ hσ
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  have h_step_6258 : aux_sym_10005.aux_decl_7 ⟨0, 2, fun t => auxDef_2809 γ (σ (b + t • (w - b))).1⟩ :=
    ⟨two_pos, ((aux_sym_725 g).2.2 γ).1.comp (complex_lem_293 hf) fun t ht => hH _ (aux_sym_7472 _ (hl t ht)),
      fun t ht => hH _ (hS.aux_sym_940 γ hγ _ (aux_sym_7472 _ (hl t ht)))⟩
  have := aux_sym_2090 g _ h_step_6258 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  refine ⟨aux_sym_5466 γ (σ b), hS.aux_sym_940 γ hγ _ (aux_sym_7472 b (mem_ball_self hr)), ?_⟩
  have e1 : q = aux_sym_5466 γ (σ w) := e0
  rw [e1]
  norm_num at this
  exact this

end aux_sym_9078.aux_sym_6091
