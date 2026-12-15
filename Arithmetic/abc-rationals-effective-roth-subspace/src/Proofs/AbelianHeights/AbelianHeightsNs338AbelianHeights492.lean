import Proofs.WittSubspace.AbelianHeightsNs338DerivSumEq

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Arithmetic2 MvPolynomial NumberField PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V
    PolynomialRingsNs1930.WittSubspaceNs138
  Arithmetic2.V.EffectiveForm

theorem abelian_heights_prop_lem_492 {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → ℚ} (H : IsMvpolyPolyInfPlaceExistsPred10 e h t)
    (he : e ≤ e') (hh : h ≤ h') :
    IsMvpolyPolyInfPlaceExistsPred10 e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩

theorem PolynomialRingsRepresentsNs.abelian_heights_eq_lem_2290 {Φ : Type} {v : Φ → ℚ} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : ℚ × ℚ × ℤ × ℤ}
    (h : PolynomialRingsRepresentsNs v b μ y) (u : Bool × Bool → ℚˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (prodDef_142 v u) =
        coreArithmeticDef_68 u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [coreArithmeticDef_68, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp

theorem ComplexAnalyticNs64.abelian_heights_ne_zero_lem {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ}
    {κ : ComplexAnalyticNs64 σ s s' r}
    {z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' ℚ} (h : κ.Regular2 z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i,
        (κ.wittSubspaceDef_20 z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero,
    (h.2.2 _).ne_zero, one_ne_zero, mul_ne_zero (by split_ifs <;> positivity) (h.2.2 _).ne_zero]

theorem abelian_heights_exists_lem_126 {r K k l y : ℕ} (hr : 0 < r) (hK : r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) :
    ∃ l', l' + (r - 1) * (l + 10 * K + 10 + 1) = r * (l - y - 4) ∧ l' ≤ l + 10 * K + 10 ∧
      2 * k * (K * (l + 10 * K + 10 - l') + 4 * (K + 1) ^ 2) ≤ l' ∧ 10 * K + 10 ≤ l := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨T, hT⟩ : ∃ T, T = (K + 1) * (y + K + 1) := ⟨_, rfl⟩
  have h₁ : r * (y + 10 * K + 15) + (y + 10 * K + 15) ≤ 15 * T :=
    (Nat.succ_mul _ _).ge.trans ((Nat.mul_le_mul (by omega : _ ≤ K + 1)
        (by omega : _ ≤ 15 * (y + K + 1))).trans_eq
      (by rw [hT]; ring))
  have h₂ : 100 * (k * ((K + 1) * T)) ≤ l := le_of_eq_of_le (by rw [hT]; ring) hl
  have h₃ : T ≤ k * ((K + 1) * T) := (Nat.le_mul_of_pos_left _ K.succ_pos).trans
      (Nat.le_mul_of_pos_left _ hk)
  have h₄ : (K + 1) ^ 2 ≤ (K + 1) * T := by
    rw [sq, hT]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : r * (y + 10 * K + 15) + (y + 4) ≤ l)
  refine ⟨t, ?_, by omega, ?_, by omega⟩
  · rw [show r * (y + 10 * K + 15) + (y + 4) + t - y - 4 =
        r * (y + 10 * K + 15) + t by omega, Nat.succ_sub_one,
      Nat.succ_eq_add_one]
    ring
  · have h₅ : K * (r * (y + 10 * K + 15) + (y + 4) + t + 10 * K + 10 - t) ≤ (K + 1) * (15 * T) :=
      Nat.mul_le_mul K.le_succ (by omega)
    refine (Nat.mul_le_mul_left _ (by linarith : _ ≤ 19 * ((K + 1) * T))).trans ?_
    linarith

theorem abelian_heights_eq_lem_2256 : IsWittSubspaceEqPred904 := by
  classical
  rintro witt_subspace_eq_of_mvpoly_poly_lem_350 h_card_hyp_78 h_step_hyp_7826 a G G' ⟨coreArithmeticDef_1626, up⟩ hM hF σ _ _ r 𝓛 K k δ l y g Q x V A J Λ hr hs hk hK hδ hy
      hl ha hg h_le_hyp_8720
    ⟨γ', _, c', r', ν, h_step_hyp_18350, hc', hr', hq, hN⟩ matrix_eq_zero_lem_168 hH h_eq_hyp_1620
  obtain ⟨mono, tensorPower, add, -⟩ := (witt_subspace_eq_of_mvpoly_poly_lem_350 a).2.2 G coreArithmeticDef_1626
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := abelian_heights_exists_lem_126 hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => h_step_hyp_7826 σ γ Φ ψ
      (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have h_le_hyp_8842 : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have h_step_hyp_62816 : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec h_le_hyp_8842 h_step_hyp_62816
  generalize l + 10 * K + 10 = D at sec h_le_hyp_8842 e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g :=
      fun e he => tensorPower 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have CoreArithmeticNs1616 : W ≤ G^[1] g := h_step_hyp_62816.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 CoreArithmeticNs1616).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W CoreArithmeticNs1616 CoreArithmeticNs1616).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have h_le_hyp_5288 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have h_le_hyp_4538 : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have h_step_hyp_60344 : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have h_step_hyp_5470 : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono tensorPower add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have h_eq_hyp_4494 : 0 ≤ Λ := by
    obtain ⟨-, -, m₀, m₁, -, -, h, -⟩ := hN
    exact le_trans (by exact_mod_cast Real.log_natCast_nonneg (m₀ * m₁)) h
  have H1 : 1 + Λ ≤ 𝓛.height_2 + Λ := add_le_add (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (𝓛.height_2 + Λ) ≤ J := fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) matrix_eq_zero_lem_168
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _
        (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have CoreArithmeticNs1878 : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : 𝓛.height_2 + Λ ≤ J := by simpa using matrix_linear_mem_of_mvpoly_poly_lem_134 1 (Nat.mul_pos (by omega) (by omega))
  have ConvexMeasureNs1902 : 0 ≤ J := by linarith
  obtain ⟨u, inf_place_fld_8, κ₁, u₁, tensorLiouvilleDef_56, u₃, u₄, u₅⟩ :=
      h_card_hyp_78 σ r r' _ K k D W l' 𝓛 (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂ h_le_hyp_8842 e₃
    h_le_hyp_8720 hN ((mul_le_mul_of_nonneg_left H1 (Nat.cast_nonneg _)).trans
      (matrix_linear_mem_of_mvpoly_poly_lem_134 _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega)
          (Nat.le_mul_of_pos_left _ (by omega))))) hH h_eq_hyp_1620
  rcases hM σ γ' _ r r' δ g D W l' 𝓛 (Fintype.equivFin σ).symm c' x V A ν Λ hs
      (by omega) hr' e₂ h_le_hyp_8842 h_step_hyp_62816 hg h_step_hyp_18350 hc' hδ h_le_hyp_8720 hN hq
    with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, submoduleDef_50, pt, core_arithmetic_eq_lem_15176, hz, all⟩
  · refine abelian_heights_prop_lem_492 h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := matrix_linear_mem_of_mvpoly_poly_lem_134 ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (tensorLiouvilleDef_56 _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (tensorLiouvilleDef_56 _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := submoduleDef_50 ℚ c _ ϑ v sat pt
  rw [hz] at rep
  have artinGaloisDef_934 := fun f i => ((rep f).2.2 i).abelian_heights_eq_lem_2290 u (ComplexAnalyticNs64.abelian_heights_ne_zero_lem (rep f).1 h_le_hyp_8720.ne_zero i)
  have wittSubspaceDef_534 := fun f => (rep f).2.1.abelian_heights_eq_lem_2290 u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have IsMvpolyPolyCardExistsPred10 : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, Bounded2 (G g) P → Bounded2 g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type}
      {P : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => 2 ^ l + 1}, P ∈ IsSubmoduleAbsLePred p _ _ 1 (20 * K * W : ℕ) →
          P ∈ IsSubmoduleAbsLePred p _ _ 1 g₂ := fun h =>
    supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, h_eq_hyp_874, h_step_hyp_20948, h_step_hyp_58156, h_step_hyp_53786⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine abelian_heights_prop_lem_492 (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q
    ⟨v₁, v₂, v₃.trans le, IsMvpolyPolyCardExistsPred10 h_eq_hyp_874, ⟨h_step_hyp_20948.1.trans le, fun i => IsMvpolyPolyCardExistsPred10 (h_step_hyp_20948.2 i)⟩, fun f =>
    ⟨(h_step_hyp_58156 f).1.trans le, fun i => IsMvpolyPolyCardExistsPred10 ((h_step_hyp_58156 f).2 i)⟩, fun b => IsMvpolyPolyCardExistsPred10 (h_step_hyp_53786 b)⟩ ⟨size.1.trans le, fun f i =>
        ⟨(size.2 f i).1.trans le, fun b μ h => ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) ℚ
        (by rw [Module.finrank_self]; omega) J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (core_arithmetic_eq_lem_15176 f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ ConvexMeasureNs1902))
    (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I submoduleDef_50 p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := matrix_linear_mem_of_mvpoly_poly_lem_134 ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [h_le_hyp_5288, discr_rat, Int.cast_one, abs_one, Real.log_one]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := matrix_linear_mem_of_mvpoly_poly_lem_134 ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [h_le_hyp_5288]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₁ : ∑ l, AbcStatement.ht (x l) ≤ K * J := by simpa [AbcStatement.ht] using hH
    have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ h₁) (Nat.cast_nonneg (α := ℝ) (G g)),
        mul_le_mul_of_nonneg_right h₂ ConvexMeasureNs1902]
  · exact_mod_cast (by omega : 4 * K + 1 ≤ g₂)
  · exact (congrArg w (artinGaloisDef_934 _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (artinGaloisDef_934 _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.wittSubspaceDef_534 v u f = _ := wittSubspaceDef_534
    have h : J ≤ ExplicitBounds.infPlaceFinPlaceDef_2 (𝒩.classes.wittSubspaceDef_534 v u) f₀ f₁ := by
      simpa only [ExplicitBounds.infPlaceFinPlaceDef_2, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left (ConvexMeasureNs1902.trans h) (Nat.one_le_cast.2 (by omega)))

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
