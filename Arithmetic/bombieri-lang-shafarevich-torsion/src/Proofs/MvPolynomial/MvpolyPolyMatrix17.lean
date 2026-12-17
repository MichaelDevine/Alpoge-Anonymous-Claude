module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.MvPolynomial.MvpolyIdealMem

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype

variable {g M s : ℕ} (T : AuxNs4691 g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.aux_sym_257 d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (h_step_32307 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (h_step_19501 : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (h_step_26873 : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

def mvpolySubmoduleIdealDef_2 : Cone :=
  { T.cone with
    I := Ideal.span (Set.range f)
    aux_sym_6678 := fun G hG m => aux_sym_5167.AuxStruct51.ideal_mem_of_mvpoly_lem_14 _ f hf hG m
    integral := hq
    aux_sym_4722 := fun α i => Ideal.subset_span (h_step_32307 α i)
    Δ := Δ
    fld_2181 := fun α => by
      obtain ⟨n, hn, h⟩ := hΔ α
      obtain ⟨m, hm⟩ := T.cone.fld_2181 α
      refine ⟨m, fun d hd => hm ?_⟩
      rw [h, MvPolynomial.coeff_smul, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) hd
    matrix_fld_6 := h_step_19501
    span := fun α G hG => by
      have h := h_step_26873 α
      induction hG using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add]
        exact add_mem hx hy
      | smul a x _ hx =>
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ a hx }

theorem aux_lem_16459 (hI : ∀ j, f j ∈ T.cone.I) :
    (mvpolySubmoduleIdealDef_2 T f Δ hf hq h_step_32307 hΔ h_step_19501 h_step_26873).AuxNs431 g M := by
  obtain ⟨hk, aux_sym_7857, aux_sym_3847, value, c, hc, h_step_38824⟩ := T.aux_lem_261
  refine ⟨hk, aux_sym_7857, aux_sym_3847, value, c, hc, fun τ hτ => ?_⟩
  obtain ⟨h₁, ⟨α, hα⟩, h₃, h₄⟩ := h_step_38824 τ hτ
  have hle : Ideal.span (Set.range f) ≤ T.cone.I := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hI j)
  refine ⟨fun G hG => h₁ G (hle hG), ⟨α, fun h₀ => hα ?_⟩, h₃, h₄⟩
  obtain ⟨n, -, he⟩ := hΔ α
  rw [he, map_nsmul]
  exact (congrArg (n • ·) h₀).trans (smul_zero n)

private theorem mvpoly_coeff_le_lem_8 {σ : Type} {s : ℕ} (k : ℕ) {P : MvPolynomial σ ℤ} (h : aux_sym_388 s P) :
    P.totalDegree ≤ 2 ^ (s + k) ∧ ∀ a, |P.coeff a| ≤ ((2 ^ (s + k) : ℕ) : ℤ) := by
  have h₂ : 2 ^ s ≤ 2 ^ (s + k) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  refine ⟨h.1.trans (Nat.lt_two_pow_self.le.trans h₂), fun a => ?_⟩
  have hc : (P.coeff a).natAbs ≤ 2 ^ s := by
    by_cases ha : a ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
    · rw [notMem_support_iff.mp ha, Int.natAbs_zero]
      exact Nat.zero_le _
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hc.trans h₂

theorem of_mvpoly_poly_lem_9 (h : AuxNs2363 T s) (hfb : ∀ j, aux_sym_388 s (f j)) (h_step_27241 : ∀ α, aux_sym_388 s (Δ α))
    (hqb : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ AuxNs4315 s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) :
    (mvpolySubmoduleIdealDef_2 T f Δ hf hq h_step_32307 hΔ h_step_19501 h_step_26873).AuxNs597 (2 ^ (s + auxDef_4242 g)) := by
  choose q hqm h_step_40234 h_step_37704 using hqb
  have hsS : s ≤ 2 ^ (s + auxDef_4242 g) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))
  have hframe : card (aux_sym_10374 g M) ≤ card (Frame g M) := by
    rw [card_fun]
    exact Nat.le_self_pow (by simp) _
  have h_step_29544 := h.level
  obtain ⟨τ, _, y, hy, -, hι, -⟩ := h.sized
  rw [card_sum, card_sum] at hι
  have hθ : card T.cone.θ ≤ s := by
    rw [card_congr T.aux_sym_7857]
    omega
  have hΦ : card T.cone.Φ ≤ s := by
    rw [card_congr T.aux_sym_3847]
    omega
  refine ⟨Finset.univ.image f, q, ?_, ?_, ?_, fun y => ⟨hqm y, h_step_37704 y, (h_step_40234 y).1.trans hsS,
    fun k => mvpoly_coeff_le_lem_8 _ ((h_step_40234 y).2 k)⟩, hθ.trans hsS, (by omega : card T.cone.η ≤ s).trans hsS,
    hΦ.trans hsS, h.aux_sym_9480.2.2.2.1.trans hsS, fun y => (h.weight y).trans hsS, ?_,
    fun f => mvpoly_coeff_le_lem_8 _ (h.aux_sym_4531.1 f), fun α => mvpoly_coeff_le_lem_8 _ (h_step_27241 α), fun α i => ?_⟩
  · show Ideal.span ((Finset.univ.image f : Finset _) : Set (MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)) =
      Ideal.span (Set.range f)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · exact Finset.card_image_le.trans ((Finset.card_univ.trans (card_fin s)).le.trans hsS)
  · intro G hG
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hG
    exact mvpoly_coeff_le_lem_8 _ (hfb j)
  · change T.cone.k₁ ≤ _
    rw [T.k₁_eq]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  · obtain ⟨j, hj⟩ := h_step_32307 α i
    have hb := mvpoly_coeff_le_lem_8 (auxDef_4242 g) (hfb j)
    rw [hj] at hb
    exact hb

end aux_sym_5167.aux_sym_6953.AuxNs5683
