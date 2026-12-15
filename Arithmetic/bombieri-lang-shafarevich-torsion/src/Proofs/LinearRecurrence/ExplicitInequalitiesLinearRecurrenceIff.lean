module
public import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyWeightedPart2
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial MatrixLinearNs24

theorem linear_recurrence_iff_lem_42 (𝒞 : Cone) (g e b : ℕ) :
    𝒞.IsMvpolyPolyWeightedHomogExistsPred g e b ↔ ∃ p₁, 𝒞.IsMvpolyPolyWeightedHomogExistsPred44 g e b p₁ :=
  ⟨fun ⟨root, q, p₁, h⟩ => ⟨p₁, root, q, h⟩, fun ⟨p₁, root, q, h⟩ => ⟨root, q, p₁, h⟩⟩

theorem linear_recurrence_prop_lem_54 {𝒞 : Cone} {g e b p₁ p₂ : ℕ} (hp : p₁ ≤ p₂)
    (h : 𝒞.IsMvpolyPolyWeightedHomogExistsPred44 g e b p₁) : 𝒞.IsMvpolyPolyWeightedHomogExistsPred44 g e b p₂ := by
  obtain ⟨root, q, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨root, q, h₁, h₂, h₃, fun p _ hp' => h₄ p (hp.trans_lt hp')⟩

theorem linear_recurrence_prop_lem_182 {𝒞 : Cone} {g e b : ℕ} {p₁ p₂ : ℕ → ℕ} (hp : ∀ d, p₁ d ≤ p₂ d)
    (h : 𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b p₁) : 𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b p₂ :=
  fun d p _ hp' => h d p ((hp d).trans_lt hp')

theorem linear_recurrence_prop_lem_198 {𝒞 : Cone} {c c' : ℕ} (hc : c ≤ c') (h : 𝒞.IsMvpolyPolyNatDegExistsPred12 c) :
    𝒞.IsMvpolyPolyNatDegExistsPred12 c' := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, hq, hsum.trans hc⟩

theorem linear_recurrence_exists_lem_92 (𝒞 : Cone) : ∃ c, 𝒞.IsMvpolyPolyNatDegExistsPred12 c := by
  choose q hq using 𝒞.integral
  exact ⟨_, q, fun y _ => hq y, le_rfl⟩

theorem linear_recurrence_prop_lem_52 {𝒞 : Cone} {s : ℕ} (h : 𝒞.AbelianHeightsNs38 s) :
    𝒞.IsMvpolyPolyNatDegExistsPred12 (s * s) := by
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := h
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.1⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem linear_recurrence_le_lem_54 {p₁ p₂ b b' c c' : ℕ} (hp : p₁ ≤ p₂) (hb : b ≤ b') (hc : c ≤ c') :
    wittSubspaceDef_546 p₁ b c ≤ wittSubspaceDef_546 p₂ b' c' :=
  max_le_max hp (add_le_add hb hc)

theorem computable_eq_lem_436 : Primrec fun x : ℕ × ℕ × ℕ => wittSubspaceDef_546 x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem linear_recurrence_eq_of_computable_lem_20 : Computable fun x : ℕ × ℕ × ℕ => wittSubspaceDef_546 x.1 x.2.1 x.2.2 :=
  computable_eq_lem_436.to_comp

theorem linear_recurrence_eq_lem_180 :
    Primrec fun x : ℕ × ℕ × ℕ => wittSubspaceDef_972 x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem linear_recurrence_eq_of_computable_lem_42 :
    Computable fun x : ℕ × ℕ × ℕ => wittSubspaceDef_972 x.1 x.2.1 x.2.2 :=
  linear_recurrence_eq_lem_180.to_comp

theorem linear_recurrence_le_lem_106 {g : ℕ} (hg : 0 < g) : g < g * abelianHeightsDef_282 g - 2 := by
  have h : 5 ≤ abelianHeightsDef_282 g := by
    unfold abelianHeightsDef_282
    omega
  have := Nat.mul_le_mul_left g h
  omega

theorem linear_recurrence_prop_of_prime_lem (h_step_hyp_26672 : IsPrimeTotDegExistsPred) (hoff : IsWeightedHomogPrimeCoeffExistsPred)
    (h_step_hyp_12932 : IsPrimeCoeffExistsPred) {𝒞 : Cone} {c : ℕ} (hc : 𝒞.IsMvpolyPolyNatDegExistsPred12 c) {p : ℕ}
    [Fact p.Prime] {k D : Type} [Field k] [Infinite k] [Finite D]
    {x : D → ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) k} (hx : ∀ j, 𝒞.IsWittSubspacePropPred52 (x j)) {g e b b' : ℕ} (hb : b ≤ b')
    (h_step_hyp_57970 : b = b' ∨ 0 < b ∨ g < e) (hp : b' + c < p) {P : 𝒞.Φ → CoreArithmeticNs16 k 𝒞.depth}
    (hP : 𝒞.PrimeStruct148 x g (p * e + b) P) :
    ∃ P' : 𝒞.Φ → CoreArithmeticNs16 k 𝒞.depth, 𝒞.PrimeStruct148 x g (p * e + b') P' ∧
      ∀ f, (P' f).totalDegree ≤ p * (e + 1) := by
  have hQ : ∃ Q : 𝒞.Φ → CoreArithmeticNs16 k 𝒞.depth, 𝒞.PrimeStruct148 x g (p * e + b') Q := by
    rcases h_step_hyp_57970 with rfl | h_step_hyp_57970
    · exact ⟨P, hP⟩
    have hw : ¬ p ∣ p * e + b ∨ p * g < p * e + b := by
      refine h_step_hyp_57970.imp (fun h0 hdvd => ?_) fun IsSumExistsPred28 => ?_
      · have := Nat.le_of_dvd h0 ((Nat.dvd_add_right (dvd_mul_right p e)).mp hdvd)
        omega
      · have := Nat.mul_lt_mul_of_pos_left IsSumExistsPred28 (Fact.out : p.Prime).pos
        omega
    have h := h_step_hyp_12932 𝒞 p k D x g (p * e + b) (b' - b) P (fun j => ?_) hP
    · rwa [add_assoc, Nat.add_sub_cancel' hb] at h
    · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
      exact hoff 𝒞 p k (x j) g _ (P f) (hx j).1 (hP.homogeneous f) (hP.discr_log_abs_le_lem_54 f) hf hw
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨P', hP', IsPolyCoeffNatDegLePred6⟩ := h_step_hyp_26672 𝒞 c hc p k D x g _ Q hx hQ
  refine ⟨P', hP', fun f => (IsPolyCoeffNatDegLePred6 f).trans ?_⟩
  rw [mul_add, mul_one]
  omega

theorem linear_recurrence_prop_lem_160 (core_arithmetic_le_lem_6836 : IsMvpolyPolyIdealExistsPred102) (h_step_hyp_62192 : IsMvpolyPolyWeightedHomogEqZeroPred2)
    (h_step_hyp_26672 : IsPrimeTotDegExistsPred) (hoff : IsWeightedHomogPrimeCoeffExistsPred) (h_step_hyp_12932 : IsPrimeCoeffExistsPred) :
    IsWittSubspaceLePred108 wittSubspaceDef_546 := by
  intro 𝒞 g e b b' p₁ c hg ⟨root, q, witt_subspace_prop_of_mvpoly_poly_lem_138, hq, h_step_hyp_25696, hA⟩ hc hb h_step_hyp_57970 d p _ hp x hx
  obtain ⟨c₀, hc₀⟩ := core_arithmetic_le_lem_6836 𝒞
  obtain ⟨hsep, h_step_hyp_47064⟩ := hA p ((le_max_left _ _).trans_lt hp)
  obtain ⟨P, hP⟩ := h_step_hyp_62192 𝒞 p _ root q g (p * e + b) c₀ witt_subspace_prop_of_mvpoly_poly_lem_138 hq h_step_hyp_25696 hsep (fun ω hω => by
    obtain ⟨𝒮, 𝒜, hρ, hdim, hw⟩ := h_step_hyp_47064 ω hω
    rw [← hdim]
    exact hc₀ p _ _ 𝒮 𝒜 _ hρ (hdim ▸ hg) hw) _ x hx
  obtain ⟨P', h, IsPolyCoeffNatDegLePred6⟩ := linear_recurrence_prop_of_prime_lem h_step_hyp_26672 hoff h_step_hyp_12932 hc hx hb h_step_hyp_57970
    ((le_max_right _ _).trans_lt hp) hP
  exact ⟨P', fun f => ⟨h.homogeneous f, IsPolyCoeffNatDegLePred6 f, h.discr_log_abs_le_lem_54 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem linear_recurrence_prop_lem_146 (h : IsWittSubspaceLePred108 wittSubspaceDef_546) :
    IsWittSubspaceLePred22 wittSubspaceDef_972 :=
  fun 𝒞 g e b b' p₁ s hg hA hs =>
    h 𝒞 g e b b' p₁ (s * s) hg hA (linear_recurrence_prop_lem_52 hs)

theorem linear_recurrence_prop_lem_80 (h_step_hyp_26672 : IsPrimeTotDegExistsPred) (hoff : IsWeightedHomogPrimeCoeffExistsPred)
    (h_step_hyp_12932 : IsPrimeCoeffExistsPred) : IsWittSubspaceLePred196 wittSubspaceDef_546 := by
  intro 𝒞 g e b b' c p₁ hS hc hb h_step_hyp_57970 d p _ hp x hx
  obtain ⟨P, IsPolyCoeffNatDegLePred6, coeff_ne_zero_of_val_lem, h_step_hyp_28838⟩ := hS d p ((le_max_left _ _).trans_lt hp) x hx
  obtain ⟨P', h, IsPolyCoeffNatDegLePred6⟩ := linear_recurrence_prop_of_prime_lem h_step_hyp_26672 hoff h_step_hyp_12932 hc hx hb h_step_hyp_57970
    ((le_max_right _ _).trans_lt hp) ⟨fun f => (IsPolyCoeffNatDegLePred6 f).1, fun f => (IsPolyCoeffNatDegLePred6 f).2.2, coeff_ne_zero_of_val_lem,
      fun S _ _ y hy => (h_step_hyp_28838 S y hy).1, fun S _ _ y hy => (h_step_hyp_28838 S y hy).2⟩
  exact ⟨P', fun f => ⟨h.homogeneous f, IsPolyCoeffNatDegLePred6 f, h.discr_log_abs_le_lem_54 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

end Arithmetic2.AbelianHeights.ExplicitInequalities
