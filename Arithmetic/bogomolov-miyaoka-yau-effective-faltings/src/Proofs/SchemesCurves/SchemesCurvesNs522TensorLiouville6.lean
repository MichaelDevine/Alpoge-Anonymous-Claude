import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs522PolynomialRingsIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

namespace ArtinGaloisNs1946

theorem tensorLiouvilleDef_6 {Ω : Type} [Field Ω] {μ ν ν' a b a' b' G : Ω} {k k' : ℕ} (m : μ ≠ 0) (n : ν ≠ 0) (n' : ν' ≠ 0) :
    1 * ((μ ^ k * ν * a) ^ k' * (ν' * b') ^ k) = G * ((ν * b) ^ k' * (μ ^ k' * ν' * a') ^ k) ↔
      1 * (a ^ k' * b' ^ k) = G * (b ^ k' * a' ^ k) := by
  rw [← mul_right_inj' (a := μ ^ (k * k') * ν ^ k' * ν' ^ k) (b := 1 * (a ^ k' * b' ^ k)) (by positivity)]
  refine Eq.congr ?_ ?_ <;> ring

variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
  {n₁ n₂ n₃ n₄ k k' : ℕ} {A : ∀ n, Fin n₁ → L n} {B : ∀ n, Fin n₂ → L n} {A' : ∀ n, Fin n₃ → L n}
  {B' : ∀ n, Fin n₄ → L n}

theorem ideal_prime_eq_zero_lem (hl : IsSurjIffPred 𝒰 ℓ) {b : ∀ n, Set (L n)} (h : ∀ n, Le (b n) k k' 1 (A n) (B n) (A' n) (B' n)) :
    Le {G | ∃ w, G = ℓ w ∧ ∀ᶠ n in 𝒰, w n ∈ b n} k k' 1 (fun i => ℓ fun n => A n i) (fun i => ℓ fun n => B n i)
      (fun i => ℓ fun n => A' n i) (fun i => ℓ fun n => B' n i) := by
  choose j i G h1 h2 using h
  obtain ⟨⟨j₀, i₀⟩, e⟩ : ∃ c, ∀ᶠ n in 𝒰, (j n, i n) = c :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun n => ⟨_, rfl⟩)
  refine ⟨j₀, i₀, fun a c => ⟨ℓ fun n => G n a c, ⟨_, rfl, .of_forall fun n => h1 n a c⟩, ?_⟩⟩
  simp only [one_mul, ← map_pow, ← map_mul] at h2 ⊢
  refine (SchemesCurvesNs528.polynomial_rings_iff_of_mvpoly_poly_lem hl).2 (e.mono fun n e => ?_)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact h2 n a c

theorem up (hl : IsSurjIffPred 𝒰 ℓ) {b : ∀ n, Set (L n)} {c : Set Ω} (hc : ∀ w, ℓ w ∈ c → ∀ᶠ n in 𝒰, w n ∈ b n)
    (h : Le c k k' 1 (fun i => ℓ fun n => A n i) (fun i => ℓ fun n => B n i) (fun i => ℓ fun n => A' n i)
      (fun i => ℓ fun n => B' n i)) : ∃ n, Le (b n) k k' 1 (A n) (B n) (A' n) (B' n) := by
  obtain ⟨j, i, h⟩ := h
  have : ∀ a c, ∀ᶠ n in 𝒰, ∃ G ∈ b n, 1 * (A n a ^ k' * B' n c ^ k) = G * (B n j ^ k' * A' n i ^ k) := fun a c => by
    obtain ⟨G, g1, g2⟩ := h a c
    obtain ⟨G, rfl⟩ := hl.1 G
    simp only [one_mul, ← map_pow, ← map_mul] at g2 ⊢
    filter_upwards [hc G g1, (SchemesCurvesNs528.polynomial_rings_iff_of_mvpoly_poly_lem hl).1 g2] with n u v using ⟨_, u, v⟩
  obtain ⟨n, hn⟩ := (eventually_all.2 fun a => eventually_all.2 (this a)).exists
  exact ⟨n, j, i, hn⟩

theorem trans {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {x y z : Ω} (h : IsAlgebraic K⟮x⟯ y)
    (h' : IsAlgebraic K⟮y⟯ z) : IsAlgebraic K⟮x⟯ z := by
  have le : K⟮y⟯ ≤ (algebraicClosure K⟮x⟯ Ω).restrictScalars K := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 h)
  have : IsAlgebraic (algebraicClosure K⟮x⟯ Ω) z :=
    h'.ringHom_of_comp_eq (inclusion le).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl
  exact this.restrictScalars _

end ArtinGaloisNs1946

open SchemesCurvesNs528 ArtinGaloisNs1946 in
theorem artin_galois_eq_lem_3792 (h : WittSubspaceStruct76) : SchemesCurvesNs522.Bounded2 := by
  classical
  intro Φ Φ'
  by_contra! H
  choose E L _ _ _ _ _ d S S' g g' le β hβ no using fun n : ℕ => H ⟨n.factorial, n.factorial_pos⟩
  let 𝒰 := hyperfilter ℕ
  obtain ⟨⟨K, _, e, he⟩, -⟩ := core_arithmetic_eq_lem_13762.val_fld_3948 𝒰 E
  obtain ⟨⟨Ω, _, ℓ, hl⟩, m⟩ := core_arithmetic_eq_lem_13762.val_fld_3948 𝒰 L
  obtain ⟨c0, ψ, hψ⟩ := m E K Ω e ℓ (fun k => algebraMap _ _) he hl
  have := c0 fun _ => inferInstance
  let _ := ψ.toAlgebra
  have := h.val_fld_3360 𝒰 E K e he fun _ => inferInstance
  obtain ⟨δ, hδ⟩ := h.val_fld_1952 𝒰 E L K Ω e ℓ he hl hψ d
  have key : ∀ (Φ : CoreArithmeticStruct470) (S : ∀ n, SchemesCurvesNs40 Φ (d n)) (T : SchemesCurvesNs40 Φ δ), (∀ n, adjoin (E n) (mvpolyPolyCoeffDef (S n).q) = ⊤) →
      IsSchemesCurvesPropPred44 𝒰 ℓ (fun n => (S n).q) T.q → ∃ (N : ℕ) (x : ∀ n, L n) (s : Finset Ω), δ (ℓ x) ≠ 0 ∧
        mvpolyPolyCoeffDef T.q ⊆ adjoin K (s : Set Ω) ∧ (∀ z ∈ s, IsAlgebraic K⟮ℓ x⟯ z) ∧ ∀ᶠ n in 𝒰, Transcendental (E n) (x n) ∧
          FiniteDimensional (E n)⟮x n⟯ (L n) ∧ finrank (E n)⟮x n⟯ (L n) ≤ N := fun Φ S T g lim => by
    obtain ⟨O, u, N, h_mem_hyp_4180, hO⟩ := h.val_fld_3334 Φ _ T.smooth
    obtain ⟨x, x1, core_arithmetic_le_lem_5742, -, s, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := hO K Ω δ T h_mem_hyp_4180
    obtain ⟨x, rfl⟩ := hl.1 x
    refine ⟨N, x, s, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, ?_⟩
    filter_upwards [(lim.1 O).1 h_mem_hyp_4180, (lim.2 _ _).1 x1] with n a b
    obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, -⟩ := hO _ _ _ (S n) a
    obtain rfl := matrix_linear_eq_of_mvpoly_poly_lem_8 b core_arithmetic_le_lem_1694
    exact ⟨(h.val_fld_106 _ _ _ _ y2).1, h_val_hyp_172 (g n)⟩
  obtain ⟨T, lim, artinGaloisDef_970, matrix_linear_le_lem_412⟩ := h.val_fld_2072 𝒰 E L K Ω e ℓ he hl hψ Φ d δ S hδ
  obtain ⟨T', lim', h_step_hyp_26802, h_step_hyp_28180⟩ := h.val_fld_2072 𝒰 E L K Ω e ℓ he hl hψ Φ' d δ S' hδ
  obtain ⟨N, x, s, x0, s1, s2, ev⟩ := key Φ S T g lim
  obtain ⟨N', x', s', -, s1', s2', matrix_linear_ne_zero_of_mvpoly_poly_lem_16⟩ := key Φ' S' T' g' lim'
  obtain ⟨tr, sub⟩ := h.val_fld_106 K Ω δ _ x0
  have alg : IsAlgebraic K⟮ℓ x⟯ (ℓ x') := by
    have : ∀ n, ∃ G : MvPolynomial (Fin 2) (E n), (G ≠ 0 ∧ G.totalDegree ≤ 2 * max N N') ∧ ((∀ j,
        Transcendental (E n) (![x, x'] j n) ∧ FiniteDimensional (E n)⟮![x, x'] j n⟯ (L n) ∧
        finrank (E n)⟮![x, x'] j n⟯ (L n) ≤ max N N') → MvPolynomial.aeval (fun j => ![x, x'] j n) G = 0) := fun n => by
      by_cases c : ∀ j, Transcendental (E n) (![x, x'] j n) ∧ FiniteDimensional (E n)⟮![x, x'] j n⟯ (L n) ∧
        finrank (E n)⟮![x, x'] j n⟯ (L n) ≤ max N N'
      · obtain ⟨G, a1, a2, a3⟩ := core_arithmetic_eq_lem_13762.val_fld_1840 _ _ _ _ c
        exact ⟨G, ⟨a1, a2⟩, fun _ => a3⟩
      · exact ⟨1, ⟨one_ne_zero, by simp⟩, fun c' => (c c').elim⟩
    choose G g1 g2 using this
    obtain ⟨G', a1, -, -, polynomial_rings_le_lem_1128⟩ := core_arithmetic_eq_lem_13762.val_fld_606 𝒰 E L K Ω e ℓ he hl hψ _ G g1
    refine ((core_arithmetic_eq_lem_13762.val_fld_1536 K Ω 0 (fun i => ℓ (![x, x'] i)) G').2 0 tr).1 a1 ((polynomial_rings_le_lem_1128 _).trans ((hl.2 _).2 ?_)) 1
    filter_upwards [ev, matrix_linear_ne_zero_of_mvpoly_poly_lem_16] with n a b
    exact g2 n (Fin.forall_fin_two.2 ⟨⟨a.1, a.2.1, a.2.2.trans (le_max_left _ _)⟩, b.1, b.2.1,
      b.2.2.trans (le_max_right _ _)⟩)
  obtain ⟨M, d₀, fn, sM, hd⟩ := sub (s ∪ s') fun z hz => (Finset.mem_union.1 hz).elim (s2 z) fun a => trans alg (s2' z a)
  rw [Finset.coe_union, Set.union_subset_iff] at sM
  obtain ⟨R, ν, n0, submoduleDef_132, polynomialRingsDef_984⟩ := h.val_fld_4894 K Ω Φ δ T M d₀ _ (s1.trans (adjoin_le_iff.2 sM.1)) hd
  obtain ⟨R', ν', h_ne_zero_hyp_1888, h_step_hyp_48380, h_step_hyp_10148⟩ := h.val_fld_4894 K Ω Φ' δ T' M d₀ _ (s1'.trans (adjoin_le_iff.2 sM.2)) hd
  obtain ⟨U, hU, hq⟩ := core_arithmetic_eq_lem_13762.val_fld_4956 𝒰 L Ω ℓ β hl hβ
  have main := h.val_fld_4868 K M Φ Φ' d₀ R R' (fun O hO => by
    obtain ⟨P, p1, p2⟩ := h.val_fld_5522 𝒰 E L K Ω e ℓ he hl hψ (fun _ => inferInstance) this M fn O hO
    obtain ⟨j, i, c⟩ := ideal_prime_eq_zero_lem hl fun n => le n (P n) (p1 n)
    simp only [← artinGaloisDef_970, ← matrix_linear_le_lem_412, ← h_step_hyp_26802, ← h_step_hyp_28180, submoduleDef_132, polynomialRingsDef_984, h_step_hyp_48380, h_step_hyp_10148, tensorLiouvilleDef_6 x0 n0 h_ne_zero_hyp_1888] at c
    refine ⟨j, i, fun a b => ?_⟩
    obtain ⟨_, ⟨w, rfl, abelianHeightsDef_260⟩, complexAnalyticDef_38⟩ := c a b
    by_cases z : R.B j ^ Φ'.k * R'.A i ^ Φ.k = 0
    · refine ⟨0, zero_mem _, Subtype.ext ?_⟩
      have := congrArg Subtype.val z
      push_cast at this ⊢
      rw [complexAnalyticDef_38, this, mul_zero, zero_mul]
    · refine ⟨_, p2 _ w ?_ abelianHeightsDef_260, (div_mul_cancel₀ _ z).symm⟩
      have : ((R.B j ^ Φ'.k * R'.A i ^ Φ.k : M) : Ω) ≠ 0 := by simpa using z
      push_cast at this ⊢
      rw [complexAnalyticDef_38, mul_div_cancel_right₀ _ this]) (U.comap (algebraMap M Ω)) fun q => by
    rw [ValuationSubring.mem_comap, map_ratCast, Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem U q.num) (hq q.den)
  refine (up hl (c := U) (fun w hw => ?_) ?_).elim no
  · obtain ⟨N, hN⟩ := (hU w).1 hw
    filter_upwards [hN, (eventually_ge_atTop (N : ℕ)).filter_mono Nat.hyperfilter_le_atTop] with n a b
    obtain ⟨c, hc⟩ : N ∣ ⟨n.factorial, n.factorial_pos⟩ := PNat.dvd_iff.2 (Nat.dvd_factorial N.2 b)
    exact hc ▸ (hβ n).mono _ _ a
  · obtain ⟨j, i, c⟩ := main
    refine ⟨j, i, fun a b => ?_⟩
    obtain ⟨G, g1, g2⟩ := c a b
    simp only [← artinGaloisDef_970, ← matrix_linear_le_lem_412, ← h_step_hyp_26802, ← h_step_hyp_28180, submoduleDef_132, polynomialRingsDef_984, h_step_hyp_48380, h_step_hyp_10148, tensorLiouvilleDef_6 x0 n0 h_ne_zero_hyp_1888]
    exact ⟨G, g1, by exact_mod_cast g2⟩

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
