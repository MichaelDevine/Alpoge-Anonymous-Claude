import Proofs.WittSubspace.RelativeFormWittSubspaceStruct94Part2

noncomputable section
namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module AbcStatement
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52 Arithmetic2.V.CombinatoricsGraphNs30 Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Fintype (card)

private lemma witt_subspace_le_lem_598 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private lemma witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ}
    (h : PolynomialRingsNs1488 g q) (hg : g ≤ g') : PolynomialRingsNs1488 g' q :=
  ⟨h.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 k) hg⟩

private lemma witt_subspace_prop_lem_346 {γ ι ζ φ : Type} {𝒜 : CombinatoricsGraphNs30 γ ι ζ φ} {g g' : ℕ} (h : PolynomialRingsNs1084 g 𝒜)
    (hg : g ≤ g') : PolynomialRingsNs1084 g' 𝒜 :=
  ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h.1 hg, witt_subspace_prop_of_mvpoly_poly_lem_18 h.2.1 hg, fun f i => witt_subspace_prop_of_mvpoly_poly_lem_18 (h.2.2.1 f i) hg,
    fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 (h.2.2.2 f) hg⟩

private lemma witt_subspace_prop_of_mvpoly_poly_lem_30 (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceStruct50) {γ σ ν ζ φ : Type}
    {𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ} {I : Ideal (MvPolynomial γ ℤ)} {e B B' : ℕ} {δ C r ρ : ℝ}
    (hB : B ≤ B') (h : ExplicitInequalities.IsMvpolyPolyPropPred164 𝒜 I e B δ C r ρ) : ExplicitInequalities.IsMvpolyPolyPropPred164 𝒜 I e B' δ C r ρ :=
  fun F _ _ J c t ϑ a b hs => h F J c t ϑ a b ((((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 B).2.2 B' hB).trans hs)

private lemma abelian_heights_le_lem_248 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (g : ℕ) :
    G (G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2) ≤ G^[9] g := by
  have sq := witt_subspace_le_lem_598 hG
  have mono := hG.1
  have up : ∀ x, x ≤ G x := fun x => by nlinarith [sq x]
  have two : ∀ x, 2 * x ≤ G x := fun x => by nlinarith [sq x]
  have three : ∀ x, 3 * x ≤ G x := fun x => by nlinarith [sq x]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have core_arithmetic_le_lem_1694 : g ≤ G g := up g
  have y2 : G g ≤ G (G g) := up _
  have h_val_hyp_172 : G (G g) ≤ G (G (G g)) := up _
  have h1 : G (3 * g) ≤ G (G g) := mono (three g)
  have h2 : g + G (3 * g) ≤ G (G (G g)) := (two _).trans' (by omega)
  have h3 : G (g + G (3 * g)) ≤ G (G (G (G g))) := mono h2
  have IsWittSubspaceLtPred50 : G (G (G g)) ≤ G (G (G (G g))) := up _
  have h4 : 2 * g + G (g + G (3 * g)) ≤ G (G (G (G (G g)))) := (three _).trans' (by omega)
  have h5 : G (2 * g + G (g + G (3 * g))) ≤ G (G (G (G (G (G g))))) := mono h4
  have h_eventually_hyp_96 : G (G (G (G g))) ≤ G (G (G (G (G g)))) := up _
  have h_eq_hyp_5448 : G (G (G (G (G g)))) ≤ G (G (G (G (G (G g))))) := up _
  have core_arithmetic_eq_lem_23628 : G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 ≤
      G (G (G (G (G (G (G g)))))) := (three _).trans' (by have := sq g; omega)
  exact (mono core_arithmetic_eq_lem_23628).trans (up _)

theorem abs_le_lem_2054 : IsWittSubspaceEqPred794 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 lift a G G' core_arithmetic_exists_lem_630 hsum hbase hdesc mvpoly_poly_tot_deg_le_lem_206 γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r _
    hn hna measurableDef_2 himp h_lt_hyp_224 hsize hδ hC hr
  rcases isEmpty_or_nonempty φ with hφ | hφ
  · have hQ : (1 : ℝ) ≤ Q + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
    refine ⟨1, by simpa using one_le_pow₀ hQ, ?_⟩
    intro F _ _ J c t ϑ a' b'
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact (IsEmpty.false (a' w)).elim
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hsize.2.2.2 f).1, fun i => (hsize.2.2.1 f i).1⟩
  have hN : 𝒜.W.natDegree ≤ g := hsize.2.1.1
  obtain ⟨E, k', h_exp_eq_hyp_8, hE, hk, desc⟩ := hdesc 𝒜.W.natDegree g n k (by omega) hn
  have hb₁ : E + k' ≤ G (3 * g) := h_exp_eq_hyp_8.trans (core_arithmetic_exists_lem_630.1.1 (by omega))
  obtain ⟨τ, h_eq_hyp_8288, hτ⟩ := hsum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬs, hℬ⟩ := hbase γ σ ν ζ φ 𝒜 g (2 * g + G (g + G (3 * g))) τ (by omega)
    (witt_subspace_prop_lem_346 hsize (by omega)) (witt_subspace_prop_of_mvpoly_poly_lem_190 h_eq_hyp_8288 (by
      have := core_arithmetic_exists_lem_630.1.1 (show 𝒜.W.natDegree + E ≤ g + G (3 * g) by omega); omega))
  have et' : ℬ.ArtinGaloisNs90 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, mvpolyPolyDef_1352]
  have imp' : ∀ (p : ℕ) [Fact p.Prime], k' < p → ∀ c, MatrixLinearNs402 I c → IsWittPrimePropPred2 ℬ p n k' e c :=
    fun p _ hp c hc =>
      desc γ σ ν ζ φ 𝒜 I τ ℬ rfl hM measurableDef_2 hτ hℬ p c e hc (himp p (hk.trans_lt hp) c hc)
  set g₂ := G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 with hg₂
  have hcard : k' + e + card γ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤ g₂ := by
    simp only [Base, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit]
    nlinarith
  have hg : g ≤ g₂ := by nlinarith
  have hδ₀ : 0 < δ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨ρ, hρ, h_eq_hyp_8450⟩ := mvpoly_poly_tot_deg_le_lem_206 γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e g₂ Q δ C r
    (by simp [hℬ.trivial]) hn hna et' imp' hcard (witt_subspace_prop_lem_346 hℬs (by omega))
    (hδ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hδ₀.le))
    (hC.trans (by exact_mod_cast hg)) hr
  have hG : G g₂ ≤ G' g := (abelian_heights_le_lem_248 core_arithmetic_exists_lem_630.1 g).trans (core_arithmetic_exists_lem_630.2 g)
  refine ⟨ρ, ?_, lift γ σ ν ζ φ 𝒜 I g E τ ℬ e (G' g) δ C r ρ hE measurableDef_2 hτ hℬ
    (witt_subspace_prop_of_mvpoly_poly_lem_30 witt_subspace_eq_of_mvpoly_poly_lem_350 hG h_eq_hyp_8450)⟩
  have h_le_hyp_2296 : 0 < ρ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [pow_pos (by positivity : (0 : ℝ) < Q + 2) (G g₂)]
  calc (1 : ℝ) ≤ (Q + 2) ^ G g₂ * ρ := hρ
    _ ≤ (Q + 2) ^ G' g * ρ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hG) h_le_hyp_2296.le

end Arithmetic2.RelativeForm
