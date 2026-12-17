import Proofs.NumberField.NumberFieldPlaceMvpoly140

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module aux_sym_4157
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs207 aux_sym_5167.V.aux_sym_280 aux_sym_5167.aux_sym_10058.aux_sym_5681
open Fintype (card)

private lemma aux_le_lem_4812 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private lemma aux_sym_6714 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private lemma of_mvpoly_poly_lem_7 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ}
    (h : AuxNs4315 g q) (hg : g ≤ g') : AuxNs4315 g' q :=
  ⟨h.1.trans hg, fun k => aux_sym_6714 (h.2 k) hg⟩

private lemma aux_lem_11972 {γ ι ζ φ : Type} {𝒜 : aux_sym_280 γ ι ζ φ} {g g' : ℕ} (h : AuxNs3237 g 𝒜)
    (hg : g ≤ g') : AuxNs3237 g' 𝒜 :=
  ⟨aux_sym_6714 h.1 hg, of_mvpoly_poly_lem_7 h.2.1 hg, fun f i => of_mvpoly_poly_lem_7 (h.2.2.1 f i) hg,
    fun f => of_mvpoly_poly_lem_7 (h.2.2.2 f) hg⟩

private lemma of_mvpoly_ideal_lem_5 (aux_sym_8186 : numberFieldDef_42) {γ σ ν ζ φ : Type}
    {𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ} {I : Ideal (MvPolynomial γ ℤ)} {e B B' : ℕ} {δ C r ρ : ℝ}
    (hB : B ≤ B') (h : AuxNs3439.numberFieldPlaceMvpolyDef_31 𝒜 I e B δ C r ρ) : AuxNs3439.numberFieldPlaceMvpolyDef_31 𝒜 I e B' δ C r ρ :=
  fun F _ _ J c t ϑ a b hs => h F J c t ϑ a b ((((aux_sym_8186 F).2 B).2.2 B' hB).trans hs)

private lemma aux_sym_2227 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (g : ℕ) :
    G (G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2) ≤ G^[9] g := by
  have sq := aux_le_lem_4812 hG
  have mono := hG.1
  have up : ∀ x, x ≤ G x := fun x => by nlinarith [sq x]
  have two : ∀ x, 2 * x ≤ G x := fun x => by nlinarith [sq x]
  have three : ∀ x, 3 * x ≤ G x := fun x => by nlinarith [sq x]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have aux_sym_2778 : g ≤ G g := up g
  have y2 : G g ≤ G (G g) := up _
  have h_step_28263 : G (G g) ≤ G (G (G g)) := up _
  have h1 : G (3 * g) ≤ G (G g) := mono (three g)
  have h2 : g + G (3 * g) ≤ G (G (G g)) := (two _).trans' (by omega)
  have h3 : G (g + G (3 * g)) ≤ G (G (G (G g))) := mono h2
  have aux_sym_9215 : G (G (G g)) ≤ G (G (G (G g))) := up _
  have h4 : 2 * g + G (g + G (3 * g)) ≤ G (G (G (G (G g)))) := (three _).trans' (by omega)
  have h5 : G (2 * g + G (g + G (3 * g))) ≤ G (G (G (G (G (G g))))) := mono h4
  have h_step_20990 : G (G (G (G g))) ≤ G (G (G (G (G g)))) := up _
  have h_step_31393 : G (G (G (G (G g)))) ≤ G (G (G (G (G (G g))))) := up _
  have aux_sym_10106 : G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 ≤
      G (G (G (G (G (G (G g)))))) := (three _).trans' (by have := sq g; omega)
  exact (mono aux_sym_10106).trans (up _)

theorem aux_lem_27391 : auxDef_6908 := by
  intro aux_sym_8186 lift a G G' aux_sym_5024 hsum hbase hdesc aux_sym_8200 γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r _
    hn hna aux_sym_4369 himp h_step_5822 hsize hδ hC hr
  rcases isEmpty_or_nonempty φ with hφ | hφ
  · have hQ : (1 : ℝ) ≤ Q + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
    refine ⟨1, by simpa using one_le_pow₀ hQ, ?_⟩
    intro F _ _ J c t ϑ a' b'
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact (IsEmpty.false (a' w)).elim
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hsize.2.2.2 f).1, fun i => (hsize.2.2.1 f i).1⟩
  have hN : 𝒜.W.natDegree ≤ g := hsize.2.1.1
  obtain ⟨E, k', h_step_19626, hE, hk, desc⟩ := hdesc 𝒜.W.natDegree g n k (by omega) hn
  have hb₁ : E + k' ≤ G (3 * g) := h_step_19626.trans (aux_sym_5024.1.1 (by omega))
  obtain ⟨τ, h_step_47604, hτ⟩ := hsum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬs, hℬ⟩ := hbase γ σ ν ζ φ 𝒜 g (2 * g + G (g + G (3 * g))) τ (by omega)
    (aux_lem_11972 hsize (by omega)) (aux_sym_6714 h_step_47604 (by
      have := aux_sym_5024.1.1 (show 𝒜.W.natDegree + E ≤ g + G (3 * g) by omega); omega))
  have et' : ℬ.AuxNs454 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, mvpolyPolyEvalDef_14]
  have imp' : ∀ (p : ℕ) [Fact p.Prime], k' < p → ∀ c, AuxNs1139 I c → wittMvpolyAlgHomDef_3 ℬ p n k' e c :=
    fun p _ hp c hc =>
      desc γ σ ν ζ φ 𝒜 I τ ℬ rfl hM aux_sym_4369 hτ hℬ p c e hc (himp p (hk.trans_lt hp) c hc)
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
  obtain ⟨ρ, hρ, h_step_48339⟩ := aux_sym_8200 γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e g₂ Q δ C r
    (by simp [hℬ.trivial]) hn hna et' imp' hcard (aux_lem_11972 hℬs (by omega))
    (hδ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hδ₀.le))
    (hC.trans (by exact_mod_cast hg)) hr
  have hG : G g₂ ≤ G' g := (aux_sym_2227 aux_sym_5024.1 g).trans (aux_sym_5024.2 g)
  refine ⟨ρ, ?_, lift γ σ ν ζ φ 𝒜 I g E τ ℬ e (G' g) δ C r ρ hE aux_sym_4369 hτ hℬ
    (of_mvpoly_ideal_lem_5 aux_sym_8186 hG h_step_48339)⟩
  have h_step_8417 : 0 < ρ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [pow_pos (by positivity : (0 : ℝ) < Q + 2) (G g₂)]
  calc (1 : ℝ) ≤ (Q + 2) ^ G g₂ * ρ := hρ
    _ ≤ (Q + 2) ^ G' g * ρ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hG) h_step_8417.le

end aux_sym_5167.AuxNs108
