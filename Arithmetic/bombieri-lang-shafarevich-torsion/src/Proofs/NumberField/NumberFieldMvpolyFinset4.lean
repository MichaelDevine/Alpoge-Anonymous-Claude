import Proofs.NumberField.NumberFieldPlaceMvpoly37

noncomputable section
namespace aux_sym_5167.AuxNs395
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open MvPolynomial aux_sym_4157 Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open Fintype (card)
open aux_sym_5167.AuxNs108 (aux_sym_6738 auxDef_10386 aux_decl_136)
variable {F : Type} [Field F]

private theorem aux_sym_6714 {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aux_sym_7553 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : AuxNs455 σ r} {g g' : ℕ}
    (h : 𝓛.AuxNs32 g) (hg : g ≤ g') : 𝓛.AuxNs32 g' :=
  ⟨h.1.trans hg, fun i => aux_sym_6714 (h.2.1 i) hg, fun i => aux_sym_6714 (h.2.2 i) hg⟩

private theorem aux_le_lem_253 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : b ≤ G b :=
  calc b ≤ a + b + 2 := by omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    _ ≤ G b := hG.2 b

private theorem aux_sym_5700 [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 0 ≤ aux_decl_136 c₀ := by
  unfold aux_decl_136
  have : 0 ≤ ∑ k, ht (c₀ k) := Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (by positivity)
  linarith

private theorem mvpoly_le_lem_223 {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    (subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ f.totalDegree := by
  have h : subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ) = map (Int.castRingHom F) f := by
    induction f using MvPolynomial.induction_on with
    | C z => simp [subst]
    | add p q hp hq => simp_all [subst]
    | mul_X p i hp => simp_all [subst]
  rw [h]
  exact Finset.sup_mono (support_map_subset _ _)

private theorem aux_le_lem_112 {s r K k y l a : ℕ} (hK : s + r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) (ha : 2 ^ (l + 1) ≤ a) : (s + r + 1) ^ (s + 1) ≤ a := by
  have h1 : (s + r + 1) ^ (s + 1) ≤ (K + 1) ^ (K + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (K + 1) ^ (K + 1) ≤ 2 ^ ((K + 1) ^ 2) := by
    rw [sq, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have h3 : (K + 1) ^ 2 ≤ l :=
    calc (K + 1) ^ 2 ≤ 100 * k * (K + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ l := hl
  have h4 : 2 ^ ((K + 1) ^ 2) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem aux_lem_12358 : auxDef_1041 := by
  intro aux_sym_7170 a G hG hNF h_step_41943 h_step_10567 F _ _ σ _ _ r K k δ l y g Q 𝓛 c₀ x V A H η hr hs hk hK hρ hy hl ha h_step_15592 h_step_31185 hH h_step_9445 hη hQ
  have hle := aux_le_lem_253 hG
  have aux_sym_5406 : (card σ + r + 1) ^ (card σ + 1) ≤ a := aux_le_lem_112 hK hk hl ha
  have hcard : card σ ≤ a := (by omega : card σ ≤ card σ + r + 1).trans
    ((Nat.le_self_pow (by omega) _).trans aux_sym_5406)
  have h_step_43670 := aux_sym_5700 c₀
  have e₀ : 1 ≤ aux_sym_7889 F := (aux_sym_7170 F).1 ▸ ((aux_sym_7170 F).2 1).1
  have e₁ : aux_sym_7889 F ≤ η := (aux_sym_7170 F).1 ▸ (((aux_sym_7170 F).2 1).2.2 _ ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (hG.2 _))).trans hη
  have h_step_8519 : 0 ≤ H := hH ▸ Finset.sum_nonneg fun i _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have aux_sym_7114 : G (G g) ≤ G^[3] g := hle _
  rcases hNF F σ r 𝓛 c₀ g x V A aux_sym_5406 (fun i => (hρ i).imp fun f hf => hf.1) h_step_15592 h_step_31185 with hE | hR | hN
  · exact Or.inl hE
  · obtain ⟨h_step_9654, c', A', hS', h_step_18863, hs', hh', h_step_39170⟩ :=
      h_step_10567 F σ r (G g) 𝓛 c₀ x V A _ hcard (aux_sym_7553 h_step_15592 (hle g)) h_step_31185 hR
    refine Or.inr ⟨h_step_9654, c', A', aux_sym_7553 hS' aux_sym_7114, h_step_18863, hs', h_step_39170, hh'.trans ?_⟩
    gcongr
    beta_reduce
    push_cast
    exact le_max_of_le_left (by gcongr)
  · have aux_sym_8921 : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ := fun i => by
      obtain ⟨f, hf, hfd⟩ := hρ i
      rw [hf]
      exact (mvpoly_le_lem_223 _ _).trans hfd
    have hsum : ∑ i, ht (x i) ≤ K * H := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      nlinarith
    have hR := h_step_41943 F σ r 𝓛 c₀ K k δ l y (G g) Q x V A H _ hr hs hk hK aux_sym_8921 hy hl ha (aux_sym_7553 h_step_15592 (hle g)) h_step_31185 hN
      (le_trans (by
        rw [mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left e₁ (by positivity : (0 : ℝ) ≤ 2 ^ G g)])
          (by positivity)) hQ) hsum h_step_9445
    obtain ⟨h_step_9654, c', A', hS', h_step_18863, hs', hh', h_step_39170⟩ :=
      h_step_10567 F σ r (G (G g)) 𝓛 c₀ x V A _ hcard (aux_sym_7553 h_step_15592 ((hle g).trans (hle _))) h_step_31185 hR
    refine Or.inr ⟨h_step_9654, c', A', hS', h_step_18863, hs', h_step_39170, hh'.trans ?_⟩
    have : 0 ≤ H / ((Q : ℝ) + 1) := by positivity
    gcongr
    · exact le_rfl
    · exact le_max_right _ _

end aux_sym_5167.AuxNs395
