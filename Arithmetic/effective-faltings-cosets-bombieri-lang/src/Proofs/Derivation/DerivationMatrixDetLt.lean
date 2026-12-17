module
public import Proofs.NumberField.NumberFieldDerivationMatrix
public import Proofs.NumberField.NumberFieldDerivationKaehlerEq
public import Proofs.Derivation.DerivationMatrixDetLe2
public import Proofs.Derivation.DerivationMvpolyList

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416.AuxNs6660 AuxNs4790

section Bounds
variable {G : ℕ → ℕ}

private theorem aux_sym_3933 (hG : aux_sym_8606 G) (b : ℕ) : b < G b := by
  have := (Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b)
  omega

private theorem aux_le_lem_5527 (hG : aux_sym_8606 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := aux_sym_3933 hG (G^[i] b)
    omega

private theorem aux_le_lem_2440 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans ((Nat.le_add_right _ _).trans (aux_le_lem_5527 hG m b')))

end Bounds

private theorem aux_lem_3156 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R}
    (hx : aux_sym_9536 g y x) (h : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem aux_lem_9341 : AuxNs6660 := by
  intro hDF h_step_11496 hFE G G' aux_sym_5952 hL g k _ _ V q s 𝒜 aux_sym_1508 K D φ κ h i hsize aux_sym_2511 hU hK hκ hD hh O hO
  have hG : aux_sym_8606 G := aux_sym_5952.1
  obtain ⟨I, d, u, hd, ⟨c, h_step_29086, hc⟩, hu, aux_sym_6589⟩ :=
    hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • aux_sym_245 𝒜.τ) κ h O hU (𝒜.aux_sym_9165 i) hK hκ hD hh.1 hO
  let y : Fin V.dim → V.K := 𝒜.t i ∘ I
  let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
  have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
  have aux_sym_4336 : κ⁻¹ * φ = c * aux_sym_211 (fun j => aux_sym_1508 j) y :=
    eq_of_number_field_derivation_lem_2 hFE (h_step_11496 k V) aux_sym_1508 aux_sym_2511 hc
  have h_step_18868 : κ ≠ 0 := by
    obtain ⟨x, hx⟩ := hU
    exact (div_ne_zero_iff.1 (hκ x hx).1).1
  have h_step_1004 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_step_15598 : c * aux_sym_211 (fun j => aux_sym_1508 j) y ≠ 0 := aux_sym_4336 ▸ mul_ne_zero (inv_ne_zero h_step_18868) h_step_1004
  have hc0 : c ≠ 0 := left_ne_zero_of_mul h_step_15598
  have h_step_35628 : aux_sym_211 (fun j => aux_sym_1508 j) y ≠ 0 := right_ne_zero_of_mul h_step_15598
  have h_step_53807 : κ / φ * aux_sym_211 (fun j => aux_sym_1508 j) y = c⁻¹ := by
    have hφ : φ = κ * (c * aux_sym_211 (fun j => aux_sym_1508 j) y) := by
      rw [← aux_sym_4336, ← mul_assoc, mul_inv_cancel₀ h_step_18868, one_mul]
    rw [hφ]
    field_simp
  have hvc : 1 ≤ O.valuation c⁻¹ := by
    have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 h_step_29086
    calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1
  have h_step_4516 : aux_sym_211 d' u = aux_sym_211 (fun j => aux_sym_1508 j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
    matrix_det_eq_of_derivation_lem_18 aux_sym_2511 d' u
  have hjm : aux_sym_211 (fun j => aux_sym_1508 j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
    matrix_det_eq_of_derivation_lem_13 aux_sym_2511 d' hd'
  have h_step_4656 : aux_sym_211 d' u = aux_sym_211 d u := rfl
  rw [h_step_4656] at h_step_4516
  have key : κ / φ * h * (Matrix.of fun a j => aux_sym_1508 j (u a) / u a).det =
      (h * aux_sym_211 d u / ∏ a, u a) * c⁻¹ := by
    rw [matrix_det_eq_of_derivation_lem_15, ← h_step_53807]
    linear_combination (-(κ / φ * h * aux_sym_211 (fun j => aux_sym_1508 j) u / ∏ a, u a)) * hjm +
      (-(h / (∏ a, u a) * (κ / φ * aux_sym_211 (fun j => aux_sym_1508 j) y))) * h_step_4516
  have hdim : V.dim ≤ g := by
    have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    have := hsize.1
    omega
  have h_step_40805 : G^[G^[99] g] g ≤ G' g := by simpa only [Function.iterate_one, aux_sym_1727] using aux_sym_5952.2 g
  have h_step_46925 : g + 6 ≤ G^[99] g := (by omega : g + 6 ≤ g + 99).trans (aux_le_lem_5527 hG 99 g)
  have hle : ∀ m, m ≤ g + 6 → G^[m] g ≤ G' g := fun m hm =>
    (aux_le_lem_2440 hG (hm.trans h_step_46925) le_rfl).trans h_step_40805
  refine ⟨u, fun a => ?_, ?_⟩
  · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
    · rw [hl]
      exact aux_lem_3156 (hsize.2 i l) ((aux_le_lem_5527 hG 0 g).trans (hle 0 (by omega)))
    · rw [hl]
      have h_step_35907 : ∀ l j, aux_sym_9536 (G^[6] g) 𝒜.τ (d' l (𝒜.τ j)) :=
        of_derivation_lem_92 hG hL 𝒜.independent hdim aux_sym_2511 (fun a => hsize.2 i (I a)) d' hd'
      have aux_sym_2965 := of_derivation_list_lem_2 hG hL 𝒜.independent
        (hdim.trans ((Nat.le_add_right _ _).trans (aux_le_lem_5527 hG 6 g))) d' h_step_35907
        (aux_lem_3156 hh.2 ((Nat.le_add_right _ _).trans (aux_le_lem_5527 hG 6 g))) L
      rw [← Function.iterate_add_apply] at aux_sym_2965
      exact aux_lem_3156 aux_sym_2965 (hle _ (by omega))
  · rw [key, map_mul]
    exact one_le_mul aux_sym_6589 hvc

end aux_sym_5167.AuxNs416
