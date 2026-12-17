module
public import Proofs.WittVector.WittNumberFieldMvpoly30
public import Proofs.Polynomial.PolyRingHomFinset2
public import Proofs.NumberField.NumberFieldPolyRingHom5
import Proofs.Computability.ComputableLe6

@[expose] public section

noncomputable section

open aux_sym_4249 NumberField Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_349 (aux_sym_7133)

namespace aux_sym_5167.aux_sym_3096

variable {Γ : ℕ → ℕ} {F φ : Type} [Field F] [NumberField F] [Finite φ] {J : ℝ}

theorem mvpoly_aeval_lt_of_place_lem (hΓ : numberFieldPlaceMvpolyDef_21 Γ) {ι : Type} [Finite ι] {x : ι → F} {i b : ℕ}
    (hd : finrank ℚ F ≤ Γ^[i] b) (aux_sym_5952 : 1 ≤ J) (hι : Nat.card ι ≤ Γ^[i] b) (hφ : Nat.card φ ≤ Γ^[i] b)
    (h₀ : 0 ∈ Set.range x) {Z : φ → Set (MvPolynomial ι ℤ)} {β : φ → MvPolynomial ι ℤ}
    (aux_sym_5944 : ∀ f, ∀ r ∈ Z f, (mvpolyDef_84 ι).size r ≤ Γ^[i] b ∧ MvPolynomial.aeval x r ∈ Set.range x ∧
      (auxDef_6454 F J).size (MvPolynomial.aeval x r) ≤ Γ^[i] b)
    (hβ : ∀ f, (mvpolyDef_84 ι).size (β f) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ∈ Set.range x ∧
      (auxDef_6454 F J).size (MvPolynomial.aeval x (β f)) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ≠ 0)
    (h_step_39156 : AuxNs1206 (Γ^[i] b)
      (fun f => Ideal.Quotient.mk (Ideal.span (mvpolyAevalDef_101 x (Γ^[i + 2] b))) '' Z f)
      fun f => Ideal.Quotient.mk (Ideal.span (mvpolyAevalDef_101 x (Γ^[i + 2] b))) (β f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : aux_sym_7133 F ≤ J / (Γ^[i + 3] b : ℕ))
    (hw : ∀ l, ∀ r ∈ Z (w l), l (MvPolynomial.aeval x r) ≤ 1)
    (hu : ∀ v, ∀ r ∈ Z (u v), v (MvPolynomial.aeval x r) ≤ Real.exp (J / (Γ^[i + 3] b : ℕ))) :
    numberFieldPlaceLogDef_2 (fun f => MvPolynomial.aeval x (β f)) u w < J / (Γ^[i + 2] b : ℕ) := by
  classical
  have hG := hΓ.1
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype φ := Fintype.ofFinite φ
  set I := Ideal.span (mvpolyAevalDef_101 x (Γ^[i + 2] b))
  have hX : ∀ l r, (mvpolyDef_84 ι).size r ≤ Γ^[i] b → MvPolynomial.aeval x r = x l →
      Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r :=
    fun l r hr h_step_32379 => (mvpoly_ideal_lem_3 x (Γ^[i + 2] b)).eq hG (i := i + 1) ((aux_le_lem_7552 l).trans hG.aux_sym_95)
      (hG.up hr (by omega)) (by simp [h_step_32379])
  have h_step_14939 : ∀ l r, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r →
      x l = MvPolynomial.aeval x r := fun l r h => by
    have h' := mvpoly_ideal_eq_zero_lem x (Γ^[i + 2] b) _ (Ideal.Quotient.eq.1 h)
    rwa [map_sub, MvPolynomial.aeval_X, sub_eq_zero] at h'
  choose β' hβ' using fun f => (hβ f).2.1
  obtain ⟨o, ho⟩ := h₀
  let z : φ → ι → ι := fun f l =>
    if ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r then l else o
  have h_step_8231 : ∀ f l, (∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r) → z f l = l :=
    fun f l h => by simp only [z, h, ↓reduceIte]
  have hz : ∀ f l, x (z f l) = 0 ∨ ∃ r ∈ Z f, x (z f l) = MvPolynomial.aeval x r := fun f l => by
    by_cases h : ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r
    · obtain ⟨r, hr, hlr⟩ := h
      exact Or.inr ⟨r, hr, by rw [h_step_8231 f l ⟨r, hr, hlr⟩]; exact h_step_14939 l r hlr⟩
    · exact Or.inl (by simp only [z, h, ↓reduceIte, ho])
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith
  have h_step_43670 : ∀ y : F, (auxDef_6454 F J).size y ≤ Γ^[i] b → ht y ≤ ((Γ^[i + 2] b : ℕ) : ℝ) * J := fun y hy => by
    rw [aux_iff_lem_399, max_eq_right aux_sym_5952] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hG.aux_sym_3857 (by omega) le_rfl)) h_step_35628)
  have hs : Γ (Γ^[i + 2] b) = Γ^[i + 3] b := (Function.iterate_succ_apply' Γ (i + 2) b).symm
  have hpf : mvpolyIdealPrimeDef_2 I z β' (Γ^[i + 2] b) := by
    refine AuxNs1206.of_mvpoly_ideal_lem_43 (Z := fun f => Ideal.Quotient.mk I '' Z f) ?_ ?_
    · intro p _ hp x₀
      obtain ⟨Φ, h_step_6692, hΦ⟩ := h_step_39156.mono (hG.aux_sym_3857 (by omega) le_rfl) p hp x₀
      exact ⟨Φ, h_step_6692, fun f => by dsimp only; rw [hX (β' f) (β f) (hβ f).1 (hβ' f).symm]; exact hΦ f⟩
    · rintro f _ ⟨r, hr, rfl⟩
      obtain ⟨l, hl⟩ := (aux_sym_5944 f r hr).2.1
      have hlr := hX l r (aux_sym_5944 f r hr).1 hl.symm
      exact ⟨l, by dsimp only; rw [h_step_8231 f l ⟨r, hr, hlr⟩]; exact hlr⟩
  have key := hΓ.2 ι ι φ (mvpolyAevalDef_101 x (Γ^[i + 2] b)) z β' (Γ^[i + 2] b)
    (lt_of_lt_of_le Nat.one_pos hG.aux_sym_95) (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hφ (by omega)) (fun q hq => hq.1) hpf F
    (hG.up hd (by omega)) J x u w (by rw [hs]; exact hD) (mvpoly_ideal_eq_zero_lem x _)
    (fun f l => (hz f l).elim (fun h => h_step_43670 _ (by rw [h]; simp))
      fun ⟨r, hr, h⟩ => h_step_43670 _ (by rw [h]; exact (aux_sym_5944 f r hr).2.2))
    (fun f => h_step_43670 _ (by rw [hβ' f]; exact (hβ f).2.2.1)) (fun f => by rw [hβ' f]; exact (hβ f).2.2.2)
    (fun l k => (hz (w l) k).elim (fun h => by rw [h]; simp) fun ⟨r, hr, h⟩ => by rw [h]; exact hw l r hr)
    (fun v k => (hz (u v) k).elim (fun h => by rw [h]; simpa using (Real.exp_pos _).le)
      fun ⟨r, hr, h⟩ => by rw [h, hs]; exact hu v r hr)
  have e : (fun f => MvPolynomial.aeval x (β f)) = fun f => x (β' f) := funext fun f => (hβ' f).symm
  rw [e]
  exact key

theorem lt_of_place_finrank_lem_2 (hΓ : numberFieldPlaceMvpolyDef_21 Γ) {i b : ℕ} (hb : 0 < b) (hd : finrank ℚ F ≤ Γ^[i] b)
    (aux_sym_5952 : 1 ≤ J) (hφ : Nat.card φ ≤ Γ^[i] b) {Z : φ → Set F} {β : φ → F} {W : Set F}
    (hW : W.encard ≤ (Γ^[i] b : ℕ)) (hcard : ∀ f, (Z f).encard ≤ (Γ^[i] b : ℕ))
    (aux_sym_5944 : ∀ f, ∀ z ∈ Z f, (auxDef_6454 F J).size z ≤ Γ^[i] b) (hβ : ∀ f, (auxDef_6454 F J).size (β f) ≤ Γ^[i] b)
    (hβ₀ : ∀ f, β f ≠ 0)
    (hlift : ∀ (R : Type) [CommRing R] (ν : AuxStruct2 R) (ρ : R →+* F), ν.aux_sym_54 ρ W →
      ∃ (Z₀ : φ → Set R) (β₀ : φ → R), (∀ f, ρ '' Z₀ f = Z f) ∧ (∀ f, ρ (β₀ f) = β f) ∧
        (∀ f, ∀ r ∈ Z₀ f, ν.size r ≤ Γ^[i] b) ∧ (∀ f, ν.size (β₀ f) ≤ Γ^[i] b) ∧
        ∀ (A : Type) [CommRing A] (π : R →+* A), AuxNs3129 ν (Γ^[i] b) π ρ →
          AuxNs1206 (Γ^[i] b) (fun f => π '' Z₀ f) fun f => π (β₀ f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : aux_sym_7133 F ≤ J / aux_sym_1727 Γ b) (hi : i ≤ 1000)
    (hw : ∀ l, ∀ z ∈ Z (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ Z (u v), v z ≤ Real.exp (J / aux_sym_1727 Γ b)) :
    numberFieldPlaceLogDef_2 β u w < J / b := by
  classical
  have hG := hΓ.1
  let L : Set F := insert 0 (W ∪ (⋃ f, Z f) ∪ Set.range β)
  have hL : L.encard ≤ (Γ^[i + 4] b : ℕ) :=
    hG.aux_le_lem_2 0 (hG.aux_le_lem_98 (hG.aux_le_lem_98 (hG.aux_le_lem_5803 hW (by omega))
      (hG.i_union_le_lem_6 hφ hcard)) (hG.aux_le_lem_5803 (hG.aux_le_lem_8561 hφ β) (by omega)))
  have : Finite L := (Set.finite_of_encard_le_coe hL).to_subtype
  have h_step_34792 : Nat.card L ≤ Γ^[i + 4] b := by
    rw [Nat.card_coe_set_eq]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 hL).2
  have h_step_8035 : ∀ z ∈ W, z ∈ L := fun z hz => by simp [L, hz]
  have h_step_30074 : ∀ f, ∀ z ∈ Z f, z ∈ L := fun f z hz => by
    simp only [L, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion]
    exact Or.inr (Or.inl (Or.inr ⟨f, hz⟩))
  have h_step_48468 : ∀ f, β f ∈ L := fun f => by simp [L]
  have hreach : (mvpolyDef_84 L).aux_sym_54
      (MvPolynomial.aeval (Subtype.val : L → F) : MvPolynomial L ℤ →ₐ[ℤ] F).toRingHom W :=
    fun z hz => ⟨MvPolynomial.X ⟨z, h_step_8035 z hz⟩, aux_le_lem_7552 _, by simp⟩
  obtain ⟨Z₀, β₀, h_step_14170, h_step_46580, h_step_44884, h_step_42946, h_step_39156⟩ := hlift (MvPolynomial L ℤ) (mvpolyDef_84 L) _ hreach
  have hmem : ∀ f, ∀ r ∈ Z₀ f, MvPolynomial.aeval (Subtype.val : L → F) r ∈ Z f := fun f r hr => by
    rw [← h_step_14170 f]
    exact Set.mem_image_of_mem _ hr
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith
  have h_step_40805 : Γ^[i + 7] b ≤ aux_sym_1727 Γ b := hG.aux_le_lem_498 (le_trans (by omega : i + 7 ≤ 1007) (by norm_num)) le_rfl
  have hpos : (0 : ℝ) < (Γ^[i + 7] b : ℕ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos hG.aux_sym_95)
  have aux_sym_2075 : J / (aux_sym_1727 Γ b : ℕ) ≤ J / (Γ^[i + 7] b : ℕ) :=
    div_le_div_of_nonneg_left h_step_35628 hpos (Nat.cast_le.2 h_step_40805)
  have key := mvpoly_aeval_lt_of_place_lem (i := i + 4) hΓ (x := (Subtype.val : L → F)) (Z := Z₀) (β := β₀)
    (hG.up hd (by omega)) aux_sym_5952 h_step_34792 (hG.up hφ (by omega)) ⟨⟨0, Set.mem_insert _ _⟩, rfl⟩
    (fun f r hr => ⟨hG.up (h_step_44884 f r hr) (by omega), ⟨⟨_, h_step_30074 f _ (hmem f r hr)⟩, rfl⟩,
      hG.up (aux_sym_5944 f _ (hmem f r hr)) (by omega)⟩)
    (fun f => by
      have e : MvPolynomial.aeval (Subtype.val : L → F) (β₀ f) = β f := h_step_46580 f
      rw [e]
      exact ⟨hG.up (h_step_42946 f) (by omega), ⟨⟨β f, h_step_48468 f⟩, rfl⟩, hG.up (hβ f) (by omega), hβ₀ f⟩)
    ((h_step_39156 _ (Ideal.Quotient.mk _) ((mvpoly_ideal_lem_3 _ _).mono (hG.aux_sym_3857 (by omega) le_rfl))).mono
      (hG.aux_sym_3857 (by omega) le_rfl))
    u w (hD.trans aux_sym_2075) (fun l r hr => hw l _ (hmem _ r hr))
    fun v r hr => (hu v _ (hmem _ r hr)).trans (Real.exp_le_exp.2 aux_sym_2075)
  have e : (fun f => MvPolynomial.aeval (Subtype.val : L → F) (β₀ f)) = β := funext h_step_46580
  rw [e] at key
  exact key.trans_le (div_le_div_of_nonneg_left h_step_35628 (Nat.cast_pos.2 hb) (Nat.cast_le.2 (hG.aux_sym_582 _ b)))

end aux_sym_5167.aux_sym_3096
