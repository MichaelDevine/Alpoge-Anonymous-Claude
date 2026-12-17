module
public import Proofs.WittVector.WittMvpolyPoly35

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_sym_10023 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {f : σ → τ}
    (hf : Function.Injective f) (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem mvpoly_lem_105 {σ : Type} {g : ℕ} {a b : σ} (hab : a ≠ b) (hg : 1 ≤ g) :
    aux_sym_388 g (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X, hg]), ?_⟩
  have hsub : (X a - X b : MvPolynomial σ ℤ).support ⊆
      {Finsupp.single a 1, Finsupp.single b 1} := fun m hm => by
    have := support_sub σ (X a : MvPolynomial σ ℤ) (X b) hm
    simp only [support_X, Finset.mem_union, Finset.mem_singleton] at this
    simpa using this
  have aux_sym_8036 : Finsupp.single a 1 ≠ Finsupp.single b 1 := fun h =>
    hab ((Finsupp.single_left_inj one_ne_zero).1 h)
  calc ∑ m ∈ (X a - X b : MvPolynomial σ ℤ).support, ((X a - X b : MvPolynomial σ ℤ).coeff m).natAbs
      ≤ ∑ m ∈ {Finsupp.single a 1, Finsupp.single b 1},
          ((X a - X b : MvPolynomial σ ℤ).coeff m).natAbs := Finset.sum_le_sum_of_subset hsub
    _ = 2 := by simp [Finset.sum_pair aux_sym_8036, coeff_X, aux_sym_8036, aux_sym_8036.symm]
    _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem aux_lt_lem_1057 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * b < G b := by
  have h₁ := hG.2 b
  have h₂ : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private def wittMvpolyPrimeDef_21 (c : ℕ) (B : ℕ → ℕ) {μ ι : Type} (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (t : ι → F), c ≤ g → mvpolyDef_104 g S → aux_sym_388 g D → mvpolyAevalDef_105 S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), mvpolyDef_104 (B g) S' ∧
      aux_sym_388 (B g) D' ∧ mvpolyAevalDef_105 S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
        (y : μ → WittVector p K), wittMvpolyPrimeDef_5 S' D' y → ∃ x, wittMvpolyPrimeDef_5 S D x ∧ x ∘ e = y

private theorem aux_lem_21248 {c c' : ℕ} {B B' : ℕ → ℕ} {μ ι : Type} {e : μ → ι}
    (h : wittMvpolyPrimeDef_21 c B e) (hc : c ≤ c') (hB : ∀ g, c' ≤ g → B g ≤ B' g) :
    wittMvpolyPrimeDef_21 c' B' e := by
  intro F _ _ g S D t hg hS hD h0 h1
  obtain ⟨S', D', hS', hD', h_step_51736, h_step_48525, hl⟩ := h F g S D t (hc.trans hg) hS hD h0 h1
  exact ⟨S', D', fun q hq => aux_sym_6714 (hB g hg) (hS' q hq), aux_sym_6714 (hB g hg) hD',
    h_step_51736, h_step_48525, hl⟩

private theorem aux_lem_1149 {c₁ c₂ : ℕ} {B₁ B₂ : ℕ → ℕ} {μ κ ι : Type} {e₁ : μ → κ}
    {e₂ : κ → ι} (h₁ : wittMvpolyPrimeDef_21 c₁ B₁ e₁) (h₂ : wittMvpolyPrimeDef_21 c₂ B₂ e₂)
    (hc : ∀ g, c₂ ≤ g → c₁ ≤ B₂ g) : wittMvpolyPrimeDef_21 c₂ (B₁ ∘ B₂) (e₂ ∘ e₁) := by
  intro F _ _ g S D t hg hS hD h0 h1
  obtain ⟨S₁, D₁, hS₁, h_step_41229, h_step_34411, h_step_23972, hl₁⟩ := h₂ F g S D t hg hS hD h0 h1
  obtain ⟨S', D', hS', hD', h_step_51736, h_step_48525, hl⟩ := h₁ F (B₂ g) S₁ D₁ (t ∘ e₂) (hc g hg) hS₁ h_step_41229 h_step_34411 h_step_23972
  refine ⟨S', D', hS', hD', h_step_51736, h_step_48525, fun p _ K _ _ _ y hy => ?_⟩
  obtain ⟨x₁, hx₁, rfl⟩ := hl p K y hy
  obtain ⟨x, hx, rfl⟩ := hl₁ p K x₁ hx₁
  exact ⟨x, hx, rfl⟩

private theorem aux_lem_13441 (c : ℕ) {μ ι : Type} (φ : μ ≃ ι) : wittMvpolyPrimeDef_21 c id φ := by
  intro F _ _ g S D t _ hS hD h0 h1
  refine ⟨rename φ.symm '' S, rename φ.symm D, ?_, aux_sym_10023 φ.symm.injective hD, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact aux_sym_10023 φ.symm.injective (hS q hq)
  · rintro _ ⟨q, hq, rfl⟩
    simpa [aeval_rename, Function.comp_def] using h0 q hq
  · simpa [aeval_rename, Function.comp_def] using h1
  · rintro p _ K _ _ _ y ⟨hy0, hy1⟩
    refine ⟨y ∘ φ.symm, ⟨fun q hq => ?_, ?_⟩, funext fun m => by simp⟩
    · simpa [aeval_rename] using hy0 _ ⟨q, hq, rfl⟩
    · simpa [aeval_rename] using hy1

private theorem aux_lem_25033 {c : ℕ} {B : ℕ → ℕ} {μ ι : Type} (e : μ → ι)
    (h : wittMvpolyPrimeDef_21 c B (Sum.inl : μ → μ ⊕ ι)) : wittMvpolyPrimeDef_21 (max c 1) B e := by
  intro F _ _ g S D t hg hS hD h0 h1
  let S₂ : Set (MvPolynomial (μ ⊕ ι) ℤ) :=
    rename Sum.inr '' S ∪ Set.range fun m => X (Sum.inl m) - X (Sum.inr (e m))
  have hS₂ : mvpolyDef_104 g S₂ := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨m, rfl⟩)
    · exact aux_sym_10023 Sum.inr_injective (hS q hq)
    · exact mvpoly_lem_105 Sum.inl_ne_inr (le_of_max_le_right hg)
  have h_step_17469 : mvpolyAevalDef_105 S₂ (Sum.elim (t ∘ e) t) := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨m, rfl⟩)
    · simpa [aeval_rename] using h0 q hq
    · simp
  obtain ⟨S', D', hS', hD', h_step_51736, h_step_48525, hl⟩ := h F g S₂ (rename Sum.inr D) _
    (le_of_max_le_left hg) hS₂ (aux_sym_10023 Sum.inr_injective hD) h_step_17469
    (by simpa [aeval_rename] using h1)
  refine ⟨S', D', hS', hD', h_step_51736, h_step_48525, fun p _ K _ _ _ y hy => ?_⟩
  obtain ⟨x, ⟨hx0, hx1⟩, rfl⟩ := hl p K y hy
  refine ⟨x ∘ Sum.inr, ⟨fun q hq => ?_, ?_⟩, funext fun m => ?_⟩
  · simpa [aeval_rename] using hx0 _ (Or.inl ⟨q, hq, rfl⟩)
  · simpa [aeval_rename] using hx1
  · exact (sub_eq_zero.1 (by simpa using hx0 _ (Or.inr ⟨m, rfl⟩))).symm

private theorem card_lem_124 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hE : auxDef_7446 G) (n : ℕ)
    (μ : Type) [Fintype μ] :
    wittMvpolyPrimeDef_21 (2 * (card μ + n)) G^[n] (Sum.inl : μ → μ ⊕ Fin n) := by
  induction n with
  | zero => exact aux_lem_13441 _ (Equiv.sumEmpty μ (Fin 0)).symm
  | succ n ih =>
    let φ : Option (μ ⊕ Fin n) ≃ μ ⊕ Fin (n + 1) :=
      (Equiv.optionEquivSumPUnit.{0} (μ ⊕ Fin n)).trans <|
      (Equiv.sumAssoc _ _ _).trans <| Equiv.sumCongr (Equiv.refl μ) <|
        (Equiv.optionEquivSumPUnit.{0} (Fin n)).symm.trans (finSuccEquiv n).symm
    have aux_sym_5024 : wittMvpolyPrimeDef_21 (card (μ ⊕ Fin n) + card (Option (μ ⊕ Fin n))) G some :=
      hE (μ ⊕ Fin n)
    have h := aux_lem_1149 ih (aux_lem_1149 aux_sym_5024 (aux_lem_13441 _ φ)
      fun _ hg => hg) fun g hg => by
        have := aux_lt_lem_1057 hG g
        simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hg
        simp only [Function.comp_apply, id_eq]
        omega
    have h_step_55675 : (φ ∘ some) ∘ (Sum.inl : μ → μ ⊕ Fin n) = Sum.inl := funext fun _ => by simp [φ]
    rw [h_step_55675] at h
    refine aux_lem_21248 h ?_ fun g _ => (Function.iterate_succ_apply G n g).ge
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega

theorem aux_lem_4572 : auxDef_801 := by
  intro G G' aux_sym_5952 hE μ ι _ _ e
  have hG := aux_sym_5952.1
  let φ : μ ⊕ Fin (card ι) ≃ μ ⊕ ι := Equiv.sumCongr (Equiv.refl μ) (Fintype.equivFin ι).symm
  have h₁ := aux_lem_1149 (card_lem_124 hG hE (card ι) μ) (aux_lem_13441 _ φ)
    fun _ hg => hg
  have h_step_55675 : φ ∘ (Sum.inl : μ → μ ⊕ Fin (card ι)) = Sum.inl := funext fun _ => rfl
  rw [h_step_55675] at h₁
  have h_step_6089 : wittMvpolyPrimeDef_21 (card μ + card ι) G (Equiv.refl ι) :=
    aux_lem_21248 (aux_lem_13441 _ (Equiv.refl ι)) le_rfl fun g _ =>
      (by have := aux_lt_lem_1057 hG g; simp only [id_eq]; omega)
  have h₂ := aux_lem_1149 (aux_lem_25033 e h₁) h_step_6089 fun g hg => by
    have := aux_lt_lem_1057 hG g
    exact max_le (by omega) (by omega)
  refine aux_lem_21248 h₂ le_rfl fun g hg => ?_
  have hg' : g ≤ G g := by have := aux_lt_lem_1057 hG g; omega
  have hmono := hG.1.monotone_iterate_of_le_map hg'
  have h_step_46925 : G g ≤ G^[99] g := by simpa using hmono (show 1 ≤ 99 by norm_num)
  calc ((G^[card ι] ∘ id) ∘ G) g = G^[card ι + 1] g := (Function.iterate_succ_apply G _ g).symm
    _ ≤ G^[G^[99] g] g := hmono (by have := aux_lt_lem_1057 hG g; omega)
    _ ≤ G' g := by simpa [aux_sym_1727] using aux_sym_5952.2 g

end aux_sym_5167.aux_sym_3096.aux_sym_7037
