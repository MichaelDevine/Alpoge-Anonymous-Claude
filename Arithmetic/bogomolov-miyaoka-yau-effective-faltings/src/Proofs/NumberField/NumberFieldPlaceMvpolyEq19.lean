module
public import Proofs.NumberField.NumberFieldDerivationMvpolyMem2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation25
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe41
public import Proofs.MvPolynomial.MvpolyAlgHomFinset14
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyAlgHomLogEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4994.AuxNs409
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs6103.AuxNs377

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : AuxNs409 r p γ K)

theorem aux_eq_lem_10151 (hX : X.AuxNs327 g) (a : X.U ⊕ X.T) : X.aux_sym_313 (X.index a) = X.v a := by
  have aux_sym_6589 : X.v a ≠ 0 := hX.indep.ne_zero a
  rcases a with j | t
  · have hv' : X.W (.inl j) ≠ 0 := aux_sym_6589
    simp [aux_sym_313, index, AuxNs6077.cardDef_55, AuxNs6077.auxDef_271, v, hv']
  · have hv' : X.W (.inr t) ≠ 0 := aux_sym_6589
    simp [aux_sym_313, index, AuxNs6077.cardDef_55, AuxNs6077.auxDef_271, v, hv']

private theorem aux_lem_10441 {τ C : Type} [CommRing C] {e e' : ℕ} {u : τ → C} {t : C} (he : e ≤ e')
    (ht : aux_sym_9536 e u t) : aux_sym_9536 e' u t := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := ht
  exact ⟨H, h_step_8519, (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ τ e e' H H).1 he h_step_53716, h_step_42719⟩

private theorem aux_lem_7501 {σ C : Type} [CommRing C] {e e' : ℕ} {t : σ → C} (he : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := ht
  exact ⟨H, h_step_8519, (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ σ e e' H H).1 he h_step_53716, h_step_42719⟩

private theorem aux_sym_3880 {τ C : Type} [CommRing C] {e e' : ℕ} {w : τ → C} {t : C} (he : e ≤ e')
    (ht : AuxNs6360 e w t) : AuxNs6360 e' w t := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := ht
  exact ⟨a, b, (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ τ e e' a a).1 he ha, (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ τ e e' b b).1 he hb, aux_sym_989, hab⟩

private theorem aux_sym_9639 {P : aux_sym_4157.Pair} {T : Fin P.n → Fin (P.M + 1)} {e e' : ℕ} (he : e ≤ e')
    (h : auxDef_4018 e P T) : auxDef_4018 e' P T :=
  ⟨h.1.trans he, h.2.1, fun b => aux_lem_10441 he (h.2.2.1 b),
    fun j => (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ ℤ e e' (P.g j) (P.g j)).1 he (h.2.2.2 j)⟩

private theorem aux_lem_28025 {τ τ' C : Type} [CommRing C] {e : ℕ} (y : τ → C) (σ : τ' ≃ τ) {t : C}
    (ht : aux_sym_9536 e (y ∘ σ) t) : aux_sym_9536 e y t := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := ht
  refine ⟨rename (Option.map σ) H, fun h0 => h_step_8519 ?_, (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ (Option τ) e e H H).2.2.2.2.2.2.2.2.2.1 h_step_53716 _, ?_⟩
  · exact rename_injective _ (Option.map_injective σ.injective) (h0.trans (map_zero _).symm)
  · have he : ((fun o : Option τ => o.elim t y) ∘ Option.map σ) = fun o => o.elim t (y ∘ σ) := by
      funext o
      rcases o with _ | i <;> rfl
    rw [aeval_rename, he, h_step_42719]

private theorem aux_le_lem_3684 {F : Type} [Field F] [NumberField F] {ι ι' : Type} [Finite ι] [Finite ι']
    (x : ι → F) (y : ι' → F) (σ : ι → ι') (h : ∀ i, x i ≠ 0 → x i = y (σ i)) : logHeight x ≤ logHeight y := by
  rw [logHeight_eq_logHeight_restrict_support x]
  have hx : (fun i : Function.support x => x i.val) = y ∘ (σ ∘ Subtype.val) := funext fun i => h i.1 i.2
  rw [hx]
  exact logHeight_comp_le _ _

private theorem aux_sym_2842 {Y Φ x₀ A t a₁ S₁ S₂ d Hc aux_sym_1603 L : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (h_step_41736 : A * t * a₁ ≤ 1 / 2)
    (h_step_33655 : 0 ≤ Y) (hY : Y ≤ A * (d + Hc + t * Φ)) (hΦ : Φ ≤ a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + aux_sym_1603)
    (hx : x₀ ≤ Y) : x₀ ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + aux_sym_1603)) := by
  have e1 := mul_le_mul_of_nonneg_left hΦ (mul_nonneg hA ht)
  have e2 : A * (d + Hc + t * Φ) = A * (d + Hc) + A * t * Φ := by ring
  have aux_sym_7858 : A * t * (a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + aux_sym_1603) =
      A * t * a₁ * Y + A * t * (S₁ * L + S₂ * d + S₂ * Hc + aux_sym_1603) := by ring
  have key : A * t * a₁ * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right h_step_41736 h_step_33655
  have aux_sym_755 : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + aux_sym_1603)) =
      2 * (A * (d + Hc) + A * t * (S₁ * L + S₂ * d + S₂ * Hc + aux_sym_1603)) := by ring
  rw [aux_sym_755]
  linarith


private theorem aux_sym_391 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g d t : ℕ) (ht : t ≤ g) :
    2 * G (G^[40] g) + 2 * G (G^[40] g) * t * (g + 3) ^ 3 ≤ G^[60] g ∧
      2 * G (G^[40] g) * d + 2 * G (G^[40] g) * t * G (G^[3] (G^[40] g) + d) +
        2 * G (G^[40] g) * t * (g + 3) ^ 3 * d ≤ G^[60] (g + d) := by
  obtain ⟨-, -, -, hmono, h_step_14142, h_step_34892, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_6251 G hG
  have aux_sym_1264 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_step_14142 i b x y hx hy).1
  have hmul := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_step_14142 i b x y hx hy).2.1
  have aux_sym_5406 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_step_14142 i b x y hx hy).2.2.1
  have h_step_48548 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_step_14142 i b x y hx hy).2.2.2.2.2
  have up : ∀ {x b : ℕ} (i j : ℕ), i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b := fun i j hij hx =>
    hx.trans (hmono i j _ _ hij le_rfl)
  have hA : G (G^[40] g) = G^[41] g := (Function.iterate_succ_apply' G 40 g).symm
  have h3 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  rw [hA, h3]
  have small : ∀ (b : ℕ) (k : ℕ), k ≤ 3 → k ≤ G^[41] b := fun b k hk =>
    le_trans (by omega : k ≤ 10 ^ 9) ((h_step_34892 b).trans (hmono 3 41 b b (by norm_num) le_rfl))
  constructor
  · have hb : g ≤ G^[41] g := hmono 0 41 g g (by norm_num) le_rfl
    have h_step_22664 : 2 * G^[41] g ≤ G^[42] g := hmul 41 g _ _ (small g 2 (by norm_num)) le_rfl
    have hg3 : g + 3 ≤ G^[42] g := aux_sym_1264 41 g _ _ hb (small g 3 le_rfl)
    have h_step_45926 : (g + 3) ^ 3 ≤ G^[43] g := aux_sym_5406 42 g _ _ hg3 (up 41 42 (by norm_num) (small g 3 le_rfl))
    have h_step_9824 : 2 * G^[41] g * t ≤ G^[44] g :=
      hmul 43 g _ _ (up 42 43 (by norm_num) h_step_22664) (up 41 43 (by norm_num) (ht.trans hb))
    have h4 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[45] g := hmul 44 g _ _ h_step_9824 (up 43 44 (by norm_num) h_step_45926)
    have h5 : 2 * G^[41] g + 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[46] g :=
      aux_sym_1264 45 g _ _ (up 42 45 (by norm_num) h_step_22664) h4
    exact up 46 60 (by norm_num) h5
  · set b := g + d
    have hgb : g ≤ b := Nat.le_add_right g d
    have hdb : d ≤ b := Nat.le_add_left d g
    have hb : b ≤ G^[41] b := hmono 0 41 b b (by norm_num) le_rfl
    have h_step_51502 : G^[41] g ≤ G^[41] b := hmono 41 41 g b le_rfl hgb
    have h_step_22664 : 2 * G^[41] g ≤ G^[42] b := hmul 41 b _ _ (small b 2 (by norm_num)) h_step_51502
    have h_step_1562 : 2 * G^[41] g * d ≤ G^[43] b := hmul 42 b _ _ h_step_22664 (up 41 42 (by norm_num) (hdb.trans hb))
    have h_step_9824 : 2 * G^[41] g * t ≤ G^[43] b := hmul 42 b _ _ h_step_22664 (up 41 42 (by norm_num) ((ht.trans hgb).trans hb))
    have h_step_53731 : G^[43] g + d ≤ G^[44] b :=
      aux_sym_1264 43 b _ _ (hmono 43 43 g b le_rfl hgb) (up 41 43 (by norm_num) (hdb.trans hb))
    have h_step_8898 : G (G^[43] g + d) ≤ G^[45] b := h_step_48548 44 b _ _ h_step_53731 h_step_53731
    have aux_sym_10464 : 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[46] b := hmul 45 b _ _ (up 43 45 (by norm_num) h_step_9824) h_step_8898
    have hg3 : g + 3 ≤ G^[42] b := aux_sym_1264 41 b _ _ (hgb.trans hb) (small b 3 le_rfl)
    have h_step_45926 : (g + 3) ^ 3 ≤ G^[43] b := aux_sym_5406 42 b _ _ hg3 (up 41 42 (by norm_num) (small b 3 le_rfl))
    have aux_sym_9822 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[44] b := hmul 43 b _ _ h_step_9824 h_step_45926
    have aux_sym_9278 : 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤ G^[45] b :=
      hmul 44 b _ _ aux_sym_9822 (up 41 44 (by norm_num) (hdb.trans hb))
    have h_step_21983 : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[47] b :=
      aux_sym_1264 46 b _ _ (up 43 46 (by norm_num) h_step_1562) aux_sym_10464
    have hS : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) + 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤
        G^[48] b := aux_sym_1264 47 b _ _ h_step_21983 (up 45 47 (by norm_num) aux_sym_9278)
    exact up 48 60 (by norm_num) hS

private theorem aux_le_lem_6166 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g n c : ℕ) (hn : n ≤ g) (hc : c ≤ g) :
    G (G^[2] (G (G^[3] (G^[40] g)))) + G^[3] (G (G^[3] (G^[40] g)) + n) + c * 1 ≤ G^[60] g := by
  obtain ⟨-, -, -, hmono, h_step_14142, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_6251 G hG
  have h_step_53731 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  have h_step_20334 : G (G^[43] g) = G^[44] g := (Function.iterate_succ_apply' G 43 g).symm
  have aux_sym_464 : G^[2] (G^[44] g) = G^[46] g := (Function.iterate_add_apply G 2 44 g).symm
  have h_step_11858 : G (G^[46] g) = G^[47] g := (Function.iterate_succ_apply' G 46 g).symm
  rw [h_step_53731, h_step_20334, aux_sym_464, h_step_11858]
  have hn' : G^[44] g + n ≤ G^[45] g :=
    (h_step_14142 44 g _ _ le_rfl (hn.trans (hmono 0 44 g g (by norm_num) le_rfl))).1
  have h_step_17377 : G^[3] (G^[45] g) = G^[48] g := (Function.iterate_add_apply G 3 45 g).symm
  have aux_sym_10464 : G^[3] (G^[44] g + n) ≤ G^[48] g := h_step_17377 ▸ hmono 3 3 _ _ le_rfl hn'
  have aux_sym_9572 : G^[47] g ≤ G^[48] g := hmono 47 48 g g (by norm_num) le_rfl
  have h_step_12536 : G^[47] g + G^[3] (G^[44] g + n) ≤ G^[49] g := (h_step_14142 48 g _ _ aux_sym_9572 aux_sym_10464).1
  have aux_sym_9278 : c * 1 ≤ G^[49] g := by rw [mul_one]; exact hc.trans (hmono 0 49 g g (by norm_num) le_rfl)
  exact ((h_step_14142 49 g _ _ h_step_12536 aux_sym_9278).1).trans (hmono 50 60 g g (by norm_num) le_rfl)

set_option maxHeartbeats 800000 in
theorem aux_lem_24525 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (hX : X.AuxNs327 g) :
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aux_sym_388 (G^[60] g) h ∧ aeval X.W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), AuxNs3351 X.W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, numberFieldPlaceFinsetDef_3 X.Λ u x) →
          logHeight x ≤ G^[60] g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) +
            ∑ j, logHeight₁ (c j)) + G^[60] (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hL, -, h_step_42658, -, -, -, -, h_step_8873, h_step_36822⟩ := hT
  obtain ⟨-, -, -, hmono, h_step_14142, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_6251 G hG
  obtain ⟨aux_sym_1508, aux_sym_2511⟩ := X.derivation_lem_7 hX
  set e := Fintype.equivFin (X.U ⊕ X.T) with he
  set P := X.aux_sym_352 hX aux_sym_1508 with hP
  set aux_sym_9859 := X.auxDef_812 hX aux_sym_1508 with h_step_45446
  set m := aux_decl_644 G g with hm
  set g₁ := G^[3] m with hg₁
  have h_step_15463 : m ≤ g₁ := hmono 0 3 m m (by norm_num) le_rfl
  have hPx : ∀ i, P.x (aux_sym_9859 i) = X.v (e.symm i) := fun i => X.aux_eq_lem_10151 hX _
  let B := {β : X.auxDef_4064 // aux_sym_5167.V.aux_sym_7846 (fun a => aux_sym_1508 a) (X.aux_sym_288 β.1 β.2.1 β.2.2) ≠ 0}
  let u : B → Fin P.n → P.K := fun β => X.auxDef_6562 hX aux_sym_1508 β.1.1 β.1.2.1 β.1.2.2
  have h_step_21567 : Fintype.card B ≤ g₁ :=
    (Fintype.card_subtype_le _).trans ((X.card_le_lem_59 hG hL hX aux_sym_2511).trans h_step_15463)
  obtain ⟨h_step_4515, h_step_38470, hframes⟩ := h_step_36822 g₁ P aux_sym_9859 B u (aux_sym_9639 h_step_15463 (X.aux_lem_25910 hG hL hX aux_sym_2511))
    (X.aux_decl_625 hX aux_sym_2511) h_step_21567 (fun β i => aux_sym_3880 h_step_15463 (X.aux_lem_10655 hG hL hX aux_sym_2511 _ _ _ i))
    (fun β => by simp only [u, P]; rw [X.eq_of_derivation_lem_429]; exact β.2)
  have h_step_56082 : X.aux_decl_58 hX aux_sym_1508 0 = 1 := rfl
  have h_step_30148 : ∀ i : Fin P.n, X.aux_decl_58 hX aux_sym_1508 i.succ =
      Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) (e.symm i) := fun i => rfl
  have hind : AlgebraicIndependent ℚ fun i : Fin P.n => X.aux_decl_58 hX aux_sym_1508 i.succ / X.aux_decl_58 hX aux_sym_1508 0 := by
    have h := (X.aux_lem_13036 hX).comp e.symm e.symm.injective
    have h_step_55675 : (fun i : Fin P.n => X.aux_decl_58 hX aux_sym_1508 i.succ / X.aux_decl_58 hX aux_sym_1508 0) =
        Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) ∘ e.symm := by
      funext i
      rw [h_step_56082, div_one, h_step_30148]
      rfl
    rw [h_step_55675]
    exact h
  obtain ⟨aux_sym_6886, qs, hps, h_step_6366⟩ := h_step_8873 m P aux_sym_9859 (X.aux_decl_58 hX aux_sym_1508) (X.aux_lem_25910 hG hL hX aux_sym_2511) hind
    (X.aux_lem_11542 hG hL hX aux_sym_2511)
  obtain ⟨Q, hQb, h_step_26107, h_step_43961⟩ := AuxNs6077.mvpoly_card_ne_zero_lem_7 hG (G g₁) (Fin P.n)
  let ι : Fin P.n → γ ⊕ Fin (r + 1) := fun i => Sum.map Subtype.val Subtype.val (e.symm i)
  have h_step_35524 : X.W ∘ ι = X.v ∘ e.symm := by
    funext i
    show X.W (Sum.map Subtype.val Subtype.val (e.symm i)) = X.v (e.symm i)
    generalize e.symm i = a
    rcases a with j | t <;> rfl
  let E : AuxNs1828 := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩
  set g₂ := G^[2] (G g₁) with hg₂
  have hgm : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
  have h_step_31993 : g₁ ≤ G g₁ := hmono 0 1 g₁ g₁ (by norm_num) le_rfl
  have h_step_38406 : G g₁ ≤ g₂ := hmono 0 2 (G g₁) (G g₁) (by norm_num) le_rfl
  have h_step_31589 : g ≤ g₂ := hgm.trans (h_step_15463.trans (h_step_31993.trans h_step_38406))
  have h_step_10068 : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
    have := hX.card_le; simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_step_21464 : Fintype.card (X.U ⊕ X.T) ≤ g := by
    have h1 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
    have h2 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_coe]; omega
  have aux_sym_9871 : E.AuxStruct302 g₂ X.W :=
    ⟨h_step_21464.trans h_step_31589, h_step_10068.trans h_step_31589, fun l => aux_lem_10441 h_step_31589 (hX.size l)⟩
  have h_step_44751 : Field.AuxNs1384 g₂ E.y (X.aux_sym_2469 aux_sym_1508 ∪ h_step_4515) := by
    obtain ⟨h_step_10007, h_step_51367⟩ := X.aux_lem_19171 hG hL hX aux_sym_2511
    refine ⟨(Finset.card_union_le _ _).trans ?_, fun f hf => ?_⟩
    · have h1 : m + G g₁ ≤ G^[0 + 1] (G g₁) :=
        (h_step_14142 0 (G g₁) _ _ (h_step_15463.trans h_step_31993) le_rfl).1
      exact (Nat.add_le_add h_step_10007 h_step_38470.1).trans (h1.trans (hmono 1 2 _ _ (by norm_num) le_rfl))
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact aux_lem_10441 ((h_step_15463.trans h_step_31993).trans h_step_38406) (h_step_51367 f hf)
      · have h1 := h_step_38470.2 f hf
        have hx : P.x ∘ aux_sym_9859 = X.v ∘ e.symm := funext hPx
        rw [hx] at h1
        exact aux_lem_10441 h_step_38406 (aux_lem_28025 X.v e.symm h1)
  obtain ⟨h₀, h_step_35367, h_step_41050, aux_sym_2202⟩ := h_step_42658 E g₂ (γ ⊕ Fin (r + 1)) X.W (X.aux_sym_2469 aux_sym_1508 ∪ h_step_4515) aux_sym_9871 hX.aux_sym_6354 h_step_44751
  let N : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := ∏ i ∈ Finset.univ.filter (fun i => X.W i ≠ 0), MvPolynomial.X i
  refine ⟨h₀ * rename ι Q * N, ?_, ?_, ?_⟩
  · have h_step_37700 := (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ (γ ⊕ Fin (r + 1)) _ 0 Q Q).2.2.2.2.2.2.2.2.2.1 hQb ι
    have h_step_16038 := ((aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (γ ⊕ Fin (r + 1)) (γ ⊕ Fin (r + 1)) 1 0 N N).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter fun i => X.W i ≠ 0) (fun i => MvPolynomial.X i)
      fun i _ => (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (γ ⊕ Fin (r + 1)) ℤ 1 0 N N).2.2.1 i).2
    have h1 := (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (γ ⊕ Fin (r + 1)) ℤ _ _ h₀ (rename ι Q)).2.2.2.2.2.2.1 h_step_35367 h_step_37700
    have h2 := (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (γ ⊕ Fin (r + 1)) ℤ _ _ (h₀ * rename ι Q) N).2.2.2.2.2.2.1 h1 h_step_16038
    refine (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (γ ⊕ Fin (r + 1)) ℤ _ _ _ N).1 ?_ h2
    have hc : (Finset.univ.filter fun i => X.W i ≠ 0).card ≤ g :=
      (Finset.card_le_univ _).trans h_step_10068
    have hn : Fintype.card (Fin P.n) ≤ g := by rw [Fintype.card_fin]; exact h_step_21464
    exact aux_le_lem_6166 hG g _ _ hn hc
  · rw [map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero h_step_41050 ?_) ?_
    · rw [aeval_rename, h_step_35524]
      exact h_step_43961 _ (hX.indep.comp e.symm e.symm.injective)
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  intro F _ _ c x hspec hh V hV
  rw [map_mul, map_mul] at hh
  have hh₀ : aeval (Sum.elim c x) h₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hQ : aeval (Sum.elim c x) (rename ι Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hN : aeval (Sum.elim c x) N ≠ 0 := right_ne_zero_of_mul hh
  have hnz : ∀ i, X.W i ≠ 0 → Sum.elim c x i ≠ 0 := fun i hi => by
    rw [map_prod] at hN
    simpa using Finset.prod_ne_zero_iff.1 hN i (by simp [hi])
  obtain ⟨z, h_step_50332, h_step_52143⟩ := aux_sym_2202 F (Sum.elim c x) hspec hh₀
  have hA : ∀ i, X.W i ∈ z.A := fun i => (h_step_52143 i).1
  have aux_sym_1515 : ∀ i, z.val (X.W i) = Sum.elim c x i := fun i => (h_step_52143 i).2
  have h_step_9001 : ∀ f ∈ X.aux_sym_2469 aux_sym_1508, f ∈ z.A := fun f hf => h_step_50332 f (Finset.mem_union_left _ hf)
  have h_step_51209 : ∀ i, (X.W i)⁻¹ ∈ z.A := fun i => h_step_9001 _ (by simp [aux_sym_2469])
  have h_step_46070 : ∀ β : X.auxDef_4064, aux_sym_5167.V.aux_sym_7846 (fun a => aux_sym_1508 a) (X.aux_sym_288 β.1 β.2.1 β.2.2) ∈ z.A :=
    fun β => h_step_9001 _ (by simp only [aux_sym_2469, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; tauto)
  have hfA : ∀ s, X.f s ∈ z.A := fun s => h_step_9001 _ (by simp [aux_sym_2469])
  have h_step_44766 : (X.f none)⁻¹ ∈ z.A := h_step_9001 _ (by simp [aux_sym_2469])
  set fs : Option X.T → F := fun s => z.val (X.f s) with h_step_20613
  set aux_sym_10603 : X.auxDef_4064 → F := fun β => z.val (aux_sym_5167.V.aux_sym_7846 (fun a => aux_sym_1508 a) (X.aux_sym_288 β.1 β.2.1 β.2.2))
    with h_step_43204
  have hxo : x X.o = 1 := by rw [← X.aux_eq_lem_3660 z hA h_step_51209 aux_sym_1515, hX.fld_292, aux_lem_319]
  have h_step_4490 : ∀ l, x l ≠ 0 → X.auxDef_261 l ≠ 0 := fun l hl h => hl (by rw [← X.aux_eq_lem_3660 z hA h_step_51209 aux_sym_1515, h, aux_sym_290])
  have hΛ : ∀ b, x b ≠ 0 → ∀ l ∈ X.Λ b, x l ≠ 0 := fun b hb l hl => by
    simpa using hnz (.inr l) ((hX.aux_sym_7565 b (h_step_4490 b hb)).1 l hl)
  have hc : ∀ j : X.U, c j ≠ 0 := fun j => by simpa using hnz (.inl j) (hX.indep.ne_zero (.inl j))
  have aux_sym_6822 : fs none ≠ 0 := (aux_sym_63 z (hfA none) h_step_44766 hX.fld_2662).2
  obtain ⟨a, aux_sym_2567, h_step_6138, h_step_13812, h_step_12597⟩ := X.place_finrank_ne_zero_of_number_field_lem_4 hX.card_le hX.bounded c x hxo hΛ hc fs aux_sym_6822 aux_sym_10603
    (fun b hb ε s => X.sum_prod_eq_of_derivation_lem_7 z hA h_step_51209 aux_sym_1515 hX aux_sym_2511 h_step_46070 b hb ε s) V hV
  have hxA : ∀ i, P.x i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      show AuxNs6077.auxDef_271 X.W _ ∈ z.A
      unfold AuxNs6077.auxDef_271
      split_ifs
      · exact one_mem _
      · exact hA _
  have h_step_19397 : (fun i => z.val (P.x (aux_sym_9859 i))) = fun i => Sum.elim c x (ι i) := by
    funext i
    rw [hPx i, ← aux_sym_1515]
    congr 1
    exact (congrFun h_step_35524 i).symm
  have h_step_16883 : ¬ aux_sym_6190 (G g₁) (fun i => z.val (P.x (aux_sym_9859 i))) := by
    rw [h_step_19397]
    exact h_step_26107 _ (by rwa [aeval_rename] at hQ)
  have hframe := ((hframes F z fun f hf => h_step_50332 f (Finset.mem_union_right _ hf)).resolve_left h_step_16883)
  let a' : InfinitePlace F → B := fun v => ⟨a v, fun h0 => h_step_6138 v (by simp only [aux_sym_10603, h0, aux_sym_290])⟩
  let b' : FinitePlace F → B := fun w => ⟨aux_sym_2567 w, fun h0 => h_step_13812 w (by simp only [aux_sym_10603, h0, aux_sym_290])⟩
  have h_step_36914 : aux_sym_5167.V.aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a' b' =
      aux_sym_5167.V.aux_sym_5267 aux_sym_10603 (fun β => X.auxDef_13346 c x β.1 β.2.1 β.2.2) a aux_sym_2567 := by
    have hj : ∀ β : B, z.val (P.aux_sym_10671 (u β)) = aux_sym_10603 β.1 := fun β => by
      simp only [u, P, aux_sym_10603]
      rw [X.eq_of_derivation_lem_429]
    have hex : ∀ (w : FinitePlace F) (β : B), (∃ i, w (z.val (u β i)) ≠ 1) ↔
        ∃ a, w (X.auxDef_13346 c x β.1.1 β.1.2.1 β.1.2.2 a) ≠ 1 := fun w β => by
      have hu : ∀ i, z.val (u β i) = X.auxDef_13346 c x β.1.1 β.1.2.1 β.1.2.2 (e.symm i) := fun i =>
        X.aux_eq_lem_14253 z hA h_step_51209 aux_sym_1515 _ _ _ _
      simp only [hu]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, hi⟩
      · rintro ⟨a, ha⟩
        exact ⟨e a, by rw [Equiv.symm_apply_apply]; exact ha⟩
    unfold aux_sym_5167.V.aux_sym_5267
    congr 1
    · exact Finset.sum_congr rfl fun v _ => by beta_reduce; rw [hj]
    · refine finsum_congr fun w => ?_
      beta_reduce
      rw [hj]
      by_cases hw : ∃ i, w (z.val (u (b' w) i)) ≠ 1
      · rw [if_pos hw, if_pos ((hex w (b' w)).1 hw)]
      · rw [if_neg hw, if_neg fun h => hw ((hex w (b' w)).2 h)]
  have h1 : aux_sym_5167.V.aux_sym_5267 aux_sym_10603 (fun β => X.auxDef_13346 c x β.1 β.2.1 β.2.2) a aux_sym_2567 ≤
      1 / ((g₁ : ℝ) + 1) * logHeight (fun i => z.val (P.x i)) +
        G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
    h_step_36914.symm.trans_le (hframe a' b')
  have h_step_585 : AuxNs3351 P.x (fun i => z.val (P.x i)) := fun f hf => by
    exact (aux_sym_10227 z P.x hxA f).2.symm.trans ((congrArg z.val hf).trans (aux_sym_290 z))
  have h_step_7169 : ¬ aux_sym_6190 (G m) ((fun i => z.val (P.x i)) ∘ aux_sym_9859) := fun hex =>
    h_step_16883 (aux_lem_7501 (hG.1 h_step_15463) hex)
  have h2 := (h_step_6366 F (fun i => z.val (P.x i)) h_step_585).resolve_left h_step_7169
  have h_step_14972 : ∀ i, X.aux_decl_58 hX aux_sym_1508 i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      rw [h_step_30148]
      generalize e.symm k = a
      rcases a with j | t
      · exact hA _
      · show X.f (some t) / X.f none ∈ z.A
        rw [div_eq_mul_inv]
        exact mul_mem (hfA _) h_step_44766
  have hqs : qs ∈ z.A := by
    have h : qs = aeval P.x (aux_sym_6886 0) := (mul_one qs).symm.trans (hps 0).2
    rw [h]
    exact (aux_sym_10227 z P.x hxA _).1
  have h_step_49140 : (fun i => aeval (fun i => z.val (P.x i)) (aux_sym_6886 i)) = z.val qs • fun i => z.val (X.aux_decl_58 hX aux_sym_1508 i) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← aux_lem_585 z hqs (h_step_14972 i)]
    exact (aux_sym_10227 z P.x hxA _).2.symm.trans (congrArg z.val (hps i).2.symm)
  have h_step_53685 : logHeight (fun i => aeval (fun i => z.val (P.x i)) (aux_sym_6886 i)) ≤
      logHeight fun i => z.val (X.aux_decl_58 hX aux_sym_1508 i) := by
    rw [h_step_49140]
    by_cases aux_sym_2439 : z.val qs = 0
    · rw [aux_sym_2439, zero_smul, logHeight_zero]
      exact logHeight_nonneg _
    · rw [logHeight_smul_eq_logHeight _ aux_sym_2439]
  have hk : ∀ k : Fin P.n, logHeight₁ (z.val (X.aux_decl_58 hX aux_sym_1508 k.succ)) =
      Sum.elim (fun j : X.U => logHeight₁ (c j)) (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) := by
    intro k
    rw [h_step_30148]
    generalize e.symm k = a
    rcases a with j | t
    · exact congrArg logHeight₁ (aux_sym_1515 (.inl j))
    · show logHeight₁ (z.val (X.f (some t) / X.f none)) = logHeight₁ (fs (some t) / fs none)
      rw [div_eq_mul_inv, aux_lem_585 z (hfA _) h_step_44766, (aux_sym_63 z (hfA none) h_step_44766 hX.fld_2662).1, ← div_eq_mul_inv]
  have hsum : logHeight (fun i => z.val (X.aux_decl_58 hX aux_sym_1508 i)) ≤
      ∑ j, logHeight₁ (c j) + (X.T.card : ℝ) * logHeight fs := by
    refine (aux_sym_5167.V.AuxNs1561.sum_le_lem_110 _).trans ?_
    have aux_sym_9897 : ∑ k : Fin P.n, Sum.elim (fun j : X.U => logHeight₁ (c j))
        (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) =
        ∑ a : X.U ⊕ X.T, Sum.elim (fun j : X.U => logHeight₁ (c j))
          (fun t : X.T => logHeight₁ (fs (some t) / fs none)) a := e.symm.sum_comp _
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun k _ => hk k, aux_sym_9897, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h0 : logHeight₁ (z.val (X.aux_decl_58 hX aux_sym_1508 0)) = 0 :=
      (congrArg logHeight₁ (aux_lem_319 z)).trans logHeight₁_one
    rw [h0, zero_add]
    gcongr
    · rw [Finset.sum_coe_sort X.U fun j => logHeight₁ (c j)]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => zero_le_logHeight₁ _
    · have hle : ∀ t : X.T, logHeight₁ (fs (some t) / fs none) ≤ logHeight fs := fun t => by
        rw [logHeight₁_div_eq_logHeight]
        have aux_sym_514 : (![fs (some t), fs none] : Fin 2 → F) = fs ∘ ![some t, none] := by
          funext i
          fin_cases i <;> rfl
        rw [aux_sym_514]
        exact logHeight_comp_le _ _
      refine (Finset.sum_le_sum fun t _ => hle t).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hxy : logHeight x ≤ logHeight fun i => z.val (P.x i) := by
    refine aux_le_lem_3684 x _ (fun l => (Fintype.equivFin (γ ⊕ Fin (r + 1)) (.inr l)).succ) fun l hl => ?_
    have hW : X.W (.inr l) ≠ 0 := h_step_4490 l hl
    show x l = z.val (X.aux_sym_313 ((Fintype.equivFin (γ ⊕ Fin (r + 1))) (Sum.inr l)).succ)
    simp only [aux_sym_313, AuxNs6077.cardDef_55, Fin.cons_succ, Equiv.symm_apply_apply,
      AuxNs6077.auxDef_271, if_neg hW]
    rw [aux_sym_1515]
    rfl
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := 1 + Real.log |(discr F : ℝ)| with h_step_47527
  set Hc : ℝ := ∑ j, logHeight₁ (c j) with h_step_3871
  set aux_sym_1603 : ℝ := ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) with hVs
  set Y : ℝ := logHeight fun i => z.val (P.x i) with h_step_47949
  set Φ : ℝ := logHeight fs with h_step_8332
  set A : ℝ := (G m : ℝ) with h_step_53407
  set t : ℝ := (X.T.card : ℝ) with h_step_40009
  set S₁ : ℝ := (G (g₁ + finrank ℚ F) : ℝ) with hS₁
  set S₂ : ℝ := ((g : ℝ) + 3) ^ 3 with hS₂
  have aux_sym_6653 : 0 ≤ d := Nat.cast_nonneg _
  have aux_sym_9303 : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h_step_30118 : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h_step_18096 : 0 ≤ aux_sym_1603 := Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _
  have h_step_37854 : 0 ≤ A := Nat.cast_nonneg _
  have aux_sym_9449 : 0 ≤ t := Nat.cast_nonneg _
  have h_step_21749 : 1 ≤ S₂ := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hY : Y ≤ A * (d + Hc + t * Φ) := by
    have h3 := h_step_53685.trans hsum
    calc Y ≤ A * (d + logHeight (fun i => aeval (fun i => z.val (P.x i)) (aux_sym_6886 i))) := h2
      _ ≤ A * (d + (Hc + t * Φ)) := by gcongr
      _ = A * (d + Hc + t * Φ) := by ring
  have hΦ : Φ ≤ 1 / ((g₁ : ℝ) + 1) * Y + S₁ * L + S₂ * d + S₂ * Hc + aux_sym_1603 := by
    have hsq : ((g : ℝ) + 3) ^ 2 * Hc ≤ S₂ * Hc :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
        (by norm_num)) h_step_30118
    linarith [h_step_12597, h1]
  have h_step_7668 : X.T.card ≤ G m := by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have h2' : r + 1 ≤ g := by have := hX.card_le; omega
    have h3 : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
    have h4 : m ≤ G m := hmono 0 1 m m (by norm_num) le_rfl
    omega
  have aux_sym_1276 : 2 * G m * X.T.card ≤ g₁ := by
    have h_step_40784 : G m ≤ G^[1] m := le_rfl
    have h_step_15217 := (h_step_14142 1 m _ _ h_step_40784 h_step_40784).1
    have h_step_11716 : G m ≤ G^[2] m := hmono 1 2 m m (by norm_num) le_rfl
    have h3 := (h_step_14142 2 m _ _ h_step_15217 h_step_11716).2.1
    calc 2 * G m * X.T.card ≤ (G m + G m) * G m := by rw [two_mul]; exact Nat.mul_le_mul_left _ h_step_7668
      _ ≤ G^[2 + 1] m := h3
  have h_step_41736 : A * t * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / 2 := by
    have hc : (2 : ℝ) * A * t ≤ (g₁ : ℝ) + 1 := by
      have : ((2 * G m * X.T.card : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast aux_sym_1276
      push_cast at this
      linarith
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hab := aux_sym_2842 h_step_37854 aux_sym_9449 h_step_41736 (logHeight_nonneg _) hY hΦ hxy
  obtain ⟨aux_sym_9197, aux_sym_2752⟩ := aux_sym_391 hG g (finrank ℚ F) X.T.card (by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le; omega)
  have h_step_15784 : 2 * A + 2 * A * t * S₂ ≤ (G^[60] g : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 aux_sym_9197
    push_cast at this
    simpa [h_step_53407, h_step_40009, hS₂, hm, aux_decl_644] using this
  have h_step_36279 : 2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d ≤ (G^[60] (g + finrank ℚ F) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 aux_sym_2752
    push_cast at this
    simpa [h_step_53407, h_step_40009, hS₂, hS₁, hd, hm, hg₁, aux_decl_644] using this
  have e1 : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + aux_sym_1603)) =
      (2 * A + 2 * A * t * S₂) * Hc + 2 * A * t * aux_sym_1603 + (2 * A * d + 2 * A * t * S₂ * d) + 2 * A * t * S₁ * L := by
    ring
  have aux_sym_5336 : 2 * A * t * aux_sym_1603 ≤ (2 * A + 2 * A * t * S₂) * aux_sym_1603 := by
    have h_step_9824 : 0 ≤ 2 * A * t := mul_nonneg (mul_nonneg (by norm_num) h_step_37854) aux_sym_9449
    have hle : 2 * A * t * 1 ≤ 2 * A * t * S₂ := mul_le_mul_of_nonneg_left h_step_21749 h_step_9824
    have : 2 * A * t ≤ 2 * A + 2 * A * t * S₂ := by linarith
    exact mul_le_mul_of_nonneg_right this h_step_18096
  have aux_sym_5555 : 2 * A * d + 2 * A * t * S₂ * d ≤ (2 * A * d + 2 * A * t * S₂ * d) * L :=
    le_mul_of_one_le_right (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_step_37854) aux_sym_6653)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_step_37854) aux_sym_9449) (by linarith)) aux_sym_6653)) aux_sym_9303
  have aux_sym_3657 : (2 * A + 2 * A * t * S₂) * (aux_sym_1603 + Hc) ≤ (G^[60] g : ℝ) * (aux_sym_1603 + Hc) :=
    mul_le_mul_of_nonneg_right h_step_15784 (add_nonneg h_step_18096 h_step_30118)
  have aux_sym_9236 : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L ≤ (G^[60] (g + finrank ℚ F) : ℝ) * L :=
    mul_le_mul_of_nonneg_right h_step_36279 (by linarith)
  calc logHeight x ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + aux_sym_1603)) := hab
    _ ≤ (G^[60] g : ℝ) * (aux_sym_1603 + Hc) + (G^[60] (g + finrank ℚ F) : ℝ) * L := by
      have e2 : (2 * A + 2 * A * t * S₂) * (aux_sym_1603 + Hc) = (2 * A + 2 * A * t * S₂) * Hc + (2 * A + 2 * A * t * S₂) * aux_sym_1603 := by
        ring
      have aux_sym_7858 : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L =
          (2 * A * d + 2 * A * t * S₂ * d) * L + 2 * A * t * S₁ * L := by
        ring
      rw [e1]
      linarith [aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, e2, aux_sym_7858]

end AuxNs3019.AuxNs3294.AuxNs4994.AuxNs409
