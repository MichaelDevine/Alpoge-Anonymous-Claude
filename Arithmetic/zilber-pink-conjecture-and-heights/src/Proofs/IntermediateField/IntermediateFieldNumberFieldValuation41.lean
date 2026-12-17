import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix30
import Proofs.Complex.ComplexLe4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix26
import Proofs.General.AuxDefs62
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankLe4

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs1671.AuxNs236
open Matrix Module aux_sym_6671 aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2902
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_8668 aux_sym_10314 auxDef_6)
open aux_sym_6501 (aux_le_lem_4116 aux_le_lem_1669)
section
variable {D : AuxStruct54} (C : D.AuxNs171)
def numberFieldDef_20 (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : AuxStruct297) [NumberField k] ξ, complexDef_542 C y k ξ → C.AuxStruct101 k y' → H.aux_sym_270 D y (A ^ c) ∨
  aux_sym_7418 k (fun O => H.aux_sym_9380 C y O ∨ (complexDef_221 (aux_sym_638 (C.θ 3 y)) (aux_sym_638 (C.θ 3 y')) O ∧ y' ∉ aux_sym_1032 (D.aux_sym_5807 3) {y})) (ht ξ / A + A ^ c)
def numberFieldFinrankDef_113 (c : ℝ) : Prop := ∀ y (k : AuxStruct297) [NumberField k] ξ (t : ℝ), complexDef_542 C y k ξ → aux_sym_7418 k (H.aux_sym_9380 C y) t →
  ht ξ ≤ c * (finrankLogDef_3 k + t + (finrank ℚ k : ℝ) ^ 2)
def AuxNs5109 (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : AuxStruct297) [NumberField k₀] [NumberField k], C.AuxStruct101 k₀ y → k₀ ≤ k → C.AuxStruct101 k y' →
  aux_sym_2733 D (A ^ c) y y' ∨ aux_sym_7418 k (complexDef_221 (aux_sym_638 (C.θ 3 y)) (aux_sym_638 (C.θ 3 y'))) (finrankLogDef_3 k₀ / A + (A + finrank ℚ k) ^ c)
theorem AuxNs5109.up {c c' : ℕ} (h : AuxNs5109 C c) (l : c ≤ c') : AuxNs5109 C c' := fun A A2 y y' k₀ k _ _ a b d => (h A A2 y y' k₀ k a b d).imp
  (fun ⟨V, M, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ => ⟨V, M, a1, a2, a3, aux_sym_6438.trans (pow_le_pow_right₀ (by linarith) l), aux_sym_6135⟩)
  fun h => aux_lem_11278 h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _)) l))
end
open aux_sym_4729 aux_sym_4729.AuxNs924 in
theorem complex_le_lem_16 {R : ℕ} (aux_sym_8675 : aux_sym_6058 R) {ζ : ℂ} (h : aux_sym_1701 R ζ) : ∃ N, 0 < N ∧ N ≤ A 4 R ∧ ∀ O σ, AuxNs3849 O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ := by
  refine ⟨R.factorial * (A 2 R).factorial, by positivity, AuxNs4961.aux_sym_255 aux_sym_8675 (AuxNs4961.aux_sym_3081 aux_sym_8675 (AuxNs4961.aux_sym_151 le_rfl)) (AuxNs4961.aux_sym_3081 aux_sym_8675 le_rfl),
    fun O σ a => or_iff_not_imp_right.2 fun n => ?_⟩
  have b : 65536 ≤ R := aux_sym_8675
  have i : ∀ x : ℂ, IsIntegral ℤ x → O.valuation x ≤ 1 := fun x u => (Valuation.integer.integers O.valuation).mem_of_integral u.tower_top
  have h1 : aux_sym_1701 (A 1 R) (((-1 : ℤ) : ℂ) * ζ) := aux_sym_8505 (aux_lem_24486 (aux_lem_17504 (by simp; omega) (by omega)) h (by omega)) ((K.aux_sym_10768 aux_sym_8675).aux_sym_212 0 4)
  have h2 : aux_sym_1701 (A 2 R) (σ ζ + ((-1 : ℤ) : ℂ) * ζ) := aux_sym_8505 (aux_lem_16060 (aux_sym_8505 ((K.AuxNs366.aux_sym_1298 R ζ h).2.2.2.1 σ) (AuxNs4961.aux_sym_151 le_rfl)) h1
    (AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide))) ((K.aux_sym_10768 aux_sym_8675).aux_sym_212 1 4)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h2
  have u := (K.AuxNs366.aux_sym_1298 R ζ h).2.2.2.2.1
  have v := a _ (u.tower_top (A := ℚ)).isAlgebraic ((O.valuation_le_one_iff _).1 (i _ u))
  have w := i _ (K.AuxNs366.aux_sym_1298 _ _ (aux_lem_4805 h2)).2.2.2.2.1
  generalize (A 2 R).factorial = m at w ⊢
  rw [map_mul σ, map_natCast, ← mul_sub] at v
  rw [Nat.cast_mul, show (R.factorial : ℂ) * m = R.factorial * (σ ζ - ζ) * (m * (σ ζ - ζ)⁻¹) by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (sub_ne_zero.2 n), mul_one], map_mul]
  exact (mul_le_of_le_one_right' w).trans_lt v
theorem aux_sym_4865 {a κ W c₁ B c g q e : ℕ} (aux_sym_5336 : κ ≤ B) (aux_sym_3055 : W ≤ B) (l1 : c₁ ≤ B) (aux_sym_8407 : 1 ≤ B) (g1 : 0 < g) (hq : q = (a + 1 + 1) * κ + 0 + 1)
    (he : e = W + q * 3 + 1) (hc : c ≤ (a + e * c₁ + 2) * g) :
    c + a + (W + q * 3 + (2 + e * c₁ + 1)) ≤ (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) := by
  have h1 : e ≤ (a + 2) * (4 * B + 4) := by nlinarith [Nat.mul_le_mul_left (a + 2) aux_sym_5336, Nat.zero_le (a * B)]
  have h2 := Nat.mul_le_mul h1 l1
  have h3 : a + e * c₁ + 2 ≤ (a + 2) * (2 * B + 1) ^ 2 := by nlinarith
  have h4 : e ≤ (a + 2) * (2 * B + 1) ^ 2 := h1.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have h5 := hc.trans (Nat.mul_le_mul_right g h3)
  have aux_sym_10106 := Nat.le_mul_of_pos_right ((a + 2) * (2 * B + 1) ^ 2) g1
  rw [show (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) = 3 * ((a + 2) * (2 * B + 1) ^ 2 * g) by ring]
  omega
attribute [local irreducible] aux_sym_4729.A
theorem aux_le_lem_4059 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_9828 : auxDef_11408) (m0 : aux_sym_67) (t1 : AuxNs475) (t2 : aux_sym_1183) {D : AuxStruct54} (C : D.AuxNs171)
    {A : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 A) (s : aux_sym_4729.AuxNs4961.aux_sym_1601 D A) (aux_sym_3555 : aux_sym_4729.AuxNs5415.finsetCardDef_20 D A) (pt : aux_sym_4729.AuxNs5415.auxDef_5478 D A) :
    ∃ κ ≤ aux_sym_4729.A 99 A, ∃ R : Set (aux_sym_3583 D.n ℝ), (∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, aux_sym_47 γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.AuxNs458 U y → D.AuxNs313 U X →
      ∃ x ∈ D.aux_sym_179 U y, ∃ t, AuxNs2409 D U t x ∧ ∃ Q : Finset (aux_sym_3583 D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.AuxNs1714 σ y y u → ∃ x' ∈ Q, ∃ v, C.AuxNs1714 σ x x' v := by
  classical
  obtain ⟨t, tb, pt⟩ := pt
  obtain ⟨c, PP, ⟨c0, re⟩, _, aux_sym_2767⟩ := aux_sym_3555
  have aux_sym_9222 := fun P a P' b => aux_sym_463.aux_lem_6485 aux_sym_8675 lv aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_6849 aux_sym_9828 s (aux_sym_2767 P a).1 (aux_sym_2767 P' b).1 ((aux_sym_2767 P a).2 P' b) ((aux_sym_2767 P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := aux_sym_6501.aux_le_lem_7847 aux_sym_8675 s tb
  have : A ≤ A := le_rfl
  have : aux_sym_4729.A 50 A ≤ aux_sym_4729.A 50 A := le_rfl
  have l : PP.card + (B * A ^ 2 + 4 + 1) * aux_sym_4729.A 50 A ≤ aux_sym_4729.A 99 A := by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  generalize aux_sym_4729.A 50 A = K at *
  refine ⟨_, l, {y | ∃ P ∈ PP, D.aux_sym_22 P c y}, re, fun y ⟨P, hP, hr⟩ U X aux_sym_1530 de => ?_⟩
  obtain ⟨v, aux_sym_6589, aux_sym_2167⟩ := (aux_sym_2767 P hP).1 U y X hr aux_sym_1530.1 de
  obtain ⟨y₁, w, aux_sym_6069⟩ := t1 D t U y X v pt aux_sym_1530.1 ⟨de.1, aux_sym_2167⟩
  choose! Q aux_sym_5078 hQ using fun P' b => aux_sym_9222 P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr aux_sym_1530 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast aux_sym_6589 p q
  refine ⟨y₁, w, _, aux_sym_6069, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ aux_sym_5078).trans (aux_sym_6501.aux_lem_451 le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, aux_sym_6438⟩ := t2 D _ σ y u U _ y₁ mk aux_sym_1530 w aux_sym_6069
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (aux_sym_6438 ▸ tr) r'⟩, _, ((m0 D (auxDef_13783 C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem number_field_finrank_le_of_complex_lem (wt : aux_sym_10314) (h0 : auxDef_6) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_4629 : finrankDef_51) (m0 : aux_sym_67) (hK : K) (aux_sym_5630 : auxDef_10222) (aux_sym_9439 : AuxNs5875.intermediateFieldNumberFieldFinrankDef_14) {S : aux_sym_10109} {D : AuxStruct54}
    {c₂ : ℝ} {N W : ℕ} (sz : numberFieldFinrankDef_113 (S.C D) c₂) (aux_sym_3759 : 0 < N) (un : ∀ O σ, AuxNs3849 O σ → O.valuation (N : ℂ) < 1 ∨ σ ((S.C D).ζ 3) = (S.C D).ζ 3)
    (hW : 2 * (Fintype.card (Fin ((S.C D).r 3)) : ℝ) ^ 2 * |c₂| + 2 + |(2 : ℝ)| + Real.log N ≤ W) : ∀ y y' x (k₀ k : AuxStruct297) [NumberField k₀] [NumberField k] b (Q : Finset (aux_sym_3583 D.n ℝ))
      (A A' B q : ℝ), (S.C D).AuxStruct101 k₀ y → k₀ ≤ k → (S.C D).AuxStruct101 k y' → D.AuxNs458 b x → y ∈ D.aux_sym_179 b x →
      (∀ σ u, (S.C D).AuxNs1714 σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).AuxNs1714 σ x x' v) →
      (∀ x' (k : AuxStruct297) [NumberField k] ξ, complexDef_542 (S.C D) x k ξ → (S.C D).AuxStruct101 k x' → aux_sym_7418 k (fun O => H.aux_sym_9380 (S.C D) x O ∨
        (complexDef_221 (aux_sym_638 ((S.C D).θ 3 x)) (aux_sym_638 ((S.C D).θ 3 x')) O ∧ x' ∉ aux_sym_1032 (D.aux_sym_5807 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 b x) ∨
        aux_sym_7418 k (complexDef_221 (aux_sym_638 ((S.C D).θ 3 y)) (aux_sym_638 ((S.C D).θ 3 y'))) (finrankLogDef_3 k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  have aux_sym_4428 := @aux_decl_445 D
  set C := S.C D with hC
  obtain ⟨AuxStruct50, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have aux_sym_6612 : 0 ≤ r := by rw [hr]; positivity
  rw [← hr] at hW
  intro y y' x k₀ k _ _ b Q A A' B q i₀ aux_sym_2730 i' aux_sym_4382 hy hQ aux_sym_6549 A1 aux_sym_2105 aux_sym_9577 hq hA
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := aux_sym_4382.1.1
  let ρ := fun z => aux_sym_638 (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := aux_sym_6215 m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, aux_eq_lem_1983 h m'⟩
  have aux_sym_4746 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have aux_sym_10825 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((aux_sym_4746 σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ aux_sym_10825
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, aux_sym_5884⟩ := aux_le_lem_6111 (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : AuxStruct297) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.AuxStruct101 E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg aux_sym_6612 (aux_sym_9449 _)) aux_sym_2105) aux_sym_9577
  have R : ∀ (E : AuxStruct297) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      aux_sym_7418 E (fun O => H.aux_sym_9380 C x O ∨ complexDef_221 (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine aux_lem_11278 (aux_sym_6549 z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((aux_iff_lem_145 hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (AuxStruct50.model.ne x hx) fun _ => rfl).2.trans ?_) aux_sym_2105) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (AuxStruct50.model.ne x hx) fun _ => rfl).1 aux_sym_6612
  have aux_sym_8218 : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast aux_sym_5884.trans d₁) (mul_le_mul (Nat.cast_le.2 (aux_le_lem_6111 aux_sym_2730).2) ((le_add_of_nonneg_right zero_le_one).trans aux_sym_8218)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := aux_sym_9439 k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ aux_sym_8668 k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ aux_sym_10825 σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := aux_sym_4746 σ a
    rw [← e] at h ne ⊢
    exact aux_lem_11278 (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (aux_lem_11278 (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have aux_sym_7858 : ht ξ ≤ |c₂| * (finrankLogDef_3 k₀ + (|(2 : ℝ)| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg aux_le_lem_3006 t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self (2 : ℝ)) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ aux_sym_8668 k₀ (ρ x) \ {ρ x}))) le_rfl).trans aux_sym_8218) t0
    linarith
  let aux_sym_4990 : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, aux_sym_10075, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, aux_sym_4990 σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, aux_sym_4990 σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨aux_sym_7014, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (aux_sym_7014.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have aux_sym_755 := (wt k).1 _ (T.filter fun η => ∃ σ, aux_sym_4990 σ ∧ η = fun i => σ (ρ x i)) (fun η => complexDef_221 (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, AuxNs3849 O σ ∧ aux_sym_4990 σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := aux_eq_lem_1983 s.1 m
      obtain ⟨E, _, l, aux_sym_6275, aux_sym_6829⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨aux_sym_10825 τ fun a ha => h a (aux_sym_2730 ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (aux_sym_6275.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le aux_sym_10075)))))) (aux_lem_11278 (R E (aux_sym_2730.trans l)
          (fun i => aux_sym_6829 (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => aux_sym_6829 (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := aux_sym_6215 m0 s.1 hx hx (o.symm.trans e)
      exact aux_sym_4428 aux_sym_4629 m0 hK aux_sym_5630 aux_sym_4382 hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine aux_lem_11278 (aux_lem_12440 wt aux_sym_755 ((wt k).2.1 N aux_sym_3759) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (aux_sym_373 aux_sym_6612 (abs_nonneg _) (abs_nonneg _) (by linarith) A1 aux_sym_9577 aux_le_lem_3006 t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) hW hA ht' aux_sym_7858))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans aux_sym_10075)).trans_eq (by ring)

theorem aux_le_lem_3606 (wt : aux_sym_10314) (h0 : auxDef_6) (f1 : aux_sym_2859.aux_sym_5369) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_9828 : auxDef_11408) (aux_sym_4629 : finrankDef_51)
    (m0 : aux_sym_67) (hK : K) (t1 : AuxNs475) (t2 : aux_sym_1183) (aux_sym_8421 : aux_sym_3388) (aux_sym_5630 : auxDef_10222) (aux_sym_9439 : AuxNs5875.intermediateFieldNumberFieldFinrankDef_14) {S : aux_sym_10109} {D : AuxStruct54} {β c₁ c₂ : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 β)
    (s : aux_sym_4729.AuxNs4961.aux_sym_1601 D β) (aux_sym_3555 : aux_sym_4729.AuxNs5415.finsetCardDef_20 D β) (pt : aux_sym_4729.AuxNs5415.auxDef_5478 D β) (az : aux_sym_4729.aux_sym_1701 β ((S.C D).ζ 3)) (r1 : (S.C D).r 3 ≤ β) (l1 : c₁ ≤ β)
    (aux_sym_1247 : c₂ ≤ β) (aux_sym_6549 : numberFieldDef_20 (S.C D) c₁) (sz : numberFieldFinrankDef_113 (S.C D) c₂) : ∃ c ≤ aux_sym_4729.A 120 β, AuxNs5109 (S.C D) c := by
  obtain ⟨κ, aux_sym_5336, R, hR, aux_sym_2030⟩ := aux_le_lem_4059 lv aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_6849 aux_sym_9828 m0 t1 t2 (S.C D) aux_sym_8675 s aux_sym_3555 pt
  obtain ⟨M, M0, aux_sym_1090, un⟩ := complex_le_lem_16 aux_sym_8675 az
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (S.C D).r 3 ^ 2 * c₂ + 4 + M := ⟨_, rfl⟩
  have aux_sym_3055 : W ≤ aux_sym_4729.A 99 β := hW.trans_le (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  have la := number_field_finrank_le_of_complex_lem wt h0 f1 aux_sym_4629 m0 hK aux_sym_5630 aux_sym_9439 (W := W) sz M0 un (by
    rw [hW, Fintype.card_fin, Nat.abs_cast, abs_two]
    push_cast
    linarith [Real.log_le_self M.cast_nonneg])
  have := s.1
  have : aux_sym_4729.A 99 β ≤ aux_sym_4729.A 99 β := le_rfl
  have g1 : (0 + 2) * (3 * (2 * aux_sym_4729.A 99 β + 1) ^ 2) ^ (D.n + 1) ≤ aux_sym_4729.A 120 β := by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  replace l1 : c₁ ≤ aux_sym_4729.A 99 β := aux_sym_4729.AuxNs4961.aux_sym_151 l1
  have aux_sym_8407 : 1 ≤ aux_sym_4729.A 99 β := aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
  generalize aux_sym_4729.A 99 β = B at *
  clear hW
  have key : ∀ j a : ℕ, ∃ c ≤ (a + 2) * (3 * (2 * B + 1) ^ 2) ^ j, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : AuxStruct297) [NumberField k₀] [NumberField k],
      (S.C D).AuxStruct101 k₀ y → k₀ ≤ k → (S.C D).AuxStruct101 k y' → ∀ b (N : ℕ), D.AuxNs458 b y → b ≤ D.aux_decl_364 y → D.AuxNs313 b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (aux_sym_3583 D.n ℚ) < finrank ℚ b + j → aux_sym_2733 D (A ^ c) y y' ∨
        aux_sym_7418 k (complexDef_221 (aux_sym_638 ((S.C D).θ 3 y)) (aux_sym_638 ((S.C D).θ 3 y'))) (finrankLogDef_3 k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, hc, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), aux_sym_4865 (g := (3 * (2 * B + 1) ^ 2) ^ j) aux_sym_5336 aux_sym_3055 l1 aux_sym_8407 (by positivity) hq he hc,
        fun A A2 y hy y' k₀ k _ _ i₀ aux_sym_2730 i' b N tb lb aux_sym_3338 hN hj => ?_⟩
      clear hc
      obtain ⟨x, w, t, p, Q, aux_sym_5078, hQ⟩ := aux_sym_2030 y hy b N tb aux_sym_3338
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases aux_sym_10448 : H.aux_sym_270 D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, h_step_23122, h_step_731, aux_sym_1596, hN'⟩ := aux_sym_10448
        obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858⟩ := aux_sym_302 aux_sym_10256 aux_sym_5655 aux_sym_9828 tb lb w p h_step_23122 h_step_731 ne aux_sym_3338 aux_sym_1596
        refine (ih A A2 y hy y' k₀ k i₀ aux_sym_2730 i' _ _ s1 s2 aux_sym_9858 ?_ (by have := Submodule.finrank_lt_finrank_of_lt aux_sym_7098; omega)).imp
          (fun ⟨V, M, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ => ⟨V, M, a1, a2, a3, aux_sym_6438.trans (pow_le_pow_right₀ A1 (by omega)), aux_sym_6135⟩)
          fun h => aux_lem_11278 h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have h_step_20475 : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ aux_sym_2730 i' (((aux_sym_5655 D b y).2 tb).1 x w)
        (aux_sym_122.aux_eq_lem_15017 w.2 ▸ aux_sym_122.aux_mem_lem_1481 tb.1.1) hQ (fun x' E _ ξ h h' => (aux_sym_6549 _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left aux_sym_10448)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, aux_sym_3338, hN.trans (pow_le_pow_right₀ A1 (by omega)), aux_sym_122.aux_eq_lem_15017 w.2 ▸ h⟩)
          fun h => aux_lem_11278 h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ aux_le_lem_4116 A2 (le_trans (by exact_mod_cast aux_sym_5078) (aux_le_lem_1669 (by positivity)
          (aux_le_lem_4116 A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := h_step_20475 A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (h_step_20475 _ p2) (by gcongr) (by positivity) (by positivity)) (aux_le_lem_4116 p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (aux_le_lem_1669 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, hc, key⟩ := key (finrank ℚ (aux_sym_3583 D.n ℚ) + 1) 0
  refine ⟨c, le_trans (by rwa [finrank_fin_fun] at hc) g1, fun A A2 y y' k₀ k _ _ i₀ aux_sym_2730 i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (aux_sym_8421 D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ aux_sym_2730 i' ⊥ 1 ⟨aux_sym_122.aux_lem_18342 i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(aux_iff_lem_145 i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := aux_lem_16043 lv aux_sym_6849 (inv_mem hγ) h
  rwa [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324] at this

open aux_sym_4729 AuxNs5875 in
theorem aux_lem_12254 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (f1 : aux_sym_2859.aux_sym_5369) (t2 : aux_sym_1183) (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (pt : AuxNs4685.auxDef_10015) : auxDef_2546 := fun aux_sym_9439 F S p aux_sym_3724 aux_sym_6549 sz D R sd => by
  have g := p.aux_sym_8744.toAuxStruct114
  have l : F R ≤ aux_sym_8270 F R := aux_le_lem_8743 (m := 1) (n := 99) g (by norm_num) R
  have aux_sym_7933 := (aux_lt_lem_777 g R).le.trans l
  have n := p.nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by norm_num) sd.1⟩
  obtain ⟨c, hc, h⟩ := aux_le_lem_3606 a.wt a.h0 f1 x.lv x.aux_sym_10256 x.aux_sym_5791 x.aux_sym_5655 x.aux_sym_6849 y.aux_sym_9828 y.conj y.m0 y.k y.t1 t2 aux_sym_8421 y.aux_sym_8975 aux_sym_9439 (le_trans sd.1 aux_sym_7933)
    (AuxNs4685.aux_lem_30014 (AuxNs4685.aux_lem_13301 sd) aux_sym_7933) (aux_sym_6671.aux_sym_2902.aux_sym_463.aux_lem_19898 x.aux_sym_10256 F g p.red D R _ sd le_rfl) (pt F g aux_sym_3724 D R _ sd le_rfl) (aux_lem_27089 n.ζ l) (n.r.trans l) l l
    (aux_sym_6549 D R sd) (sz D R sd)
  have b : 65536 ≤ R := sd.1
  exact h.up _ (hc.trans ((aux_le_lem_6523 (n := 9 * 14) (by norm_num) _).trans ((aux_le_lem_3118 g 14 _).trans
    ((Function.iterate_add_apply F 14 99 R).ge.trans (aux_le_lem_3524 g (by omega))))))
end AuxNs1671.AuxNs236
