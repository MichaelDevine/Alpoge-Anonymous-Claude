import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12
import Proofs.NumberField.NumberFieldMvpolyMatrix51

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V
open aux_sym_5167.V.aux_sym_7037 (aux_sym_8606 Lift aux_sym_388 AuxNs332)

namespace AuxNs5655
open aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs1390

theorem aux_le_lem_2929 {G G' : ℕ → ℕ} (hT : numberFieldFinrankLogDef_28) (hL : Lift G G') (g : ℕ) (F : Type) [Field F]
    [NumberField F] : 2 * auxDef_26 (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ) ≤ auxDef_26 (G' g) F := by
  obtain ⟨-, hmono, aux_sym_6294, -, hmul⟩ := hT F
  have hG := hL.1
  set y := G (G g) with hy
  have h1 : G (2 ^ g) ≤ y := hG.1 (aux_le_lem_4240 hG g)
  have h3 : 3 * g ≤ G g := le_trans (by nlinarith) (aux_le_lem_9836 hG g)
  have h2 : G (3 * g) ≤ y := hG.1 h3
  have h_step_8918 : 4 ≤ y := le_trans (by nlinarith) (aux_le_lem_9836 hG (G g))
  have h4 : 4 * y ≤ G' g :=
    calc 4 * y ≤ y * y := Nat.mul_le_mul_right _ h_step_8918
      _ ≤ G y := le_trans (by nlinarith) (aux_le_lem_9836 hG y)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := aux_le_lem_2440 hG (by norm_num) g
      _ ≤ G' g := hL.2 g
  have hA : auxDef_26 (G (2 ^ g)) F ≤ auxDef_26 y F := hmono _ _ h1
  have hB : (G (3 * g) : ℝ) ≤ auxDef_26 y F := (Nat.cast_le.2 h2).trans (aux_sym_6294 y)
  have hC : ((4 : ℕ) : ℝ) * auxDef_26 y F ≤ auxDef_26 (4 * y) F := hmul y 4
  have hD : auxDef_26 (4 * y) F ≤ auxDef_26 (G' g) F := hmono _ _ h4
  push_cast at hC
  linarith

end AuxNs5655

open aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs1390 AuxNs5655 in
theorem aux_lem_14534 : AuxNs5655 := by
  intro hT G G' hL h_step_5138 h_step_11989 g n N Φ hN hhom aux_sym_7917 h_step_29503 F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (h_step_29503 (fun _ => 1) (by simp)) none)
  have h_step_43032 : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans aux_sym_7917.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have aux_sym_2511 : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have h_step_41736 : AuxNs2565.aux_sym_270 β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (iff_of_mvpoly_lem_2 β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (aux_sym_7917.1.trans hg2.le),
      fun α => (coeff_le_of_mvpoly_lem_32 _ α).trans ((le_of_mvpoly_lem_106 e Φ).trans aux_sym_7917.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have aux_sym_6647 : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have aux_sym_6395 : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (aux_sym_2511 none).trans_ne hx0
  have hv1 : ∀ s t, aux_sym_288 w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have aux_sym_3543 : ∀ s (i : Unit), ∑ l, aux_sym_288 w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [aux_sym_288, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [aux_sym_2511, aux_sym_2511, ← hc]
    simp only [w]
    field_simp
    ring
  rcases h_step_11989 (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => h_step_41736) F x' (aux_sym_288 w)
    ⟨aux_sym_6647, aux_sym_6395, hv1, aux_sym_3543⟩ with ⟨H, h_step_8519, ⟨⟨k, hk⟩, aux_sym_8921, hcoeff⟩, h_step_39941⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := aux_lem_33075 hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), h_step_8519, (iff_of_mvpoly_lem_2 _ H k).1 hk,
      ⟨aux_sym_8921.trans (h1.trans (hL.2 g)), ?_⟩, h_step_39941⟩
    calc coeffSumDef_11 H ≤ (G (2 ^ g) + 1) ^ (n + 1) := of_mvpoly_lem_13 H aux_sym_8921 hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨aux_sym_900 j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => aux_sym_288 w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => aux_sym_288 w s (aux_sym_900 j t)).det
        rw [aux_sym_2511, matrix_det_eq_lem_55]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => aux_sym_288 w s (.inl t)).det
        rw [map_neg, aux_sym_2511, matrix_det_eq_lem_50, ← hc, mul_one]
    have h_step_17849 : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ aux_sym_388 (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, mvpoly_lem_307 _ (aux_sym_10023 e aux_sym_7917)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, aux_lem_16499 (mvpoly_lem_307 _ (aux_sym_10023 e aux_sym_7917))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := h_step_29503 _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have h_step_39156 := h_step_5138 (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f h_step_17849 hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at h_step_39156
    have h_step_34380 := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => aux_sym_288 w s (I.1 t)).det
    have h_step_8435 : ∀ b, AuxNs2565.numberFieldDef_113 β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have h_step_39682 : ∑ s : Fin n, AuxNs2565.numberFieldDef_113 β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => h_step_8435 _
        _ = n * logHeight x' := by simp
    have h_step_10244 : ∑ b : Unit, AuxNs2565.numberFieldDef_113 β x' b ≤ logHeight x' := by simpa using h_step_8435 ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h_step_45802 : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, AuxNs2565.numberFieldDef_113 β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left h_step_10244 hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have h_step_45970 : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    have h_step_7688 : logHeight x' ≤ (finrank ℚ F : ℝ) * (2 * auxDef_26 (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ)) := by
      linarith
    have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc logHeight x ≤ logHeight x' := hx'
      _ ≤ _ := h_step_7688
      _ ≤ finrank ℚ F * auxDef_26 (G' g) F := mul_le_mul_of_nonneg_left (aux_le_lem_2929 hT hL g F) hd

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
