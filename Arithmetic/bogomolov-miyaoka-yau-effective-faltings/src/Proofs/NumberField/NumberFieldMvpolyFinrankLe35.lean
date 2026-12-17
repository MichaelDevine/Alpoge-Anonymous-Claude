import Proofs.General.AuxLemmas850
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero2
import Proofs.General.AuxLeLemmas21

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial AuxNs3019.AuxNs3294
  aux_sym_5167.V.aux_sym_7037

namespace AuxNs2468

theorem aux_lem_1077 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {g r d : ℕ} (hr : r ≤ g) {h h_step_9044 aux_sym_9112 Sc L : ℝ}
    (h_step_39072 : 0 ≤ h_step_9044) (h_step_16026 : 0 ≤ aux_sym_9112) (hL : 1 ≤ L)
    (hSc : Sc ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * ((G g : ℝ) * (h_step_9044 + aux_sym_9112 + d)))))
    (hh : h ≤ (G (G g + 3 * g + 1) : ℝ) * (0 + h_step_9044 + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L) :
    h ≤ (G' g : ℝ) * (h_step_9044 + aux_sym_9112) + (G' (g + d) : ℝ) * L := by
  have hG := aux_sym_5952.1
  have hlift := aux_sym_5952.lift
  set A := G (G g + 3 * g + 1) with hA
  set M := (r + 1) * ((r + 1) * ((r + 1) * G g)) with hM
  have hsize : ∀ b, g ≤ b → A * M ≤ G^[5] b ∧ G g + 3 * g + 1 ≤ G^[3] b := by
    intro b hb
    have h1 : G g ≤ G^[1] b := by simpa using hG.aux_sym_3857 (i := 1) (j := 1) le_rfl hb
    have h2 : g + 2 ≤ G^[1] b := (hG.aux_le_lem_2123 g).trans h1
    have h3 : 3 * g + 1 ≤ G^[2] b := by
      have := hG.aux_sym_351 h2 h2
      nlinarith
    have hg' : G g + 3 * g + 1 ≤ G^[3] b := by
      have := hG.aux_sym_266 (hG.up h1 (by norm_num : 1 ≤ 2)) h3
      simpa [add_assoc] using this
    have hA' : A ≤ G^[4] b := hG.aux_le_lem_6 hg'
    have hr1 : r + 1 ≤ G^[1] b := by omega
    have aux_sym_4352 : (r + 1) * (r + 1) ≤ G^[2] b := hG.aux_sym_351 hr1 hr1
    have h_step_19514 : (r + 1) * ((r + 1) * (r + 1)) ≤ G^[3] b := hG.aux_sym_351 (hG.up hr1 (by norm_num)) aux_sym_4352
    have hM' : M ≤ G^[4] b := by
      have := hG.aux_sym_351 h_step_19514 (hG.up h1 (by norm_num : 1 ≤ 3))
      rw [hM]
      calc (r + 1) * ((r + 1) * ((r + 1) * G g)) = (r + 1) * ((r + 1) * (r + 1)) * G g := by ring
        _ ≤ _ := this
    exact ⟨hG.aux_sym_351 hA' hM', hg'⟩
  obtain ⟨h5, -⟩ := hsize g le_rfl
  have hc1 : A + A * M ≤ G' g := by
    have aux_sym_1810 : A ≤ G^[5] g := hG.up (hG.aux_le_lem_6 (hsize g le_rfl).2) (by norm_num)
    exact hlift.le (hG.aux_sym_266 aux_sym_1810 h5) (by norm_num)
  have aux_sym_514 : A * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by
    obtain ⟨h_step_5302, hg3⟩ := hsize (g + d) (by omega)
    have hd : d ≤ G^[5] (g + d) := (Nat.le_add_left d g).trans (hG.aux_sym_582 5 _)
    have hB : G (G g + 3 * g + 1 + d) ≤ G^[6] (g + d) := by
      have h_step_56180 : d ≤ G^[3] (g + d) := (Nat.le_add_left d g).trans (hG.aux_sym_582 3 _)
      exact hG.up (hG.aux_le_lem_6 (hG.aux_sym_266 hg3 h_step_56180)) (by norm_num)
    exact hlift.le (hG.aux_sym_266 (hG.aux_sym_351 h_step_5302 hd) hB) (by norm_num)
  have h_step_43986 : (A : ℝ) + A * M ≤ G' g := by exact_mod_cast hc1
  have h_step_41168 : (A : ℝ) * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by exact_mod_cast aux_sym_514
  have h_step_21684 : (M : ℝ) = ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (G g : ℝ))) := by
    rw [hM]; push_cast; ring
  have h_step_37823 : Sc ≤ (M : ℝ) * (h_step_9044 + aux_sym_9112 + d) := by
    rw [h_step_21684]; nlinarith [hSc]
  have h_step_37854 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have aux_sym_7333 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ G (G g + 3 * g + 1 + d) := Nat.cast_nonneg _
  calc h ≤ (A : ℝ) * (0 + h_step_9044 + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L := hh
    _ ≤ (A : ℝ) * (h_step_9044 + M * (h_step_9044 + aux_sym_9112 + d)) + (G (G g + 3 * g + 1 + d) : ℝ) * L := by
        gcongr
        linarith
    _ ≤ ((A : ℝ) + A * M) * (h_step_9044 + aux_sym_9112) + ((A : ℝ) * M * d + G (G g + 3 * g + 1 + d)) * L := by
        have h1 : (A : ℝ) * M * d ≤ A * M * d * L := le_mul_of_one_le_right (by positivity) hL
        nlinarith [mul_nonneg h_step_37854 h_step_16026, mul_nonneg (mul_nonneg h_step_37854 aux_sym_7333) h_step_16026]
    _ ≤ (G' g : ℝ) * (h_step_9044 + aux_sym_9112) + (G' (g + d) : ℝ) * L := by
        gcongr

theorem le_of_mvpoly_lem_29 {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : 0 ≤ aux_decl_970 p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

theorem log_le_of_number_field_lem_21 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end AuxNs2468

open AuxNs5806 AuxNs2468 in
theorem aux_lem_28955 : AuxNs2468 := by
  intro aux_sym_3527 presentation G G' aux_sym_5952 h_step_4500 h_step_38945 g F _ A r c X m n σ law hσ hX h_step_25479 hsize h_step_15412 h_step_51879 P z hz hP
  obtain ⟨n₀, ρ, ω, AuxStruct114, f, hρ, span, closed, hΛ, hf⟩ := mvpoly_iff_lem_5 aux_sym_3527 presentation c
  haveI : IsAlgClosure F aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  let S : AuxNs1802 := AuxNs1802.mk F r (Fin n₀) ρ hρ ω AuxStruct114 span closed aux_sym_335
  have h_step_26491 : ∀ Q y, c.AuxNs5668 Q y → (Set.range Q.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0) := by
    intro Q y hQ
    have hy0 : y ≠ 0 := ((hf Q y).2 hQ).aux_sym_356
    refine ⟨fun h => (hX y hy0).2 ⟨Q, hQ, h⟩, fun h => ?_⟩
    obtain ⟨Q', hQ', hX'⟩ := (hX y hy0).1 h
    have e : f (.ofMul Q') = f (.ofMul Q) := AuxNs3590.AuxStruct13.AuxNs346.ext ((hf Q' y).2 hQ') ((hf Q y).2 hQ)
    have e' : Q' = Q := by simpa using f.injective e
    exact e' ▸ hX'
  have h_step_19434 := aux_sym_7477 hf h_step_26491
  obtain ⟨cc, hexpr, hcc⟩ := h_step_4500 S g m n σ law hΛ hσ
    (fun y hy0 hy => by
      obtain ⟨Q, hQ, -⟩ := (hX y hy0).1 hy
      exact ⟨f (.ofMul Q), (hf Q y).2 hQ⟩)
    (fun P₁ Q₁ x y hP₁ hQ₁ hx hy => by
      obtain ⟨P', rfl⟩ : ∃ P', f (.ofMul P') = P₁ := ⟨(f.symm P₁).toMul, by simp⟩
      obtain ⟨Q', rfl⟩ : ∃ Q', f (.ofMul Q') = Q₁ := ⟨(f.symm Q₁).toMul, by simp⟩
      have h := h_step_25479 P' Q' x y ((h_step_19434 P').1 hP₁) ((h_step_19434 Q').1 hQ₁) ((hf P' x).1 hx) ((hf Q' y).1 hy)
      refine ⟨h.1, fun j l hjl => ?_⟩
      have := (hf (P' * Q'⁻¹) _).2 (h.2 j l hjl)
      rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg] at this)
    hsize h_step_15412 h_step_51879
  rcases h_step_38945 S (G g + 3 * g + 1) (r + 1) (Fin m) σ cc hσ hexpr (by show Fintype.card (Fin m) + r + (r + 1) ≤ _; simp only [Fintype.card_fin]; omega)
    (fun i => (h_step_15412 i).trans (by omega)) (fun i b l => (hcc i b l).1.trans (by omega)) z (f (.ofMul P))
    ((hf P _).2 hz) ((h_step_19434 P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨aux_decl_258 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [aux_iff_lem_1904, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← h_step_19434, ofMul_mul, map_add]
      exact hb _ ((aux_iff_lem_1904 f H b).1 hb')
  · have h0 : S.ω.aux_sym_2182 z = 0 := eq_zero_of_number_field_lem_15 hΛ z
    rw [h0] at hz'
    refine .inr (aux_lem_1077 aux_sym_5952 (by omega : r ≤ g)
      (Finset.sum_nonneg fun i _ => le_of_mvpoly_lem_29 (σ i))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => le_of_mvpoly_lem_29 (law j l))
      (log_le_of_number_field_lem_21 F) ?_ hz')
    calc ∑ a, ∑ b, ∑ l, aux_decl_970 (cc a b l)
        ≤ ∑ _a : Fin (r + 1), ∑ _b : Fin (r + 1), ∑ _l : Fin (r + 1), (G g : ℝ) *
          (∑ i, aux_decl_970 (σ i) + ∑ j, ∑ l, aux_decl_970 (law j l) + (finrank ℚ F : ℝ)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ => (hcc a b l).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem aux_lem_5950 : auxDef_2506 := by
  intro aux_sym_3527 cut presentation F _ A r c X hX
  obtain ⟨n', σ, h_step_47735, hσ⟩ := cut F A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, -, -, hΛ, hf⟩ := AuxNs5806.mvpoly_iff_lem_5 aux_sym_3527 presentation c
  have hsplit : ∀ y : Fin (r + 1) → aux_sym_335, (∀ i, aeval y (Fin.append ρ σ i) = 0) ↔
      (∀ i, aeval y (ρ i) = 0) ∧ ∀ i, aeval y (σ i) = 0 := fun y =>
    ⟨fun h => ⟨fun i => by simpa using h (Fin.castAdd n' i), fun i => by simpa using h (Fin.natAdd n i)⟩,
      fun h i => by
        induction i using Fin.addCases with
        | left i => simpa using h.1 i
        | right i => simpa using h.2 i⟩
  refine ⟨n + n', G.n, Fin.append ρ σ, G.law, fun i => ?_, fun y hy0 => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hρ i
    | right i => simpa using h_step_47735 i
  · rw [hsplit]
    constructor
    · rintro ⟨h_step_42386, h_step_1650⟩
      obtain ⟨o, ho⟩ := Function.ne_iff.1 hy0
      obtain ⟨Q, hQ⟩ : ∃ Q : G.AuxStruct13 aux_sym_335, Q.AuxNs346 y :=
        AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ h_step_42386 ⟨o, hΛ o, ho⟩
      have hc : c.AuxNs5668 (f.symm Q).toMul y := (hf _ y).1 (by simpa using hQ)
      exact ⟨_, hc, (hσ _ y hc).2 h_step_1650⟩
    · rintro ⟨Q, hQ, h_step_12133⟩
      have hQ' := (hf Q y).2 hQ
      exact ⟨fun i => hQ'.aeval_lem_2 hρ i, (hσ Q y hQ).1 h_step_12133⟩
  · intro P Q x y _ _ hx hy
    have hx' := (hf P x).2 hx
    have hy' := (hf Q y).2 hy
    refine ⟨G.complete aux_sym_335 _ _ x y hx' hy', fun j l hjl => (hf _ _).1 ?_⟩
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg]
    exact G.sound aux_sym_335 _ _ x y hx' hy' j l hjl

end AuxNs4536
