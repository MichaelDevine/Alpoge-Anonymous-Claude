module
public import Proofs.Computability.Computable30

public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168

open aux_sym_4157 NumberField Height Module aux_sym_5167.V.aux_sym_7037 MvPolynomial

namespace AuxNs2869

theorem aux_sym_6714 {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_lem_7501 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, aux_sym_6714 h hb, hz⟩

theorem aux_sym_3880 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : AuxNs6360 g w x) : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_8036, heq⟩ := hx
  exact ⟨a, b, aux_sym_6714 h ha, aux_sym_6714 h hb, aux_sym_8036, heq⟩

theorem aux_sym_9639 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : auxDef_4018 g P T) : auxDef_4018 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => aux_lem_7501 h (hP.2.2.1 b), fun j => aux_sym_6714 h (hP.2.2.2 j)⟩

theorem aux_lem_4734 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : aux_sym_5167.V.AuxNs6103.aux_sym_280 P m k f} (h𝒞 : auxDef_12278 g 𝒞) : auxDef_12278 g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨aux_sym_6714 h (h𝒞.2.1 t).1, aux_sym_6714 h (h𝒞.2.1 t).2⟩,
    fun t i a => aux_sym_6714 h (h𝒞.2.2.1 t i a), fun t a l i => aux_sym_3880 h (h𝒞.2.2.2 t a l i)⟩

theorem aux_le_lem_4151 {X Y A t ε m B E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (h_step_6668 : 2 * A * ε ≤ 1)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (h1 : X ≤ A * (1 + Y)) (h2 : Y ≤ m * t + ε * X + B) (hE : 2 * A * m ≤ E)
    (hC : 2 * A * (1 + B) ≤ C) : X ≤ E * t + C := by
  have h_step_4308 : 0 ≤ E := le_trans (by positivity) hE
  have aux_sym_9176 : 0 ≤ C := le_trans (by positivity) hC
  rcases lt_or_ge X 0 with hX | hX
  · have : 0 ≤ E * t := mul_nonneg h_step_4308 ht
    linarith
  have h3 : A * Y ≤ A * (m * t) + (A * ε) * X + A * B := by nlinarith
  have h4 : (2 * A * ε) * X ≤ X := by nlinarith
  have h5 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem le_of_number_field_lem_43 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.logSumDef_13 y := by
  unfold Pair.logSumDef_13
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem log_le_lem_509 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

end AuxNs2869

open AuxNs2869 in
theorem aux_lem_6847 : AuxNs2869 := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  set d := finrank ℚ F
  set c := g + d
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  have aux_sym_4071 : c ≤ G c := hG.aux_sym_582 1 c
  have aux_sym_8786 : G g ≤ G c := hG.1 (by omega)
  have aux_sym_4939 : G g ≤ G^[1] c := aux_sym_8786
  have h_step_35632 : 2 * G c ≤ G^[2] c := hG.aux_sym_351 (i := 1) (by have := hG.aux_le_lem_2123 c; simp; omega) le_rfl
  have h_step_38810 : G (2 * G c) ≤ G^[3] c := hG.aux_le_lem_6 h_step_35632
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (aux_lem_7501 (hL.le aux_sym_4939 (by norm_num)) hE)
  rcases hV (2 * G c) P T m 0 (P.n + 1) f 𝒞 p q (aux_sym_9639 (by omega) hP)
      (aux_lem_4734 (by omega) h𝒞) (fun i => aux_sym_6714 (by omega) (hpq i).1) (fun i => (hpq i).2)
      F (by omega) y hy with hE | hV1
  · exact Or.inl (aux_lem_7501 (hL.le h_step_38810 (by norm_num)) hE)
  right
  have hd : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := hG.aux_le_lem_2123 g; exact_mod_cast (show 0 < G g by omega)
  simp only [Nat.cast_zero, zero_add] at hV1
  refine aux_le_lem_4151 hA (by have := le_of_number_field_lem_43 P y; have := log_le_lem_509 F; positivity)
    ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ hV1 ?_ ?_
  · rw [mul_one_div, div_le_one (by positivity)]
    have : (G g : ℝ) ≤ G c := by exact_mod_cast aux_sym_8786
    push_cast
    linarith
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((d : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / d) * d := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h2 : 2 * G g ≤ G^[2] g := hG.aux_sym_351 (i := 1) (by have := hG.aux_le_lem_2123 g; simp; omega) le_rfl
    have aux_sym_3668 : m ≤ G^[2] g := by have := hG.aux_sym_582 2 g; omega
    have h3 : 2 * G g * m ≤ G' g := hL.le (hG.aux_sym_351 h2 aux_sym_3668) (by norm_num)
    exact_mod_cast h3
  · have h4 : 1 + G (2 * G c) ≤ G^[4] c := hG.aux_sym_266 (hG.up (show 1 ≤ G^[3] c by
      have := hG.aux_sym_582 3 c; have := hG.aux_le_lem_2123 c; have := hG.aux_sym_3857 (i := 1) (j := 3) (b := c) (by norm_num) le_rfl; simp at *; omega) le_rfl) h_step_38810
    have h5 : 2 * G g ≤ G^[5] c := hG.aux_sym_351 (hG.up (show 2 ≤ G^[1] c by have := hG.aux_le_lem_2123 c; simp; omega)
      (by norm_num)) (hG.up aux_sym_4939 (by norm_num))
    have aux_sym_10106 : 2 * G g * (1 + G (2 * G c)) ≤ G' c := hL.le (hG.aux_sym_351 h5 (hG.up h4 (by norm_num))) (by norm_num)
    exact_mod_cast aux_sym_10106

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
