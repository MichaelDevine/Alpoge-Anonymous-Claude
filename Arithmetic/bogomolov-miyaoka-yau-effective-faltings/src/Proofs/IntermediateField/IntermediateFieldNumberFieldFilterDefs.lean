import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomMem3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

structure AuxStruct209 (g n : ℕ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : NumberField F]
  [i₃ : Algebra F aux_sym_7787]
  [i₄ : Field K]
  [i₅ : Algebra aux_sym_7787 K]
  [i₆ : AuxNs699 aux_sym_7787 K]
  C : AuxNs1909 F K n
  aux_sym_2928 : aux_sym_2928 aux_sym_7787 K = g

attribute [instance] AuxStruct209.i₁ AuxStruct209.i₂ AuxStruct209.i₃ AuxStruct209.i₄ AuxStruct209.i₅ AuxStruct209.i₆

theorem aux_eq_lem_10264 {v : AbsoluteValue aux_sym_7787 ℝ} (aux_sym_6589 : IsNonarchimedean v) {L N : ℕ} (h : L ≤ N)
    (h1 : v (N.factorial : aux_sym_7787) = 1) : v (L.factorial : aux_sym_7787) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have le (n : ℕ) : v (n : aux_sym_7787) ≤ 1 := aux_sym_6589.apply_natCast_le_one_of_isNonarchimedean (by simp) (by simp)
  rw [hc, Nat.cast_mul, map_mul] at h1
  nlinarith [le L.factorial, le c, v.nonneg (L.factorial : aux_sym_7787), v.nonneg (c : aux_sym_7787)]

theorem aux_sym_7159 : auxDef_9083 := by
  intro hp aux_sym_4070 sp aux_sym_4494 aux_sym_9054 aux_sym_5026 cl g n n₀ n₁ hg h₀ h₁
  suffices h : ∃ N : ℕ, ∀ c : AuxStruct209 g n, ∃ (L : ℕ) (X : Frame aux_sym_7787 c.K) (s : ℕ) (b : Fin s → aux_sym_7787)
      (e : ∀ w, Fin (dim g w) → c.K), AuxNs177 g n₀ n₁ N L c.C.z X b e ∧ aux_sym_270 c.C g n₀ n₁ N X b e N by
    obtain ⟨N, h⟩ := h
    exact ⟨N, N, N.cast_nonneg, fun F K _ _ _ _ _ _ C hC => h ⟨F, K, C, hC⟩⟩
  by_contra hc
  rw [not_exists] at hc
  choose c hc using fun N => not_forall.mp (hc N)
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, hz₀, hz, halg⟩ := sp.aux_sym_7923 ℕ (hyperfilter ℕ) aux_sym_7787 (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (Fin (n + 1) × Fin (n + 1)) (fun t i => (c i).C.G.coeff (box t))
    (fun i => (c i).C.aux_sym_3472) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := aux_eq_lem_11249 μ h0 h1
      exact ⟨t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := AuxNs699.fld_78 F₀
  obtain ⟨σ, hσ⟩ := sp.aux_sym_7738 ℕ _ k₀ F₀ aux_sym_7787 _ φ Φ hl
  obtain ⟨N, L, X₀, s, b, e, hex, hf⟩ := aux_sym_4494 k₀ F₀ z₀ g n₀ n₁ hz₀ (fun X₀ => by
    obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ aux_sym_7787 _ φ Φ hl X₀
    obtain ⟨i, hi⟩ := (sp.canon ℕ _ k₀ F₀ aux_sym_7787 _ φ Φ hl X₀ X σ hX hσ).2.2.exists
    exact hi.symm.trans (c i).aux_sym_2928) hg h₀ h₁
  obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ aux_sym_7787 _ φ Φ hl X₀
  obtain ⟨C₁, hC₁⟩ := cl ℕ _ k₀ φ _ a₀ hl.const halg _ F₀ _ Φ X₀ X g n₀ n₁ N L z₀ s b e rfl hl hX hf
  obtain ⟨C₂, hC₂⟩ := aux_sym_4070.aux_sym_7231 ℕ _ k₀ φ _ a₀ hl.const halg _ b
  obtain ⟨i, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := (hz.and <| hC₁.and <| hC₂.and <|
    (aux_sym_9054 ℕ _ k₀ F₀ aux_sym_7787 _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z₀ s b e hf).and <|
    ((sp.aux_sym_1088 ℕ _ k₀ F₀ aux_sym_7787 _ φ Φ hl X₀ X σ hX hσ s b).2 hex).and <|
    (aux_lem_13779 C₁).and <| (aux_lem_13779 C₂).and (aux_lem_13779 N)).exists
  rw [funext h1.1] at h4
  rw [funext h1.2] at h2 h3
  have hN : N ≤ i := by exact_mod_cast h_step_21241
  have h_step_6129 := h4.mono hN
  obtain ⟨r1, r2⟩ := aux_sym_5026 n _ _ (c i).C g n₀ n₁ N L _ s _ _ h4 h5
  obtain ⟨t1, t2⟩ := coeff_le_lem_28 hp (c i).C (box (n := n))
  have le (C : ℝ) (hC : C ≤ i) : C * (ht (fun t => (c i).C.G.coeff (box (n := n) t)) + 1) ≤ i * ((c i).C.H + 1) :=
    mul_le_mul hC (by linarith) (by linarith) (by positivity)
  obtain ⟨M, m1, aux_sym_1112, aux_sym_9946⟩ := h2 (c i).F fun t => (h1.2 t).symm ▸ (c i).C.rat _
  exact hc i ⟨L, _, s, _, _, h_step_6129, h4.branch, h_step_6129.card, h4.ne, r1, r2, h3.trans (le _ h7), M, m1,
    aux_sym_1112.trans (mul_le_mul_of_nonneg_left (le _ aux_sym_10106) (by positivity)),
    fun v aux_sym_6589 h => aux_sym_9946 v aux_sym_6589 (aux_eq_lem_10264 aux_sym_6589 h_step_6129.aux_sym_3124.2 h)⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
