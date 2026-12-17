module
public import Proofs.NumberField.NumberFieldMvpolyMatrix23
public import Proofs.NumberField.NumberFieldMatrixFinrank16
public import Proofs.General.AuxLeLemmas21

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module AuxNs5683

namespace AuxNs1067

private theorem aux_sym_6714 {σ : Type} {s s' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 s P) (hs : s ≤ s') :
    aux_sym_388 s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem of_mvpoly_ideal_lem_22 {σ : Type} {s s' : ℕ} {I : Ideal (MvPolynomial σ ℤ)} (h : AuxNs2876.AuxNs5196 s I)
    (hs : s ≤ s') : AuxNs2876.AuxNs5196 s' I := by
  obtain ⟨f, hf, h_step_26873⟩ := h
  refine ⟨fun j => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < s
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, aux_sym_6714 (hf _).2 hs⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [aux_sym_388]⟩
  · obtain ⟨a, ha⟩ := h_step_26873 F hF
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hs
    have hsub : Ideal.span (Set.range f) ≤
        Ideal.span (Set.range fun j : Fin s' => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0) := by
      apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, lt_of_lt_of_le j.2 hs⟩, by simp [j.2]⟩
    refine ⟨a, ?_⟩
    rw [hk, mul_pow, mul_comm, ← smul_smul]
    exact nsmul_mem (hsub ha) _

private theorem aux_lem_20031 {𝒞 : Cone} {g : ℕ} {𝓗 : aux_sym_3661 𝒞 g} {s s' : ℕ} (h : 𝓗.AuxNs302 s) (hs : s ≤ s') :
    𝓗.AuxNs302 s' where
  aux_sym_9480 := h.aux_sym_9480.trans hs
  aux_sym_4531 := ⟨fun f => aux_sym_6714 (h.aux_sym_4531.1 f) hs, fun E => aux_sym_6714 (h.aux_sym_4531.2.1 E) hs,
    fun a e e' c => aux_sym_6714 (h.aux_sym_4531.2.2.1 a e e' c) hs, fun α => aux_sym_6714 (h.aux_sym_4531.2.2.2 α) hs⟩
  generated := of_mvpoly_ideal_lem_22 h.generated hs
  integral y := by
    obtain ⟨q, hq, hb, hI⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hs, fun k => aux_sym_6714 (hb.2 k) hs⟩, hI⟩

private theorem aux_lem_21967 {𝒞 : Cone} {g : ℕ} {𝓗 : aux_sym_3661 𝒞 g} {N s s' : ℕ} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {y : 𝒞.θ → L} {x : 𝒞.θ ⊕ 𝒞.η → L'} {a₀ : 𝒞.θ}
    {E₀ : Fin g → 𝓗.E} (h : 𝓗.aux_sym_8606 N s y x a₀ E₀) (hs : s ≤ s') : 𝓗.aux_sym_8606 N s' y x a₀ E₀ := by
  have hs' : (s : ℝ) ≤ s' := by exact_mod_cast hs
  have hr : (s : ℝ) * finrank ℚ L' ≤ s' * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)
  have hy : 0 ≤ Real.log |(discr L : ℝ)| + logHeight y + 1 := by
    have := log_le_lem_384 L
    have := logHeight_nonneg y
    linarith
  exact ⟨h.degree.trans hs, h.base, h.one, h.isOpen, h.ne_zero, h.injective, h.frames.trans (by linarith),
    h.aux_sym_7300.trans (by linarith), fun D hD Ψ hΨ hh => le_trans (by linarith) (h.positive D hD Ψ hΨ hh),
    h.aux_sym_7777.trans (by linarith), h.discriminant.trans (mul_le_mul_of_nonneg_right hs' hy)⟩

private theorem aux_le_lem_15 {G : ℕ → ℕ} (hG : V.aux_sym_7037.aux_sym_8606 G) {g n M d s : ℕ} (hs : s ≤ G (g + M + G (g + M))) :
    G (G (s + aux_sym_2476 g n + d) + G s + n) ≤ G^[11] (g + n + M + d) := by
  have hB : g + n + M + d + 2 ≤ G^[1] (g + n + M + d) := by
    rw [Function.iterate_one]; exact hG.aux_le_lem_2123 _
  have h0 : g + M ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hd : d ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hn : n ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hg1 : g + 1 ≤ G^[1] (g + n + M + d) := by omega
  have hn1 : n + 1 ≤ G^[1] (g + n + M + d) := by omega
  have h1 : G (g + M) ≤ G^[1] (g + n + M + d) := hG.aux_le_lem_6 h0
  have h2 : g + M + G (g + M) ≤ G^[2] (g + n + M + d) := hG.aux_sym_266 (hG.up h0 (by norm_num)) h1
  have h3 : s ≤ G^[3] (g + n + M + d) := hs.trans (hG.aux_le_lem_6 h2)
  have h_step_40367 : 100 ≤ G^[3] (g + n + M + d) := hG.up ((by norm_num : 100 ≤ 1000).trans (hG.aux_le_lem_4309 _)) (by norm_num)
  have hsq : (g + 1) ^ 2 ≤ G^[3] (g + n + M + d) := by
    rw [sq]; exact hG.aux_sym_351 (i := 2) (hG.up hg1 (by norm_num)) (hG.up hg1 (by norm_num))
  have h4 : 100 * (g + 1) ^ 2 ≤ G^[4] (g + n + M + d) := hG.aux_sym_351 (i := 3) h_step_40367 hsq
  have hN : aux_sym_2476 g n ≤ G^[5] (g + n + M + d) := hG.aux_sym_351 (i := 4) h4 (hG.up hn1 (by norm_num))
  have aux_sym_10106 : s + aux_sym_2476 g n ≤ G^[6] (g + n + M + d) := hG.aux_sym_266 (i := 5) (hG.up h3 (by norm_num)) hN
  have h7 : s + aux_sym_2476 g n + d ≤ G^[7] (g + n + M + d) := hG.aux_sym_266 (i := 6) aux_sym_10106 (hG.up hd (by norm_num))
  have h_step_21241 : G (s + aux_sym_2476 g n + d) ≤ G^[8] (g + n + M + d) := hG.aux_le_lem_6 h7
  have h_step_6129 : G s ≤ G^[4] (g + n + M + d) := hG.aux_le_lem_6 h3
  have h_step_256 : G (s + aux_sym_2476 g n + d) + G s ≤ G^[9] (g + n + M + d) := hG.aux_sym_266 (i := 8) h_step_21241 (hG.up h_step_6129 (by norm_num))
  have h_step_42554 : G (s + aux_sym_2476 g n + d) + G s + n ≤ G^[10] (g + n + M + d) :=
    hG.aux_sym_266 (i := 9) h_step_256 (hG.up hn (by norm_num))
  exact hG.aux_le_lem_6 h_step_42554

private theorem aux_le_lem_115 (hL : AuxNs2289) {M₁ : ℕ → ℕ} {M₂ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : V.aux_sym_7037.aux_sym_8606 G)
    (hC : auxDef_4116 G M₁) (hR : auxDef_7843 G) (hS : auxDef_753 G) (h_step_5373 : auxDef_12289 G)
    (hP : auxDef_11488 M₂ G) (hA : AuxNs6557 G) {g n M : ℕ} (hg : 2 ≤ g) (hM : 0 < M)
    (hdvd : M₁ g * M₂ g (aux_sym_2476 g n) ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : aux_sym_10374 g M → L}
    (hy : ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y) :
    2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
      (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
  have hD := log_le_lem_384 L
  have hK : (0 : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    have : (0 : ℝ) ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext h)
  set y₁ : aux_sym_10374 g M → L := (y c₀)⁻¹ • y with hy₁
  have hh₁ : logHeight y₁ = logHeight y := logHeight_smul_eq_logHeight y (inv_ne_zero hc₀)
  have hp₁ : ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y₁ := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ * i (y c₀), funext fun c => ?_⟩
    rw [hκ]
    simp only [hy₁, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [mul_assoc, mul_inv_cancel_left₀ ((map_ne_zero i).mpr hc₀)]
  have aux_sym_3753 : y₁ c₀ = 1 := by simp [hy₁, hc₀]
  have hM₁ : M₁ g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hM₂ : M₂ g (aux_sym_2476 g n) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨h_step_21305, hcone⟩ := (hC g hg).2 M hM hM₁
  obtain ⟨s, hs₀, hsle, T, hT⟩ := hcone (G (g + M))
  obtain ⟨R, h_step_14193⟩ := hR g M hM (dvd_trans (by norm_num) h_step_21305.2.2.1)
  have hRs : mvpolyOptionAevalDef_10 s R := fun a e e' =>
    ⟨fun c => ⟨aux_sym_6714 ((h_step_14193 a e e').1 c).1 hs₀, ((h_step_14193 a e e').1 c).2⟩, (h_step_14193 a e e').2⟩
  obtain ⟨f, -, -, -, hα⟩ := hT.aux_sym_10633
  choose aux_sym_6170 U hU using fun α => (hα α).2
  have hUs : ∀ α, aux_sym_388 s (U α) ∧ ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • U α := fun α =>
    ⟨(hU α).2.2.1, aux_sym_6170 α, (hU α).1.choose, (hU α).1.choose_spec, (hU α).2.1⟩
  have h_step_40194 : (mvpolyOptionAevalDef_4 T R U).AuxNs302 (G s) := hS g M s T R U h_step_21305 hT hRs hUs
  have h_step_35783 : (mvpolyOptionAevalDef_4 T R U).AuxNs263 := hL g M s T R U h_step_21305 hT hRs hUs
  obtain ⟨b, hb, hcol⟩ := h_step_5373 g M s T R U h_step_21305 hT hRs hUs
  obtain ⟨L', _, _, _, x, E₀, h_step_52168⟩ := hP g M s T R U h_step_21305 hT hRs hUs (aux_sym_2476 g n) hM₂ τ hτ L i y₁
    (T.aux_sym_7857.symm c₀) hp₁ (by simpa using aux_sym_3753)
  have h_step_25186 : (mvpolyOptionAevalDef_4 T R U).AuxNs4590 b (G (s + aux_sym_2476 g n + finrank ℚ L) + G s + n) := by
    intro p _ hp
    exact hcol p (by omega)
  have hbelow := hA _ g n b T.cone (mvpolyOptionAevalDef_4 T R U) L L' (y₁ ∘ T.aux_sym_7857) x (T.aux_sym_7857.symm c₀) E₀
    (aux_lem_20031 h_step_40194 (by omega)) h_step_35783 (by omega) h_step_25186 (aux_lem_21967 h_step_52168 (by omega))
  beta_reduce at hbelow
  unfold AuxNs1162 at hbelow
  rw [logHeight_comp_equiv, hh₁] at hbelow
  have hc : (G (G (s + aux_sym_2476 g n + finrank ℚ L) + G s + n) : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
    exact_mod_cast aux_le_lem_15 hG hsle
  linarith

end AuxNs1067

open AuxNs1067 in
public theorem aux_lem_22647 : AuxNs1067 := by
  intro hdiag hL M₁ M₂ G G' hGG' hM₂ hC hR hS h_step_5373 hP hA g n
  have hG := hGG'.1
  rcases Nat.lt_or_ge g 2 with hg | hg
  · have hpos : 0 < M₁ 2 * M₂ 2 (aux_sym_2476 2 n) := Nat.mul_pos (hC 2 le_rfl).1 (hM₂ 2 (aux_sym_2476 2 n) le_rfl)
    interval_cases g
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have hD := log_le_lem_384 L
      have : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
      have : (0 : ℝ) ≤ (G' (0 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      linarith
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      change M₁ 2 * M₂ 2 (aux_sym_2476 2 n) ∣ M at hdvd
      have hD := log_le_lem_384 L
      have he : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by positivity
      have hK0 : (0 : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        push_cast
        linarith
      obtain ⟨hs, aux_sym_8200⟩ := hdiag M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : aux_sym_10374 2 M → L :=
        (fun q : aux_sym_10374 1 M × aux_sym_10374 1 M => y q.1 * y q.2) ∘ auxDef_11128 M with hY
      have hY' : ringHomComplexDef_4 i (matrixComplexDef_138 M (matrixComplexDef_90 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [aux_sym_8200 c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := aux_le_lem_115 hL hG hC hR hS h_step_5373 hP hA le_rfl hM hdvd hs hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have h1 : 2 + n + M + finrank ℚ L ≤ G^[1] (1 + n + M + finrank ℚ L) := by
        rw [Function.iterate_one]
        have := hG.aux_le_lem_2123 (1 + n + M + finrank ℚ L)
        omega
      have hc : (G^[11] (2 + n + M + finrank ℚ L) : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := by
        exact_mod_cast hGG'.le (hG.aux_le_lem_9759 11 h1) (by norm_num)
      have hk : (((2 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      have hk' : (((1 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| / 2 + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      rw [hk] at hb
      rw [hk']
      have h0 := logHeight_nonneg y
      linarith
  · simp only [max_eq_left hg]
    refine ⟨Nat.mul_pos (hC g hg).1 (hM₂ g _ hg), fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
    have hb := aux_le_lem_115 hL hG hC hR hS h_step_5373 hP hA hg hM hdvd hτ hy
    have hc : ((G^[11] (g + n + M + finrank ℚ L) : ℕ) : ℝ) ≤ (G' (g + n + M + finrank ℚ L) : ℕ) := by
      exact_mod_cast hGG'.le le_rfl (by norm_num)
    linarith

end aux_sym_5167.aux_sym_6953.AuxNs6656
