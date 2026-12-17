module
public import Proofs.NumberField.NumberFieldMvpolyPoly91

@[expose] public section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs5658

variable {F : Type} [Field F] [NumberField F] {d : ℕ}

private theorem aux_lem_31771 {g g' : ℕ} {f : AuxNs5658 F d} (h : numberFieldDef_44 g f)
    (hg : g ≤ g') : numberFieldDef_44 g' f :=
  ⟨h.1.trans hg, fun e => (h.2 e).mono hg⟩

private theorem aux_eq_lem_13845 (x : Fin 2 → F) : ht (aux_sym_172 x) = finrankDef_38 x := by
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [ht, finrankDef_38, aux_sym_172, Height.logHeight₁_div_eq_logHeight, hx]

private theorem aux_iff_lem_915 {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : AuxNs3584 v β (c • x) ↔ AuxNs3584 v β x := by
  simp only [AuxNs3584, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, map_mul, map_mul]
  exact mul_lt_mul_iff_right₀ ((Valuation.pos_iff _).2 hc)

private theorem aux_iff_lem_509 {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : auxDef_9160 v β (c • x) ↔ auxDef_9160 v β x := by
  simp only [auxDef_9160, aux_iff_lem_915 hc, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem le_of_poly_finset_lem_8 {P : Polynomial F} {a : F}
    {U : Finset (HeightOneSpectrum (𝓞 F))}
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
      (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) → v ∈ U) :
    polyFinrankIdealDef P a ≤ aux_decl_841 U := by
  rw [polyFinrankIdealDef, aux_decl_841]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set A : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F a ≤ 1 ∧
    v.valuation F (P.eval a) < 1 ∧
    ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)}
  have hA : A ⊆ U := fun v aux_sym_6589 => hU v aux_sym_6589.1 aux_sym_6589.2.1 aux_sym_6589.2.2
  have hfin : A.Finite := U.finite_toSet.subset hA
  change ∑ᶠ v ∈ A, Real.log (Ideal.absNorm v.asIdeal) ≤ _
  rw [← finsum_mem_coe_finset, ← Set.union_sdiff_cancel hA,
    finsum_mem_union Set.disjoint_sdiff_right hfin (U.finite_toSet.sdiff)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ =>
    Real.log_natCast_nonneg _)

private theorem aux_le_lem_10157 {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2]
    nlinarith

private theorem aux_lt_lem_191 {C E N : ℕ} (hN : 3 * C + 2 * E + 4 ≤ N) :
    E * (N + 1) < 2 ^ (N - C) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + C := ⟨N - C, by omega⟩
  rw [Nat.add_sub_cancel]
  have hk : 2 * (C + E + 2) ≤ k := by omega
  have := aux_le_lem_10157 (show 4 ≤ k by omega)
  nlinarith

private theorem aux_le_lem_2231 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g + 12 + 3 * G g + 2 * (G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1)) + 4 ≤ G' g := by
  have hG := hL.1
  have h₂ := hG.aux_le_lem_4309 g
  have h₄ : 8 * g + 12 ≤ G^[4] g :=
    hG.aux_sym_266 (hG.aux_sym_351 (le_trans (by norm_num) h₂) (hG.aux_sym_582 2 g))
      (hG.up (le_trans (by norm_num) h₂) (by norm_num))
  have h₅ := hG.aux_le_lem_6 h₄
  have h₆ := hG.aux_le_lem_6 h₅
  set M := G^[6] g with hM
  have h_step_56129 : g ≤ M := hG.aux_sym_582 6 g
  have h_step_35176 : G g ≤ M := hG.up (hG.aux_le_lem_6 (i := 0) le_rfl) (by norm_num)
  have h_step_2010 : 8 * g + 12 ≤ M := hG.up h₄ (by norm_num)
  have h_step_32298 : G (8 * g + 12) ≤ M := hG.up h₅ (by norm_num)
  have h_step_34892 : 1000 ≤ M := hG.up h₂ (by norm_num)
  have h₇ : M ^ 3 ≤ G^[7] g := hG.aux_sym_32 le_rfl (le_trans (by norm_num) h_step_34892)
  refine hL.le (i := 7) (le_trans ?_ h₇) (by norm_num)
  have aux_sym_8200 := Nat.mul_le_mul (Nat.add_le_add_right h_step_32298 1) h_step_32298
  nlinarith [Nat.mul_le_mul_right (M * M) h_step_34892, Nat.mul_le_mul_right M h_step_34892]

theorem aux_lem_13990 : numberFieldFinrankDef_55 := by
  intro G G' hL h_step_2868 h_step_11403 h_step_7039 aux_sym_9614 h_step_24352 hLP h_step_27215 g F _ _ hF h_step_52693 d f α β hd hf hβ hα0 hfin h_step_14909
    n hn
  classical
  obtain ⟨i, hi, s, hs, h_step_17290⟩ := h_step_7039 F d f β hd h_step_14909
  obtain ⟨P, Q, hsP, h_step_21305, hPQ, hcop⟩ := aux_sym_9614 F d f β i s (Finset.card_pos.1 (by omega)) h_step_17290
  have hd₁ : 1 ≤ d := by omega
  have hig : i ≤ 8 * g + 12 := by have := hf.1; omega
  have hf₁ : numberFieldDef_44 (8 * g + 12) f := aux_lem_31771 hf (by omega)
  have hβ₁ : ht β ≤ ((8 * g + 12 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega))
  obtain ⟨hPb, S₁, hS₁, h_step_29544⟩ := hLP (8 * g + 12) F d f β i P hd₁ hf₁ hβ₁ hig h_step_21305
  obtain ⟨S₂, hS₂, h_step_1924⟩ := h_step_27215 (8 * g + 12) F d f β i P Q hd₁ hf₁ hβ₁ hig h_step_21305.1 hPQ hcop
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := ⟨_, rfl⟩
  have h_step_16030 := aux_le_lem_2231 hL g
  rw [← hE] at h_step_16030
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  have h_step_23429 : 3 * G g + 2 * E + 4 ≤ N := by omega
  have hlt : (E : ℝ) * (N + 1) < 2 ^ (N - G g) := by exact_mod_cast aux_lt_lem_191 h_step_23429
  obtain ⟨hsum, h_step_47766⟩ := h_step_24352 g F d f α hF hd hf hα0 hfin N
  obtain ⟨T, hT, h_step_52567⟩ := h_step_11403 F (f.aux_decl_327 α) β N
  obtain ⟨x, hx⟩ : ∃ x, f.aux_decl_327 α N = x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, aux_sym_172 x = a := ⟨_, rfl⟩
  have hxa : finrankDef_38 x = ht a := by rw [← ha, aux_eq_lem_13845]
  have hh : (2 : ℝ) ^ (N - G g) ≤ ht a := hxa ▸ hx ▸ h_step_47766 (by omega)
  have h_step_35869 : (E : ℝ) = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := by exact_mod_cast hE
  have hN₀ : (0 : ℝ) ≤ N := N.cast_nonneg
  have h_step_29080 : (E : ℝ) < ht a := by nlinarith [(Nat.cast_nonneg (α := ℝ) E)]
  have hx₁ : x 1 ≠ 0 := by
    intro h0
    have : ht a = 0 := by simp [← ha, aux_sym_172, h0, ht]
    have := (Nat.cast_nonneg (α := ℝ) E)
    linarith
  have hPa : P.eval a ≠ 0 := by
    intro h0
    have aux_sym_5102 := h_step_2868 F F P P.natDegree (G (8 * g + 12)) a h_step_21305.1.ne_zero le_rfl hPb.2
      (by rwa [Polynomial.coe_aeval_eq_eval])
    have aux_sym_8921 : (P.natDegree : ℝ) ≤ G (8 * g + 12) := by exact_mod_cast hPb.1
    have hG₀ := Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))), Nat.cast_nonneg (α := ℝ) (G g),
      Nat.cast_nonneg (α := ℝ) g]
  have h_step_40890 : 2 * ht a - G (G (8 * g + 12)) ≤ polyFinrankIdealDef P a := by
    have hg₂ : g ≤ G (8 * g + 12) := le_trans (by omega) (hL.1.aux_sym_117 (8 * g + 12)).le
    have h₁ := (h_step_52693 (G (8 * g + 12)) P hg₂ hPb h_step_21305.2.1 a hPa).2
    have aux_sym_8921 : (8 : ℝ) ≤ P.natDegree := by exact_mod_cast hs.trans hsP
    nlinarith [aux_sym_6339 a]
  obtain ⟨v, ⟨hva, aux_sym_10432, h_step_45925⟩, aux_sym_6589⟩ : ∃ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1 ∧
        ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) ∧
      v ∉ S₁ ∪ S₂ ∪ T := by
    by_contra! hno
    have hU := le_of_poly_finset_lem_8 (U := S₁ ∪ S₂ ∪ T) fun v h₁ h₂ h₃ =>
      hno v ⟨h₁, h₂, h₃⟩
    have hw₁ := le_of_finset_lem_10 (S₁ ∪ S₂) T
    have hw₂ := le_of_finset_lem_10 S₁ S₂
    have h_step_51695 : ht β + 1 ≤ g + 1 := by linarith
    have h_step_11470 := mul_le_mul_of_nonneg_left h_step_51695 hN₀
    have h_step_55487 : (N : ℝ) * (G g + g + 1) ≤ N * E := by
      refine mul_le_mul_of_nonneg_left ?_ hN₀
      nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))),
        Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
    rw [hx, hxa] at hsum
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
  simp only [Finset.mem_union, not_or] at aux_sym_6589
  obtain ⟨⟨hv₁, hv₂⟩, h_step_37996⟩ := aux_sym_6589
  have hxs (s : ℕ) : f.aux_decl_327 α (N + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := by
    have hsx : x 1 • ![a, 1] = x := by
      ext e
      fin_cases e <;> simp [← ha, aux_sym_172, mul_div_cancel₀ _ hx₁]
    rw [← aux_eq_lem_12403, hsx, ← hx, aux_decl_327, aux_decl_327, add_comm, Function.iterate_add_apply]
  have hc (s : ℕ) : x 1 ^ d ^ s ≠ 0 := pow_ne_zero _ hx₁
  have h_step_31735 : auxDef_9160 v β (f.aux_decl_327 α (N + i)) := by
    rw [hxs, aux_iff_lem_509 (hc i)]
    exact h_step_1924 v hv₂ a hva aux_sym_10432 h_step_45925
  refine ⟨v, ⟨h_step_31735.1, fun m hm aux_sym_8036 => ?_⟩, h_step_31735⟩
  rcases lt_or_ge m N with hmN | hmN
  · exact h_step_52567 v h_step_37996 m hmN aux_sym_8036
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmN
    rw [hxs, aux_iff_lem_915 (hc s)]
    exact (h_step_29544 v hv₁ a hva aux_sym_10432).2 s (by omega)

end AuxNs3019.AuxNs1893
