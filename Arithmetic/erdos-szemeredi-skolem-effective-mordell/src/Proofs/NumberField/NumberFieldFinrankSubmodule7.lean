module
public import Proofs.NumberField.NumberFieldFinrankFinsetLe8
public import Proofs.General.AuxLeLemmas84

@[expose] public section

noncomputable section

open NumberField Module
open aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_3096.AuxNs3460

def AuxNs6272 (m d c : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E],
      finrank K E = m → ∀ (N : AuxNs4416 K E) (M : Submodule (𝓞 K) E), M.FG → Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (u : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        AuxStruct253 N M u lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c

theorem AuxNs6272.aux_decl_289 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {m d c : ℕ} (hm : m ≤ c) (hd : d ≤ c)
    (h : AuxNs6272 m d c) : AuxNs6272 (m + 1) d (G^[18] c) := by
  have hdc := hd
  have aux_sym_2239 := hm
  have hc' := h
  have h_step_294 : d ≤ G^[6] c := hG.aux_sym_224 6 hdc
  have h_step_46769 : m ≤ G^[6] c := hG.aux_sym_224 6 aux_sym_2239
  have h_step_46974 : c ≤ G^[6] c := hG.aux_sym_224 6 le_rfl
  unfold AuxNs6272 at hc' ⊢
  intro K _ _ hd E _ _ _ _ _ hE N M hFG h_step_26873
  have hD := le_of_number_field_lem_78 K
  set D : ℝ := ((discr K).natAbs : ℝ) with h_step_7547
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
  obtain ⟨f, hfM, aux_sym_706, lam, aux_sym_6910, h_step_48416, aux_sym_2099⟩ := 
    aux_lem_23416 aux_lem_8215 K E N M hFG h_step_26873 hnt
  obtain ⟨I, I₁, h_step_12905, hI₁, hnorm, hint⟩ := aux_lem_4765 aux_lem_8215 K E M f hFG hfM aux_sym_706
  obtain ⟨h_step_13677, h_step_43223⟩ := 
    aux_lem_27719 aux_lem_20557 K E N M f lam I I₁ aux_sym_706 aux_sym_6910 h_step_12905 hnorm h_step_48416 aux_sym_2099
  obtain ⟨N', aux_sym_1386, aux_sym_5010⟩ := aux_lem_2493 K E N f
  have h_step_42058 : finrank K (E ⧸ Submodule.span K {f}) = m := by
    have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
    rw [finrank_span_singleton aux_sym_706, hE] at h1
    omega
  have h_step_14507 : (submoduleDef_65 M f).FG := hFG.map _
  have h_step_27437 :
      Submodule.span K (submoduleDef_65 M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
    have hcoe : (submoduleDef_65 M f : Set (E ⧸ Submodule.span K {f})) =
        (Submodule.span K {f}).mkQ '' (M : Set E) := by
      simp [submoduleDef_65]
    rw [hcoe, Submodule.span_image, h_step_26873, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨ι, hι, b', h_step_53604, I', C', h_step_30032, h_step_17917, h_step_985, h_step_20286⟩ :=
    hc' K hd (E ⧸ Submodule.span K {f}) h_step_42058 N' (submoduleDef_65 M f) h_step_14507 h_step_27437
  obtain ⟨h_step_23617, h_step_4369, h_step_19429, hint', h_step_22125, h_step_665⟩ := h_step_30032
  obtain ⟨κ, h_step_9480, h_step_12081, h_step_28865, h_step_25723⟩ := finrank_le_of_number_field_lem_7 hG (i := 0) (b := c) K (by rw [hd]; exact hdc)
  rw [hd] at h_step_25723
  have hcard : Fintype.card ι = m := by
    rw [← h_step_42058, Module.finrank_eq_card_basis b']
  obtain ⟨b, aux_sym_989, h_step_45519, h_step_43635, h_step_53266⟩ := aux_lem_17367 K E N M f κ N' b' h_step_28865 hfM aux_sym_706 aux_sym_5010 h_step_23617
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
  have aux_sym_8976 : ∀ a, lam ≤ 8 * Q * C' * h_step_53604 a := by
    intro a
    have h_step_35520 : b (some a) ∈ M := h_step_43635 _
    have hsn : b (some a) ∉ Submodule.span K {f} := by
      intro hmem
      have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [h_step_45519 a] at this
      exact b'.ne_zero a this
    choose t ht using fun w => aux_sym_5010 w (b (some a))
    obtain ⟨w, hw⟩ := aux_lem_16591 K E N M Q f lam h_step_25723 hfM h_step_48416 aux_sym_2099 (b (some a)) h_step_35520 hsn t
    have ht := ht w
    rw [h_step_45519 a] at ht
    have aux_sym_10764 := (h_step_22125 a w).2
    have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    nlinarith
  have h_step_54855 : (0 : ℝ) ≤ C' := by linarith
  have h_step_18868 : (0 : ℝ) ≤ κ := by linarith
  set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
  have h_step_6616 : 1 ≤ C'' := by
    have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
    nlinarith
  have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * h_step_53604 a := by
    intro a w
    have h1 := h_step_53266 a w
    have h2 := (h_step_22125 a w).2
    have h3 := h_step_48416 w
    have h4 := aux_sym_8976 a
    have hla := h_step_4369 a
    calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
      _ ≤ 2 * (C' * h_step_53604 a) + κ * lam := by gcongr
      _ ≤ 2 * (C' * h_step_53604 a) + κ * (8 * Q * C' * h_step_53604 a) := by gcongr
      _ = C'' * h_step_53604 a := by rw [hC'']; ring
  set δ : ℝ := 2 ^ d * D with hδ
  have hδ1 : 1 ≤ δ := by
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  rw [hd] at h_step_13677 h_step_43223
  subst aux_sym_989
  have h_step_35907 := aux_lem_22889 K E N b N' b' h_step_53604 lam δ C' C'' aux_sym_1386 h_step_45519 h_step_4369 aux_sym_6910 h_step_54855 (by linarith)
    h_step_665 h_step_43223 hlift
  have h_step_893 := aux_lem_32188 K E M b b' I₁ I' h_step_43635 h_step_45519 (fun a ha => hint a ((h_step_12905 a).2 ha)) hint'
  rw [hcard] at h_step_35907
  set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with h_step_29206
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_step_36035 : δ ≤ C := by
    have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
    nlinarith
  have aux_sym_9197 : 1 ≤ C := le_trans hδ1 h_step_36035
  have h_step_22777 : ∀ a : ι, C' * C'' ≤ C := by
    intro a
    have hm1 : (1 : ℝ) ≤ m := by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
      rw [hcard] at this
      exact_mod_cast this
    have h1 : C' * C'' ≤ (m : ℝ) * C' * C'' := by
      have : 0 ≤ C' * C'' := by positivity
      nlinarith
    have h2 : (m : ℝ) * C' * C'' ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    linarith
  have h_step_34807 : ∀ a : ι, C' ≤ C := fun a => by nlinarith [h_step_22777 a]
  have h_step_51910 : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [h_step_22777 a]
  have hN := N.aux_sym_189
  have hcs := aux_le_lem_8374 hG (i := 6) (h_step_21435 := G^[6] c) h_step_294 h_step_46769 le_rfl h_step_46974
    (Int.natAbs_pos.mpr (discr_ne_zero K)) h_step_9480 h_step_12081 h_step_17917 h_step_20286
  refine ⟨Option ι, inferInstance, b, fun o => o.elim lam h_step_53604, I₁ * I', C,
    ⟨h_step_43635, ?_, ?_, ?_, ?_, ?_⟩, aux_sym_9197, ?_, ?_⟩
  · rintro (_ | a)
    · exact aux_sym_6910
    · exact h_step_4369 a
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · exact h_step_893
  · rintro (_ | a) w
    · refine ⟨?_, ?_⟩
      · change lam / C ≤ N.toFun w (b none)
        rw [div_le_iff₀ (by linarith)]
        have h1 := h_step_43223 w
        have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
          mul_le_mul_of_nonneg_right h_step_36035 (hN _ _)
        linarith
      · change N.toFun w (b none) ≤ C * lam
        have h1 := h_step_48416 w
        have h2 : lam ≤ C * lam := le_mul_of_one_le_left aux_sym_6910.le aux_sym_9197
        linarith
    · refine ⟨?_, ?_⟩
      · change h_step_53604 a / C ≤ N.toFun w (b (some a))
        have h1 := (h_step_22125 a w).1
        have h2 := aux_sym_1386 w (b (some a))
        rw [h_step_45519 a] at h2
        have h3 : h_step_53604 a / C ≤ h_step_53604 a / C' :=
          div_le_div_of_nonneg_left (h_step_4369 a).le (by linarith) (h_step_34807 a)
        linarith
      · change N.toFun w (b (some a)) ≤ C * h_step_53604 a
        exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (h_step_51910 a) (h_step_4369 a).le)
  · rintro (_ | a) w s
    · exact (h_step_35907 w s).1
    · change w (b.repr s (some a)) ≤ C * N.toFun w s / h_step_53604 a
      have h1 := (h_step_35907 w s).2 a
      have h2 : C' * N.toFun w s / h_step_53604 a ≤ C * N.toFun w s / h_step_53604 a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h_step_34807 a) (hN w s)) (h_step_4369 a).le
      linarith
  · have h := hcs.2
    have h_step_35958 : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
    have h_step_2860 : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
    rw [Nat.cast_mul]
    exact le_trans (mul_le_mul h_step_13677 h_step_985 h_step_2860 (by positivity)) h
  · have h := hcs.1
    exact h

end aux_sym_5167.aux_sym_3096.AuxNs3460
