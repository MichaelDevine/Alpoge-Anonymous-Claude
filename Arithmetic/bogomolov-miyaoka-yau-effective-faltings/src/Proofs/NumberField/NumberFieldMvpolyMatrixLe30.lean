import Proofs.NumberField.NumberFieldPlaceMvpolyLe39

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

namespace AuxNs6836

variable {F : Type} [Field F] [NumberField F]

theorem sum_le_lem_464 {r : ℕ} (f : aux_sym_371 r) {m δ y u w h_step_43641 h_step_11746 : ℕ} (h_step_34073 : AuxNs1035 f m δ y) (o : Fin 6 → ℝ)
    (ho : o = ![((u + m : ℕ) : ℝ), (u : ℝ), (w : ℝ), ((f.e * y : ℕ) : ℝ), (h_step_43641 : ℝ), ((δ + 1 : ℕ) : ℝ)])
    (habc : 2 * u + m ≤ h_step_11746) (h_step_25035 : 1 ≤ h_step_11746) (h_step_38117 : 3 * δ ≤ h_step_11746)
    (hL : if f.shift then u + 1 ≤ w ∧ w ≤ u + δ + 1 ∧ h_step_43641 + u = δ + w
      else w = u + m ∧ h_step_43641 + f.k * y = δ + 1 + m) :
    f.AuxStruct289 o (o 0 + o 1 - aux_sym_7170 f m δ y) ∧ ∑ s, o s ≤ 6 * (h_step_11746 : ℝ) + 3 * (aux_sym_7170 f m δ y : ℝ) := by
  subst ho
  obtain ⟨-, h_step_38403, -, h_step_45126⟩ := h_step_34073
  unfold aux_sym_7170
  cases hs : f.shift
  · simp only [hs, Bool.false_eq_true, if_false] at h_step_45126 hL ⊢
    obtain ⟨rfl, hE⟩ := hL
    obtain ⟨Q, hQ⟩ : ∃ Q, f.k * y = Q := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, f.e * y = P := ⟨_, rfl⟩
    have hrel : (f.k : ℝ) * P = f.e * Q := by rw [← hP, ← hQ]; push_cast; ring
    rw [hQ] at h_step_45126 hE ⊢
    rw [hP] at h_step_38403 ⊢
    have hPl : (P : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have h_step_4305 : (h_step_43641 : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast (by omega : h_step_43641 ≤ max P (δ + 1 + m - Q))
    have hd : ((δ : ℝ) + 1) ≤ P := by exact_mod_cast h_step_38403
    have h_step_42058 : (h_step_43641 : ℝ) + Q = δ + 1 + m := by exact_mod_cast hE
    have h_step_8783 : (2 * u + m : ℝ) ≤ h_step_11746 := by exact_mod_cast habc
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp [hs]
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination -(f.e : ℝ) * h_step_42058 - hrel
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast at hPl h_step_4305 ⊢
      refine ⟨by linarith, by linarith, by linarith, by simp [hs]⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      push_cast at hPl h_step_4305 ⊢
      linarith
  · simp only [hs, if_true] at h_step_45126 hL ⊢
    obtain ⟨rfl, he, hk, rfl⟩ := h_step_45126
    obtain ⟨hw1, aux_sym_5848, hE⟩ := hL
    have h_step_6783 : (u : ℝ) + 1 ≤ w := by exact_mod_cast hw1
    have h_step_13367 : (w : ℝ) ≤ u + δ + 1 := by exact_mod_cast aux_sym_5848
    have h_step_42058 : (h_step_43641 : ℝ) + u = δ + w := by exact_mod_cast hE
    have h_step_8783 : (2 * u : ℝ) ≤ h_step_11746 := by exact_mod_cast (by omega : 2 * u ≤ h_step_11746)
    have hfin : (3 * u + 2 * δ + 4 : ℝ) ≤ 6 * h_step_11746 := by exact_mod_cast (by omega : 3 * u + 2 * δ + 4 ≤ 6 * h_step_11746)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      exact ⟨by simp, by linarith, by simp [hs]⟩
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he, hk]
      push_cast
      linear_combination -((δ : ℝ) + 1) * h_step_42058
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he]
      push_cast
      refine ⟨by linarith, by linarith, by linarith, fun _ => by linarith⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      rw [he]
      push_cast
      linarith

end AuxNs6836

open AuxNs6836 in
theorem aux_lem_20764 : AuxNs6836 := by
  intro hR hT hL hP F _ _ x θ a b r f S m y hB hf hS
  obtain ⟨π, A, n, E, L, hπ, hn, hE, h_step_14704, h_step_47527, h_step_37854, hrel, h_step_33640, aux_sym_4639, aux_sym_7584, aux_sym_10768, aux_sym_829, aux_sym_4598, aux_sym_9634, fn, aux_sym_5055, h_step_26621⟩ :=
    aux_lem_20899 hR hT hL hP hB hf hS
  obtain ⟨h_step_17229, h_step_19156, h_step_25862, h_step_25832, hsum⟩ := aux_ne_zero_lem_784 hB f.aux_sym_288
  have hθ := aux_le_lem_103 hB
  have hw : f.aux_sym_257 = ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7] := by
    rcases f with f | f
    · rfl
    · simp at hf
  refine ⟨![π ^ f.e, E, n, 1, A], ?_⟩
  have hfst : aeval (aux_decl_682 a b ![π ^ f.e, E, n, 1, A]) f.aux_decl_90 = ![a, b, a + b] f.aux_sym_288 := by
    unfold aux_sym_371.aux_decl_90; generalize f.aux_sym_288 = j; fin_cases j <;> simp [aux_decl_682]
  have hsnd : aeval (aux_decl_682 a b ![π ^ f.e, E, n, 1, A]) f.snd = ![b, a, a] f.aux_sym_288 := by
    unfold aux_sym_371.snd; generalize f.aux_sym_288 = j; fin_cases j <;> simp [aux_decl_682]
  have h_step_55390 : ∀ i, aeval (aux_decl_682 a b ![π ^ f.e, E, n, 1, A]) (f.aux_sym_2394 i) = ![π ^ f.e, E, n, 1, A] i :=
    fun i => by simp [aux_sym_371.aux_sym_2394, aux_decl_682]
  have hunit : aeval (aux_decl_682 a b ![π ^ f.e, E, n, 1, A]) f.aux_sym_303 = 1 := by
    unfold aux_sym_371.aux_sym_303; split_ifs <;> simp [h_step_55390]
  have htop : aeval (aux_decl_682 a b ![π ^ f.e, E, n, 1, A]) f.top = L := by
    unfold aux_sym_371.top; rw [h_step_47527]; split_ifs <;> simp [h_step_55390, hfst, hsnd]
  have aux_sym_4336 : ∀ s, aeval (aux_decl_682 a b ![π ^ f.e, E, n, 1, A]) (f.aux_sym_198 s) =
      ![![a, b, a + b] f.aux_sym_288, ![b, a, a] f.aux_sym_288, L, π ^ f.e, E, n] s := by
    intro s; fin_cases s <;> simp [aux_sym_371.aux_sym_198, hfst, hsnd, htop, h_step_55390]
  have sY : aux_sym_2211 (π ^ f.e) ≤ ((7 * f.e : ℕ) : ℝ) * θ := by
    calc aux_sym_2211 (π ^ f.e) ≤ f.e * aux_sym_2211 π := aux_le_lem_2234 _ _
      _ ≤ f.e * (7 * θ) := by gcongr
      _ = _ := by push_cast; ring
  refine ⟨⟨⟨by simp, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hw]
    fin_cases i
    · exact ⟨aux_sym_4598, sY⟩
    · exact ⟨aux_sym_9634, aux_sym_4639⟩
    · exact ⟨fn, aux_sym_7584⟩
    · refine ⟨by simpa using (hR (𝓞 F) 2).1 1, ?_⟩
      simpa [aux_lem_30658] using (by linarith : (0 : ℝ) ≤ 7 * θ)
    · exact ⟨aux_sym_5055, by simpa using aux_sym_10768⟩
  · simp only [aux_sym_371.aux_sym_282, map_sub, map_pow, map_mul, h_step_55390, htop, hunit, hsnd]
    simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [sub_eq_zero, hrel]
    ring
  · intro s
    rw [aux_sym_4336]
    fin_cases s
    · exact ⟨h_step_17229, by simpa [aux_sym_371.auxDef_5871] using h_step_25862⟩
    · exact ⟨h_step_19156, by simpa [aux_sym_371.auxDef_5871] using h_step_25832⟩
    · exact ⟨h_step_14704, by simpa [aux_sym_371.auxDef_5871] using aux_sym_829⟩
    · refine ⟨pow_ne_zero _ hπ, ?_⟩
      simp only [aux_sym_371.auxDef_5871, hw]
      simpa using sY
    · refine ⟨hE, ?_⟩
      simp only [aux_sym_371.auxDef_5871, hw]
      simpa using aux_sym_4639
    · refine ⟨hn, ?_⟩
      simp only [aux_sym_371.auxDef_5871, hw]
      simpa using aux_sym_7584
  · intro v aux_sym_6589
    obtain ⟨h_step_29225, hm, h_step_34073⟩ := hS v aux_sym_6589
    obtain ⟨aux_sym_681, h_step_48919, h_step_55136⟩ := h_step_26621 v aux_sym_6589
    have hpo : aevalDef_31 f a b ![π ^ f.e, E, n, 1, A] v =
        ![((aux_sym_61 v (![b, a, a] f.aux_sym_288) + m v : ℕ) : ℝ), (aux_sym_61 v (![b, a, a] f.aux_sym_288) : ℝ), (aux_sym_61 v L : ℝ),
          ((f.e * y v : ℕ) : ℝ), (aux_sym_61 v E : ℝ), ((auxDef_8222 v + 1 : ℕ) : ℝ)] := by
      funext s
      unfold aevalDef_31
      rw [aux_sym_4336]
      fin_cases s <;> simp [hm, aux_lem_108 v hπ, aux_sym_681, h_step_48919]
    have h_step_24344 : aux_sym_61 v n + aux_sym_61 v L = f.k * aux_sym_61 v π + (aux_sym_61 v E + aux_sym_61 v (![b, a, a] f.aux_sym_288)) := by
      have := congrArg (aux_sym_61 v) hrel
      rwa [aux_lem_136 v hn h_step_14704, aux_lem_136 v (pow_ne_zero _ hπ) (mul_ne_zero hE h_step_19156), aux_lem_108 v hπ,
        aux_lem_136 v hE h_step_19156] at this
    have h_step_25035 : 1 ≤ aux_sym_61 v (a * b * (a + b)) := (aux_iff_lem_122 v hB.eq.2 1).1 (by rwa [pow_one])
    refine sum_le_lem_464 f h_step_34073 _ hpo ?_ h_step_25035 (aux_le_lem_3795 hB v) ?_
    · have := hsum v
      rw [hm] at this
      omega
    · obtain ⟨-, -, -, h_step_45126⟩ := h_step_34073
      cases hs : f.shift
      · simp only [hs, Bool.false_eq_true, if_false] at h_step_47527 h_step_45126 ⊢
        subst h_step_47527
        rw [hm, aux_sym_681, h_step_48919] at h_step_24344
        refine ⟨hm, ?_⟩
        generalize f.k * y v = Q at h_step_24344 ⊢
        omega
      · simp only [hs, if_true] at h_step_45126 ⊢
        obtain ⟨-, -, hk, hy⟩ := h_step_45126
        rw [aux_sym_681, h_step_48919, hk, hy] at h_step_24344
        obtain ⟨h1, h2⟩ := h_step_55136 hs
        exact ⟨h1, h2, by omega⟩

end aux_sym_5167.Flat.AuxNs21
