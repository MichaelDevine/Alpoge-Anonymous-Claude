module
public import Proofs.PolynomialRings.WittSubspaceNs584LogLe1324
public import Proofs.WittSubspace.WittSubspaceNs584AbsLe486

public section
noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
  WittSubspaceNs584
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 PolynomialRingsNs54 pull)
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

theorem finrank_exists_lem_10 : IsWittSubspaceEqPred336 := by
  rintro hH hT - G G' hL hW hS h_le_hyp_12420 hK hA ι _ _ 𝒟 u g h_step_hyp_27998 F _ _ matrix_linear_eq_lem_5466 J γ x τ matrix_eq_zero_lem_168 witt_subspace_eq_zero_lem_174 hE hτ hγ h_step_hyp_6248
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨d, hd⟩ : ∃ d, d = finrank ℚ F := ⟨_, rfl⟩
  rw [← hd] at matrix_linear_eq_lem_5466 hlt
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hg1 : 1 ≤ g := core_arithmetic_eq_lem_3242.trans matrix_linear_eq_lem_5466
  obtain ⟨t, h_le_hyp_7066, h_step_hyp_14332⟩ := hK ι 𝒟 g h_step_hyp_27998
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = g * (d * t * g + 1) := ⟨_, rfl⟩
  obtain ⟨e, k, h_le_hyp_12408, h_step_hyp_14332⟩ := h_step_hyp_14332 a
  obtain ⟨subsetLogPrice, hgs⟩ : ∃ subsetLogPrice : ℕ, subsetLogPrice = d + a + e + k + g := ⟨_, rfl⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : ℕ, bs = G g + g + a + e + 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = d * (G g * g) := ⟨_, rfl⟩
  obtain ⟨core_arithmetic_exists_lem_766, h_eq_hyp_678⟩ : ∃ core_arithmetic_exists_lem_766 : ℕ, core_arithmetic_exists_lem_766 = G subsetLogPrice + g + 2 + bs + 2 * B + a * g + e * B := ⟨_, rfl⟩
  obtain ⟨ρ, hρ, hW'⟩ := hW d (ι ⊕ Fin 3) ({l // l ∉ 𝒟.T} ⊕ Fin 2) 2 1 core_arithmetic_exists_lem_766 two_pos (by omega)
  set N := d + card (ι ⊕ Fin 3) + card ({l // l ∉ 𝒟.T} ⊕ Fin 2) + 2 + 1 + core_arithmetic_exists_lem_766 with hN
  have h_le_hyp_4398 : G N * bs ≤ G' g := by
    refine (polynomial_rings_le_lem_1066 hL.1 hg1 matrix_linear_eq_lem_5466 h_le_hyp_7066 ha h_le_hyp_12408 hgs hbs hB h_eq_hyp_678 ?_).trans (hL.2 g)
    have h1 := h_step_hyp_27998.card_le
    have h2 : card {l // l ∉ 𝒟.T} ≤ card ι := Fintype.card_subtype_le _
    simp only [hN, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_le_hyp_15032 : 1 ≤ discrLogAbsDef_6 F := (hH F).1
  have h_step_hyp_2940 : ∀ y : 𝓞 F, 0 ≤ logHeightFinrankDef_2 y := fun y => ((hH F).2 y y).2.2.2.1
  have h_log_le_hyp_542 : (1 : ℝ) ≤ G N := by
    have := hL.1.2 N
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity)).trans this
  obtain ⟨-, hJ1, h_val_hyp_76, h_step_hyp_440⟩ := core_arithmetic_le_lem_1650 (bs := (bs : ℝ)) hρ h_log_le_hyp_542
    (by exact_mod_cast (by omega : 1 ≤ bs))
    (by exact_mod_cast h_le_hyp_4398) h_le_hyp_15032 matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 < J := by linarith
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right h_lt_hyp_1466).mp ((h_step_hyp_2940 (x l)).trans (hτ l).1)
  have h_step_hyp_13820 : ∀ n : ℕ, n ≤ core_arithmetic_exists_lem_766 → ∀ r : ℝ, r ≤ n * J → r ≤ core_arithmetic_exists_lem_766 * J := fun n hn r hr =>
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_lt_hyp_1466.le)
  have h_step_hyp_10822 : logHeightFinrankDef_2 (aeval x 𝒟.E) ≤ G g * (g * J) := by
    have hb : Bounded2 g (rename Sum.inr 𝒟.E : MvPolynomial (Empty ⊕ ι) ℤ) :=
      (combinatorics_graph_eq_lem_6106 ι (Empty ⊕ ι) g 0 𝒟.E 0).2.2.2.2.2.2.2.2.2.1 h_step_hyp_27998.val_fld_5412 Sum.inr
    have h := ((hS Empty ι _ g hb).2 F (fun c => c.elim) (g * J)
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg1) hJ1) (fun c => c.elim)).2 x
      (fun l => (hτ l).1.trans (mul_le_mul_of_nonneg_right (hτ l).2 h_lt_hyp_1466.le))
    have e' : V.abelianHeightsDef_36 (fun c : Empty => c.elim) x (rename Sum.inr 𝒟.E) = aeval x 𝒟.E := by
      simp [V.abelianHeightsDef_36, eval₂_rename, aeval_def, algebraMap_int_eq]
    rwa [e'] at h
  obtain ⟨matrixDef_896, h_step_hyp_40174, prop_fld_1538, h_step_hyp_36258, h_step_hyp_53524, h_step_hyp_536⟩ := finrank_ne_zero_lem_12 hH hE h_step_hyp_10822
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = Algebra.norm ℤ (aeval x 𝒟.E) := ⟨_, rfl⟩
  rw [← hM] at h_step_hyp_40174 prop_fld_1538 h_step_hyp_36258 h_step_hyp_53524
  rw [← hd] at h_step_hyp_53524 h_step_hyp_536
  have h_le_hyp_8136 : (d : ℝ) * (G g * (g * J)) = B * J := by rw [hB]; push_cast; ring
  rw [h_le_hyp_8136] at h_step_hyp_53524
  have h_le_hyp_14120 : logHeightFinrankDef_2 matrixDef_896 ≤ ((2 * B : ℕ) : ℝ) * J := by push_cast; linarith
  obtain ⟨U, hU⟩ : ∃ U : 𝓞 F, U = x u ^ a * (M : 𝓞 F) ^ e := ⟨_, rfl⟩
  have h_le_hyp_14004 : logHeightFinrankDef_2 U ≤ ((a * g + e * B : ℕ) : ℝ) * J := by
    have h := ((hH F).2 (x u ^ a) ((M : 𝓞 F) ^ e)).1
    have ha' := abs_le_lem_486 hH (x u) a
    have matrix_linear_eq_zero_lem_1192 := abs_le_lem_486 hH (M : 𝓞 F) e
    have hxu := mul_le_mul_of_nonneg_left ((hτ u).1.trans (mul_le_mul_of_nonneg_right (hτ u).2
      h_lt_hyp_1466.le)) (Nat.cast_nonneg (α := ℝ) a)
    have h_exp_hyp_50 := mul_le_mul_of_nonneg_left (h_step_hyp_36258 ▸ h_step_hyp_53524) (Nat.cast_nonneg (α := ℝ) e)
    rw [hU]
    push_cast
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ι ⊕ Fin 3 → 𝓞 F, z = Sum.elim x ![matrixDef_896, (M : 𝓞 F), U] := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ι ⊕ Fin 3 → ℝ, τ' = Sum.elim τ ![logHeightFinrankDef_2 matrixDef_896 / J, artinGaloisDef M / J, logHeightFinrankDef_2 U / J] :=
    ⟨_, rfl⟩
  obtain ⟨h_step_hyp_9052, hγs⟩ : ∃ h_step_hyp_9052 : ℝ, h_step_hyp_9052 = d * (a * γ + t * g + e * τ' (.inr 1)) := ⟨_, rfl⟩
  have h_size : ∀ l, logHeightFinrankDef_2 (z l) ≤ τ' l * J ∧ τ' l ≤ core_arithmetic_exists_lem_766 := by
    have log_height_le_lem_26 : ∀ (n : ℕ) (y : ℝ), n ≤ core_arithmetic_exists_lem_766 → y ≤ n * J → y ≤ y / J * J ∧ y / J ≤ core_arithmetic_exists_lem_766 :=
      fun n y hn hy => ⟨(div_mul_cancel₀ y h_lt_hyp_1466.ne').ge, (div_le_iff₀ h_lt_hyp_1466).mpr (h_step_hyp_13820 n hn y hy)⟩
    rw [hz, hτ']
    rintro (l | i)
    · exact ⟨(hτ l).1, (hτ l).2.trans (by exact_mod_cast (by omega : g ≤ core_arithmetic_exists_lem_766))⟩
    · fin_cases i
      · exact log_height_le_lem_26 _ _ (by omega) h_le_hyp_14120
      · simpa [h_step_hyp_36258] using log_height_le_lem_26 B (artinGaloisDef M) (by omega) h_step_hyp_53524
      · exact log_height_le_lem_26 _ _ (by omega) h_le_hyp_14004
  have h_rel : ∀ q, (map (Int.castRingHom (𝓞 F)) (wittMvpolyDef_28 𝒟.rel 𝒟.E u a e q)).totalDegree ≤ core_arithmetic_exists_lem_766 ∧
      (∀ m, logHeightFinrankDef_2 ((map (Int.castRingHom (𝓞 F)) (wittMvpolyDef_28 𝒟.rel 𝒟.E u a e q)).coeff m) ≤ ρ * J) ∧
      eval z (map (Int.castRingHom (𝓞 F)) (wittMvpolyDef_28 𝒟.rel 𝒟.E u a e q)) = 0 := by
    intro q
    have hq := witt_subspace_prop_of_mvpoly_poly_lem_102 (h_le_hyp_12420 ι 𝒟 g h_step_hyp_27998).2.1 h_step_hyp_27998.val_fld_5412 u a e q
    rw [← hbs] at hq
    refine ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hq.1.trans (by omega)),
      fun m => ?_, ?_⟩
    · rw [coeff_map, eq_intCast, ((hH F).2 0 0).2.2.2.2.2.2.2.2.2]
      exact (log_coeff_le_of_mvpoly_poly_lem_2 hq m).trans h_step_hyp_440
    · rw [hz, hU]
      exact witt_subspace_eq_zero_of_mvpoly_poly_lem_42 _ _ u a e x matrixDef_896 _ (fun i => witt_subspace_eq_zero_lem_174 _ ⟨i, rfl⟩) h_step_hyp_40174 q
  have h_step_hyp_30000 : Algebra.norm ℤ (x u) ≠ 0 := by
    intro h0
    have h_ne_zero_hyp_608 : artinGaloisDef 0 = 0 := by simp [artinGaloisDef]
    rw [h0, h_ne_zero_hyp_608] at hlt
    have : 0 < ((d : ℝ) * γ + 1 / g) * J := mul_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) h_lt_hyp_1466
    linarith
  have h_lt_hyp_2184 : ∀ j < 1, (fun _ => 1) j ≤ core_arithmetic_exists_lem_766 ∧ 0 ≤ (fun _ : ℕ => h_step_hyp_9052) j ∧
      (fun _ : ℕ => h_step_hyp_9052) j + 1 / (core_arithmetic_exists_lem_766 : ℝ) ≤
      ((fun _ => 1 : ℕ → ℕ) j : ℝ) * (artinGaloisDef (Algebra.norm ℤ (z ((fun _ => .inr 2) j))) / J) := by
    intro j _
    have h_step_hyp_18092 : τ' (.inr 1) = artinGaloisDef M / J := by rw [hτ']; rfl
    refine ⟨show 1 ≤ core_arithmetic_exists_lem_766 by omega, ?_, ?_⟩
    · rw [hγs, h_step_hyp_18092]
      have := log_le_lem_1324 M
      positivity
    · have h_mem_hyp_1992 : z (.inr 2) = U := by rw [hz]; rfl
      have h_le_hyp_11278 : Algebra.norm ℤ (M : 𝓞 F) = M ^ d := by
        rw [← eq_intCast (algebraMap ℤ     (𝓞 F)), Algebra.norm_algebraMap, RingOfIntegers.rank, hd]
      simp only [Nat.cast_one, one_mul]
      rw [h_mem_hyp_1992, hU, map_mul, map_pow, map_pow, h_le_hyp_11278, polynomial_rings_eq_lem_2614 h_step_hyp_30000 (pow_ne_zero _ prop_fld_1538),
        abs_le_lem_2358 prop_fld_1538, le_div_iff₀ h_lt_hyp_1466, hγs, h_step_hyp_18092]
      exact polynomial_rings_le_lem_722 ha (by omega)          (by omega) h_lt_hyp_1466 hlt
  obtain ⟨p, hp, s, h_not_hyp_164, hkp, mvpoly_poly_tot_deg_le_lem_206, h_step_hyp_34084⟩ := hW' F hd.symm J z
    (fun q => map (Int.castRingHom (𝓞 F)) (wittMvpolyDef_28 𝒟.rel 𝒟.E u a e q)) (fun _ => .inr 2)
    (fun _ => 1) τ' (fun _ => h_step_hyp_9052) M h_val_hyp_76 h_size h_rel h_lt_hyp_2184 prop_fld_1538 (h_step_hyp_13820 _ (by omega) _ h_step_hyp_53524)
  have h_step_hyp_11712 : ∀ i, IsUnit (s i (aeval x 𝒟.E)) :=
    witt_subspace_prop_of_witt_prime_lem_8 s mvpoly_poly_tot_deg_le_lem_206 _ (hM ▸ h_not_hyp_164)
  have h_step_hyp_19700 : ∀ i, IsUnit (s i (M : 𝓞 F)) := fun i => by
    rw [map_intCast]
    exact witt_prop_of_prime_lem_12 h_not_hyp_164
  have h_step_hyp_5348 : ∀ i, IsWittMvpolyPropPred (Set.range 𝒟.rel) 𝒟.E (fun l => s i (x l)) := fun i => by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      rw [combinatorics_graph_eq_of_mvpoly_poly_lem_88, witt_subspace_eq_zero_lem_174 _ ⟨l, rfl⟩, map_zero]
    · rw [combinatorics_graph_eq_of_mvpoly_poly_lem_88]
      exact coeff_ne_zero_of_prime_lem_2 (h_step_hyp_11712 i)
  have hY : ∀ i : Fin d, ∃ Y B' : MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) 2 ι,
      Y ∈ IsSubmoduleAbsLePred p _ _ τ (a * γ + t * g) ∧ Y ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ B' ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
      mvpolyPolySubmoduleDef_26 p _ 𝒟.E ^ e * (Y - mvpolyPolySubmoduleDef_26 p _ (X u) ^ a * B') ∈ submoduleDef_74 p _ 𝒟.rel k ∧
      ev _ _ (fun l => s i (x l)) Y ≠ 0 := fun i => by
    obtain ⟨P, R, h_mem_hyp_1184, hP1, hR1, hP0, hPR⟩ := h_step_hyp_6248 p (by omega) _ (h_step_hyp_5348 i)
    exact h_step_hyp_14332 p (MatrixLinearNs370.AlgClosureLoc6 p) (by omega) u τ g γ P R _ (fun l => ⟨h_le_hyp_8702 l, (hτ l).2⟩) h_mem_hyp_1184 hP1
      hR1 hPR (h_step_hyp_5348 i) hP0
  choose Y B' h_step_hyp_56102 using hY
  have h_step_hyp_29260 : τ' ∘ Sum.inl = τ := by rw [hτ']; rfl
  have hmem := hA ι {l // l ∉ 𝒟.T} 𝒟.rel 𝒟.E u d a e k subsetLogPrice (by omega)
    (h_step_hyp_27998.val_fld_5412.1.trans (by omega)) core_arithmetic_exists_lem_766 (by omega) p (MatrixLinearNs370.AlgClosureLoc6 p) τ' (a * γ + t * g)
    (fun _ => h_step_hyp_9052) Y B' (fun i => ⟨h_step_hyp_29260 ▸ (h_step_hyp_56102 i).1, (h_step_hyp_56102 i).2.1, (h_step_hyp_56102 i).2.2.1, (h_step_hyp_56102 i).2.2.2.1⟩)
    (by rw [hγs])
  have h_witt_eq_hyp_2 : (fun q : ({l // l ∉ 𝒟.T} ⊕ Fin 2) × Fin d => eval₂ ((WittVector.map C).comp (s q.2))
      (fun l => threeSiteGhzOrWittVar p (fun _ => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2))
      (map (Int.castRingHom (𝓞 F)) (wittMvpolyDef_28 𝒟.rel 𝒟.E u a e q.1))) =
      fun q => aeval (fun l => threeSiteGhzOrWittVar p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2))
        (wittMvpolyDef_28 𝒟.rel 𝒟.E u a e q.1) := by
    funext q
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hzero' := h_step_hyp_34084 _ (by rw [h_witt_eq_hyp_2]; exact hmem)
  refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) ((map_prod _ _ _).symm.trans hzero')
  have analyticMatrixDef := ((hT p (MatrixLinearNs370.AlgClosureLoc6 p) 2).2.2.2.1 (fun l : ι => (Sum.inl l, i))
    (fun l l' h => Sum.inl_injective (Prod.ext_iff.mp h).1)).2.2.1 (MatrixLinearNs370.AlgClosureLoc6 p)
    (fun q => s q.2 (z q.1)) (Y i)
  rw [map_mul, map_pow, coeff_eq_lem_564, analyticMatrixDef]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ?_)) ?_
  · have h_step_hyp_58938 : z (.inr 1) = (M : 𝓞 F) := by rw [hz]; rfl
    rw [h_step_hyp_58938]
    exact coeff_ne_zero_of_prime_lem_2 (h_step_hyp_19700                       i)
  · have hx : (fun q => s q.2 (z q.1)) ∘ (fun l : ι => (Sum.inl l, i)) = fun l => s i (x l) := by
      rw [hz]; rfl
    rw [hx]
    exact (h_step_hyp_56102 i).2.2.2.2

end Arithmetic2.CurveReduction.EffectiveForm
