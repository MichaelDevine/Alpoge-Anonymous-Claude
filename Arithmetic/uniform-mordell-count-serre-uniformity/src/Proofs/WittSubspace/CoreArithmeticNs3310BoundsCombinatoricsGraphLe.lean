module

public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open NumberField Height MvPolynomial Module

section Bounds

variable {G G' : ℕ → ℕ}

private theorem combinatorics_graph_le_lem_1332 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans (hG.2 b) |>.trans' (by simp)

private theorem witt_subspace_le_lem_534 (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 ^ b ≤ G b :=
  (Nat.pow_le_pow_left (by omega : 2 ≤ b + 2) b).trans
    ((Nat.pow_le_pow_right (by omega) (by omega : b ≤ b + 2)).trans (hG.2 b))

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j b c : ℕ} (hij : i ≤ j) (hbc : b ≤ c) :
    G^[i] b ≤ G^[j] c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] c := hG.1.iterate i hbc
    _ ≤ G^[k] (G^[i] c) := Function.id_le_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG) k _
    _ = G^[i + k] c := by rw [add_comm, Function.iterate_add_apply]

private theorem mvpoly_poly_le_lem_296 {n g : ℕ} (hG : Lift G G') (hn : n ≤ g) (H : MvPolynomial (Fin n) ℤ)
    (IsPolyCoeffNatDegLePred6 : H.totalDegree ≤ G (2 ^ g)) (hcoeff : ∀ a, (H.coeff a).natAbs ≤ G (2 ^ g)) :
    Bounded2 (G' g) H := by
  classical
  set D := G (2 ^ g)
  set E := G (G g)
  have hDE : D ≤ E := hG.1.1 (witt_subspace_le_lem_534 hG.1 g)
  have h_le_hyp_1368 : g ≤ E := (combinatorics_graph_le_lem_1332 hG.1 g).trans (combinatorics_graph_le_lem_1332 hG.1 _)
  have hE : G E ≤ G' g := (combinatorics_graph_le_lem_1586 hG.1 (by norm_num : 3 ≤ 99) le_rfl).trans (hG.2 g)
  have hsupp : H.support ⊆ (Fintype.piFinset fun _ : Fin n => Finset.range (D + 1)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding := by
    intro a ha
    refine Finset.mem_map.mpr ⟨a, Fintype.mem_piFinset.mpr fun i => ?_, by simp⟩
    refine Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((?_ : a i ≤ _).trans (le_totalDegree ha) |>.trans IsPolyCoeffNatDegLePred6))
    by_cases hi : i ∈ a.support
    · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  have hcard : H.support.card ≤ (D + 1) ^ n :=
    (Finset.card_le_card hsupp).trans (by simp)
  refine ⟨IsPolyCoeffNatDegLePred6.trans (hDE.trans ((combinatorics_graph_le_lem_1332 hG.1 E).trans hE)), ?_⟩
  calc ∑ a ∈ H.support, (H.coeff a).natAbs ≤ H.support.card * D := by
        simpa using Finset.sum_le_card_nsmul _ _ _ fun a _ => hcoeff a
    _ ≤ (D + 1) ^ n * (D + 1) := Nat.mul_le_mul hcard (by omega)
    _ = (D + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ (E + 2) ^ (E + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G E := hG.1.2 E
    _ ≤ G' g := hE
    _ ≤ 2 ^ G' g := Nat.lt_two_pow_self.le

private theorem artin_galois_le_lem_2796 (hG : Lift G G') (g d : ℕ) :
    2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ G' (g + d) := by
  set A := G (g + d)
  set B := G A
  have hA : (g + d + 2) ^ 2 ≤ A :=
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + d + 2)).trans (hG.1.2 _)
  have hgd : 2 ^ g + d ≤ 2 ^ (g + d) := by
    have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    rw [pow_add]; nlinarith
  have hA1 : 2 ^ g + d ≤ A := hgd.trans (witt_subspace_le_lem_534 hG.1 _)
  have hA2 : 3 * g ≤ A := le_trans (by nlinarith) hA
  have hAB : A ≤ B := combinatorics_graph_le_lem_1332 hG.1 A
  have hB : 4 ≤ B := le_trans (by nlinarith) (hA.trans hAB)
  have h3 : (B + 2) ^ 3 ≤ G B :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ B + 2)).trans (hG.1.2 B)
  have h4 : G^[3] (g + d) ≤ G' (g + d) :=
    (combinatorics_graph_le_lem_1586 hG.1 (by norm_num : 3 ≤ 99) le_rfl).trans (hG.2 _)
  calc 2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ 2 * B + 2 * B * B := by
        gcongr
        · exact hG.1.1 hA1
        · exact hG.1.1 hA2
        · exact le_trans (by omega) ((combinatorics_graph_le_lem_1332 hG.1 _).trans hAB)
    _ ≤ (B + 2) ^ 3 := by
        have h5 : (B + 2) ^ 3 = B ^ 3 + 6 * B ^ 2 + 12 * B + 8 := by ring
        rw [h5]; nlinarith
    _ ≤ G B := h3
    _ ≤ G' (g + d) := h4

end Bounds

section h_step_hyp_26134

variable {ι κ : Type}

private theorem coeff_le_of_mvpoly_poly_lem_60 (P : MvPolynomial ι ℤ) (a : ι →₀ ℕ) :
    (P.coeff a).natAbs ≤ ∑ b ∈ P.support, (P.coeff b).natAbs := by
  by_cases h : a ∈ P.support
  · exact Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) h
  · simp [notMem_support_iff.mp h]

private theorem supp_coeff_mem_of_mvpoly_poly_lem_74 {f : ι → κ} (hf : Function.Injective f)
    (P : MvPolynomial ι ℤ) :
    ∑ b ∈ (rename f P).support, ((rename f P).coeff b).natAbs =
      ∑ b ∈ P.support, (P.coeff b).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem deriv_supp_le_of_mvpoly_poly_lem_2 (P : MvPolynomial ι ℤ) (i : ι) :
    ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs ≤
      P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  have hinj : Function.Injective fun a : ι →₀ ℕ => a + Finsupp.single i 1 :=
    add_left_injective _
  have hmem : ∀ a ∈ (pderiv i P).support, a + Finsupp.single i 1 ∈ P.support := by
    intro a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    intro h
    rw [coeff_pderiv, h, zero_mul] at ha
    exact ha rfl
  calc ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs
      ≤ ∑ a ∈ (pderiv i P).support, P.totalDegree * (P.coeff (a + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun a ha => ?_
        have IsPolyCoeffNatDegLePred6 := le_totalDegree (hmem a ha)
        set b : ι →₀ ℕ := a + Finsupp.single i 1 with hb
        have hi : b i ≤ b.sum fun _ e => e := by
          by_cases h : i ∈ b.support
          · exact Finset.single_le_sum (f := fun j => b j) (fun _ _ => Nat.zero_le _) h
          · simp [Finsupp.notMem_support_iff.mp h]
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        gcongr
        have : ((a i : ℤ) + 1).natAbs = b i := by simp [hb]; omega
        rw [this]
        exact hi.trans IsPolyCoeffNatDegLePred6
    _ = P.totalDegree * ∑ b ∈ (pderiv i P).support.image fun a => a + Finsupp.single i 1,
          (P.coeff b).natAbs := by
        rw [← Finset.mul_sum, Finset.sum_image fun a _ b _ h => hinj h]
    _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        gcongr
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact hmem a ha

private theorem deriv_prop_of_mvpoly_poly_lem_30 {g N : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous N)
    (hb : Bounded2 g P) (i : ι) : Bounded2 (3 * g) (pderiv i P) := by
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  refine ⟨?_, ?_⟩
  · by_cases h0 : P = 0
    · simp [h0]
    · have := hP.totalDegree h0
      have := hP.pderiv (i := i) |>.totalDegree_le
      have := hb.1
      omega
  · calc _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := deriv_supp_le_of_mvpoly_poly_lem_2 P i
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hb.1.trans hg.le) hb.2
      _ ≤ 2 ^ (3 * g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem weighted_homog_iff_of_mvpoly_poly_lem (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun _ => Pi.single () 1) k ↔ P.IsHomogeneous (k ()) := by
  have hw : ∀ d : ι →₀ ℕ,
      Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d = fun _ => Finsupp.weight 1 d := by
    intro d; ext u; simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · have := congrFun ((hw d).symm.trans (h hd)) ()
    simpa using this
  · rw [hw d, h hd]

end h_step_hyp_26134

private def wittSubspaceDef_132 {n : ℕ} {F : Type} [Field F] (w : Fin n → F) (s : Fin n) :
    Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

private def matrixDetDef_48 {n : ℕ} : Option (Fin n) → Fin n → Fin n ⊕ Unit :=
  fun o => o.elim Sum.inl fun s => Function.update Sum.inl s (Sum.inr ())

private theorem matrix_det_eq_lem_90 {n : ℕ} {F : Type} [Field F] (w : Fin n → F)
    (o : Option (Fin n)) :
    (Matrix.of fun s t => wittSubspaceDef_132 w s (matrixDetDef_48 o t)).det = o.elim 1 w := by
  classical
  cases o with
  | none =>
    have : (Matrix.of fun s t => wittSubspaceDef_132 w s (matrixDetDef_48 none t)) = 1 := by
      ext s t; simp [wittSubspaceDef_132, matrixDetDef_48, Matrix.one_apply]
    simp [this]
  | some s =>
    have : (Matrix.of fun s' t => wittSubspaceDef_132 w s' (matrixDetDef_48 (some s) t)) =
        1 + Matrix.replicateCol Unit (w - Pi.single s (1 : F)) *
          Matrix.replicateRow Unit (Pi.single s (1 : F)) := by
      ext s' t
      by_cases ht : t = s
      · subst ht
        simp [wittSubspaceDef_132, matrixDetDef_48, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
      · simp [wittSubspaceDef_132, matrixDetDef_48, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          Function.update_apply, ht]
    rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp

theorem witt_subspace_eq_lem_1542 : AbelianHeightsNs486 := by
  intro G G' hG h_eq_hyp_862 h_step_hyp_13586 g n N Φ hN hΦ hb polynomial_rings_eq_of_mvpoly_poly_lem_560 F _ _ x hx h0
  classical
  have h_step_hyp_7622 : Φ ≠ 0 := by
    rintro rfl
    have := congrFun (polynomial_rings_eq_of_mvpoly_poly_lem_560 1 fun i => by simp) none
    simp at this
  have h_ne_zero_hyp_1574 : N ≤ g := (hΦ.totalDegree h_step_hyp_7622).symm.le.trans hb.1
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  let j : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl
  have hj : Function.Injective j := by rintro (_ | a) (_ | b) h <;> simp_all [j]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have h_step_hyp_16748 : x' ∘ j = x := by funext o; cases o <;> rfl
  have hxx' : logHeight x' = logHeight x := by
    refine le_antisymm ?_ ?_
    · have : x' = x ∘ Sum.elim some fun _ => none := by funext l; cases l <;> rfl
      rw [this]; exact logHeight_comp_le _ _
    · rw [← h_step_hyp_16748]; exact logHeight_comp_le _ _
  have diff_deriv_eq_lem_12 : ∀ o, aeval x' (pderiv (j o) (rename j Φ)) = aeval x (pderiv o Φ) := by
    intro o; rw [pderiv_rename hj, aeval_rename, h_step_hyp_16748]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  have h_step_hyp_47216 : WittSubspaceNs424.ConvexMeasurePermNs (fun _ : Fin n ⊕ Unit => ()) (2 ^ g) (rename j Φ) := by
    refine ⟨⟨fun _ => N, (weighted_homog_iff_of_mvpoly_poly_lem _ _).mpr hΦ.rename_isHomogeneous⟩,
      (totalDegree_rename_le j Φ).trans (hb.1.trans hg.le), fun a => ?_⟩
    exact (coeff_le_of_mvpoly_poly_lem_60 _ a).trans ((supp_coeff_mem_of_mvpoly_poly_lem_74 hj Φ).le.trans hb.2)
  obtain hH | hh := h_step_hyp_13586 (2 ^ g) (Fin n) Unit Unit (fun _ => ()) (fun _ => rename j Φ)
    (by simp; omega) (fun _ => h_step_hyp_47216) F x' (wittSubspaceDef_132 w)
    (fun _ => by rw [aeval_rename, h_step_hyp_16748, hx])
    (by rw [Matrix.det_unique, Matrix.of_apply]; exact (diff_deriv_eq_lem_12 none).trans_ne h0)
    (fun _ _ => rfl)
    (fun s _ => by
      rw [Fintype.sum_sum_type]
      simp only [wittSubspaceDef_132, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
      rw [show (Sum.inl s : Fin n ⊕ Unit) = j (some s) from rfl, diff_deriv_eq_lem_12,
        show (Sum.inr default : Fin n ⊕ Unit) = j none from rfl, diff_deriv_eq_lem_12]
      simp only [w]
      field_simp
      ring)
  · obtain ⟨H, h_ne_zero_hyp_280, ⟨⟨k, hk⟩, h_tot_deg_hyp_2, h_ne_zero_hyp_124⟩, h_step_hyp_45232⟩ := hH
    exact Or.inl ⟨H, k (), h_ne_zero_hyp_280, (weighted_homog_iff_of_mvpoly_poly_lem H k).mp hk,
      mvpoly_poly_le_lem_296 hG (by omega) H h_tot_deg_hyp_2 h_ne_zero_hyp_124, h_step_hyp_45232⟩
  right
  set d := finrank ℚ F
  set L := 1 + Real.log |(discr F : ℝ)|
  have hL : 1 ≤ L := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg this
    linarith
  have h_step_hyp_9594 : ∀ b, WittSubspaceNs424.logHeightDef (fun _ : Fin n ⊕ Unit => ()) x' b = logHeight x := by
    intro b
    rw [← hxx']
    exact logHeight_comp_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _) x'
  simp only [h_step_hyp_9594, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_unit,
    nsmul_eq_mul, Nat.cast_one, one_mul, wittSubspaceDef_390] at hh
  let forms : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ :=
    fun o => o.elim (pderiv none Φ) fun s => -pderiv (some s) Φ
  have h_step_hyp_44314 := h_eq_hyp_862 (3 * g) (N - 1) (Option (Fin n)) (Option (Fin n)) forms
    (by simp; omega)
    (fun o => by
      cases o with
      | none => exact ⟨hΦ.pderiv, deriv_prop_of_mvpoly_poly_lem_30 hΦ hb none⟩
      | some s =>
        refine ⟨hΦ.pderiv.neg, ?_⟩
        simpa [forms, Bounded2, totalDegree_neg] using deriv_prop_of_mvpoly_poly_lem_30 hΦ hb (some s))
    (fun y hy => polynomial_rings_eq_of_mvpoly_poly_lem_560 y fun i => by
      cases i with
      | none => exact hy none
      | some s => simpa [forms] using hy (some s))
    F x
  have h_log_height_hyp_54 : (fun o => aeval x (forms o)) =
      c • fun o => (Matrix.of fun s t => wittSubspaceDef_132 w s (matrixDetDef_48 o t)).det := by
    funext o
    cases o with
    | none => simp [forms, matrix_det_eq_lem_90, hc]
    | some s =>
      simp only [forms, matrix_det_eq_lem_90, Pi.smul_apply, smul_eq_mul, Option.elim_some, w, map_neg]
      field_simp
  have mvpoly_poly_ideal_exists_lem_42 : logHeight (fun o => aeval x (forms o)) ≤
      logHeight fun I : {I : Fin n → Fin n ⊕ Unit //
        (fun _ : Fin n ⊕ Unit => ()) ∘ I = (fun _ => ()) ∘ (Sum.inl : Fin n → Fin n ⊕ Unit)} =>
          (Matrix.of fun s t => wittSubspaceDef_132 w s (I.1 t)).det := by
    rw [h_log_height_hyp_54, logHeight_smul_eq_logHeight _ h0]
    exact logHeight_comp_le (ι := Option (Fin n)) (fun o => ⟨matrixDetDef_48 o, rfl⟩)
      fun I : {I : Fin n → Fin n ⊕ Unit // (fun _ : Fin n ⊕ Unit => ()) ∘ I =
        (fun _ => ()) ∘ (Sum.inl : Fin n → Fin n ⊕ Unit)} =>
          (Matrix.of fun s t => wittSubspaceDef_132 w s (I.1 t)).det
  have matrix_linear_eq_lem_8968 := mvpoly_poly_ideal_exists_lem_42.trans hh
  change _ ≤ _ + (G (3 * g) : ℝ) * d at h_step_hyp_44314
  simp only [wittSubspaceDef_390]
  have log_height_abs_le_lem : ((2 * G (2 ^ g + d) + 2 * G (3 * g) * d : ℕ) : ℝ) * L ≤ (G' (g + d) : ℝ) * L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast artin_galois_le_lem_2796 hG g d) (by linarith)
  push_cast at log_height_abs_le_lem
  have hx0 := logHeight_nonneg x
  have hN1 : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
  have hq : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    gcongr
    linarith
  have h_le_hyp_5456 := mul_le_mul_of_nonneg_right hq hx0
  have h_eq_hyp_7904 := mul_le_mul_of_nonneg_right hN1 hx0
  have hd : (G (3 * g) : ℝ) * d ≤ G (3 * g) * d * L :=
    le_mul_of_one_le_right (by positivity) hL
  nlinarith

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
