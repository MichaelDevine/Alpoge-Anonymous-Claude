module
public import Proofs.WittSubspace.PolynomialRingsNs464WittSubspaceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs1664

section Helpers
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

private theorem witt_subspace_eq_zero_lem_54 : z.val 0 = 0 := by
  simp only [CoreArithmeticNs62.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

private theorem witt_subspace_eq_lem_3578 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  simp only [CoreArithmeticNs62.val, z.A.mul_mem ha hc, ha, hc, dite_true]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem witt_subspace_eq_lem_958 {a : K} (ha : a ∈ z.A) (e : ℕ) : z.val (a ^ e) = z.val a ^ e := by
  simp only [CoreArithmeticNs62.val, z.A.pow_mem ha e, ha, dite_true]
  exact map_pow z.φ ⟨a, ha⟩ e

end Helpers
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem witt_subspace_exists_of_fin_place_lem_14 (hG : CoreArithmeticNs3170 G) (h_mem_hyp_3372 : HeightTransfer.IsValExistsPred32 G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : IsMatrixLinearEqPred736 P m k u f) (log_height_finrank_log_le_lem_8 : Sized2 P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : CoreArithmeticNs62 P.K F) (hz : IsWittSubspaceMemPred14 (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P (fun b => z.val (P.x b)) w) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.matrixDetDef_90 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧ (∀ l, w (z.val (u (I l))) = 1) ∧
      ∀ i, w (z.val (f i)) ≤ w (z.val (P.x b)) ^ k * w (z.val (P.matrixDetDef_90 (u ∘ I))) ^ m := by
  classical
  have hA : ∀ c, AlgOfSize g₁ (P.x ∘ T) c → c ∈ z.A := fun c hc => witt_subspace_mem_lem_362 z hG hz hc
  obtain ⟨b, -, hb'⟩ :=
    Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b)) := fun b' => hb' b' (Finset.mem_univ _)
  obtain ⟨j, hj0, hj1⟩ := witt_subspace_exists_of_fin_place_lem_16 hG log_height_finrank_log_le_lem_8 z hz w hD b hb
  let U : Set (Fin t) := {l | w (z.val (u l)) = 1}
  obtain ⟨I₀, h_step_hyp_54400, h_step_hyp_4796⟩ := witt_subspace_prop_of_fin_place_lem_6 hG h_mem_hyp_3372 hind hF log_height_finrank_log_le_lem_8 z hz w hN hD
  obtain ⟨I, hIS, h_step_hyp_41578⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Fin P.n → Fin t => (∀ l, I l ∈ U) ∧ P.matrixDetDef_90 (u ∘ I) ≠ 0)
    (fun I => w (z.val (P.matrixDetDef_90 (u ∘ I)))) ⟨I₀, by simpa [U, h_step_hyp_54400] using h_step_hyp_4796⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIS h_step_hyp_41578
  obtain ⟨h_step_hyp_33954, hI0⟩ := hIS
  refine ⟨b, I, hI0, hb, h_step_hyp_33954, fun i => ?_⟩
  by_cases hfi : f i = 0
  · rw [hfi, witt_subspace_eq_zero_lem_54, map_zero]
    positivity
  obtain ⟨h_step_hyp_6910, h_step_hyp_56080⟩ := witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.coord b).1 (log_height_finrank_log_le_lem_8.coord b).2 (P.x_ne b)
  obtain ⟨hJi, h_lt_hyp_1466⟩ := witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.jac I I).1 (log_height_finrank_log_le_lem_8.jac I I).2.1 hI0
  have h_lt_hyp_940 : 0 < w (z.val (P.x b)) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 h_step_hyp_56080).symm
  have h_ideal_hyp_148 : 0 < w (z.val (P.matrixDetDef_90 (u ∘ I))) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 h_lt_hyp_1466).symm
  let α := Fin (P.M + 1) ⊕ Unit ⊕ {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U}
  let a : α → P.K := Sum.elim (fun i' => P.x i' / P.x b) (Sum.elim
    (fun _ => (aeval (fun i' => P.x i' / P.x b) (P.g j))⁻¹)
    fun I' => P.matrixDetDef_90 (u ∘ I'.1) / P.matrixDetDef_90 (u ∘ I))
  let c : Option {l : Fin t // l ∉ U} → P.K := fun o => o.elim
    (P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m / f i)
    fun l => if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹
  have hcard := log_height_finrank_log_le_lem_8.card
  have hτ : Fintype.card (wittSubspaceDef_270 P T hind).τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have hα : Fintype.card α ≤ g₁ := by
    have h2 : Fintype.card {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U} ≤ t ^ P.n :=
      (Fintype.card_subtype_le _).trans (by simp)
    simp only [α, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have hβ : Fintype.card (Option {l : Fin t // l ∉ U}) ≤ g₁ := by
    have h1 : Fintype.card {l : Fin t // l ∉ U} ≤ t :=
      (Fintype.card_subtype_le _).trans (Fintype.card_fin t).le
    rw [Fintype.card_option]
    omega
  have hsa : ∀ l, AlgOfSize g₁ (P.x ∘ T) (a l) := by
    rintro (i' | _ | I')
    · exact log_height_finrank_log_le_lem_8.ratio i' b
    · exact (log_height_finrank_log_le_lem_8.form j b).2
    · exact (log_height_finrank_log_le_lem_8.jac I I'.1).2.2
  have mvpoly_poly_supp_mem_lem_114 : ∀ o, AlgOfSize g₁ (P.x ∘ T) (c o) := by
    rintro (_ | l)
    · exact log_height_finrank_log_le_lem_8.quot I b i
    · simp only [c, Option.elim]
      split_ifs
      · exact (log_height_finrank_log_le_lem_8.unit l.1).1
      · exact (log_height_finrank_log_le_lem_8.unit l.1).2
  have polynomial_rings_lt_lem_106 : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | _ | I')
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, witt_subspace_eq_lem_3578 z (hA _ (log_height_finrank_log_le_lem_8.coord i').1) (hA _ (log_height_finrank_log_le_lem_8.coord b).2), h_step_hyp_6910,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (hb i') h_lt_hyp_940.le
    · exact hj1
    · change w (z.val (P.matrixDetDef_90 (u ∘ I'.1) / P.matrixDetDef_90 (u ∘ I))) ≤ 1
      by_cases h0 : P.matrixDetDef_90 (u ∘ I'.1) = 0
      · rw [h0, zero_div, witt_subspace_eq_zero_lem_54, map_zero]
        exact zero_le_one
      rw [div_eq_mul_inv, witt_subspace_eq_lem_3578 z (hA _ (log_height_finrank_log_le_lem_8.jac I'.1 I).1) (hA _ (log_height_finrank_log_le_lem_8.jac I I).2.1), hJi,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (h_step_hyp_41578 I'.1 ⟨I'.2, h0⟩) h_ideal_hyp_148.le
  have zmodDef_48 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ l, algebraMap P.K _ (a l) ∈ O) →
      ∃ o, 1 ≤ O.valuation (algebraMap P.K _ (c o)) := by
    intro O hQ ha
    let h_step_hyp_54108 := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hm : ∀ y, y ∈ h_step_hyp_54108 ↔ algebraMap P.K _ y ∈ O := fun y => ValuationSubring.mem_comap
    have h_step_hyp_43780 : ∀ q : ℚ, (q : P.K) ∈ h_step_hyp_54108 := fun q => (hm _).2 (by rw [map_ratCast]; exact hQ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ h_step_hyp_54108 := fun i' => (hm _).2 (ha (Sum.inl i'))
    have prop_fld_236 := (hm _).2 (ha (Sum.inr (Sum.inl ())))
    have hI₀ : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.matrixDetDef_90 (u ∘ I') ≠ 0 →
        P.matrixDetDef_90 (u ∘ I') / P.matrixDetDef_90 (u ∘ I) ∈ h_step_hyp_54108 := fun I' h _ =>
      (hm _).2 (ha (Sum.inr (Sum.inr ⟨I', h⟩)))
    rcases polynomial_rings_prop_lem_144 hF h_step_hyp_54108 h_step_hyp_43780 b hb₀ j hj0 prop_fld_236 U I hI0 hI₀ i with
      h | ⟨l, h_le_hyp_14004, h_ne_zero_hyp_608, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩
    · refine ⟨none, val_le_lem_160 O ((map_ne_zero _).2 (div_ne_zero
        (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi)) ?_⟩
      change (algebraMap P.K _ (P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact (hm _).1 h
    · refine ⟨some ⟨l, h_le_hyp_14004⟩, ?_⟩
      change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
      split_ifs
      · refine (val_eq_lem_458 O ((map_ne_zero _).2 h_ne_zero_hyp_608) ((hm _).1 val_fld_1682) ?_).ge
        rw [← map_inv₀]
        exact (hm _).1 polynomial_rings_mem_of_mvpoly_poly_lem_170
      · refine (val_eq_lem_458 O ((map_ne_zero _).2 (inv_ne_zero h_ne_zero_hyp_608))
          ((hm _).1 polynomial_rings_mem_of_mvpoly_poly_lem_170) ?_).ge
        rw [← map_inv₀, inv_inv]
        exact (hm _).1 val_fld_1682
  obtain ⟨N', h_step_hyp_6506, h_step_hyp_43518, o, ho⟩ :=
    h_mem_hyp_3372 (wittSubspaceDef_270 P T hind) g₁ _ _ a c ⟨hτ, hα, hsa⟩ ⟨hτ, hβ, mvpoly_poly_supp_mem_lem_114⟩ zmodDef_48 F z w.1 hz polynomial_rings_lt_lem_106
  rw [witt_subspace_eq_of_fin_place_lem_80, one_mul] at ho
  have h1 : 1 ≤ w (z.val (c o)) := (hN N' h_step_hyp_43518 h_step_hyp_6506).symm.le.trans ho
  rcases o with _ | l
  ·
    have hc : f i * (P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m / f i) =
        P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m := by
      field_simp
    have hxA := hA _ (log_height_finrank_log_le_lem_8.coord b).1
    have h_mem_hyp_3576 := hA _ (log_height_finrank_log_le_lem_8.jac I I).1
    have core_arithmetic_eq_lem_15176 := congrArg (fun y => w (z.val y)) hc
    rw [witt_subspace_eq_lem_3578 z (hA _ (log_height_finrank_log_le_lem_8.sec i).1) (hA _ (log_height_finrank_log_le_lem_8.quot I b i)),
      witt_subspace_eq_lem_3578 z (z.A.pow_mem hxA k) (z.A.pow_mem h_mem_hyp_3576 m), witt_subspace_eq_lem_958 z hxA, witt_subspace_eq_lem_958 z h_mem_hyp_3576,
      map_mul, map_mul, map_pow, map_pow] at core_arithmetic_eq_lem_15176
    rw [← core_arithmetic_eq_lem_15176]
    exact le_mul_of_one_le_right (by positivity) h1
  · exfalso
    have hl : w (z.val (u l.1)) ≠ 1 := l.2
    change 1 ≤ w (z.val (if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹)) at h1
    split_ifs at h1 with hlt
    · linarith
    · have hgt : 1 < w (z.val (u l.1)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hl)
      have h_ne_zero_hyp_608 : u l.1 ≠ 0 := by
        intro h0
        rw [h0, witt_subspace_eq_zero_lem_54, map_zero] at hgt
        linarith
      rw [(witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.unit l.1).1 (log_height_finrank_log_le_lem_8.unit l.1).2 h_ne_zero_hyp_608).1, map_inv₀] at h1
      linarith [inv_lt_one_of_one_lt₀ hgt]

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
