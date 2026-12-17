module
public import Proofs.Matrix.MatrixDetZmod12
public import Proofs.Matrix.MatrixZmodPrime21

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {h_step_5050 h_step_17928 : ℕ → ℝ} {q : ℚ}

lemma ne_zero_of_zmod_lem_12 (t : ZMod p) : aux_decl_666 t ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp [aux_decl_666] at this

private lemma det_eq_of_zmod_lem (t : ZMod p) : (aux_decl_666 t).det = t := by
  simp [aux_decl_666, Matrix.det_fin_two]

private lemma eq_of_zmod_lem_79 (k t : ZMod p) : matrixTraceZmodDef_2 (k • aux_decl_666 t) (aux_decl_666 t) = 2 * k * t := by
  rw [matrixTraceZmodDef_2, Matrix.trace_fin_two]
  simp [aux_decl_666, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma ne_zero_of_matrix_zmod_lem_2 (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0)
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hX : X ≠ 0) (hk : ∃ k : ZMod p, X = k • aux_decl_666 t) :
    matrixTraceZmodDef_2 X (aux_decl_666 t) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hk
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    exact hX (zero_smul _ _)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  rw [eq_of_zmod_lem_79]
  exact mul_ne_zero (mul_ne_zero h2 aux_sym_6142) ht

private lemma eq_zero_of_det_zmod_lem {t k : ZMod p} (ht : t ≠ 0)
    (h : (k • aux_decl_666 t).det = 0) : k = 0 := by
  rw [Matrix.det_smul, det_eq_of_zmod_lem, Fintype.card_fin] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_right ht)

private lemma aux_eq_lem_12598 {i n : ℕ} (h : i / 3 = n) : auxDef_11728 i = n + 1 := by
  unfold auxDef_11728
  omega

private lemma eq_of_matrix_zmod_lem_16 (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i j : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hi : AuxNs3722 (aux_decl_666 t) i X)
    (hj : AuxNs3722 (aux_decl_666 t) j X) : i % 3 = j % 3 := by
  obtain ⟨-, hi⟩ := hi
  obtain ⟨-, hj⟩ := hj
  rcases hi with ⟨h_step_49003, hX, h_step_51372⟩ | ⟨h_step_49003, hX, hk⟩ | ⟨h_step_49003, hX⟩ <;>
  rcases hj with ⟨h_step_16832, hY, h_step_21084⟩ | ⟨h_step_16832, hY, hk'⟩ | ⟨h_step_16832, hY⟩ <;>
  first
  | omega
  | exact absurd h_step_51372 (ne_zero_of_matrix_zmod_lem_2 hp ht hX hk')
  | exact absurd h_step_21084 (ne_zero_of_matrix_zmod_lem_2 hp ht hY hk)
  | exact absurd hY hX
  | exact absurd hX hY

private lemma eq_of_matrix_zmod_lem_54 (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : AuxNs3722 (aux_decl_666 t) i X) :
    auxDef_11477 h_step_5050 h_step_17928 (aux_decl_666 t) X (auxDef_11728 i) = auxDef_8802 h_step_5050 h_step_17928 i := by
  obtain ⟨-, h⟩ := h
  unfold auxDef_11477 auxDef_8802
  rcases h with ⟨hi, hX, h_step_51372⟩ | ⟨hi, hX, hk⟩ | ⟨hi, rfl⟩
  · have hk : ¬ ∃ k : ZMod p, X = k • aux_decl_666 t := fun hk => ne_zero_of_matrix_zmod_lem_2 hp ht hX hk h_step_51372
    rw [ite_eq_left h_step_51372, ite_eq_right hk, ite_eq_right (by omega), ite_eq_left hi]
  · rw [ite_eq_right (ne_zero_of_matrix_zmod_lem_2 hp ht hX hk), ite_eq_left hk, ite_eq_left hi, ite_eq_right (by omega)]
  · have hk : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • aux_decl_666 t :=
      ⟨0, (zero_smul _ _).symm⟩
    have h_step_51372 : matrixTraceZmodDef_2 (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) (aux_decl_666 t) = 0 := by simp [matrixTraceZmodDef_2]
    rw [ite_eq_left h_step_51372, ite_eq_left hk, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma finsupp_eq_zero_of_matrix_det_lem {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}
    (aux_sym_6910 : ∀ P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p, lam P = 0) {m : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : (m : ZMod p) ≠ X.det) :
    lam (Finsupp.single (m, X) 1) = 0 :=
  aux_sym_6910 _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))

theorem submodule_of_matrix_linear_map_lem (hp : p ≠ 2)
    (h_step_35907 : ∀ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p, lam P = 0) →
      ∃ G, AuxNs3277 G (matrixDef_7 lam))
    {t : ZMod p} (ht : t ≠ 0) (hw : auxDef_10224 (aux_decl_666 t) h_step_5050 h_step_17928) (hO : h_step_5050 0 = 1) (hq : h_step_17928 0 = q)
    (f : Module.Dual ℚ (matrixZmodDef_30 p)) :
    HasSum (fun i => auxDef_8802 h_step_5050 h_step_17928 i *
        (f (Submodule.Quotient.mk (matrixZmodFinsetDef_6 (aux_decl_666 t) i)) : ℝ))
      (-(f (Submodule.Quotient.mk (matrixDetZmodDef_4 q (aux_decl_666 t))) : ℝ)) := by
  classical
  obtain ⟨lam, h_step_44975⟩ : ∃ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ,
      ∀ P, lam P = f (Submodule.Quotient.mk P) :=
    ⟨f ∘ₗ (matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p).mkQ, fun _ => rfl⟩
  have aux_sym_6910 : ∀ P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p, lam P = 0 := fun P hP => by
    rw [h_step_44975, (Submodule.Quotient.mk_eq_zero (matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p)).mpr hP, map_zero]
  obtain ⟨G, hG⟩ := h_step_35907 lam aux_sym_6910
  have hrel := hw G _ hG
  let a : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℝ := fun aux_sym_1718 =>
    auxDef_11477 h_step_5050 h_step_17928 (aux_decl_666 t) aux_sym_1718.2 aux_sym_1718.1 * (lam (Finsupp.single aux_sym_1718 1) : ℝ)
  have ha : HasSum a 0 := by
    rw [← Complex.hasSum_ofReal]
    convert hrel using 1
    · funext aux_sym_1718
      simp [a, matrixDef_7]
  have hb : HasSum (fun aux_sym_1718 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if aux_sym_1718.1 = 0 then a aux_sym_1718 else 0)
      (∑ X, a (0, X)) := by
    have hfin : HasSum (fun aux_sym_1718 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if aux_sym_1718.1 = 0 then a aux_sym_1718 else 0)
        (∑ aux_sym_1718 ∈ {0} ×ˢ (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
          if aux_sym_1718.1 = 0 then a aux_sym_1718 else 0) := by
      refine hasSum_sum_of_ne_finset_zero fun aux_sym_1718 h_step_16289 => ?_
      obtain ⟨m, X⟩ := aux_sym_1718
      have hm : m ≠ 0 := by
        rintro rfl
        simp at h_step_16289
      simp [hm]
    convert hfin using 1
    rw [Finset.sum_product, Finset.sum_singleton]
    simp
  have ha' : HasSum (fun aux_sym_1718 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if aux_sym_1718.1 = 0 then 0 else a aux_sym_1718)
      (0 - ∑ X, a (0, X)) := by
    convert ha.sub hb using 1
    funext aux_sym_1718
    split_ifs <;> simp
  let S : Set (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p)) := {q | AuxNs3722 (aux_decl_666 t) q.1 q.2}
  let e : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) :=
    fun q => (auxDef_11728 q.1, q.2)
  have hinj : Function.Injective (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))) := by
    rintro ⟨⟨i, X⟩, hi⟩ ⟨⟨j, Y⟩, hj⟩ h
    simp only [Function.comp_apply, e, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have h3 := eq_of_matrix_zmod_lem_16 hp ht hi hj
    unfold auxDef_11728 at h1
    have hij : i = j := by omega
    subst hij
    rfl
  have hrange : ∀ x ∉ Set.range (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))),
      (fun aux_sym_1718 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if aux_sym_1718.1 = 0 then 0 else a aux_sym_1718) x = 0 := by
    rintro ⟨m, X⟩ hx
    dsimp only
    split_ifs with hm
    · rfl
    by_contra aux_sym_8036
    apply hx
    have aux_sym_6395 : X.det = (m : ZMod p) := by
      by_contra hd
      apply aux_sym_8036
      simp [a, finsupp_eq_zero_of_matrix_det_lem aux_sym_6910 (Ne.symm hd)]
    have hw : matrixTraceZmodDef_2 X (aux_decl_666 t) = 0 ∨ ∃ k : ZMod p, X = k • aux_decl_666 t := by
      by_contra hw
      rw [not_or] at hw
      apply aux_sym_8036
      simp only [a, auxDef_11477, ite_eq_right hw.1, ite_eq_right hw.2]
      simp
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hsub : ∀ s < 3, auxDef_11728 (3 * n + s) = n + 1 := fun s hs =>
      aux_eq_lem_12598 (by omega)
    by_cases h_step_54353 : X = 0
    · refine ⟨⟨(3 * n + 2, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 2 (by norm_num), aux_sym_6395], Or.inr (Or.inr ⟨by omega, h_step_54353⟩)⟩
      · simp only [Function.comp_apply, e, hsub 2 (by norm_num)]
    rcases hw with h_step_51372 | hk
    · refine ⟨⟨(3 * n + 0, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 0 (by norm_num), aux_sym_6395], Or.inl ⟨by omega, h_step_54353, h_step_51372⟩⟩
      · simp only [Function.comp_apply, e, hsub 0 (by norm_num)]
    · refine ⟨⟨(3 * n + 1, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 1 (by norm_num), aux_sym_6395], Or.inr (Or.inl ⟨by omega, h_step_54353, hk⟩)⟩
      · simp only [Function.comp_apply, e, hsub 1 (by norm_num)]
  have hc : HasSum (S.indicator ((fun aux_sym_1718 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
      if aux_sym_1718.1 = 0 then 0 else a aux_sym_1718) ∘ e)) (0 - ∑ X, a (0, X)) := by
    rw [← hasSum_subtype_iff_indicator]
    exact (hinj.hasSum_iff hrange).mpr ha'
  have h_step_23817 := hc.prod_fiberwise fun i => hasSum_fintype _
  convert h_step_23817 using 1
  · funext i
    rw [← h_step_44975]
    simp only [matrixZmodFinsetDef_6, map_sum, Rat.cast_sum, Finset.mul_sum, Finset.sum_filter, apply_ite lam,
      map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [Set.indicator_apply, Function.comp_apply, S, e, Set.mem_ofPred_eq]
    split_ifs with hX hm
    · simp [auxDef_11728] at hm
    · simp only [a]
      rw [eq_of_matrix_zmod_lem_54 hp ht hX]
    · rfl
  · rw [← h_step_44975, zero_sub, neg_inj]
    simp only [matrixDetZmodDef_4, map_add, map_sum, Rat.cast_add, Rat.cast_sum, Finset.sum_filter,
      apply_ite lam, map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, map_smul, smul_eq_mul,
      Rat.cast_mul]
    have h0 : (q : ℝ) * ((lam (Finsupp.single (0, 0) 1) : ℚ) : ℝ) =
        ∑ X : Matrix (Fin 2) (Fin 2) (ZMod p),
          if X = 0 then (q : ℝ) * ((lam (Finsupp.single (0, X) 1) : ℚ) : ℝ) else 0 := by
      simp
    rw [h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [a]
    by_cases hd : X.det = 0
    · have hmul : (∃ k : ZMod p, X = k • aux_decl_666 t) ↔ X = 0 := by
        constructor
        · rintro ⟨k, rfl⟩
          rw [eq_zero_of_det_zmod_lem ht hd, zero_smul]
        · intro h
          exact ⟨0, by rw [h, zero_smul]⟩
      simp only [auxDef_11477, hmul, hd, true_and, hO, hq]
      split_ifs <;> ring
    · have hl : lam (Finsupp.single (0, X) 1) = 0 :=
        finsupp_eq_zero_of_matrix_det_lem aux_sym_6910 (by rw [Nat.cast_zero]; exact Ne.symm hd)
      have hX : X ≠ 0 := by
        rintro rfl
        simp at hd
      simp [hl, hd, hX]

end AuxNs3019
