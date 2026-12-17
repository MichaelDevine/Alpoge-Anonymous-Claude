import Proofs.General.AuxLemmas303

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459

namespace MvpolyIdealNs5

theorem alg_hom_complex_eq_of_mvpoly_lem_10 {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : AuxStruct22 N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

theorem of_complex_lem_409 (k : Type) [Field k] [Algebra k ℂ] : CharZero k :=
  (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance

theorem of_mvpoly_complex_lem_52 (h_step_47929 : auxDef_7471) (h_step_35302 : AuxNs4412)
    (h_step_41740 : complexDef_77) (h_step_36324 : AuxNs164) (h_step_35048 : mvpolyComplexEventuallyDef_10)
    (k : Type) [Field k] [Algebra k ℂ] (V : ProjVarietyInternal k) (n g : ℕ)
    (G : MvPolynomial (Fin (V.M + 1)) k) (hn : 0 < n) (aux_sym_6778 : HasTrdeg2 k V.auxDef_212 n)
    (hG : G.IsHomogeneous g) (h_step_8321 : G ∉ V.ideal)
    (h_step_23787 : ∀ (Y : AuxNs400 k V.auxDef_212) (C : Cone (Y.M + 1) n) (e e' : ℕ)
      (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      complexDef_118 {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} → 0 < e →
      (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
      (∀ y ∈ C.aux_sym_8060, (fun i => aeval y (a i)) ∈ insert 0 {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l) →
      ∀ y ∈ C.aux_sym_8060, aeval y h ≠ 0 → aeval (fun i => aeval y (a i)) G ≠ 0 →
        ∃ D, ∀ᶠ x in nhds y, C.derivDef x D) :
    algHomDef_167 k V.auxDef_212 n := by
  have := of_complex_lem_409 k
  obtain ⟨Y₀⟩ := h_step_47929 k V
  obtain ⟨Y, hY⟩ := h_step_35302 k V.auxDef_212 ⟨Y₀⟩
  obtain ⟨C, hC⟩ := h_step_41740 k V.auxDef_212 n Y aux_sym_6778 hY
  obtain ⟨hclosed, e, e', a, b, h, he, hb, ha, aux_sym_8036, h_step_31441⟩ := h_step_36324 k V Y C.aux_sym_8060 G g hC hG h_step_8321
  refine h_step_35048 k V.auxDef_212 n Y C (h * aeval a G) hn aux_sym_6778 hC aux_sym_8036 ?_
  intro y hy hy0
  rw [map_mul] at hy0
  have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
  have h_step_17485 : aeval (fun i => aeval y (a i)) G ≠ 0 := by
    have := right_ne_zero_of_mul hy0
    rwa [aeval_eq_bind₁, aeval_bind₁] at this
  exact h_step_23787 Y C e e' a b h hclosed he hb ha h_step_31441 y hy hh h_step_17485

end MvpolyIdealNs5

open MvpolyIdealNs5 in
theorem aux_lem_1017 : auxDef_5369 := by
  intro h_step_47929 h_step_35302 h_step_41740 h_step_36324 h_step_23787 h_step_35048 k _ _ V n hn aux_sym_6778 h_step_10895
  refine of_mvpoly_complex_lem_52 h_step_47929 h_step_35302 h_step_41740 h_step_36324 h_step_35048 k V n 0 1 hn aux_sym_6778
    (isHomogeneous_one _ _) (Ideal.IsPrime.ne_top' ∘ (Ideal.eq_top_iff_one _).mpr) ?_
  intro Y C e _ a b h hclosed he hb _ h_step_31441 y hy hh _
  refine h_step_23787 (Y.M + 1) n (V.M + 1) e C {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y}
    (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed h_step_10895 he (fun i => (hb i).map _) ?_ y hy ?_
  · intro z hz
    simp only [alg_hom_complex_eq_of_mvpoly_lem_10]
    exact h_step_31441 z hz
  · rwa [alg_hom_complex_eq_of_mvpoly_lem_10]

open MvpolyIdealNs5 in
theorem aux_lem_639 : auxDef_1443 := by
  intro h_step_47929 h_step_35302 h_step_41740 h_step_36324 h_step_23787 h_step_35048 k _ _ V n e G hn aux_sym_6778 hG h_step_8321 hMod
  refine of_mvpoly_complex_lem_52 h_step_47929 h_step_35302 h_step_41740 h_step_36324 h_step_35048 k V n e G hn aux_sym_6778 hG h_step_8321 ?_
  intro Y C e₁ e₂ a b h hclosed he hb ha h_step_31441 y hy hh h_step_17485
  refine h_step_23787 (Y.M + 1) n (V.M + 1) e₁ e₂ C {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y}
    {z | aeval z G = 0} (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed hMod he (fun i => (hb i).map _) (fun i => (ha i).map _) ?_ y hy
    ?_ ?_
  · intro z hz
    simp only [alg_hom_complex_eq_of_mvpoly_lem_10]
    exact h_step_31441 z hz
  · rwa [alg_hom_complex_eq_of_mvpoly_lem_10]
  · simpa only [alg_hom_complex_eq_of_mvpoly_lem_10, Set.mem_ofPred_eq] using h_step_17485

end aux_sym_5167.AuxNs5459
