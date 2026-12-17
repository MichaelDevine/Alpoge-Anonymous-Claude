import Proofs.MvPolynomial.MvpolyPolyMatrix
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g g' : ℕ}

theorem of_complex_lem_528 {a : aux_sym_10005 g} (ha : a.aux_decl_7) {f : complexDef_360 g → complexDef_360 g'} (hf : AnalyticOnNhd ℂ f (aux_sym_7103 g))
    (hm : Set.MapsTo f (aux_sym_7103 g) (aux_sym_7103 g')) : (a.map f).aux_decl_7 :=
  ⟨ha.1, hf.comp ha.2.1 ha.2.2, hm.comp ha.2.2⟩

theorem of_complex_lem_943 {k : ℕ} {a b : aux_sym_10005 g} (h : AuxNs1675 AuxStruct17 k a b) {f : complexDef_360 g → complexDef_360 g'} (hf : AnalyticOnNhd ℂ f (aux_sym_7103 g))
    (hm : Set.MapsTo f (aux_sym_7103 g) (aux_sym_7103 g')) : AuxNs1675 AuxStruct17 k (a.map f) (b.map f) := by
  obtain ⟨x, rfl, rfl, hx⟩ := h
  refine ⟨fun i => (x i).map f, rfl, rfl, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx i hi
  exact ⟨of_complex_lem_528 h1 hf hm, of_complex_lem_528 h2 hf hm, h3, h4, fun t ht => congrArg f (h5 ht)⟩

theorem of_dist_lem_4 {a b : aux_sym_10005 g} (ha : a.aux_decl_7) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    AuxStruct17 a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem aux_sym_78 : auxDef_5087 := by
  intro aux_sym_4350 aux_sym_725 aux_sym_4865 aux_sym_2090 aux_sym_2347 g k a ha
  obtain ⟨C, -, hE⟩ := aux_sym_2347 g
  have hs : ∀ b : aux_sym_10005 g, b.aux_decl_7 → sym (b.β b.c) ∈ aux_sym_5808 g := fun b hb => hb.2.2 (mem_ball_self hb.1)
  have two : ∀ b b' : aux_sym_10005 g, AuxStruct17 b b' → Eqv 2 (sym (b.β b.c)) (sym (b'.β b'.c)) := by
    rintro b b' ⟨h1, h2, h3, -, h5⟩
    have hR := h1.1
    have aux_sym_10106 : ‖b'.c - b.c‖ ≤ b.R / 10 := by
      rw [norm_sub_rev]
      exact h3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h7 : b'.c ∈ ball b.c b.R := by
      rw [mem_ball, dist_eq_norm]
      linarith
    have h_step_21241 := aux_sym_2090 g b h1 _ h7
    rw [h5 ⟨h7, mem_ball_self h2.1⟩] at h_step_21241
    have h_step_256 := norm_nonneg (b'.c - b.c)
    refine (((hE _ (hs b h1)).2.2.2 _ (hs b' h2)).2 _ ?_ h_step_21241).2.1 2 ?_
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
  refine ⟨fun b hb => ?_, fun b => of_dist_lem_4 ha, fun G _ ρ A m γ hA ⟨L, hL, h_step_32148, hγ⟩ => ?_⟩
  · have key : b.aux_decl_7 ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) := by
      obtain ⟨x, rfl, rfl, hx⟩ := hb
      induction k with
      | zero => exact ⟨ha, by simpa using (hE _ (hs _ ha)).2.2.1⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih fun i hi => hx i (by omega)
        have h3 := hx k (by omega)
        refine ⟨h3.2.1, ?_⟩
        rw [pow_succ]
        exact (((hE _ (hs _ ha)).2.2.2 _ (hs _ h1)).2 _ (one_le_pow₀ one_le_two) h2).2.2.1 2 _ zero_le_two
          (two _ _ h3)
    exact ⟨key.1, key.2, fun g' f hf hm => ⟨of_complex_lem_528 ha hf hm, of_complex_lem_943 hb hf hm⟩⟩
  have han : ∀ δ : aux_sym_5458 g, AnalyticOnNhd ℂ (auxDef_2809 δ) (aux_sym_7103 g) := fun δ => ((aux_sym_725 g).2.2 δ).1
  have hmp : ∀ δ : aux_sym_5458 g, Set.MapsTo (auxDef_2809 δ) (aux_sym_7103 g) (aux_sym_7103 g) := fun δ v aux_sym_6589 => ((aux_sym_4350 g).2.2.2 δ v aux_sym_6589).2.1
  have one : ∀ b b' : aux_sym_10005 g, AuxStruct17 b b' → AuxNs1675 AuxStruct17 1 b b' := fun b b' => (aux_sym_4865 _ _ AuxStruct17 (AuxStruct17 (g := g)) 0 0 b b' b).2.2.2.1.1
  have cat : ∀ (i j : ℕ) (b b' b'' : aux_sym_10005 g), AuxNs1675 AuxStruct17 i b b' → AuxNs1675 AuxStruct17 j b' b'' → AuxNs1675 AuxStruct17 (i + j) b b'' :=
    fun i j b b' b'' => (aux_sym_4865 _ _ AuxStruct17 (AuxStruct17 (g := g)) i j b b' b'').2.1
  have key : AuxNs1675 AuxStruct17 (L.length * (k + 1) + 1) a (a.map (auxDef_2809 (ρ L.prod))) := by
    clear hL hγ
    induction L with
    | nil =>
      simp only [List.length_nil, zero_mul, zero_add, List.prod_nil, map_one]
      exact one _ _ (of_dist_lem_4 ha rfl rfl fun t ht => ((aux_sym_4350 g).2.2.1 _ (ha.2.2 ht)).symm)
    | cons δ L ih =>
      have h1 := of_complex_lem_943 (ih fun x hx => h_step_32148 x (List.mem_cons_of_mem _ hx)) (han (ρ δ)) (hmp _)
      have h2 : AuxStruct17 ((a.map (auxDef_2809 (ρ L.prod))).map (auxDef_2809 (ρ δ))) (a.map (auxDef_2809 (ρ δ * ρ L.prod))) :=
        of_dist_lem_4 (of_complex_lem_528 (of_complex_lem_528 ha (han _) (hmp _)) (han _) (hmp _)) rfl rfl fun t ht =>
          (((aux_sym_4350 g).2.2.2 _ _ (ha.2.2 ht)).2.2.2 _).symm
      have h3 := cat _ _ _ _ _ (cat _ _ _ _ _ (hA δ (h_step_32148 δ List.mem_cons_self)) h1) (one _ _ h2)
      rw [List.prod_cons, map_mul, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact (aux_sym_4865 _ _ AuxStruct17 (AuxStruct17 (g := g)) _ _ a _ a).1 (by gcongr)
    (of_dist_lem_4 (of_complex_lem_528 ha (han _) (hmp _)) rfl rfl fun _ _ => rfl) key

end aux_sym_9078.aux_sym_6091
