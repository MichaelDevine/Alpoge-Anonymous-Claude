import Proofs.WittSubspace.RothTheoremDegreesSuppSumMem

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section lift
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}

theorem witt_subspace_exists_lem_8 (hW : IsMvpolyPolyWeightedHomogLtPred) {A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)} {t : ℝ}
    (hA : A ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittIdealPrimeDef p n F) t) :
    ∃ E₀ ∈ IsSubmoduleAbsLePred4 p (wittSubspaceDef_920 n) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_160 (wittSubspaceDef_1000 0 1) 1) t,
        wittSubspaceDef_1008 p n F E₀ = primeDef_38 p n A := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (wittSubspaceDef_1008 p n F).comp (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) fun _ => wittDef_92 p n) =
      (primeDef_38 p n).comp
          (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) fun _ => wittIdealPrimeDef p n F) := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev, ev, aeval_X, aeval_X]
    exact (coeff_eq_lem_436 p n F u.2).trans (WittVector.map_coeff _ _ _)
  have hφ : ∀ u : ConvexMeasureNs106 fun _ : Unit => n, (wittDef_92 p n).coeff u.1.2 ∈
      submoduleAbsDef_16 p (wittSubspaceDef_920 n) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_160 (wittSubspaceDef_1000 0 1) 1)
              ((1 : Unit → ℝ) u.1.1 * val_iff_lem_160 p u) := by
    intro u
    have h := coeff_mem_lem_206 (p := p) (n := n) hW 1 (w := wittSubspaceDef_160 (wittSubspaceDef_1000 0 1) 1)
        (by simp [wittSubspaceDef_160, wittSubspaceDef_1000])
      (by simp [wittSubspaceDef_160]) u.2
    rw [Nat.cast_one, one_mul] at h
    show _ ∈ submoduleAbsDef_16 _ _ _ _ (1 * ((p : ℝ) ^ (u.1.2 + 1) / (p : ℝ) ^ n))
    rw [one_mul]
    exact h
  have hA' : A ∈ Submodule.span (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))
      ((IsSubmoduleAbsLePred4 p (fun _ : Unit => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 t).map
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) fun _ => wittIdealPrimeDef p n F).toLinearMap : Set _) := hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 (SetLike.mem_coe.1 hx)
    exact ⟨ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (fun _ => wittDef_92 p n) q,
      witt_subspace_mem_lem_112 (fun u => (wittDef_92 p n).coeff u.1.2) 1 hφ hq, AlgHom.congr_fun matrix_linear_eq_of_mvpoly_poly_lem_12 q⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    obtain ⟨E₂, h₂, e₂⟩ := hy
    exact ⟨E₁ + E₂, add_mem h₁ h₂, by rw [map_add, map_add, e₁, e₂]⟩
  | smul a x _ hx =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    have h₀ : wittSubspaceDef_440 p n a ∈ IsSubmoduleAbsLePred4 p (wittSubspaceDef_920 n) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_160
        (wittSubspaceDef_1000 0 1) 1) 0 :=
      supp_iff_lem_72.2 fun b _ => witt_subspace_le_lem_98 (witt_subspace_le_lem_26 (witt_subspace_le_lem_526 le_rfl zero_le_one)
          zero_le_one) b
    have h₂ := witt_subspace_mem_lem_158 h₀ h₁
    rw [zero_add] at h₂
    exact ⟨wittSubspaceDef_440 p n a * E₁, h₂, by rw [map_mul, e₁, witt_subspace_eq_lem_542,
        smul_eq_mul, map_mul]⟩

theorem witt_subspace_exists_lem_178 (hW : IsMvpolyPolyWeightedHomogLtPred) {d : ℕ} (hF : F.IsHomogeneous d)
    {A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)} {E t : ℝ} (h_step_hyp_7626 : A ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 E)
    (hA : A ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittIdealPrimeDef p n F) t) :
    ∃ E₁, E₁ ∈ submoduleAbsDef_16 p (wittSubspaceDef_920 n) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_160 (wittSubspaceDef_1000 1 d) d) E ∧
      E₁ ∈ IsSubmoduleAbsLePred4 p (wittSubspaceDef_920 n) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_160 (wittSubspaceDef_1000 0 1) 1) t ∧
          wittSubspaceDef_1008 p n F E₁ = primeDef_38 p n A := by
  classical
  obtain ⟨E₀, h_step_hyp_40588, hψ⟩ := witt_subspace_exists_lem_8 hW hA
  have h_step_hyp_20834 : ∀ v, wittSubspaceDef_516 p n F v ∈ submoduleAbsDef_16 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_1000
      1 d)
      (wittSubspaceDef_160 (wittSubspaceDef_1000 1 d) d v.1.1 * val_iff_lem_160 p v) := by
    rintro ⟨⟨_ | l, j⟩, hj⟩
    · rw [coeff_eq_lem_392]
      have h := coeff_mem_lem_50 (p := p) hW hF hj
      rw [mul_div_assoc] at h
      exact h
    · rw [witt_subspace_eq_lem_682]
      have h := WittSubspaceNs372.supp_mem_lem_30 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := wittSubspaceDef_1000 1 d)
        (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
      rw [pow_one, Nat.cast_one, one_mul] at h
      exact h
  have h_abs_hyp_36 : ∀ (a : CombinatoricsGraphNs4 (wittSubspaceDef_920 n)) (x : MatrixLinearNs370.AlgClosureLoc6 p), wittSubspaceDef_1008 p n F (monomial a x) ∈
      submoduleAbsDef_16 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_1000 1 d)
              (deg_ne_lem p (wittSubspaceDef_160 (wittSubspaceDef_1000 1 d) d) a) :=
    fun a x => witt_subspace_mem_lem_330 _ _ h_step_hyp_20834 a x
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ a ∈ E₀.support.filter
      (fun a => deg_ne_lem p (wittSubspaceDef_160 (wittSubspaceDef_1000 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ a ∈ E₀.support.filter
      (fun a => ¬ deg_ne_lem p (wittSubspaceDef_160 (wittSubspaceDef_1000 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  have hsum : wittSubspaceDef_1008 p n F S₁ + wittSubspaceDef_1008 p n F S₂ = primeDef_38 p n A := by
    rw [← map_add, hS₁, hS₂, Finset.sum_filter_add_sum_filter_not, ← E₀.as_sum, hψ]
  have h1 : wittSubspaceDef_1008 p n F S₁ ∈ submoduleAbsDef_16 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_1000 1 d) E := by
    rw [hS₁, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : deg_ne_lem p (wittSubspaceDef_160 (wittSubspaceDef_1000 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact h_abs_hyp_36 a _
  have h2 : ∀ b ∈ (wittSubspaceDef_1008 p n F S₂).support, deg_ne_lem p (wittSubspaceDef_1000 1 d) b ≠ E := by
    have hmem : wittSubspaceDef_1008 p n F S₂ ∈ restrictSupport
        (MatrixLinearNs370.AlgClosureLoc6 p) {b | deg_ne_lem p (wittSubspaceDef_1000 1 d) b ≠ E} := by
      rw [hS₂, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hd : ¬ deg_ne_lem p (wittSubspaceDef_160 (wittSubspaceDef_1000 1 d) d) a = E := (Finset.mem_filter.1 ha).2
      refine (mem_restrictSupport_iff _).2 fun b hb => ?_
      show deg_ne_lem p (wittSubspaceDef_1000 1 d) b ≠ E
      rw [supp_iff_lem_32.1 (h_abs_hyp_36 a _) b hb]
      exact hd
    exact fun b hb => (mem_restrictSupport_iff _).1 hmem (Finset.mem_coe.2 hb)
  have h_eq_hyp_2418 : primeDef_38 p n A ∈ submoduleAbsDef_16 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p)
      (wittSubspaceDef_1000 1 d) E :=
    witt_subspace_mem_of_prime_inj_lem_2 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : Fin 3 => n) (h_step_hyp_19286 := wittPrimeDef_20 n)
      (φ := Fin.castSucc) (ω := wittSubspaceDef_1000 1 d) (c := 1) (fun _ => rfl)
      (fun k => by fin_cases k <;> simp [wittSubspaceDef_1000, Fin.ext_iff]) h_step_hyp_7626
  have h3 : wittSubspaceDef_1008 p n F S₂ = primeDef_38 p n A - wittSubspaceDef_1008 p n F S₁ := by
    rw [← hsum, add_sub_cancel_left]
  have h4 : wittSubspaceDef_1008 p n F S₂ = 0 :=
    witt_subspace_eq_zero_of_supp_lem_8 (h3 ▸ Submodule.sub_mem _ h_eq_hyp_2418 h1) h2
  refine ⟨S₁, ?_, ?_, ?_⟩
  · rw [hS₁]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : deg_ne_lem p (wittSubspaceDef_160 (wittSubspaceDef_1000 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact supp_mem_lem_64 _ a _
  · rw [hS₁]
    exact Submodule.sum_mem _ fun a ha =>
      witt_subspace_mem_lem_360 (supp_mem_lem_64 _ a _) (supp_iff_lem_72.1 h_step_hyp_40588 a (Finset.mem_filter.1 ha).1)
  · rw [← hsum, h4, add_zero]

theorem witt_subspace_mem_lem_524 {k : ℕ} {E : ℝ} (a : CombinatoricsGraphNs4 (wittSubspaceDef_920 n)) (x : MatrixLinearNs370.AlgClosureLoc6 p)
    (h1 : 1 ≤ deg_ne_lem p (wittSubspaceDef_160 0 1) a) (hk : deg_ne_lem p (wittSubspaceDef_160 0 1) a ≤ k) (hE : deg_ne_lem p
        (wittSubspaceDef_160 1 0) a ≤ E) :
    wittSubspaceDef_1008 p n F (monomial a x) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) * IsSubmoduleAbsLePred p (fun _ : Fin 3 => n)
          (MatrixLinearNs370.AlgClosureLoc6 p) 1 E := by
  have hrel : wittSubspaceDef_516 p n F =
      fun v => ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (mvpolyPolyMvpolyDef_270 p n F) (wittSubspaceDef_862 p n v)
          * IsPrimeSuppMemPred p n v := rfl
  rw [wittSubspaceDef_1008, hrel, witt_subspace_eq_lem_650]
  refine Submodule.mul_mem_mul ?_ ?_
  · have hg : aeval
      (fun v => ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (mvpolyPolyMvpolyDef_270 p n F) (wittSubspaceDef_862 p n v))
        (monomial a (1 : MatrixLinearNs370.AlgClosureLoc6 p)) =
          ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (mvpolyPolyMvpolyDef_270 p n F)
              (aeval (wittSubspaceDef_862 p n) (monomial a (1 : MatrixLinearNs370.AlgClosureLoc6 p))) :=
      by simp only [aeval_monomial, Finsupp.prod, map_one, one_mul, map_prod, map_pow]
    have hφ : ∀ v, wittSubspaceDef_862 p n v ∈ submoduleAbsDef_16 p (fun _ : Unit => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        (wittSubspaceDef_160 0 1 v.1.1 * val_iff_lem_160 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · have h := WittSubspaceNs372.supp_mem_lem_30 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : Unit => n)
          (ω := (1 : Unit → ℝ))
          ⟨((), j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
      · show (1 : CoreArithmeticNs16 _ _) ∈ submoduleAbsDef_16 _ _ _ _ (0 * val_iff_lem_160 p _)
        rw [zero_mul, ← C_1]
        exact supp_mem_lem_42 _ 1
    have hq := witt_subspace_mem_lem_330 (wittSubspaceDef_862 p n) (wittSubspaceDef_160 0 1) hφ a (1 : MatrixLinearNs370.AlgClosureLoc6 p)
    have hmem : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (mvpolyPolyMvpolyDef_270 p n F)
        (aeval (wittSubspaceDef_862 p n) (monomial a (1 : MatrixLinearNs370.AlgClosureLoc6 p))) ∈
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) :=
      Submodule.mem_map_of_mem
          (f := (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (mvpolyPolyMvpolyDef_270 p n F)).toLinearMap)
        (Submodule.mem_inf.2 ⟨witt_subspace_mem_lem_360 hq h1, artin_galois_mem_lem_1048 hq hk⟩)
    convert hmem using 1
  · have hx : ∀ v, IsPrimeSuppMemPred p n v ∈ submoduleAbsDef_16 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1
      (wittSubspaceDef_160 1 0 v.1.1 * val_iff_lem_160 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · show (1 : CoreArithmeticNs16 _ _) ∈ submoduleAbsDef_16 _ _ _ _ (0 * val_iff_lem_160 p _)
        rw [zero_mul, ← C_1]
        exact supp_mem_lem_42 _ 1
      · have h := WittSubspaceNs372.supp_mem_lem_30 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : Fin 3 => n)
          (ω := (1 : Fin 3 → ℝ))
          ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
    exact artin_galois_mem_lem_1048 (witt_subspace_mem_lem_330 _ _ hx a x) hE

end lift

theorem abs_eq_zero_lem_358 (hW : IsMvpolyPolyWeightedHomogLtPred) : IsMvpolyPolyPrimeLePred34 := by
  intro p _ n d k t F A E κ lam s τ hn hF hA h_exp_eq_hyp_8 h_le_hyp_8720 hκ val_fld_4140 hs h0 h_deriv_hyp_28 h1 h_eq_hyp_8490 h2 h2'
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h_le_hyp_1028 : κ * lam = 0 := by
      have h := h2.trans h2'
      push_cast at h
      nlinarith [mul_nonneg hκ val_fld_4140]
    refine ⟨primeDef_38 p n A, Submodule.mem_inf.2 ⟨?_, ?_⟩, by rw [sub_self]; exact zero_mem _⟩
    · exact artin_galois_mem_lem_1048
        (witt_subspace_mem_of_prime_inj_lem_2 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : Fin 3 => n)
        (h_step_hyp_19286 := wittPrimeDef_20 n) (φ := Fin.castSucc) (ω := 1) (c := 1) (fun _ => rfl) (fun _ => rfl) hA) h_exp_eq_hyp_8
    · have h_step_hyp_40974 : ∀ l : Fin 2, τ (Fin.castSucc l) ≤ (1 + s) * lam * (1 : Fin 2 → ℝ) l := by
        intro l
        fin_cases l
        · simpa using h_deriv_hyp_28
        · simpa using h_eq_hyp_8490
      have hτ : A ∈ IsSubmoduleAbsLePred p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => τ (Fin.castSucc l))
          ((1 + s) * lam * E) :=
        supp_iff_lem_50.2 fun b hb => (sum_le_lem_1482 h_step_hyp_40974 b).trans_eq
            (by rw [witt_subspace_eq_lem_3420, supp_iff_lem_32.1 hA b hb])
      have hr := WittSubspaceNs372.witt_subspace_mem_lem_462 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : Fin 3 => n)
        (h_step_hyp_6540 := wittPrimeDef_20 n) (φ := Fin.castSucc) (fun _ => rfl) hτ
      refine witt_subspace_mem_lem_182 hr (le_of_eq ?_)
      have e : lam * ((1 + s) * E - κ * ((t : ℝ) - 1)) = (1 + s) * lam * E - κ * lam *
          ((t : ℝ) - 1) := by ring
      rw [e, h_le_hyp_1028]
      ring
  · have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h_le_hyp_1028 : 0 ≤ κ * lam := mul_nonneg hκ val_fld_4140
    obtain ⟨E₁, h_step_hyp_23638, h_step_hyp_23380, hψ⟩ := witt_subspace_exists_lem_178 hW hF hA h_le_hyp_8720
    obtain ⟨L, hL⟩ : ∃ L, L = ∑ a ∈ E₁.support.filter (fun a => deg_ne_lem p (wittSubspaceDef_160 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ a ∈ E₁.support.filter (fun a => ¬ deg_ne_lem p (wittSubspaceDef_160 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    have hsplit : E₁ = L + H := by
      rw [hL, hH, Finset.sum_filter_add_sum_filter_not]
      exact E₁.as_sum
    have hT : ∀ a ∈ E₁.support, IsWittSubspaceLePred88 p n a (some 0) + IsWittSubspaceLePred88 p n a (some
        1) + d * IsWittSubspaceLePred88 p n a (some 2) +
        d * IsWittSubspaceLePred88 p n a none = E ∧ (t : ℝ) ≤ IsWittSubspaceLePred88 p n a (some 2) + IsWittSubspaceLePred88 p n a none := by
      intro a ha
      have e1 := witt_subspace_eq_of_prime_lem_16 (p := p) (n := n) (wittSubspaceDef_1000 1 d) d a
      have e2 := witt_subspace_eq_of_prime_lem_16 (p := p) (n := n) (wittSubspaceDef_1000 0 1) 1 a
      rw [witt_subspace_eq_lem_1336, witt_subspace_eq_lem_1438, witt_subspace_le_lem_708, supp_iff_lem_32.1 h_step_hyp_23638 a ha] at e1
      rw [witt_subspace_eq_lem_1336, witt_subspace_eq_lem_1438, witt_subspace_le_lem_708] at e2
      have ht := supp_iff_lem_72.1 h_step_hyp_23380 a ha
      rw [e2] at ht
      constructor <;> linarith
    have hg : ∀ a, deg_ne_lem p (wittSubspaceDef_160 0
        1) a = IsWittSubspaceLePred88 p n a none := fun a => by rw [witt_subspace_eq_of_prime_lem_16]; simp
    have hxyz : ∀ a, deg_ne_lem p (wittSubspaceDef_160 1 0) a = IsWittSubspaceLePred88 p n a (some 0) + IsWittSubspaceLePred88 p n a (some
        1) + IsWittSubspaceLePred88 p n a
        (some 2) :=
      fun a => by rw [witt_subspace_eq_of_prime_lem_16]; simp
    have matrix_linear_le_lem_796 : ∀ a, deg_ne_lem p (wittSubspaceDef_160 1 d) a =
        IsWittSubspaceLePred88 p n a (some 0) + IsWittSubspaceLePred88 p n a (some 1) + IsWittSubspaceLePred88 p n a (some
            2) + d * IsWittSubspaceLePred88 p n a none :=
      fun a => by rw [witt_subspace_eq_of_prime_lem_16]; simp
    have h_mem_hyp_3162 : ∀ v, wittSubspaceDef_516 p n F v ∈ IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        (wittSubspaceDef_160 1 d v.1.1 * val_iff_lem_160 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [coeff_eq_lem_392]
        have h := coeff_mem_lem_50 (p := p) hW hF hj
        rw [mul_div_assoc] at h
        refine witt_subspace_mem_lem_458 (fun l => ?_) (artin_galois_mem_lem_1048 h le_rfl)
        unfold wittSubspaceDef_1000
        split_ifs
        · simpa using core_arithmetic_eq_lem_3242
        · simp
      · rw [witt_subspace_eq_lem_682]
        have h := WittSubspaceNs372.supp_mem_lem_30 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := (1 : Fin 3 → ℝ))
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact artin_galois_mem_lem_1048 h le_rfl
    have h_mem_hyp_978 : ∀ v, wittSubspaceDef_516 p n F v ∈ IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ
        (wittSubspaceDef_160 τ (d * (1 + s) * lam) v.1.1 * val_iff_lem_160 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [coeff_eq_lem_392]
        have h := coeff_mem_lem_50 (p := p) hW hF hj
        have hs' : (mvpolyPolyMvpolyDef_270 p n F ()).coeff j ∈ IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p)
            (fun l => (1 + s) * lam * wittSubspaceDef_1000 1 d l)
                ((1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
          supp_iff_lem_50.2 fun b hb => by rw [witt_subspace_eq_lem_3420, supp_iff_lem_32.1 h b hb]
        have h_step_hyp_22412 : ∀ l, τ l ≤ (1 + s) * lam * wittSubspaceDef_1000 1 d l := by
          intro l
          unfold wittSubspaceDef_1000
          split_ifs with hl
          · subst hl
            nlinarith
          · fin_cases l
            · simpa using h_deriv_hyp_28
            · simpa using h_eq_hyp_8490
            · exact absurd rfl hl
        refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_458 h_step_hyp_22412 hs') (le_of_eq ?_)
        show _ = d * (1 + s) * lam * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        ring
      · rw [witt_subspace_eq_lem_682]
        have h := WittSubspaceNs372.supp_mem_lem_30 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := τ)
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact artin_galois_mem_lem_1048 h le_rfl
    refine ⟨wittSubspaceDef_1008 p n F L, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have h_exp_le_hyp_114 := (hT a (Finset.mem_filter.1 ha).1).1
      refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_18 _ _ h_mem_hyp_3162 a _) ?_
      rw [matrix_linear_le_lem_796]
      nlinarith [witt_subspace_le_lem_494 p n a (some 0), witt_subspace_le_lem_494 p n a (some 1), witt_subspace_le_lem_494 p
          n a (some 2),
        witt_subspace_le_lem_494 p n a none, mul_nonneg (sub_nonneg.2 core_arithmetic_eq_lem_3242) (witt_subspace_le_lem_494 p n a (some 2))]
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := Finset.mem_filter.1 ha
      obtain ⟨h_exp_le_hyp_114, ht'⟩ := hT a polynomial_rings_lt_lem_106
      have val_fld_5644 : IsWittSubspaceLePred88 p n a none < 1 := by rw [← hg]; exact matrix_linear_eq_lem_2406
      have val_fld_2864 := witt_subspace_le_lem_494 p n a (some 0)
      have val_fld_5822 := witt_subspace_le_lem_494 p n a (some 1)
      have val_fld_6406 := witt_subspace_le_lem_494 p n a (some 2)
      have h_step_hyp_38248 := witt_subspace_le_lem_494 p n a none
      refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_18 _ _ h_mem_hyp_978 a _) ?_
      rw [witt_subspace_eq_of_prime_lem_16, ← h_exp_le_hyp_114]
      nlinarith [mul_le_mul_of_nonneg_right h_deriv_hyp_28 val_fld_2864, mul_le_mul_of_nonneg_right h_eq_hyp_8490 val_fld_5822,
        mul_le_mul_of_nonneg_right h2' val_fld_6406,
        mul_le_mul_of_nonneg_left (show (t : ℝ) - 1 ≤ IsWittSubspaceLePred88 p n a (some 2) by linarith) h_le_hyp_1028]
    · have e : primeDef_38 p n A - wittSubspaceDef_1008 p n F L = wittSubspaceDef_1008 p n F H := by
        rw [← hψ, hsplit, map_add, add_sub_cancel_left]
      rw [e, hH, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := Finset.mem_filter.1 ha
      obtain ⟨h_exp_le_hyp_114, _⟩ := hT a polynomial_rings_lt_lem_106
      have val_fld_5644 : 1 ≤ IsWittSubspaceLePred88 p n a none := by rw [← hg]; exact not_lt.1 matrix_linear_eq_lem_2406
      have val_fld_2864 := witt_subspace_le_lem_494 p n a (some 0)
      have val_fld_5822 := witt_subspace_le_lem_494 p n a (some 1)
      have val_fld_6406 := witt_subspace_le_lem_494 p n a (some 2)
      have h_le_hyp_13640 : 0 ≤ (d : ℝ) * IsWittSubspaceLePred88 p n a (some 2) := mul_nonneg (by positivity) val_fld_6406
      have h_le_hyp_2914 : IsWittSubspaceLePred88 p n a none ≤ d * IsWittSubspaceLePred88 p n a none := le_mul_of_one_le_left (by
          linarith) core_arithmetic_eq_lem_3242
      have h_step_hyp_1394 : IsWittSubspaceLePred88 p n a (some 2) ≤ d * IsWittSubspaceLePred88 p n a (some
          2) := le_mul_of_one_le_left val_fld_6406 core_arithmetic_eq_lem_3242
      exact witt_subspace_mem_lem_524 a _ (by rw [hg]; exact val_fld_5644) (by rw [hg]; linarith)
        (by rw [hxyz]; linarith)


end ExplicitBounds.RothTheorem
