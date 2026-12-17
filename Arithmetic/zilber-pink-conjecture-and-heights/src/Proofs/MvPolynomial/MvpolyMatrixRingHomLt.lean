import Proofs.Matrix.MatrixComplexSum
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq5
import Proofs.Matrix.MatrixSubmonoidZmodLe
import Proofs.MvPolynomial.MvpolyMatrixFinrank9
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}

theorem aux_lt_lem_882 (h : Lw g M) : 0 < M := let ⟨_, _, h, _⟩ := h.2.1 g (.inl rfl); h.aux_sym_5190.1
theorem aux_eq_lem_11621 (j : Bool) (A B : aux_sym_3628 (g + r)) : (aux_sym_2836 A B).submatrix (aux_sym_9982 j) (aux_sym_9982 j) = cond j B A := by
  ext a b; cases j <;> simp [aux_sym_2836, aux_sym_9982]
theorem complex_analytic_lem_18 (j : Bool) (v : complexDef_360 (aux_sym_4202 g r)) :
    AnalyticAt ℂ (fun v : complexDef_360 (aux_sym_4202 g r) => (fun a b => aux_sym_2646 j v a b : Fin (g + r) → Fin (g + r) → ℂ)) v := by
  refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
  simp only [aux_sym_2646, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : aux_sym_5475.aux_sym_6959 (aux_sym_4202 g r) => ℂ) _).analyticAt v
theorem complex_analytic_lem_105 (aux_sym_8407 : aux_sym_10729) (j : Bool) {v : complexDef_360 (aux_sym_4202 g r)} (h : aux_sym_2646 j v ∈ aux_sym_10858 g r) (y : aux_sym_6975 (g + r) → ℚ) :
    AnalyticAt ℂ (fun v => aux_sym_376 (aux_sym_2646 j v) y) v :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => aux_sym_376 (Matrix.of T') y)
    (f := fun v a b => aux_sym_2646 j v a b) (((aux_sym_8407 g r).1 _ h).2.2.1 y) (complex_analytic_lem_18 j v)
theorem complex_analytic_lem_45 (aux_sym_8407 : aux_sym_10729) (j : Bool) {v : complexDef_360 (aux_sym_4202 g r)} (h : aux_sym_2646 j v ∈ aux_sym_10858 g r) {c₀ : aux_sym_6119 g M}
    (h0 : aux_sym_2832.co M (aux_sym_2646 j v) (none, c₀) ≠ 0) (L : ℕ) (a : AuxStruct24 (g + r)) : AnalyticAt ℂ (fun v => aux_sym_2578 L c₀ (aux_sym_2646 j v) a) v :=
  (complex_analytic_lem_105 aux_sym_8407 j h _).div (complex_analytic_lem_105 aux_sym_8407 j h _) h0
theorem sum_le_lem_424 {L : ℕ} {a : AuxStruct24 (g + r)} (h : aux_sym_8115 L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : ∀ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L := fun j => by
    have v : aux_sym_317 o j = 0 ∨ aux_sym_317 o j = 1 := by
      cases o with
      | none => exact .inl rfl
      | some p => simp only [aux_sym_317, Option.elim]; split_ifs <;> simp
    have e := h2 j
    rw [h3, abs_mul]
    rcases v with v | v <;> rw [v] at e
    · rw [show b _ = 0 by exact_mod_cast e.trans (mul_zero _)]; simp
    · rw [show b _ = μ by exact_mod_cast e.trans (mul_one _)]; norm_num; exact h1
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => this j
theorem aux_sym_6694 {F F' : Type} [Field F] [Field F'] {A : Subring F} (φ : A →+* F') {I : aux_sym_6957 g r M m} {C X : ℕ}
    {ξ : Fin m → F} (hξ : ∀ i, ξ i ∈ A) {t : aux_sym_7292 g r M} (h : Is I C X ξ t) : Is I C X (fun i => val φ (ξ i)) t := by
  have pr : ∀ (s : Finset (aux_sym_3063 g r M)) (f : aux_sym_3063 g r M → Fin m) i, ξ i * ∏ c ∈ s, ξ (f c) = 1 →
      val φ (ξ i) * ∏ c ∈ s, val φ (ξ (f c)) = 1 := fun s f i e => by
    rw [← aux_sym_3096.aux_lem_14696 φ s fun c _ => hξ (f c), ← aux_sym_3096.aux_lem_585 φ (hξ _) (prod_mem fun c _ => hξ _), e, aux_sym_3096.aux_lem_319]
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, pr _ _ _ h2, pr _ _ _ h3, by simp only [h4, aux_sym_3096.aux_lem_432 φ (hξ _) (hξ _)], fun c => by
      simp only [← aux_sym_3096.aux_lem_432 φ (hξ _) (hξ _), ← aux_sym_3096.aux_lem_585 φ (hξ _) (hξ _), h5]⟩
  · obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h
    exact ⟨h1, h2, h3, by simp only [h4], fun c => by simp only [h5], fun c hc => by simp only [aux_sym_10106 c hc, aux_sym_3096.aux_sym_290],
      fun c hc => ⟨by simp only [← aux_sym_3096.aux_lem_531 φ (hξ _), ← aux_sym_3096.aux_lem_585 φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1],
        by simp only [← aux_sym_3096.aux_lem_585 φ (hξ _) (hξ _), (h7 c hc).2, aux_sym_3096.aux_lem_319]⟩, h_step_21241⟩
theorem eq_of_complex_finset_lem_3 {O : ValuationSubring ℂ} {ι : Type} {s : Finset ι} {f : ι → ℂ} {x : ℂ} (hx : O.valuation x ≤ 1)
    (hf : ∀ i, O.valuation (f i) ≤ 1) (e : x * ∏ i ∈ s, f i = 1) {i : ι} (hi : i ∈ s) : O.valuation (f i) = 1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ hi, mul_left_comm] at e
  refine aux_sym_9078.aux_sym_6091.R.aux_sym_9398 (hf i) ?_ e
  rw [map_mul, map_prod]
  exact mul_le_one' hx (Finset.prod_le_one' fun _ _ => hf _)

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : aux_sym_6957 g r M m} {c₀ : aux_sym_6119 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {aux_sym_3377 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (aux_sym_5458 (aux_sym_4202 g r))}
  {ρ : Bool → Γ →* aux_sym_5458 (g + r)} {p : TM g r n m} {C' X Z N : ℕ} {t : aux_sym_7292 g r M} {S : Fin m → ℂ} {ev : aux_sym_4464 T →+* ℂ}
theorem aux_ne_zero_lem_509 (C : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) (j : Bool) (hp : p ∈ 𝒮) : aux_sym_2646 j p.2.1 ∈ aux_sym_10858 g r ∧
    aux_sym_2832.co M (aux_sym_2646 j p.2.1) (none, c₀) ≠ 0 ∧
      ∀ k, p.2.2 (cond j (I.u' k) (I.u k)) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) (aux_sym_2646 j p.2.1) k := by
  obtain ⟨a1, a2, a3, aux_sym_6438, -, aux_sym_1912⟩ := (C.aux_sym_8060 p hp).1
  cases j
  exacts [⟨a1, a3, fun c => (aux_sym_1912 c).1⟩, ⟨a2, aux_sym_6438, fun c => (aux_sym_1912 c).2⟩]
theorem aux_eq_lem_684 (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_2765 : auxDef_5463) (C : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) (γ : Γ) (hp : p ∈ 𝒮) (j : Bool) :
    aux_sym_2646 j (aux_sym_5466 γ.1 p.2).1 = aux_sym_47 (ρ j γ).1 (aux_sym_2646 j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (aux_sym_2765 g r g r).2.1 _ _ ((C.aux_sym_3836.grp γ).2.2 false) ((C.aux_sym_3836.grp γ).2.2 true)
  have h1 := ((h_step_14905 _ p.2.1).2 γ.1 ((C.aux_sym_3836.aux_sym_5928.mem p hp).2 _ γ.2)).2.1
  have h2 := h _ (aux_ne_zero_lem_509 C false hp).1 _ (aux_ne_zero_lem_509 C true hp).1
  rw [← (C.aux_sym_3836.aux_sym_7739 p hp).2, e, ← (C.aux_sym_3836.grp γ).1, ← h1] at h2
  change (sym (auxDef_2809 γ.1 p.2.1)).submatrix _ _ = _
  rw [h2, aux_eq_lem_11621]; cases j <;> rfl
theorem aux_sym_561 (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (C : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) (x a : Γ) (hp : p ∈ 𝒮) :
    aux_sym_5466 (x * a).1 p.2 = aux_sym_5466 x.1 (aux_sym_5466 a.1 p.2) :=
  Prod.ext ((((h_step_14905 _ p.2.1).2 a.1 ((C.aux_sym_3836.aux_sym_5928.mem p hp).2 _ a.2)).2.2.2 x.1).2) rfl
theorem aux_ne_zero_lem_977 (C : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) (hp : p ∈ 𝒮) : p.1 none ≠ 0 := fun e =>
  (C.aux_sym_3836.aux_sym_5928.mem p hp).1 (by simp [mvpolyComplexDef_27, mvpolyOptionDef, e])
theorem aux_lem_18810 (C : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) (j : Bool) (γ : Γ) : AuxNs1940 4 (aux_sym_8626 (ρ j γ).1) 1 := fun a b =>
  dvd_trans (by norm_num) ((C.st j γ).2 a b)
theorem aux_mem_lem_196 (D : AuxStruct54 I C' t S X Z T ξ ev N) (i : Fin m) : ξ i ∈ aux_sym_4464 T := aux_mem_lem_694 D.mod.pos (D.mod.hs i).1
theorem mvpoly_aeval_eq_lem_109 (D : AuxStruct54 I C' t S X Z T ξ ev N) (C : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) (hp : p ∈ 𝒮) : Is I C' X p.2.2 t ∧
    (∀ i, p.2.2 i ∈ aux_sym_4464 p.1) ∧ ∀ Q : MvPolynomial (Fin m) ℤ, T 0 = ξ I.z * MvPolynomial.aeval ξ Q →
      p.1 none = p.2.2 I.z * MvPolynomial.aeval p.2.2 Q := by
  obtain ⟨-, φ, a, b⟩ := C.aux_sym_8060 p hp
  have b' : p.2.2 = _ := funext b
  refine ⟨b' ▸ aux_sym_6694 φ (aux_mem_lem_196 D) D.ty, fun i => ?_, fun Q hQ => ?_⟩
  · rw [a, b i]
    exact aux_sym_3096.aux_iff_lem_386.2 fun O h h' => aux_sym_3096.aux_iff_lem_386.1 (aux_sym_9078.aux_sym_6091.R.mem_of_ring_hom_complex_lem_14 φ (aux_mem_lem_196 D i)) O
      (fun k => by simpa only [eq_of_complex_lem_1012] using h (finSuccEquiv n k)) h'
  · have := eq_of_complex_lem_1012 (fun i => val φ (T i)) 0
    rw [finSuccEquiv_zero, ← a] at this
    rw [this, hQ, aux_sym_3096.aux_lem_585 φ (aux_mem_lem_196 D _) (aux_sym_3096.aux_sym_8037 _ (aux_mem_lem_196 D) Q), aux_sym_3096.aux_sym_10227 φ (aux_mem_lem_196 D), b']
theorem sum_le_lem_334 (hi : complexSumDef_35) (lw : Lw g M) (D : AuxStruct54 I C' t S X Z T ξ ev N) (C : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) : ∃ e₀ : ℕ → ℕ,
    ∀ p ∈ 𝒮, ∀ (j : Bool) (L k E : ℕ) (a : AuxStruct24 (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k →
      (t.isLeft ∨ e₀ k ≤ E) → p.1 none ^ E * aux_sym_2578 L c₀ (aux_sym_2646 j p.2.1) a ∈ aux_sym_4464 p.1 := by
  obtain ⟨e, hi⟩ := hi
  refine ⟨fun k => X * (e * (k ^ 2 + 1)), fun p hp j L k E a hL ha hE => aux_sym_3096.aux_iff_lem_386.2 fun O h1 h2 => ?_⟩
  obtain ⟨ty, aux_sym_6480, aux_sym_3308⟩ := mvpoly_aeval_eq_lem_109 D C hp
  obtain ⟨p1, p2, aux_sym_838⟩ := aux_ne_zero_lem_509 C j hp
  have mem : ∀ i, p.2.2 i ∈ O := fun i => aux_sym_3096.aux_iff_lem_386.1 (aux_sym_6480 i) O h1 h2
  have le : ∀ i, O.valuation (p.2.2 i) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (mem i)
  have aux_sym_3055 : O.valuation (p.1 none) ≤ 1 := (O.valuation_le_one_iff _).2 (h1 _)
  have v2 : O.valuation 2 = 1 := aux_sym_9078.aux_sym_6091.R.aux_sym_9398 (b := 2⁻¹) ((O.valuation_le_one_iff _).2 (by simpa using h2 2))
    ((O.valuation_le_one_iff _).2 (by simpa using h2 2⁻¹)) (by norm_num)
  have key := fun B hB hU => hi g r M c₀ lw.1 (aux_lt_lem_882 lw) _ p1 O B p2 v2 hB (fun c => aux_sym_838 c ▸ mem _) hU L k a hL ha
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine mul_le_one' (pow_le_one' aux_sym_3055 _) ((key 1 le_rfl ⟨U, ty.1, fun c hc => ?_⟩).trans_eq (one_pow _))
    rw [one_mul, ← aux_sym_838]
    cases j
    exacts [(eq_of_complex_finset_lem_3 (le _) (fun _ => le _) ty.2.1 hc).ge, (eq_of_complex_finset_lem_3 (le _) (fun _ => le _) ty.2.2.1 hc).ge]
  · obtain ⟨-, aux_sym_9003, aux_sym_6212, -, aux_sym_2337, -, aux_sym_4882, ⟨U, u1, aux_sym_8753⟩, -⟩ := ty
    obtain ⟨Q, -, hQ⟩ := D.div
    have aux_sym_6643 : 0 < O.valuation (p.1 none) ^ X := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (aux_ne_zero_lem_977 C hp))) _
    have wz : O.valuation (p.1 none) ≤ O.valuation (p.2.2 I.z) := by
      rw [aux_sym_3308 Q hQ, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (aux_sym_3096.aux_sym_8037 O mem Q))
    have := key _ ((one_le_inv₀ aux_sym_6643).2 (pow_le_one' aux_sym_3055 X)) ⟨U, u1, fun c hc => by
      have hc' := aux_sym_4882 c (Finset.disjoint_left.1 aux_sym_8753 hc)
      have e1 : p.2.2 (cond j (I.u' c) (I.u c)) = p.2.2 (I.u c) := by cases j; exacts [rfl, aux_sym_2337 c]
      have e2 := congrArg O.valuation hc'.1
      rw [map_pow, map_mul, map_pow, aux_sym_9078.aux_sym_6091.R.aux_sym_9398 (le _) (le _) hc'.2, mul_one] at e2
      rw [le_inv_mul_iff₀ aux_sym_6643, mul_one, ← aux_sym_838, e1]
      calc _ ≤ O.valuation (p.2.2 I.z) ^ X := pow_le_pow_left' wz X
        _ ≤ O.valuation (p.2.2 I.z) ^ o c := pow_le_pow_right_of_le_one' (le _) (aux_sym_6212 c)
        _ ≤ _ := e2 ▸ (pow_le_pow_right_of_le_one' (le _) aux_sym_9003).trans_eq (pow_one _)⟩
    refine (mul_le_mul' (pow_le_pow_right_of_le_one' aux_sym_3055 (hE.resolve_left (by simp))) this).trans_eq ?_
    rw [pow_mul, ← mul_pow, mul_inv_cancel₀ aux_sym_6643.ne', one_pow]
end
end aux_sym_2832.aux_sym_7288.aux_sym_2249
