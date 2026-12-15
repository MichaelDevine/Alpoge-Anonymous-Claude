import Proofs.CoreArithmetic.CoreArithmeticNs862CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs862MvpolyPoly720
import Proofs.ArtinGalois.ArtinGaloisNs774ArtinGaloisMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {v w : Valuation F Γ}
theorem abs_prod_eq_lem_4 : (IsAbsProdExistsPred2 D u).Finite := (abs_lt_lem_226 u).union
  (((Set.finite_range fun q : Fin 4 × Fin 4 => artinGaloisDef_26 D (u q.1 / u q.2)).union
    (Set.toFinite {deriv_dvd_lem D u ^ 4, (∏ i, u i) ^ 3})).subset (by
      rintro g (⟨i, j, rfl⟩ | h)
      exacts [Or.inl ⟨(i, j), rfl⟩, Or.inr h]))
theorem combinatorics_graph_ne_zero_lem_232 (e : v.IsEquiv w) {i : Fin 4} (h : v (u i) = norm_le_lem v u) : w (u i) = norm_le_lem w u :=
  core_arithmetic_iff_lem_402.2 fun j => (e _ _).1 (core_arithmetic_iff_lem_402.1 h j)
theorem combinatorics_graph_eq_lem_4086 (hu : ∀ i, u i ≠ 0) (core_arithmetic_eq_lem_15176 : Place K v) (hw : Place K w) (e : v.IsEquiv w) {s t : F} (hs : IsPolynomialRingsIffPred48 (v s) = 1)
    (ht : IsPolynomialRingsIffPred48 (w t) = 1) (i : Fin 4) : nat_deg_exists_lem v u i = nat_deg_exists_lem w u i := by
  have s0 : s ≠ 0 := fun z => by simp [z, combinatorics_graph_eq_zero_lem_506] at hs
  have key : ∀ g, g ≠ 0 → v g ≤ 1 → IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) * IsPolynomialRingsIffPred48 (w s) := fun g matrixLinearDef_936 h => by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((abs_iff_lem_166 core_arithmetic_eq_lem_15176).1 h)
    have a : IsPolynomialRingsIffPred48 (v g) = IsPolynomialRingsIffPred48 (v (s ^ n)) := by rw [map_pow, abs_ne_zero_lem_230 (matrix_linear_iff_lem_1166 v s0).ne', hs, hn, mul_one]
    rw [le_antisymm ((e _ _).1 ((artin_galois_le_lem_3524 core_arithmetic_eq_lem_15176 matrixLinearDef_936 (pow_ne_zero n s0)).2 a.ge))
      ((e _ _).1 ((artin_galois_le_lem_3524 core_arithmetic_eq_lem_15176 (pow_ne_zero n s0) matrixLinearDef_936).2 a.le)), map_pow, abs_ne_zero_lem_230 (matrix_linear_iff_lem_1166 w s0).ne', hn]
  have a := key t (fun z => by simp [z, combinatorics_graph_eq_zero_lem_506] at ht) (e.le_one_iff_le_one.2 ((abs_iff_lem_166 hw).2 (by omega)))
  have b : IsPolynomialRingsIffPred48 (w s) = 1 := Int.eq_one_of_mul_eq_one_left
    ((abs_iff_lem_166 hw).1 (e.le_one_iff_le_one.1 ((abs_iff_lem_166 core_arithmetic_eq_lem_15176).2 (by omega)))) (a.symm.trans ht)
  obtain ⟨k, hk⟩ := core_arithmetic_exists_lem_818 v u
  rw [nat_deg_exists_lem, nat_deg_exists_lem, ← combinatorics_graph_ne_zero_lem_232 e hk, ← hk, ← combinatorics_graph_eq_lem_4784 (hu i) (hu k), ← combinatorics_graph_eq_lem_4784 (hu i) (hu k), key _ (div_ne_zero (hu i) (hu k))
    (by rw [map_div₀, div_le_one₀ (matrix_linear_iff_lem_1166 v (hu k))]; exact core_arithmetic_iff_lem_402.1 hk i), b, mul_one]
theorem combinatorics_graph_eq_lem_5086 (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : nat_deg_exists_lem v (u ∘ σ) i = nat_deg_exists_lem v u (σ i) := by
  rw [nat_deg_exists_lem, combinatorics_graph_eq_lem_5604]; rfl
end

theorem combinatorics_graph_eq_lem_2954 (core_arithmetic_eq_of_matrix_lem_184 : IsCoreArithmeticEqPred280) (coeff_exists_lem_24 : IsCoreArithmeticEqPred1930) : IsCoreArithmeticEqPred1978 := by
  intro hG hQ hR hE hY K F _ _ _ _ _ D u s hD hC hA f
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨v, core_arithmetic_eq_lem_15176, j, hj⟩ : ∃ v : Valuation F Γ, Place K v ∧ ∃ j, v (u 0) < v (u j) := by
    by_contra c
    choose k hk using fun j => hD.const (u j / u 0) fun v core_arithmetic_eq_lem_15176 => by
      rw [map_div₀, div_le_one₀ (matrix_linear_iff_lem_1166 v (s.ne 0))]; exact le_of_not_gt fun z => c ⟨v, core_arithmetic_eq_lem_15176, j, z⟩
    obtain ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016
    exact h (by rw [← div_div_div_cancel_right₀ (s.ne 0), hk, hk, ← map_div₀, Derivation.map_algebraMap])
  have hk : ∀ i l, ∃ c : K, v (u i) = v (u l) → v (artinGaloisDef_26 D (u i / u l) - algebraMap K F c) < 1 := fun i l => by
    by_cases a : v (u i) = v (u l)
    · have b : v (u i / u l) = 1 := by rw [map_div₀, a, div_self (matrix_linear_iff_lem_1166 v (s.ne l)).ne']
      exact (ArtinGaloisNs780.ArtinGaloisNs774.InjValStruct2 hC core_arithmetic_eq_lem_15176 (div_ne_zero (s.ne 0) (s.ne j))
        (by rwa [map_div₀, div_lt_one₀ (matrix_linear_iff_lem_1166 v (s.ne j))]) (y := artinGaloisDef_26 D (u i / u l))
        (by rw [artinGaloisDef_26, map_div₀, b, div_one]; exact hD.reg v core_arithmetic_eq_lem_15176 _ b.le)).imp fun _ z _ => z
    · exact ⟨0, fun z => (a z).elim⟩
  choose k hk using hk
  have sum_le_lem_864 : ∀ σ : Equiv.Perm (Fin 4), IsWittSubspaceExistsPred316 K (u ∘ σ) fun _ e => e = 0 ∨ 7 ≤ e := fun σ w a b i => by
    rw [combinatorics_graph_eq_lem_5086]; exact f w a b _
  choose T₀ artinGaloisDef_540 hT using fun σ : Equiv.Perm (Fin 4) => coeff_exists_lem_24 hE K F D _ (s.combinatoricsGraphDef_24 σ) hC (sum_le_lem_864 σ) (k (σ 2) (σ 3))
  obtain ⟨B, T, schemesCurvesDef_832, h_step_hyp_9900, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, t1, t2⟩ : ∃ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite ∧
      (∀ δ q, (T δ q).Finite) ∧ (∀ σ : Equiv.Perm (Fin 4), IsAbsProdExistsPred2 D (u ∘ σ) ⊆ B) ∧ (∀ m, CoreArithmeticNs3660 ((k 1 3)⁻¹ • D) (coreArithmeticDef_26 m u) ∈ B) ∧
      (∀ δ q, MatrixLinearSizeNs D u (k 1 3) (k 2 3) δ ⊆ T δ q) ∧ ∀ (σ : Equiv.Perm (Fin 4)) δ q, combinatoricsGraphDef_446 D δ q (u ∘ σ) ⊆ T δ q ∧
        wittSubspaceDef_4 D δ (u ∘ σ) ⊆ T δ q ∧ T₀ σ ⊆ T δ q :=
    ⟨(⋃ σ : Equiv.Perm (Fin 4), IsAbsProdExistsPred2 D (u ∘ σ)) ∪ Set.range fun m => CoreArithmeticNs3660 ((k 1 3)⁻¹ • D) (coreArithmeticDef_26 m u),
      fun δ q => MatrixLinearSizeNs D u (k 1 3) (k 2 3) δ ∪ ⋃ σ : Equiv.Perm (Fin 4), combinatoricsGraphDef_446 D δ q (u ∘ σ) ∪ (wittSubspaceDef_4 D δ (u ∘ σ) ∪ T₀ σ),
      (Set.finite_iUnion fun _ => abs_prod_eq_lem_4).union (Set.finite_range _), fun δ _ => (core_arithmetic_eq_lem_22490 _ _ δ).union
        (Set.finite_iUnion fun σ => (polynomial_rings_eq_lem_5668 _ _).union ((polynomial_rings_eq_lem_5668 _ _).union (artinGaloisDef_540 σ))),
      fun σ _ h => Or.inl (Set.mem_iUnion.2 ⟨σ, h⟩), fun m => Or.inr ⟨m, rfl⟩, fun _ _ _ h => Or.inl h,
      fun σ _ _ => ⟨fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inl h⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inl h)⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inr h)⟩)⟩⟩
  obtain ⟨C, ⟨l, hl⟩, core_arithmetic_eq_lem_9302⟩ := hA B T schemesCurvesDef_832 h_step_hyp_9900
  have matrix_linear_eq_lem_4104 : ∀ σ : Equiv.Perm (Fin 4), LevelSeven.ArtinGaloisStruct12 (u ∘ σ) ⊆ B := fun σ _ h => mvpoly_poly_eq_lem_1986 σ (Or.inl h)
  have ub : ∀ i, u i ∈ B := fun i => matrix_linear_eq_lem_4104 1 (Or.inl ⟨i, rfl⟩)
  obtain ⟨x0, d0, v', e', hv'⟩ := core_arithmetic_eq_lem_9302 v core_arithmetic_eq_lem_15176 (by_contra fun c => hj.not_ge ((artin_galois_le_lem_3524 core_arithmetic_eq_lem_15176 (s.ne j) (s.ne 0)).2 (by
    rw [not_not.1 fun z => c ⟨_, ub 0, z⟩, not_not.1 fun z => c ⟨_, ub j, z⟩])))
  have e : v.IsEquiv v' := Valuation.isEquiv_iff_val_le_one.2 (e' _)
  have v0 : v' (u 0) < norm_le_lem v' u := (combinatorics_graph_le_lem_174 _ _ _).lt_of_ne fun z => hj.not_ge (core_arithmetic_iff_lem_402.1 (combinatorics_graph_ne_zero_lem_232 e.symm z) j)
  have hk' : ∀ i l, v' (u i) = v' (u l) → v' (artinGaloisDef_26 D (u i / u l) - algebraMap K F (k i l)) < 1 := fun i l a =>
    e.lt_one_iff_lt_one.1 (hk i l (le_antisymm ((e _ _).2 a.le) ((e _ _).2 a.ge)))
  have key : ∀ x d w, IsCoreArithmeticExistsPred140 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d w → ∀ i, nat_deg_exists_lem w u i = 0 ∨ nat_deg_exists_lem w u i = 8 := by
    by_cases z : IsCombinatoricsGraphExistsPred20 D (C.S C.root).polynomial_rings_lt_lem_158 u
    · obtain ⟨i, hi⟩ := z
      obtain ⟨σ, h_step_hyp_7516, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧
          LevelSeven.polynomial_rings_eq_lem_2 D (C.S C.root).polynomial_rings_lt_lem_158 (u ∘ σ) < LevelSeven.tensor_liouville_eq_lem D (C.S C.root).polynomial_rings_lt_lem_158 (u ∘ σ) :=
        ⟨Equiv.swap 1 i.succ, Equiv.swap_apply_of_ne_of_ne (by decide) i.succ_ne_zero.symm, hi.trans_eq (core_arithmetic_eq_lem_16528 _ _ _).symm⟩
      obtain ⟨L, Θ, h⟩ := hR K F D _ (s.combinatoricsGraphDef_24 σ) (sum_le_lem_864 σ) B (matrix_linear_eq_lem_4104 σ) (C.mono fun δ q => (t2 σ δ q).1) C.root hσ
      replace h : ∀ y, IsCoreArithmeticNeZeroPred28 (u ∘ σ) (C.S y) L Θ ∧ IsFinrankEqPred22 (u ∘ σ) (C.S y) L Θ := h
      have := (hT σ B T C L Θ (mvpoly_poly_eq_lem_1986 σ) (fun δ q => (t2 σ δ q).2) h
        ⟨x0, d0, v', hv', by rwa [combinatorics_graph_eq_lem_5604, Function.comp_apply, h_step_hyp_7516], hk' _ _⟩).resolve_right fun c =>
          hY K F D _ (s.combinatoricsGraphDef_24 σ) (sum_le_lem_864 σ) B (mvpoly_poly_eq_lem_1986 σ) (C.mono fun δ q => (t2 σ δ q).2.1) L Θ fun x => ⟨(h x).1, c x⟩
      intro x d w hw i
      simpa only [combinatorics_graph_eq_lem_5086, Equiv.apply_symm_apply] using this x d w hw (σ.symm i)
    · have C1 : ∀ δ q, combinatoricsGraphDef_446 D δ q u ⊆ T δ q := fun δ q => (t2 1 δ q).1
      have bu : LevelSeven.ArtinGaloisStruct12 u ⊆ B := matrix_linear_eq_lem_4104 1
      obtain ⟨core_arithmetic_le_lem_4224, L, h_eq_hyp_7516, h_eq_hyp_7246, hL⟩ := core_arithmetic_eq_of_matrix_lem_184 hG hQ K F D u s f B bu (C.mono C1) ⟨C.root, z⟩
      obtain ⟨x, mv⟩ := (C.mono C1).core_arithmetic_exists_lem_1016 s bu
      obtain ⟨E, θ, η, t, h⟩ := core_arithmetic_prop_lem_3466 s f (fun m => ⟨ub m, polynomial_rings_eq_lem_4406 m⟩) t1 hl ⟨⟨x, (C.derivDef_6 s bu x).some⟩, mv⟩
        (fun e m a i => core_arithmetic_le_lem_4224 e.1 e.2 m i a) h_eq_hyp_7516 h_eq_hyp_7246 hL (e0 := ⟨x0, d0⟩) hv' v0 (hk' 1 3) (hk' 2 3)
      exact fun x d w hw => h.matrix_eq_zero_lem_78 (e := ⟨x, d⟩) hw
  rintro w hw ⟨t, ht⟩ i
  by_cases c : ∃ g ∈ B, IsPolynomialRingsIffPred48 (w g) ≠ 0
  · obtain ⟨x, d, w', a, b⟩ := core_arithmetic_eq_lem_9302 w hw c
    obtain ⟨t', ht'⟩ := b.2.1
    rw [combinatorics_graph_eq_lem_4086 s.ne hw b.1 (Valuation.isEquiv_iff_val_le_one.2 (a _)) ht ht']
    exact key x d w' b i
  · obtain ⟨n, hn⟩ := core_arithmetic_exists_lem_818 w u
    left
    rw [nat_deg_exists_lem, ← hn, not_not.1 fun z => c ⟨_, ub i, z⟩, not_not.1 fun z => c ⟨_, ub n, z⟩, sub_self]

end Arithmetic2.CoreArithmeticNs862
