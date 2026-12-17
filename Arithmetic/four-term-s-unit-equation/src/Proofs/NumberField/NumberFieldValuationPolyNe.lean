import Proofs.NumberField.NumberFieldValuationFinrankLe3

namespace aux_sym_5167.AuxNs391
open Classical aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.aux_sym_6426.Field.aux_sym_1022 NumberField IsDedekindDomain Height

variable {F : Type} [Field F] [NumberField F] {c : Fin 4 → F} {N : ℕ}

theorem aux_lem_30179 (hc : ∀ i, c i ≠ 0) : {v : HeightOneSpectrum (𝓞 F) | ∃ i, v.valuation F (c i) ≠ 1}.Finite :=
  (Set.finite_iUnion fun i => (HeightOneSpectrum.Support.finite (𝓞 F) (c i)).union
    (HeightOneSpectrum.Support.finite (𝓞 F) (c i)⁻¹)).subset fun v ⟨i, h⟩ => Set.mem_iUnion.2 ⟨i, by_contra fun z =>
      h (aux_lem_65 v _ (hc i) (fun a => z (.inl a)) fun a => z (.inr a))⟩

theorem aux_sym_177 (hN : 7 ≤ N) {x : Fin 4 → F} {t : F} (h : ∀ i, c i * x i ^ N / t ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (aux_sym_6589 : ¬ ∃ i, v.valuation F (c i) ≠ 1) {i j : Fin 4} {y : WithZero (Multiplicative ℤ)}
    (e : v.valuation F (c i * x i ^ N / t / (c j * x j ^ N / t)) = y) (h1 : y ≤ 1) :
    (y = 1 ∨ y ≤ WithZero.exp (-7 : ℤ)) ∧ (y = WithZero.exp (-8 : ℤ) → N = 8) := by
  have x0 : ∀ i, x i ≠ 0 := fun i z => h i (by rw [z, zero_pow (by omega), mul_zero, zero_div])
  have c1 : ∀ i, v.valuation F (c i) = 1 := fun i => by_contra fun z => aux_sym_6589 ⟨i, z⟩
  rw [div_div_div_cancel_right₀ (div_ne_zero_iff.1 (h 0)).2, mul_div_mul_comm, ← div_pow, map_mul, map_div₀, c1, c1,
    div_one, one_mul, map_pow] at e
  subst e
  exact aux_sym_4893 _ ((Valuation.ne_zero_iff _).2 (div_ne_zero (x0 i) (x0 j)))
    ((pow_le_one_iff_of_nonneg zero_le (by omega)).1 h1) N hN

theorem aux_le_lem_4624 (hN : 7 ≤ N) {x : Fin 4 → F} {t : F} (h : ∀ i, c i * x i ^ N / t ≠ 0) :
    numberFieldExpDef_8 (fun i => c i * x i ^ N / t) ≤ aux_decl_297 fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1 :=
  have f := aux_lem_30179 fun i => left_ne_zero_of_mul (div_ne_zero_iff.1 (h i)).1
  (aux_le_lem_100 _ _ f fun _ ⟨_, _, _, h2, h3⟩ => by_contra fun z =>
    (aux_sym_177 hN h z rfl h2.le).1.elim h2.ne h3.not_ge).trans_eq (finsum_mem_eq_finite_toFinset_sum _ f).symm

theorem eq_of_alg_hom_lem_117 {A B : ℝ} (hA : 0 ≤ A) (hO : numberFieldAlgHomExpDef_2) (hN : 7 ≤ N) (h_step_21241 : N ≠ 8) (h : ∀ s : Fin 4 → F, auxDef_210 s →
      (AuxNs1900.auxDef_8992 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨ logHeight s ≤ A * numberFieldExpDef_8 s + B) :
    {x : Fin 4 → F | x 0 = 1 ∧ auxDef_210 fun i => c i * x i ^ N}.Finite := by
  by_cases hc : ∀ i, c i ≠ 0
  swap
  · exact Set.finite_empty.subset fun x hx => hc fun i => left_ne_zero_of_mul (hx.2.2.1 i)
  refine Set.Finite.of_finite_fibers (fun x i => c i * x i ^ N / c 0) (((hO F _ 0 (aux_lem_30179 hc)).union
    (Set.Finite.pi' fun _ : Fin 4 => finite_setOfPred_logHeight₁_le F (A * (aux_decl_297
      fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) + B))).subset ?_) fun s _ => ?_
  · rintro _ ⟨x, ⟨x0, p1, p2, aux_sym_838⟩, rfl⟩
    have n : ∀ i, c i * x i ^ N / c 0 ≠ 0 := fun i => div_ne_zero (p2 i) (hc 0)
    have s0 : c 0 * x 0 ^ N / c 0 = 1 := by rw [x0, one_pow, mul_one, div_self (hc 0)]
    have p : auxDef_210 fun i => c i * x i ^ N / c 0 := ⟨by rw [← Finset.sum_div, p1, zero_div], n,
      fun i j e => (add_div _ _ _).symm.trans_ne (div_ne_zero (aux_sym_838 i j e) (hc 0))⟩
    refine (h _ p).imp (fun y => ⟨s0, p, y, fun v aux_sym_6589 e => ?_⟩) fun y j => ?_
    · obtain ⟨j, -, aux_sym_7117⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun j => v.valuation F (c j * x j ^ N / c 0)
      rw [aux_sym_7117, ← div_eq_iff ((Valuation.ne_zero_iff _).2 (n j)), ← map_div₀] at e
      exact h_step_21241 ((aux_sym_177 hN n aux_sym_6589 e (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)).2 rfl)
    · refine le_trans ?_ (y.trans (add_le_add (mul_le_mul_of_nonneg_left (aux_le_lem_4624 hN n) hA) le_rfl))
      rw [logHeight₁_eq_logHeight, show ![c j * x j ^ N / c 0, 1] = (fun i => c i * x i ^ N / c 0) ∘ ![j, 0] by
        funext k; fin_cases k; exacts [rfl, s0.symm]]
      exact logHeight_comp_le _ _
  · refine (Set.Finite.pi' fun i => (Polynomial.nthRoots N (s i * c 0 / c i)).finite_toSet).subset fun x hx i => ?_
    have := hc 0
    have := hc i
    rw [Set.mem_setOf_eq, Polynomial.mem_nthRoots (by omega), ← Set.mem_singleton_iff.1 hx.2]
    field_simp

end aux_sym_5167.AuxNs391
