import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open Set

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open Arithmetic2.V.SchemeSetting
open Hyperbolic (Dominates)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Products

variable (k) {m : ℕ} (x : Fin m → K)

private def coreArithmeticDef_2934 (E : ℕ) : Submodule k K :=
  Submodule.span k (range fun f : Fin E → Fin m => ∏ l, x (f l))

private def combinatorics_graph_eq_of_finrank_lem (E : ℕ) {J : Type} (b : J → Fin m) (t : J → K) : (Fin E → Fin m) ⊕ J → K :=
  Sum.elim (fun f => ∏ l, x (f l)) fun j => x (b j) ^ E * t j

variable {k x}

private lemma submodule_prod_mem_lem {E : ℕ} (f : Fin E → Fin m) : ∏ l, x (f l) ∈ coreArithmeticDef_2934 k x E :=
  Submodule.subset_span ⟨f, rfl⟩

private lemma artin_galois_mem_lem_1312 {E F : ℕ} {u v : K} (hu : u ∈ coreArithmeticDef_2934 k x E)
    (core_arithmetic_eq_lem_15176 : v ∈ coreArithmeticDef_2934 k x F) : u * v ∈ coreArithmeticDef_2934 k x (E + F) := by
  have h := Submodule.mul_mem_mul hu core_arithmetic_eq_lem_15176
  rw [coreArithmeticDef_2934, coreArithmeticDef_2934, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
  exact ⟨Fin.append f g, by simp [Fin.prod_univ_add]⟩

private lemma artin_galois_mem_lem_1040 (i : Fin m) (E : ℕ) : x i ^ E ∈ coreArithmeticDef_2934 k x E := by
  simpa using submodule_prod_mem_lem (k := k) (x := x) (fun _ : Fin E => i)

private lemma artin_galois_mem_lem_778 : (1 : K) ∈ coreArithmeticDef_2934 k x 0 := by
  simpa using submodule_prod_mem_lem (k := k) (x := x) (Fin.elim0 : Fin 0 → Fin m)

private lemma artin_galois_mem_lem_142 {i : Fin m} {t : K} {e E : ℕ}
    (h : x i ^ e * t ∈ coreArithmeticDef_2934 k x e) (hle : e ≤ E) : x i ^ E * t ∈ coreArithmeticDef_2934 k x E := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  have := artin_galois_mem_lem_1312 (artin_galois_mem_lem_1040 (k := k) (x := x) i c) h
  rwa [← mul_assoc, ← pow_add, add_comm c e] at this

end Products

private lemma artin_galois_exists_lem_66 (Y : ArtinGaloisNs80 k K) (b : Fin (Y.M + 1)) {t : K}
    (ht : t ∈ Y.artin_galois_eq_lem_7100 b) : ∃ e, ∀ E, e ≤ E → Y.x b ^ E * t ∈ coreArithmeticDef_2934 k Y.x E := by
  suffices ∃ e, Y.x b ^ e * t ∈ coreArithmeticDef_2934 k Y.x e from
    this.imp fun e he E hE => artin_galois_mem_lem_142 he hE
  rw [ArtinGaloisNs80.artin_galois_eq_lem_7100] at ht
  induction ht using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    refine ⟨1, ?_⟩
    have h : Y.x b ^ 1 * (Y.x i / Y.x b) = Y.x i ^ 1 := by field_simp [Y.x_ne b]
    rw [h]
    exact artin_galois_mem_lem_1040 i 1
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r artin_galois_mem_lem_778
  | add u v _ _ hu core_arithmetic_eq_lem_15176 =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := core_arithmetic_eq_lem_15176
    refine ⟨e + e', ?_⟩
    rw [mul_add]
    exact add_mem (artin_galois_mem_lem_142 he (Nat.le_add_right _ _))
      (artin_galois_mem_lem_142 matrix_linear_eq_zero_lem_1192 (Nat.le_add_left _ _))
  | mul u v _ _ hu core_arithmetic_eq_lem_15176 =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := core_arithmetic_eq_lem_15176
    refine ⟨e + e', ?_⟩
    convert artin_galois_mem_lem_1312 he matrix_linear_eq_zero_lem_1192 using 1
    ring

private lemma matrix_linear_mem_lem_1736 (Y : ArtinGaloisNs80 k K) (c : Fin (Y.M + 1)) {E : ℕ} {v : K}
    (core_arithmetic_eq_lem_15176 : v ∈ coreArithmeticDef_2934 k Y.x E) : v / Y.x c ^ E ∈ Y.artin_galois_eq_lem_7100 c := by
  induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, rfl⟩ := hu
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => Algebra.subset_adjoin ⟨f l, rfl⟩
  | zero => simp
  | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [add_div]; exact add_mem hu core_arithmetic_eq_lem_15176
  | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r

private lemma schemes_curves_le_lem_104 (A : Subalgebra k K) (s : K) : A ≤ matrixLinearDef_4 A s :=
  fun _ h => Algebra.subset_adjoin (mem_insert_of_mem _ h)

private lemma core_arithmetic_mem_lem_550 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ matrixLinearDef_4 A s :=
  Algebra.subset_adjoin (mem_insert _ _)

private lemma artin_galois_eq_lem_8980 (Y : ArtinGaloisNs80 k K) {E : ℕ} {J : Type} (b : J → Fin (Y.M + 1))
    (t : J → K) (IsPolyCoeffNatDegLePred6 : ∀ j, Y.x (b j) ^ E * t j ∈ coreArithmeticDef_2934 k Y.x E) (j : J) (matrix_linear_eq_lem_4026 : t j ≠ 0) :
    Algebra.adjoin k (range fun i => combinatorics_graph_eq_of_finrank_lem Y.x (E + 1) b t i / combinatorics_graph_eq_of_finrank_lem Y.x (E + 1) b t (Sum.inr j)) =
      matrixLinearDef_4 (Y.artin_galois_eq_lem_7100 (b j)) (t j) := by
  set σ := combinatorics_graph_eq_of_finrank_lem Y.x (E + 1) b t (Sum.inr j)
  have hσ : σ = Y.x (b j) ^ (E + 1) * t j := rfl
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have key : ∀ v ∈ coreArithmeticDef_2934 k Y.x (E + 1), v / σ ∈ matrixLinearDef_4 (Y.artin_galois_eq_lem_7100 (b j)) (t j) := by
      intro v core_arithmetic_eq_lem_15176
      rw [hσ, div_mul_eq_div_div, div_eq_mul_inv (v / _)]
      exact mul_mem (schemes_curves_le_lem_104 _ _ (matrix_linear_mem_lem_1736 Y (b j) core_arithmetic_eq_lem_15176)) (core_arithmetic_mem_lem_550 _ _)
    rcases i with f | j'
    · exact key _ (submodule_prod_mem_lem _)
    · exact key _ (artin_galois_mem_lem_142 (IsPolyCoeffNatDegLePred6 j') (Nat.le_succ E))
  · set R := Algebra.adjoin k (range fun i => combinatorics_graph_eq_of_finrank_lem Y.x (E + 1) b t i / σ)
    have key : ∀ v ∈ coreArithmeticDef_2934 k Y.x (E + 1), v / σ ∈ R := by
      intro v core_arithmetic_eq_lem_15176
      induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨f, rfl⟩ := hu
        exact Algebra.subset_adjoin ⟨Sum.inl f, rfl⟩
      | zero => simp
      | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [add_div]; exact add_mem hu core_arithmetic_eq_lem_15176
      | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r
    have h_step_hyp_260 : Y.artin_galois_eq_lem_7100 (b j) ≤ R := by
      rw [ArtinGaloisNs80.artin_galois_eq_lem_7100, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h := key _ (add_comm E 1 ▸ artin_galois_mem_lem_1312 (artin_galois_mem_lem_1040 (k := k) i 1) (IsPolyCoeffNatDegLePred6 j))
      have e : Y.x i ^ 1 * (Y.x (b j) ^ E * t j) / σ = Y.x i / Y.x (b j) := by
        rw [hσ]
        field_simp [Y.x_ne (b j), matrix_linear_eq_lem_4026]
        ring
      rwa [e] at h
    rw [matrixLinearDef_4, Algebra.adjoin_le_iff]
    rintro _ (rfl | hu)
    · have e : Y.x (b j) ^ (E + 1) / σ = (t j)⁻¹ := by
        rw [hσ]
        field_simp [Y.x_ne (b j), matrix_linear_eq_lem_4026]
      have h := key _ (artin_galois_mem_lem_1040 (k := k) (b j) (E + 1))
      rwa [e] at h
    · exact h_step_hyp_260 hu

private lemma val_le_lem_52 (O : ValuationSubring K) {u v : K} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (h : u / v ∈ O) : O.valuation u ≤ O.valuation v := by
  have h1 := (O.valuation_le_one_iff _).2 h
  calc O.valuation u = O.valuation (u / v) * O.valuation v := by
        rw [← map_mul, div_mul_cancel₀ _ core_arithmetic_eq_lem_15176]
    _ ≤ 1 * O.valuation v := mul_le_mul_left h1 _
    _ = O.valuation v := one_mul _

private lemma artin_galois_exists_of_ideal_lem_2 (Y : ArtinGaloisNs80 k K) (F : ∀ b, Finset (Y.artin_galois_eq_lem_7100 b))
    (hF : ∀ b, Ideal.span (F b : Set (Y.artin_galois_eq_lem_7100 b)) = ⊤) (O : ValuationSubring K)
    (hO : ∀ a : k, algebraMap k K a ∈ O) : ∃ b, ∃ t ∈ F b, ∀ u ∈ matrixLinearDef_4 (Y.artin_galois_eq_lem_7100 b) t, u ∈ O := by
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  let O' : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have h_step_hyp_260 : Y.artin_galois_eq_lem_7100 c ≤ O' := by
    rw [ArtinGaloisNs80.artin_galois_eq_lem_7100, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show Y.x i / Y.x c ∈ O
    have hc0 : O.valuation (Y.x c) ≠ 0 := (Valuation.ne_zero_iff _).2 (Y.x_ne c)
    rw [← O.valuation_le_one_iff]
    calc O.valuation (Y.x i / Y.x c) = O.valuation (Y.x i) * (O.valuation (Y.x c))⁻¹ := by
          rw [map_div₀, div_eq_mul_inv]
      _ ≤ O.valuation (Y.x c) * (O.valuation (Y.x c))⁻¹ :=
          mul_le_mul_left (hc i (Finset.mem_univ _)) _
      _ = 1 := mul_inv_cancel₀ hc0
  have hunit : ∃ t ∈ F c, O.valuation (t : K) = 1 := by
    by_contra! hno
    let φ : Y.artin_galois_eq_lem_7100 c →+* O :=
      { toFun := fun u => ⟨u, h_step_hyp_260 u.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hle : Ideal.span (F c : Set (Y.artin_galois_eq_lem_7100 c)) ≤ (IsLocalRing.maximalIdeal O).comap φ := by
      rw [Ideal.span_le]
      intro t ht
      show φ t ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact lt_of_le_of_ne (O.valuation_le_one (φ t)) (hno t ht)
    rw [hF c] at hle
    have h1 : φ 1 ∈ IsLocalRing.maximalIdeal O := hle Submodule.mem_top
    rw [map_one] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨t, ht, core_arithmetic_eq_lem_15176⟩ := hunit
  refine ⟨c, t, ht, fun u hu => ?_⟩
  have hle : matrixLinearDef_4 (Y.artin_galois_eq_lem_7100 c) t ≤ O' := by
    rw [matrixLinearDef_4, Algebra.adjoin_le_iff]
    rintro _ (rfl | hv')
    · show (t : K)⁻¹ ∈ O
      rw [← O.valuation_le_one_iff, map_inv₀, core_arithmetic_eq_lem_15176, inv_one]
    · exact h_step_hyp_260 hv'
  exact hle hu

private lemma artin_galois_exists_lem_856 {ι : Type} [Fintype ι] (i₀ : ι) :
    ∃ (M : ℕ) (τ : ι ≃ Fin (M + 1)), τ i₀ = 0 := by
  have h : Fintype.card ι = Fintype.card ι - 1 + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i₀⟩)).symm
  let τ₀ : ι ≃ Fin (Fintype.card ι - 1 + 1) := (Fintype.equivFin ι).trans (finCongr h)
  exact ⟨_, τ₀.trans (Equiv.swap (τ₀ i₀) 0), by simp⟩

theorem ideal_abs_ne_zero_lem : IdealPrimeStruct20 := by
  intro k K _ _ _ Y P hP
  classical
  have htop : ∀ b, Ideal.span {s : Y.artin_galois_eq_lem_7100 b | (s : K) ≠ 0 ∧ P (matrixLinearDef_4 (Y.artin_galois_eq_lem_7100 b) s)} = ⊤ := by
    intro b
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
    obtain ⟨s, hs, hPs⟩ := hP b ⟨q, hq.isPrime⟩ hq
    refine hs (hle (Ideal.subset_span ⟨fun h0 => hs ?_, hPs⟩))
    rw [show s = 0 from Subtype.ext h0]
    exact q.zero_mem
  choose F h_step_hyp_11128 h_le_hyp_12194 using fun b => (Ideal.span_eq_top_iff_finite _).1 (htop b)
  choose deg IsPolyCoeffNatDegLePred6 using fun b (t : Y.artin_galois_eq_lem_7100 b) => artin_galois_exists_lem_66 Y b t.2
  set E := ∑ b, ∑ t ∈ F b, deg b t
  have h_step_hyp_35106 : ∀ b, ∀ t ∈ F b, deg b t ≤ E := fun b t ht =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht).trans
      (Finset.single_le_sum (f := fun b => ∑ t ∈ F b, deg b t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b))
  let J := Σ b, {t // t ∈ F b}
  let w := combinatorics_graph_eq_of_finrank_lem Y.x (E + 1) (fun j : J => j.1) fun j => (j.2.1 : K)
  have coeff_ne_zero_of_val_lem : ∀ j : J, (j.2.1 : K) ≠ 0 := fun j => (h_step_hyp_11128 j.1 j.2.2).1
  have h_eq_hyp_4880 : ∀ j : J,
      Algebra.adjoin k (range fun i => w i / w (Sum.inr j)) = matrixLinearDef_4 (Y.artin_galois_eq_lem_7100 j.1) j.2.1 :=
    fun j => artin_galois_eq_lem_8980 Y _ _ (fun j => IsPolyCoeffNatDegLePred6 _ _ _ (h_step_hyp_35106 _ _ j.2.2)) j (coeff_ne_zero_of_val_lem j)
  have hσ : ∀ j : J, w (Sum.inr j) ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ (Y.x_ne _)) (coeff_ne_zero_of_val_lem j)
  obtain ⟨M', τ, hτ⟩ := artin_galois_exists_lem_856 (ι := (Fin (E + 1) → Fin (Y.M + 1)) ⊕ J)
    (Sum.inl fun _ => 0)
  have h_mem_hyp_4058 : ∀ j, τ.symm (τ (Sum.inr j)) = Sum.inr j := fun j => τ.symm_apply_apply _
  refine ⟨M', Fintype.card J, w ∘ τ.symm, fun j => τ (Sum.inr ((Fintype.equivFin J).symm j)),
    ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, ← hτ, τ.symm_apply_apply]
    simp [w, combinatorics_graph_eq_of_finrank_lem, Y.x_zero]
  · have hrange : range (w ∘ τ.symm) = range w := EquivLike.range_comp w τ.symm
    rw [hrange, eq_top_iff, ← Y.adjoin_x]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨Sum.inl (Fin.cons i fun _ => 0), ?_⟩
    simp [w, combinatorics_graph_eq_of_finrank_lem, Fin.prod_univ_succ, Y.x_zero]
  · intro i O hO
    obtain ⟨b, t, ht, hsub⟩ := artin_galois_exists_of_ideal_lem_2 Y F h_le_hyp_12194 O hO
    refine ⟨Fintype.equivFin J ⟨b, t, ht⟩, ?_⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply, h_mem_hyp_4058]
    refine val_le_lem_52 O (hσ _) (hsub _ ?_)
    rw [← h_eq_hyp_4880 ⟨b, t, ht⟩]
    exact Algebra.subset_adjoin ⟨τ.symm i, rfl⟩
  · intro j
    simp only [Function.comp_apply, h_mem_hyp_4058]
    refine ⟨hσ _, ?_⟩
    have hr : polynomial_rings_eq_lem_4130 k (w ∘ τ.symm) (w (Sum.inr ((Fintype.equivFin J).symm j))) =
        Algebra.adjoin k (range fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) := by
      rw [polynomial_rings_eq_lem_4130]
      congr 1
      exact EquivLike.range_comp (fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) τ.symm
    rw [hr, h_eq_hyp_4880]
    exact (h_step_hyp_11128 _ ((Fintype.equivFin J).symm j).2.2).2

end Arithmetic2.MilnorWood.MatrixLinearNs110
