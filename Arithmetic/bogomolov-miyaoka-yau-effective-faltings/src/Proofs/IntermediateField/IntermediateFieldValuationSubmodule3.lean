import Proofs.General.AuxLemmas941

noncomputable section

open Set

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

open aux_sym_5167.V.aux_sym_956
open AuxNs5459 (AuxNs4911)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Products

variable (k) {m : ℕ} (x : Fin m → K)

private def aux_sym_10970 (E : ℕ) : Submodule k K :=
  Submodule.span k (range fun f : Fin E → Fin m => ∏ l, x (f l))

private def aux_sym_313 (E : ℕ) {J : Type} (b : J → Fin m) (t : J → K) : (Fin E → Fin m) ⊕ J → K :=
  Sum.elim (fun f => ∏ l, x (f l)) fun j => x (b j) ^ E * t j

variable {k x}

private lemma prod_mem_lem_24 {E : ℕ} (f : Fin E → Fin m) : ∏ l, x (f l) ∈ aux_sym_10970 k x E :=
  Submodule.subset_span ⟨f, rfl⟩

private lemma aux_mem_lem_2595 {E F : ℕ} {u v : K} (hu : u ∈ aux_sym_10970 k x E)
    (aux_sym_6589 : v ∈ aux_sym_10970 k x F) : u * v ∈ aux_sym_10970 k x (E + F) := by
  have h := Submodule.mul_mem_mul hu aux_sym_6589
  rw [aux_sym_10970, aux_sym_10970, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
  exact ⟨Fin.append f g, by simp [Fin.prod_univ_add]⟩

private lemma aux_mem_lem_2067 (i : Fin m) (E : ℕ) : x i ^ E ∈ aux_sym_10970 k x E := by
  simpa using prod_mem_lem_24 (k := k) (x := x) (fun _ : Fin E => i)

private lemma aux_mem_lem_1518 : (1 : K) ∈ aux_sym_10970 k x 0 := by
  simpa using prod_mem_lem_24 (k := k) (x := x) (Fin.elim0 : Fin 0 → Fin m)

private lemma aux_mem_lem_272 {i : Fin m} {t : K} {e E : ℕ}
    (h : x i ^ e * t ∈ aux_sym_10970 k x e) (hle : e ≤ E) : x i ^ E * t ∈ aux_sym_10970 k x E := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  have := aux_mem_lem_2595 (aux_mem_lem_2067 (k := k) (x := x) i c) h
  rwa [← mul_assoc, ← pow_add, add_comm c e] at this

end Products

private lemma aux_le_lem_669 (Y : AuxNs400 k K) (b : Fin (Y.M + 1)) {t : K}
    (ht : t ∈ Y.aux_sym_7565 b) : ∃ e, ∀ E, e ≤ E → Y.x b ^ E * t ∈ aux_sym_10970 k Y.x E := by
  suffices ∃ e, Y.x b ^ e * t ∈ aux_sym_10970 k Y.x e from
    this.imp fun e he E hE => aux_mem_lem_272 he hE
  rw [AuxNs400.aux_sym_7565] at ht
  induction ht using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    refine ⟨1, ?_⟩
    have h : Y.x b ^ 1 * (Y.x i / Y.x b) = Y.x i ^ 1 := by field_simp [Y.x_ne b]
    rw [h]
    exact aux_mem_lem_2067 i 1
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r aux_mem_lem_1518
  | add u v _ _ hu aux_sym_6589 =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', aux_sym_7719⟩ := aux_sym_6589
    refine ⟨e + e', ?_⟩
    rw [mul_add]
    exact add_mem (aux_mem_lem_272 he (Nat.le_add_right _ _))
      (aux_mem_lem_272 aux_sym_7719 (Nat.le_add_left _ _))
  | mul u v _ _ hu aux_sym_6589 =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', aux_sym_7719⟩ := aux_sym_6589
    refine ⟨e + e', ?_⟩
    convert aux_mem_lem_2595 he aux_sym_7719 using 1
    ring

private lemma aux_mem_lem_1704 (Y : AuxNs400 k K) (c : Fin (Y.M + 1)) {E : ℕ} {v : K}
    (aux_sym_6589 : v ∈ aux_sym_10970 k Y.x E) : v / Y.x c ^ E ∈ Y.aux_sym_7565 c := by
  induction aux_sym_6589 using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, rfl⟩ := hu
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => Algebra.subset_adjoin ⟨f l, rfl⟩
  | zero => simp
  | add u v _ _ hu aux_sym_6589 => rw [add_div]; exact add_mem hu aux_sym_6589
  | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r

private lemma le_of_subalgebra_lem_3 (A : Subalgebra k K) (s : K) : A ≤ aux_decl_45 A s :=
  fun _ h => Algebra.subset_adjoin (mem_insert_of_mem _ h)

private lemma aux_mem_lem_1120 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ aux_decl_45 A s :=
  Algebra.subset_adjoin (mem_insert _ _)

private lemma aux_lem_28294 (Y : AuxNs400 k K) {E : ℕ} {J : Type} (b : J → Fin (Y.M + 1))
    (t : J → K) (aux_sym_8921 : ∀ j, Y.x (b j) ^ E * t j ∈ aux_sym_10970 k Y.x E) (j : J) (aux_sym_3332 : t j ≠ 0) :
    Algebra.adjoin k (range fun i => aux_sym_313 Y.x (E + 1) b t i / aux_sym_313 Y.x (E + 1) b t (Sum.inr j)) =
      aux_decl_45 (Y.aux_sym_7565 (b j)) (t j) := by
  set σ := aux_sym_313 Y.x (E + 1) b t (Sum.inr j)
  have hσ : σ = Y.x (b j) ^ (E + 1) * t j := rfl
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have key : ∀ v ∈ aux_sym_10970 k Y.x (E + 1), v / σ ∈ aux_decl_45 (Y.aux_sym_7565 (b j)) (t j) := by
      intro v aux_sym_6589
      rw [hσ, div_mul_eq_div_div, div_eq_mul_inv (v / _)]
      exact mul_mem (le_of_subalgebra_lem_3 _ _ (aux_mem_lem_1704 Y (b j) aux_sym_6589)) (aux_mem_lem_1120 _ _)
    rcases i with f | j'
    · exact key _ (prod_mem_lem_24 _)
    · exact key _ (aux_mem_lem_272 (aux_sym_8921 j') (Nat.le_succ E))
  · set R := Algebra.adjoin k (range fun i => aux_sym_313 Y.x (E + 1) b t i / σ)
    have key : ∀ v ∈ aux_sym_10970 k Y.x (E + 1), v / σ ∈ R := by
      intro v aux_sym_6589
      induction aux_sym_6589 using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨f, rfl⟩ := hu
        exact Algebra.subset_adjoin ⟨Sum.inl f, rfl⟩
      | zero => simp
      | add u v _ _ hu aux_sym_6589 => rw [add_div]; exact add_mem hu aux_sym_6589
      | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r
    have h_step_206 : Y.aux_sym_7565 (b j) ≤ R := by
      rw [AuxNs400.aux_sym_7565, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h := key _ (add_comm E 1 ▸ aux_mem_lem_2595 (aux_mem_lem_2067 (k := k) i 1) (aux_sym_8921 j))
      have e : Y.x i ^ 1 * (Y.x (b j) ^ E * t j) / σ = Y.x i / Y.x (b j) := by
        rw [hσ]
        field_simp [Y.x_ne (b j), aux_sym_3332]
        ring
      rwa [e] at h
    rw [aux_decl_45, Algebra.adjoin_le_iff]
    rintro _ (rfl | hu)
    · have e : Y.x (b j) ^ (E + 1) / σ = (t j)⁻¹ := by
        rw [hσ]
        field_simp [Y.x_ne (b j), aux_sym_3332]
      have h := key _ (aux_mem_lem_2067 (k := k) (b j) (E + 1))
      rwa [e] at h
    · exact h_step_206 hu

private lemma aux_le_lem_2476 (O : ValuationSubring K) {u v : K} (aux_sym_6589 : v ≠ 0)
    (h : u / v ∈ O) : O.valuation u ≤ O.valuation v := by
  have h1 := (O.valuation_le_one_iff _).2 h
  calc O.valuation u = O.valuation (u / v) * O.valuation v := by
        rw [← map_mul, div_mul_cancel₀ _ aux_sym_6589]
    _ ≤ 1 * O.valuation v := mul_le_mul_left h1 _
    _ = O.valuation v := one_mul _

private lemma mem_of_ideal_alg_hom_lem_3 (Y : AuxNs400 k K) (F : ∀ b, Finset (Y.aux_sym_7565 b))
    (hF : ∀ b, Ideal.span (F b : Set (Y.aux_sym_7565 b)) = ⊤) (O : ValuationSubring K)
    (hO : ∀ a : k, algebraMap k K a ∈ O) : ∃ b, ∃ t ∈ F b, ∀ u ∈ aux_decl_45 (Y.aux_sym_7565 b) t, u ∈ O := by
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  let O' : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have h_step_206 : Y.aux_sym_7565 c ≤ O' := by
    rw [AuxNs400.aux_sym_7565, Algebra.adjoin_le_iff]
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
    let φ : Y.aux_sym_7565 c →+* O :=
      { toFun := fun u => ⟨u, h_step_206 u.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hle : Ideal.span (F c : Set (Y.aux_sym_7565 c)) ≤ (IsLocalRing.maximalIdeal O).comap φ := by
      rw [Ideal.span_le]
      intro t ht
      show φ t ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact lt_of_le_of_ne (O.valuation_le_one (φ t)) (hno t ht)
    rw [hF c] at hle
    have h1 : φ 1 ∈ IsLocalRing.maximalIdeal O := hle Submodule.mem_top
    rw [map_one] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨t, ht, aux_sym_6589⟩ := hunit
  refine ⟨c, t, ht, fun u hu => ?_⟩
  have hle : aux_decl_45 (Y.aux_sym_7565 c) t ≤ O' := by
    rw [aux_decl_45, Algebra.adjoin_le_iff]
    rintro _ (rfl | hv')
    · show (t : K)⁻¹ ∈ O
      rw [← O.valuation_le_one_iff, map_inv₀, aux_sym_6589, inv_one]
    · exact h_step_206 hv'
  exact hle hu

private lemma aux_eq_zero_lem_1799 {ι : Type} [Fintype ι] (i₀ : ι) :
    ∃ (M : ℕ) (τ : ι ≃ Fin (M + 1)), τ i₀ = 0 := by
  have h : Fintype.card ι = Fintype.card ι - 1 + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i₀⟩)).symm
  let τ₀ : ι ≃ Fin (Fintype.card ι - 1 + 1) := (Fintype.equivFin ι).trans (finCongr h)
  exact ⟨_, τ₀.trans (Equiv.swap (τ₀ i₀) 0), by simp⟩

theorem aux_lem_22780 : intermediateFieldSubalgebraDef_2 := by
  intro k K _ _ _ Y P hP
  classical
  have htop : ∀ b, Ideal.span {s : Y.aux_sym_7565 b | (s : K) ≠ 0 ∧ P (aux_decl_45 (Y.aux_sym_7565 b) s)} = ⊤ := by
    intro b
    by_contra aux_sym_8036
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
    obtain ⟨s, hs, hPs⟩ := hP b ⟨q, hq.isPrime⟩ hq
    refine hs (hle (Ideal.subset_span ⟨fun h0 => hs ?_, hPs⟩))
    rw [show s = 0 from Subtype.ext h0]
    exact q.zero_mem
  choose F h_step_9772 h_step_43801 using fun b => (Ideal.span_eq_top_iff_finite _).1 (htop b)
  choose deg aux_sym_8921 using fun b (t : Y.aux_sym_7565 b) => aux_le_lem_669 Y b t.2
  set E := ∑ b, ∑ t ∈ F b, deg b t
  have h_step_30953 : ∀ b, ∀ t ∈ F b, deg b t ≤ E := fun b t ht =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht).trans
      (Finset.single_le_sum (f := fun b => ∑ t ∈ F b, deg b t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b))
  let J := Σ b, {t // t ∈ F b}
  let w := aux_sym_313 Y.x (E + 1) (fun j : J => j.1) fun j => (j.2.1 : K)
  have aux_sym_8036 : ∀ j : J, (j.2.1 : K) ≠ 0 := fun j => (h_step_9772 j.1 j.2.2).1
  have h_step_28292 : ∀ j : J,
      Algebra.adjoin k (range fun i => w i / w (Sum.inr j)) = aux_decl_45 (Y.aux_sym_7565 j.1) j.2.1 :=
    fun j => aux_lem_28294 Y _ _ (fun j => aux_sym_8921 _ _ _ (h_step_30953 _ _ j.2.2)) j (aux_sym_8036 j)
  have hσ : ∀ j : J, w (Sum.inr j) ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ (Y.x_ne _)) (aux_sym_8036 j)
  obtain ⟨M', τ, hτ⟩ := aux_eq_zero_lem_1799 (ι := (Fin (E + 1) → Fin (Y.M + 1)) ⊕ J)
    (Sum.inl fun _ => 0)
  have h_step_52148 : ∀ j, τ.symm (τ (Sum.inr j)) = Sum.inr j := fun j => τ.symm_apply_apply _
  refine ⟨M', Fintype.card J, w ∘ τ.symm, fun j => τ (Sum.inr ((Fintype.equivFin J).symm j)),
    ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, ← hτ, τ.symm_apply_apply]
    simp [w, aux_sym_313, Y.x_zero]
  · have hrange : range (w ∘ τ.symm) = range w := EquivLike.range_comp w τ.symm
    rw [hrange, eq_top_iff, ← Y.intermediate_field_fld_3]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨Sum.inl (Fin.cons i fun _ => 0), ?_⟩
    simp [w, aux_sym_313, Fin.prod_univ_succ, Y.x_zero]
  · intro i O hO
    obtain ⟨b, t, ht, hsub⟩ := mem_of_ideal_alg_hom_lem_3 Y F h_step_43801 O hO
    refine ⟨Fintype.equivFin J ⟨b, t, ht⟩, ?_⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply, h_step_52148]
    refine aux_le_lem_2476 O (hσ _) (hsub _ ?_)
    rw [← h_step_28292 ⟨b, t, ht⟩]
    exact Algebra.subset_adjoin ⟨τ.symm i, rfl⟩
  · intro j
    simp only [Function.comp_apply, h_step_52148]
    refine ⟨hσ _, ?_⟩
    have hr : aux_sym_6290 k (w ∘ τ.symm) (w (Sum.inr ((Fintype.equivFin J).symm j))) =
        Algebra.adjoin k (range fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) := by
      rw [aux_sym_6290]
      congr 1
      exact EquivLike.range_comp (fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) τ.symm
    rw [hr, h_step_28292]
    exact (h_step_9772 _ ((Fintype.equivFin J).symm j).2.2).2

end aux_sym_5167.aux_sym_7962.aux_sym_279
