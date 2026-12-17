import Proofs.General.AuxLemmas534
import Proofs.General.Log17
import Proofs.General.AuxLemmas1215
import Proofs.NumberField.NumberFieldMvpolyFinrankDefs6

noncomputable section
namespace aux_sym_5167.AuxNs1827
open NumberField Module TopologicalSpace aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416 AuxNs4790
open aux_sym_5167.V.aux_sym_956 (AuxNs1037 numberFieldDerivationLinearMapDef)

theorem aux_lem_6966 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (le : e ≤ e') (h : aux_sym_388 e H) : aux_sym_388 e' H :=
  ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩

theorem mvpoly_lem_201 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | aux_sym_388 e H}.Finite := by
  classical
  have box : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have small {H : MvPolynomial σ ℤ} (hH : aux_sym_388 e H) (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
    by_cases hs : s ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans hH.2
    · rw [MvPolynomial.mem_support_iff, not_not] at hs
      simp [hs]
  have low {H : MvPolynomial σ ℤ} (hH : aux_sym_388 e H) {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i < e + 1 :=
    Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1))
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (box.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    refine abs_le.1 ?_
    rw [← Int.natCast_natAbs]
    exact_mod_cast small hH _
  · intro H hH H' h_step_47210 aux_sym_1626
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have h := congrFun aux_sym_1626 fun i => ⟨s i, hs.elim (low hH · i) (low h_step_47210 · i)⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

section
variable {k : Type} [Field k] {V : AuxNs4790 k}

theorem aeval_eq_lem_55 {F : Type} [Field F] [Algebra k F] (P : V.AuxStruct13 F) {σ : Type} (τ : σ → V.K)
    (hτ : ∀ j, AuxNs1037 P.pt (τ j)) (H : MvPolynomial σ ℤ) : AuxNs1037 P.pt (MvPolynomial.aeval τ H) ∧
      P.aux_sym_42 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.aux_sym_42 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ alg_hom_lem_211 _ _, ?_⟩
    rw [h, P.aux_lem_450]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.aux_lem_4782 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(aux_sym_5398 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.aux_lem_10141 hp.1 (hτ j), hp.2]
    exact ⟨(aux_sym_5398 P.pt).mul_mem hp.1 (hτ j), rfl⟩

theorem aux_lem_15118 (f : V.K) : IsOpen {x : V.X | AuxNs5534 x f} := isOpen_iff_forall_mem_open.2 fun x hx => by
  obtain ⟨U, hU, h⟩ := aux_mem_lem_2562 hx.2.1
  obtain ⟨U', hU', h'⟩ := aux_mem_lem_2562 hx.2.2
  exact ⟨U ∩ U', fun y hy => ⟨hx.1, h y hy.1, h' y hy.2⟩, U.isOpen.inter U'.isOpen, hU, hU'⟩

theorem aux_lem_414 (D : V.AuxNs84) : IsClosed D.aux_decl_382 :=
  ⟨isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨U, hU, h⟩ := D.locally x
    refine ⟨U ∩ {y | AuxNs5534 y (D.eqn x)}, fun y hy no => no ?_, U.isOpen.inter (aux_lem_15118 _), hU, not_not.1 hx⟩
    have unit := (h y hy.1).aux_decl_130.mul hy.2
    rwa [inv_div, div_mul_cancel₀ _ (D.aux_ne_zero_lem_859 x)] at unit⟩

theorem aux_lem_28314 {f : V.K} (h : f ≠ 0) : AuxNs5534 (genericPoint V.X) f :=
  ⟨h, aux_sym_8540 _, aux_sym_8540 _⟩

variable [NumberField k] {K D A : V.AuxNs84} {g : ℕ}

theorem aux_lem_22550 (atlas : auxDef_8338) (aux_sym_7269 : numberFieldDef_170) (dual : auxDef_13547) (rank : AuxNs6223)
    (form : numberFieldDerivationLinearMapDef) (hK : K.AuxNs3658) (hA : A.AuxNs6264) : ∃ g, Nonempty (AuxStruct29 K D A g) := by
  classical
  obtain ⟨m, σ, hσ⟩ := aux_sym_7269 k V A hA
  obtain ⟨q, s, 𝒜, nonempty, eqn⟩ := atlas k V (Fin 3) ![K, D, A]
  choose f hf using eqn
  obtain ⟨φ, hφ⟩ := AuxNs973.exists_of_number_field_lem rank dual form K hK 𝒜.τ 𝒜.independent
  choose sz aux_sym_2965 using (dual k V 𝒜.τ 𝒜.independent).1
  obtain ⟨b, hb⟩ := (Set.finite_range (sz ∘ Sum.elim (fun x : Fin (q + 1) × Fin s => 𝒜.t x.1 x.2)
    (Sum.elim (fun x : Fin 3 × Fin (q + 1) => f x.1 x.2) σ))).bddAbove
  have small {y : V.K} (le : sz y ≤ q + s + m + sz φ + b) : aux_sym_9536 (q + s + m + sz φ + b) 𝒜.τ y := by
    obtain ⟨H, ne, size, zero⟩ := aux_sym_2965 y
    exact ⟨H, ne, aux_lem_6966 le size, zero⟩
  have all (x) := small ((hb ⟨x, rfl⟩).trans (Nat.le_add_left b _))
  exact ⟨_, ⟨⟨q, s, 𝒜, φ, f 0, f 1, f 2, m, σ, nonempty, ⟨by omega, fun i j => all (.inl (i, j))⟩,
    ⟨hφ, small (by omega)⟩, fun i => ⟨⟨hf 0 i, all (.inr (.inl (0, i)))⟩, ⟨hf 1 i, all (.inr (.inl (1, i)))⟩,
      hf 2 i, all (.inr (.inl (2, i)))⟩, hσ, by omega, fun l => all (.inr (.inr l))⟩⟩⟩

theorem aux_lem_14282 (S : Finset (aux_sym_9762 k)) : ∃ R : ℕ+, (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) ∧
    Real.log (R : ℕ) = Real.log 2 + ∑ v ∈ S, v.aux_sym_4393 := by
  let p : aux_sym_9762 k → ℕ := Sum.elim (fun _ => 1) fun v => Ideal.absNorm v.maximalIdeal.asIdeal
  have pos (v : aux_sym_9762 k) : 0 < p v := by
    cases v with
    | inl _ => exact one_pos
    | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have all : 0 < ∏ v ∈ S, p v := Finset.prod_pos fun v _ => pos v
  refine ⟨⟨2 * ∏ v ∈ S, p v, by omega⟩, fun v aux_sym_6589 => ?_, ?_⟩
  · rw [PNat.mk_coe]
    cases v with
    | inl v =>
      change v _ ^ v.mult ≠ 1
      rw [InfinitePlace.map_natCast]
      exact (one_lt_pow₀ (Nat.one_lt_cast.2 (by omega)) InfinitePlace.mult_ne_zero).ne'
    | inr v =>
      obtain ⟨m, hm⟩ := (Finset.dvd_prod_of_mem p aux_sym_6589).mul_left 2
      refine ne_of_lt ?_
      change v _ < 1
      rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
        Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  · rw [PNat.mk_coe, Nat.cast_mul, Real.log_mul (by norm_num) (Nat.cast_ne_zero.2 all.ne'), Nat.cast_prod,
      Real.log_prod fun v _ => Nat.cast_ne_zero.2 (pos v).ne', Nat.cast_ofNat]
    refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
    cases v with
    | inl _ => simp [p, aux_sym_9762.aux_sym_4393]
    | inr _ => rfl

namespace AuxStruct29
variable (Δ : AuxStruct29 K D A g)

theorem aux_lem_288 (e : ℕ) : IsClosed (Δ.aux_decl_737 e) := by
  refine (((aux_lem_414 K).union (aux_lem_414 D)).union (aux_lem_414 A)).union
    ((IsClosed.union ?_ (aux_lem_15118 _).isClosed_compl).union ?_)
  · rw [Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun i => (Δ.atlas.U i).1.isOpen.isClosed_compl
  · convert ((mvpoly_lem_201 (Fin V.dim) e).subset (t := {H | H ≠ 0 ∧ aux_sym_388 e H}) fun _ h => h.2).isClosed_biUnion
      fun H _ => (aux_lem_15118 (MvPolynomial.aeval Δ.atlas.τ H)).isClosed_compl using 1
    ext x
    simp [and_assoc]

theorem aux_ne_lem (e : ℕ) : Δ.aux_decl_737 e ≠ Set.univ := fun all => by
  have mem : genericPoint V.X ∈ Δ.aux_decl_737 e := all ▸ Set.mem_univ _
  rcases mem with ((h | h) | h) | (⟨i, h⟩ | h) | ⟨H, ne, -, h⟩
  · exact h (aux_lem_28314 (K.aux_ne_zero_lem_859 _))
  · exact h (aux_lem_28314 (D.aux_ne_zero_lem_859 _))
  · exact h (aux_lem_28314 (A.aux_ne_zero_lem_859 _))
  · exact h (aux_mem_lem_2726 (Δ.nonempty i).choose_spec)
  · exact h (aux_lem_28314 Δ.sections.1.2.1)
  · refine h (aux_lem_28314 fun zero => ne ?_)
    have zero' : MvPolynomial.aeval Δ.atlas.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, zero]
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
      ((algebraicIndependent_iff.1 Δ.atlas.independent _ zero').trans (map_zero _).symm)

theorem mono {e e' : ℕ} (le : e ≤ e') : Δ.aux_decl_737 e ⊆ Δ.aux_decl_737 e' :=
  Set.union_subset_union_right _ (Set.union_subset_union_right _ fun _ ⟨H, ne, size, h⟩ =>
    ⟨H, ne, aux_lem_6966 le size, h⟩)

theorem aux_le_lem_4730 {F : Type} [Field F] [Algebra k F] {P : V.AuxStruct13 F} {e : ℕ} (off : P.pt ∉ Δ.aux_decl_737 e) :
    (∀ i, P.pt ∈ (Δ.atlas.U i).1) ∧ P.pt ∉ K.aux_decl_382 ∧ P.pt ∉ D.aux_decl_382 ∧ P.pt ∉ A.aux_decl_382 ∧
      AuxNs5534 P.pt (Δ.σ 0) ∧ ∀ e' ≤ e, ¬ aux_sym_6190 e' (P.aux_sym_42 ∘ Δ.atlas.τ) := by
  have all (i) : P.pt ∈ (Δ.atlas.U i).1 := by_contra fun h => off (.inr (.inl (.inl ⟨i, h⟩)))
  refine ⟨all, fun h => off (.inl (.inl (.inl h))), fun h => off (.inl (.inl (.inr h))), fun h => off (.inl (.inr h)),
    by_contra fun h => off (.inr (.inl (.inr h))), fun e' le ⟨H, ne, size, zero⟩ =>
      off (.inr (.inr ⟨H, ne, aux_lem_6966 le size, fun unit => P.aux_sym_6882.2 unit ?_⟩))⟩
  exact (aeval_eq_lem_55 P Δ.atlas.τ (fun l => (Δ.atlas.aux_sym_9165 0 _).2
    (Algebra.subset_adjoin (R := k) (Set.mem_range_self (Δ.atlas.base l))) P.pt (all 0)) H).2.trans zero

theorem aux_lem_4358 {G : ℕ → ℕ} (aux_sym_9131 : numberFieldNormDef G) (ε : ℝ) {h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602}
    (hK : K.numberFieldNormLogDef_8 h_step_55577) (hD : D.numberFieldNormLogDef_8 aux_sym_7133) (hA : A.numberFieldNormLogDef_8 aux_sym_966) :
    ∃ N, Δ.auxDef_8123 (G g) ε h_step_55577 aux_sym_7133 aux_sym_966 N := by
  obtain ⟨aux_sym_6374, aux_sym_2718⟩ := aux_lem_15632 k V _ _ Δ.atlas K Δ.κ h_step_55577 (aux_decl_18 (G g)) hK fun i => (Δ.equations i).1.1
  obtain ⟨aux_sym_3402, aux_sym_4757⟩ := aux_lem_15632 k V _ _ Δ.atlas D Δ.h aux_sym_7133 (aux_decl_18 (G g)) hD fun i => (Δ.equations i).2.1.1
  obtain ⟨aux_sym_7888, aux_sym_7235⟩ := aux_lem_15632 k V _ _ Δ.atlas A Δ.a aux_sym_966 (aux_decl_18 (G g)) hA fun i => (Δ.equations i).2.2.1
  obtain ⟨M, hM⟩ := AuxNs973.number_field_finrank_le_lem_6 aux_lem_18416 (aux_lem_24193 aux_lem_18416) Δ.atlas A
    Δ.a (fun i => (Δ.equations i).2.2.1) Δ.m (Δ.σ 0) (Δ.sections.1.2.2.1 0) (aux_decl_18 (G g))
  refine ⟨aux_sym_6374 * (aux_sym_3402 * (aux_sym_7888 * (aux_sym_7888 * (M * M)))), aux_sym_2718 _, mul_left_comm aux_sym_3402 aux_sym_6374 _ ▸ aux_sym_4757 _, ?_, fun _ F _ _ _ P off => ?_⟩
  · rw [mul_left_comm aux_sym_3402, mul_left_comm aux_sym_6374]
    exact aux_sym_7235 _
  obtain ⟨all, -, -, h_step_18242, unit, aux_sym_7162⟩ := Δ.aux_le_lem_4730 off
  have small := (aux_sym_9131 g k V _ _ Δ.atlas Δ.size F P all).resolve_left (aux_sym_7162 _ le_rfl)
  choose c hc using AuxNs973.aux_sym_4372 Δ.atlas P ⟨0, all 0⟩
  obtain ⟨finite, low⟩ := hM F P c (fun w => all _) h_step_18242 unit fun w => small w _ (hc w)
  have aux_sym_3679 := (abs_le.1 (AuxNs973.finrank_log_le_of_number_field_lem_29 aux_lem_18416 aux_sym_7888 (aux_sym_966 F P) _ finite fun w => by
    rw [sub_neg_eq_add]
    simpa only [mul_one] using aux_sym_7235 1 F P w (c w) (all _) h_step_18242 (small w _ (hc w))).2).1
  have nonneg (N : ℕ+) : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  have mul (N N' : ℕ+) : Real.log ((N * N' : ℕ+) : ℕ) = Real.log (N : ℕ) + Real.log (N' : ℕ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N.ne_zero) (Nat.cast_ne_zero.2 N'.ne_zero)]
  have pos : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have one : (1 : ℝ) ≤ Δ.m := Nat.one_le_cast.2 Δ.sections.1.1
  generalize ∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (Δ.a (c w)))) = x at low aux_sym_3679
  have aux_sym_10273 : -(2 * finrank ℚ F * Real.log (M : ℕ)) ≤ x := by
    rcases le_total 0 x with h | h
    · exact (neg_nonpos.2 (mul_nonneg (by positivity) (nonneg M))).trans h
    · exact low.trans (mul_le_of_one_le_left h one)
  unfold AuxNs5602.aux_decl_136
  rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank, le_div_iff₀ pos, mul, mul, mul, mul, mul]
  nlinarith [mul_nonneg (nonneg aux_sym_6374) pos.le, mul_nonneg (nonneg aux_sym_3402) pos.le]

theorem aux_lem_31217 {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (bound : numberFieldFinrankNormDef_7 G e err)
    (hD : D.algHomDef_115) {ε : ℝ} (pos : 0 < ε) {h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602} {N : ℕ+}
    (hN : Δ.auxDef_8123 (G g) ε h_step_55577 aux_sym_7133 aux_sym_966 N) (S : Finset (aux_sym_9762 k)) {F : Type} [Field F] [NumberField F] [Algebra k F]
    {P : V.AuxStruct13 F} {B : ℕ} (off : P.pt ∉ Δ.aux_decl_737 (max (G g) B)) {X Y : ℝ} (last : X + weilTerm_2 S ε N ≤ Y)
    (le : ∀ j ≤ ⌊ε⁻¹⌋₊, e g j (finrank ℚ F) ≤ B ∧
      err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ finrank ℚ F * X) : numberFieldFinrankFinsetDef_23 h_step_55577 aux_sym_7133 aux_sym_966 S ε P Y := by
  obtain ⟨all, h_step_26034, h_step_42839, h_step_18242, -, aux_sym_7162⟩ := Δ.aux_le_lem_4730 off
  obtain ⟨R, unit, hR⟩ := aux_lem_14282 S
  have nonneg : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  obtain ⟨j, hj, aux_sym_2102⟩ : ∃ j ≤ ⌊ε⁻¹⌋₊, 1 / ((j : ℝ) + 1) * (aux_sym_966.aux_decl_136 P / finrank ℚ k) ≤
      ε * (aux_sym_966.aux_decl_136 P / finrank ℚ k) + ε * Real.log (N : ℕ) := by
    have low := fun h => hN.2.2.2 h F P fun mem => off (Δ.mono (le_max_left _ _) mem)
    generalize aux_sym_966.aux_decl_136 P / finrank ℚ k = x at low ⊢
    rcases le_total 0 x with h | h
    · refine ⟨_, le_rfl, (mul_le_mul_of_nonneg_right ?_ h).trans (le_add_of_nonneg_right (by positivity))⟩
      rw [one_div]
      exact inv_le_of_inv_le₀ pos (Nat.lt_floor_add_one _).le
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Nat.cast_zero, zero_add, div_one, one_mul]
      rcases le_or_gt ε 1 with h₁ | h₁
      · nlinarith [mul_nonneg pos.le nonneg]
      · nlinarith [low h₁]
  have main := ((bound g j k V _ _ Δ.atlas K D A Δ.φ Δ.κ Δ.h Δ.a Δ.m Δ.σ Δ.size Δ.form.1 Δ.form.2
    (fun i => (Δ.equations i).1) hD (fun i => (Δ.equations i).2.1) Δ.sections.1 Δ.sections.2.1 Δ.sections.2.2
    (fun i => (Δ.equations i).2.2) F P all h_step_26034 h_step_42839 h_step_18242).resolve_left
      (aux_sym_7162 _ (le_max_left _ _))).resolve_left (aux_sym_7162 _ ((le j hj).1.trans (le_max_right _ _)))
    h_step_55577 aux_sym_7133 aux_sym_966 S N R hN.1 hN.2.1 hN.2.2.1 unit
  have n : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
  have f : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have small : err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F / finrank ℚ k ≤ X := by
    rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank,
      div_le_iff₀' (Nat.cast_pos.2 finrank_pos)]
    exact (le j hj).2
  have main' := div_le_div_of_nonneg_right main n.le
  rw [add_div, add_div, add_div, add_div, mul_div_assoc, mul_div_cancel_left₀ _ n.ne', hR] at main'
  unfold weilTerm_2 at last
  unfold numberFieldFinrankFinsetDef_23
  linarith
end AuxStruct29

theorem le_of_finset_lem_20 (S : Finset (aux_sym_9762 k)) {ε : ℝ} (pos : 0 < ε) (N : ℕ+) : 0 ≤ weilTerm_2 S ε N :=
  add_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (mul_nonneg two_pos.le
    (add_nonneg (Real.log_nonneg one_le_two) (Finset.sum_nonneg fun v _ => ((aux_lem_18416 k).2.1 v 1 1).2.2.1)))
end

theorem log_le_lem_58 {d x c : ℝ} (B : ℕ) (one : 1 ≤ d) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    B * ((1 + Real.log d) ^ B + x) + c ≤ 2 ^ B * (B + c) * Real.log (2 * d) ^ B * (1 + x) := by
  have nonneg := Real.log_nonneg one
  have base : 1 + Real.log d ≤ 2 * Real.log (2 * d) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_two_gt_d9]
  have le : (1 + Real.log d) ^ B ≤ (2 * Real.log (2 * d)) ^ B := pow_le_pow_left₀ (by positivity) base B
  have aux_sym_7269 : 1 ≤ (2 * Real.log (2 * d)) ^ B := (one_le_pow₀ (by linarith)).trans le
  rw [mul_right_comm (2 ^ B), ← mul_pow]
  generalize (2 * Real.log (2 * d)) ^ B = y at le aux_sym_7269
  generalize (1 + Real.log d) ^ B = u at le
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  nlinarith [mul_le_mul_of_nonneg_left le hB, mul_nonneg (sub_nonneg.2 aux_sym_7269) hc,
    mul_nonneg (sub_nonneg.2 aux_sym_7269) (mul_nonneg hB hx), mul_nonneg (zero_le_one.trans aux_sym_7269) (mul_nonneg hc hx)]

theorem of_log_lem_34 (atlas : auxDef_8338) (aux_sym_7269 : numberFieldDef_170) (dual : auxDef_13547) (rank : AuxNs6223)
    (form : numberFieldDerivationLinearMapDef) {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (mono : ∀ b b' j j', b ≤ b' → j ≤ j' → T b j ≤ T b' j') (aux_sym_9131 : numberFieldNormDef G)
    (aux_sym_8652 : numberFieldFinrankNormDef_7 G (fun g j d => T (g + d) j) fun g j d L => L + T (g + d) j)
    (all : numberFieldFinrankNormDef_7 G (fun g j _ => T g j) fun g j d L => T g j * (d * (1 + Real.log d) ^ T g j + L)) :
    numberFieldFinrankLogDef_48 G T := by
  intro k _ _ V K D A hK hD hA
  refine ⟨aux_lem_22550 atlas aux_sym_7269 dual rank form hK hA, fun g Δ => ⟨fun e => ⟨Δ.aux_lem_288 e, Δ.aux_ne_lem e⟩,
    fun ε pos h_step_55577 aux_sym_7133 aux_sym_966 => ⟨Δ.aux_lem_4358 aux_sym_9131 ε, fun N hN S F _ _ _ P B off => ?_⟩⟩⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have L : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have root : finrank ℚ F * logRoot_2 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  refine ⟨fun r hr hB => Δ.aux_lem_31217 aux_sym_8652 hD pos hN S off (add_assoc _ _ _).le fun j hj => ?_, fun hB =>
    Δ.aux_lem_31217 all hD pos hN S off (log_le_lem_58 B one (div_nonneg L (by positivity)) (le_of_finset_lem_20 S pos N))
      fun j hj => ?_⟩
  · have le : T (g + finrank ℚ F) j ≤ B := hB ▸ mono _ _ _ _ (Nat.add_le_add_left (by
      rw [← finrank_mul_finrank ℚ k F, mul_comm]
      exact Nat.mul_le_mul_right _ hr) g) hj
    refine ⟨le, ?_⟩
    rw [mul_add, root]
    exact add_le_add le_rfl ((Nat.cast_le.2 le).trans (le_mul_of_one_le_left (Nat.cast_nonneg B) one))
  · have le : T g j ≤ B := hB ▸ mono _ _ _ _ le_rfl hj
    refine ⟨le, ?_⟩
    have base : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_nonneg one)
    rw [mul_left_comm, mul_add (finrank ℚ F : ℝ), root]
    exact mul_le_mul (Nat.cast_le.2 le) (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base le)
      (by positivity)) le_rfl) (by positivity) (Nat.cast_nonneg B)

theorem aux_lem_17189 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (h : numberFieldFinrankLogDef_48 G T) : numberFieldFinrankLogDef_118 := by
  intro k _ _ V K D A hK hD hA ε pos
  obtain ⟨⟨g, ⟨Δ⟩⟩, h⟩ := h k V K D A hK hD hA
  obtain ⟨closed, h⟩ := h g Δ
  have ne (e) : (⟨_, (closed e).1⟩ : Closeds V.X) ≠ ⊤ := fun top => (closed e).2 (congrArg Closeds.carrier top)
  refine ⟨fun r => ⟨_, ne (max (G g) (T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S h_step_55577 aux_sym_7133 aux_sym_966 wK aux_sym_1715 h_step_20475 => ?_⟩, _, T g ⌊ε⁻¹⌋₊, ne (max (G g) (T g ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S h_step_55577 aux_sym_7133 aux_sym_966 wK aux_sym_1715 h_step_20475 => ?_⟩
  all_goals obtain ⟨N, hN⟩ := (h ε pos h_step_55577 aux_sym_7133 aux_sym_966).1 wK aux_sym_1715 h_step_20475
  · exact ⟨_, fun F _ _ _ hr P off => ((h ε pos h_step_55577 aux_sym_7133 aux_sym_966).2 N hN S F P _ off).1 r hr rfl⟩
  · exact ⟨_, fun F _ _ _ P off => ((h ε pos h_step_55577 aux_sym_7133 aux_sym_966).2 N hN S F P _ off).2 rfl⟩

open aux_sym_5167.V.AuxNs1303

theorem aux_le_lem_8920 (b b' j j' : ℕ) (hb : b ≤ b') (hj : j ≤ j') : auxDef_7953 b j ≤ auxDef_7953 b' j' := by
  have aux_sym_8097 (h : ℕ) {x y : ℕ} (le : x ≤ y) : aux_sym_4157.aux_sym_8097 h x ≤ aux_sym_4157.aux_sym_8097 h y := by
    induction h with
    | zero => exact le
    | succ h ih => exact Nat.pow_le_pow_right two_pos ih
  exact aux_sym_8097 3 ((Nat.pow_le_pow_left (Nat.add_le_add_right hj 2) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 5)))))

open aux_sym_5167.V.aux_sym_956 in
theorem vojtaExplicitInternal : numberFieldFinrankLogDef_48 auxDef_5271 auxDef_7953 :=
  have atlas := aux_lem_30751 aux_lem_31357 aux_lem_5717 aux_lem_1298
    (aux_lem_17030 aux_lem_1298)
  of_log_lem_34 atlas (aux_lem_12052 (aux_lem_28726 aux_lem_22910 aux_lem_27986) atlas
    aux_lem_13822.dual aux_lem_29158) aux_lem_13822.dual aux_lem_21100 aux_lem_2308 aux_le_lem_8920
    aux_lem_10129.2 aux_lem_19518 log_lem_46

theorem vojtaBothDegreesInternal : numberFieldFinrankLogDef_118 := aux_lem_17189 vojtaExplicitInternal

end aux_sym_5167.AuxNs1827
