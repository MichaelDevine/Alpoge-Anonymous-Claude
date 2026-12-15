module
public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset

variable {n : ℕ}

private theorem polynomial_rings_eq_lem_1524 (a b : Fin (n + 1) → ℤ) :
    #(Icc a b) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  simp only [Pi.card_Icc, Fin.prod_univ_succ, Fin.tail]

open Classical in
private theorem abs_sum_le_lem_192 (a b : Fin (n + 1) → ℤ) (P : ℤ → (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | P (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | P t y} := by
  calc #{x ∈ Icc a b | P (x 0) (Fin.tail x)}
      ≤ #((Icc (Fin.tail a) (Fin.tail b)).biUnion fun y =>
          ({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hP⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_Icc]
          exact ⟨fun i => hax i.succ, fun i => hxb i.succ⟩
        · rw [mem_image]
          refine ⟨x 0, ?_, Fin.cons_self_tail x⟩
          rw [mem_filter, mem_Icc]
          exact ⟨⟨hax 0, hxb 0⟩, hP⟩
    _ ≤ ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #(({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ _ := sum_le_sum fun y _ => card_image_le

open Classical in
private theorem abs_le_lem_1348 (a b : Fin (n + 1) → ℤ) (Q : (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | Q (Fin.tail x)} ≤
      #(Icc (a 0) (b 0)) * #{y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y} := by
  calc #{x ∈ Icc a b | Q (Fin.tail x)}
      ≤ #(({y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}).biUnion fun y =>
          (Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hQ⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_filter, mem_Icc]
          exact ⟨⟨fun i => hax i.succ, fun i => hxb i.succ⟩, hQ⟩
        · rw [mem_image]
          exact ⟨x 0, mem_Icc.2 ⟨hax 0, hxb 0⟩, Fin.cons_self_tail x⟩
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y},
          #((Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}, #(Icc (a 0) (b 0)) :=
        sum_le_sum fun y _ => card_image_le
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
private theorem abs_le_lem_858 {α : Type*} (s : Finset α) (P P₁ P₂ P₃ P₄ : α → Prop)
    (h : ∀ x ∈ s, P x → ((P₁ x ∨ P₂ x) ∨ P₃ x) ∨ P₄ x) :
    #{x ∈ s | P x} ≤ #{x ∈ s | P₁ x} + #{x ∈ s | P₂ x} + #{x ∈ s | P₃ x} + #{x ∈ s | P₄ x} := by
  calc #{x ∈ s | P x}
      ≤ #({x ∈ s | P₁ x} ∪ {x ∈ s | P₂ x} ∪ {x ∈ s | P₃ x} ∪ {x ∈ s | P₄ x}) := by
        apply card_le_card
        intro x hx
        rw [mem_filter] at hx
        simp only [mem_union, mem_filter]
        rcases h x hx.1 hx.2 with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl ⟨hx.1, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hx.1, h⟩))
        · exact Or.inl (Or.inr ⟨hx.1, h⟩)
        · exact Or.inr ⟨hx.1, h⟩
    _ ≤ _ := by
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact card_union_le _ _

private theorem mvpoly_poly_supp_le_lem_78 (P : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X)
    (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |(MvPolynomial.eval y P : ℝ)| ≤
      (∑ m ∈ P.support, |(P.coeff m : ℝ)|) * X ^ P.totalDegree := by
  rw [MvPolynomial.eval_eq', sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul]
  gcongr
  rw [abs_prod]
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i := by
        gcongr with i
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ ∑ i, m i := by rw [prod_pow_eq_pow_sum]
    _ ≤ X ^ P.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private theorem card_supp_le_of_mvpoly_poly_lem_30 (P : MvPolynomial (Fin n) ℤ) {e : ℕ} (hP : P.totalDegree ≤ e) :
    #P.support ≤ (e + 1) ^ n := by
  classical
  have hsub : P.support ⊆ (Fintype.piFinset fun _ : Fin n => range (e + 1)).image
      (Finsupp.equivFunOnFinite.symm) := by
    intro m hm
    rw [mem_image]
    refine ⟨⇑m, ?_, Finsupp.equivFunOnFinite_symm_coe m⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    have h1 := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    have h2 : m i ≤ ∑ j, m j := single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)
    omega
  calc #P.support ≤ #((Fintype.piFinset fun _ : Fin n => range (e + 1)).image
        (Finsupp.equivFunOnFinite.symm)) := card_le_card hsub
    _ ≤ #(Fintype.piFinset fun _ : Fin n => range (e + 1)) := card_image_le
    _ = (e + 1) ^ n := by simp [Fintype.card_piFinset]

private theorem mvpoly_poly_abs_le_lem_10 (P : MvPolynomial (Fin n) ℤ) {e K : ℕ} (hP : CoreArithmeticNs3446 e K P)
    (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |(MvPolynomial.eval y P : ℝ)| ≤ ((e : ℝ) + 1) ^ n * K * X ^ e := by
  refine (mvpoly_poly_supp_le_lem_78 P y hX hy).trans ?_
  have hsum : ∑ m ∈ P.support, |(P.coeff m : ℝ)| ≤ #P.support * (K : ℝ) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun m _ => ?_
    exact_mod_cast hP.2 m
  have hcard : (#P.support : ℝ) ≤ ((e : ℝ) + 1) ^ n := by
    exact_mod_cast card_supp_le_of_mvpoly_poly_lem_30 P hP.1
  calc (∑ m ∈ P.support, |(P.coeff m : ℝ)|) * X ^ P.totalDegree
      ≤ (#P.support * (K : ℝ)) * X ^ e :=
        mul_le_mul hsum (pow_le_pow_right₀ hX hP.1) (by positivity) (by positivity)
    _ ≤ ((e : ℝ) + 1) ^ n * K * X ^ e := by gcongr

private theorem mvpoly_poly_prop_lem_2 {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f) {e K : ℕ}
    {P : MvPolynomial σ ℤ} (hP : CoreArithmeticNs3446 e K P) : CoreArithmeticNs3446 e K (MvPolynomial.rename f P) := by
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, fun s => ?_⟩
  by_cases h : (MvPolynomial.rename f P).coeff s = 0
  · rw [h, abs_zero]
    exact Int.natCast_nonneg K
  · obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero f P s h
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact hP.2 u

private theorem CoreArithmeticNs3446.polynomial_rings_prop_of_mvpoly_poly_lem_528 {σ : Type*} {e e' K K' : ℕ} {P : MvPolynomial σ ℤ}
    (hP : CoreArithmeticNs3446 e K P) (he : e ≤ e') (hK : K ≤ K') : CoreArithmeticNs3446 e' K' P :=
  ⟨hP.1.trans he, fun s => (hP.2 s).trans (by exact_mod_cast hK)⟩

private theorem mvpoly_poly_coeff_prop_lem_4 {e K : ℕ} {G : MvPolynomial (Fin (n + 1)) ℤ}
    (hG : CoreArithmeticNs3446 e K G) (i : ℕ) : CoreArithmeticNs3446 e K ((MvPolynomial.finSuccEquiv ℤ n G).coeff i) := by
  refine ⟨?_, fun m => ?_⟩
  · by_cases h : (MvPolynomial.finSuccEquiv ℤ n G).coeff i = 0
    · rw [h, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le e
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le G i h
      have := hG.1
      omega
  · rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact hG.2 _

private theorem abs_le_lem_1908 (e K : ℕ) : K ≤ absDef_102 n e K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact Nat.zero_le _
  unfold absDef_102 linearRecurrenceDef_182
  have h1 : 1 ≤ (e + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos e)
  have h2 : 1 ≤ ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * K) ^ (2 * e + 1) :=
    Nat.one_le_pow _ _ (by positivity)
  calc K = 1 * K * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2

private theorem polynomial_rings_le_lem_426 {A B C D z : ℕ} (h : z = A + B + C + D) :
    A ≤ z ∧ B ≤ z ∧ C ≤ z ∧ D ≤ z := by
  omega

private theorem polynomial_rings_le_lem_1416 {A B C D E G z : ℕ} (h : z = A + B + C + D + E + G) :
    A ≤ z ∧ B ≤ z ∧ C ≤ z ∧ D ≤ z ∧ E ≤ z ∧ G ≤ z := by
  omega

private theorem polynomial_rings_le_lem_816 {X η : ℝ} (hX : 0 ≤ X) (h_lt_hyp_1032 : 0 ≤ η) (h_le_hyp_6070 : η ≤ 1) :
    (X + 1) ^ η ≤ X ^ η + 1 := by
  have h := NNReal.coe_le_coe.2 (NNReal.rpow_add_le_add_rpow (Real.toNNReal X) 1 h_lt_hyp_1032 h_le_hyp_6070)
  simpa only [NNReal.coe_rpow, NNReal.coe_add, Real.coe_toNNReal _ hX, NNReal.coe_one,
    Real.one_rpow] using h

theorem polynomial_rings_eq_lem_3214 : IsArtinGaloisEqPred176 := by
  classical
  intro C h_step_hyp_47554 h_step_hyp_16146 h_eq_hyp_3144 h_step_hyp_9082 n h_mem_hyp_962 F hF e H hsize a b X hX lo hi hB
  obtain ⟨c, F₁, rfl, hc, hF₁, hcF, hprim, mvpoly_poly_supp_mem_lem_114, hsF⟩ := h_eq_hyp_3144 n F e H hF hsize
  have hT : absDef_212 C (n + 1) e H a b =
      absDef_212 C n e (linearRecurrenceDef_226 (n + 1) e H) a (4 * b + 3) +
      absDef_556 (n + 1) 2 e (linearRecurrenceDef_226 (n + 1) e H) a (polynomialRingsDef_120 (n + 1) e H a b) +
      absDef_556 (n + 1) 2 (linearRecurrenceDef_164 e) (absDef_102 n e (linearRecurrenceDef_226 (n + 1) e H)) a
        (polynomialRingsDef_120 (n + 1) e H a b) +
      absDef_404 C e (e + 1) a (4 * b + 3) (polynomialRingsDef_120 (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * linearRecurrenceDef_226 (n + 1) e H + 2 := by
    rw [absDef_212]
  have hL : polynomialRingsDef_120 (n + 1) e H a b =
      polynomialRingsDef_120 n e (linearRecurrenceDef_226 (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * absDef_416 (n + 1) 2 e (linearRecurrenceDef_226 (n + 1) e H) a +
      4 * (b + 1) * absDef_416 (n + 1) 2 (linearRecurrenceDef_164 e)
        (absDef_102 n e (linearRecurrenceDef_226 (n + 1) e H)) a +
      linearRecurrenceDef_214 e (4 * b + 3) := by
    rw [polynomialRingsDef_120]
  unfold cardDef_46
  obtain ⟨z, hz⟩ : ∃ z, polynomialRingsDef_120 (n + 1) e H a b = z := ⟨_, rfl⟩
  obtain ⟨IsDiffOnDiffNormMemPred, h_eq_hyp_2402⟩ : ∃ IsDiffOnDiffNormMemPred, linearRecurrenceDef_226 (n + 1) e H = IsDiffOnDiffNormMemPred := ⟨_, rfl⟩
  rw [hz] at hT hL ⊢
  rw [h_eq_hyp_2402] at hT hL mvpoly_poly_supp_mem_lem_114 hsF
  obtain ⟨U, V, D, -, hUV, hDF, h_eq_hyp_5872⟩ := h_step_hyp_9082 n F₁ e IsDiffOnDiffNormMemPred hF₁ hprim hsF
  obtain ⟨hX₁, hX₂, hX₃, h_eq_hyp_2896, h_step_hyp_7368, -⟩ := polynomial_rings_le_lem_1416 hT
  obtain ⟨hz₁, hz₂, h_eq_hyp_4970, h_step_hyp_30032⟩ := polynomial_rings_le_lem_426 hL
  have h_le_hyp_470 : ∀ m : ℕ, m ≤ absDef_212 C (n + 1) e H a b → (m : ℝ) ≤ X :=
    fun m hm => le_trans (by exact_mod_cast hm) hX
  have hX2 : (2 : ℝ) ≤ X := h_le_hyp_470 2 (by omega)
  have h_le_hyp_11880 : ((e : ℝ) + 1) ^ n * IsDiffOnDiffNormMemPred ≤ X := by
    have h : (e + 1) ^ n * IsDiffOnDiffNormMemPred ≤ absDef_212 C (n + 1) e H a b :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos e) (Nat.le_succ n))).trans h_step_hyp_7368
    exact_mod_cast h_le_hyp_470 _ h
  have val_fld_4958 : 1 ≤ linearRecurrenceDef_214 e (4 * b + 3) := by
    unfold linearRecurrenceDef_214
    exact Nat.succ_le_of_lt (by positivity)
  have matrix_linear_eq_lem_13028 : 1 ≤ z := val_fld_4958.trans h_step_hyp_30032
  have hzpos : (0 : ℝ) < z := by exact_mod_cast matrix_linear_eq_lem_13028
  have hB0 : (0 : ℝ) ≤ #(Icc lo hi) := Nat.cast_nonneg _
  have h_step_hyp_38566 : (((4 * b + 3 : ℕ) : ℝ) + 1) = 4 * ((b : ℝ) + 1) := by push_cast; ring
  have hBc : (#(Icc lo hi) : ℝ) = #(Icc (lo 0) (hi 0)) * #(Icc (Fin.tail lo) (Fin.tail hi)) := by
    exact_mod_cast polynomial_rings_eq_lem_1524 lo hi
  have hBt : IsPolynomialRingsLePred194 X (1 / ((a : ℝ) + 1)) (Fin.tail lo) (Fin.tail hi) := fun i => hB i.succ
  have hS₁ : (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ) ≤
        #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    have h := h_mem_hyp_962 c hc e IsDiffOnDiffNormMemPred mvpoly_poly_supp_mem_lem_114 a (4 * b + 3) X (h_le_hyp_470 _ hX₁) _ _ hBt
    rw [h_step_hyp_38566] at h
    have hmono : #{y ∈ Icc (Fin.tail lo) (Fin.tail hi) | ∃ p : ℕ, p.Prime ∧ z < p ∧
        (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} ≤
          cardDef_46 c (polynomialRingsDef_120 n e IsDiffOnDiffNormMemPred a (4 * b + 3)) (Fin.tail lo) (Fin.tail hi) := by
      unfold cardDef_46
      apply card_le_card
      intro y
      simp only [mem_filter]
      rintro ⟨hy, p, hp, h_norm_lt_hyp_2, hd⟩
      exact ⟨hy, p, hp, by omega, hd⟩
    calc (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ)
        ≤ ((#(Icc (lo 0) (hi 0)) * #{y ∈ Icc (Fin.tail lo) (Fin.tail hi) | ∃ p : ℕ, p.Prime ∧
            z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} : ℕ) : ℝ) :=
          Nat.cast_le.2 (abs_le_lem_1348 lo hi (fun y => ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval y c))
      _ ≤ #(Icc (lo 0) (hi 0)) * (#(Icc (Fin.tail lo) (Fin.tail hi)) / (4 * ((b : ℝ) + 1))) := by
          push_cast
          gcongr
          exact (Nat.cast_le.2 hmono).trans h
      _ = #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by rw [hBc]; ring
  have hE : ∀ E : ℕ, 4 * (b + 1) * E ≤ z →
      (E : ℝ) / z * #(Icc lo hi) ≤ #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    intro E h_eq_hyp_752
    have h_exp_le_hyp_114 : (4 * ((b : ℝ) + 1)) * E ≤ z := by exact_mod_cast h_eq_hyp_752
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    nlinarith
  have hS₂ := h_step_hyp_47554 (n + 1) 2 ![MvPolynomial.rename Fin.succ c, F₁] e IsDiffOnDiffNormMemPred hcF
    (Fin.forall_fin_two.2 ⟨mvpoly_poly_prop_lem_2 (Fin.succ_injective n) mvpoly_poly_supp_mem_lem_114, hsF⟩) a z matrix_linear_eq_lem_13028 X
    (h_le_hyp_470 _ hX₂) lo hi hB
  have h_mvpoly_poly_eq_hyp_42 := h_step_hyp_47554 (n + 1) 2 ![MvPolynomial.rename Fin.succ
      ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] (linearRecurrenceDef_164 e)
    (absDef_102 n e IsDiffOnDiffNormMemPred) hDF
    (Fin.forall_fin_two.2 ⟨mvpoly_poly_prop_lem_2 (Fin.succ_injective n) h_eq_hyp_5872,
      hsF.polynomial_rings_prop_of_mvpoly_poly_lem_528 (by unfold linearRecurrenceDef_164 linearRecurrenceDef_28; omega) (abs_le_lem_1908 e IsDiffOnDiffNormMemPred)⟩)
    a z matrix_linear_eq_lem_13028 X (h_le_hyp_470 _ hX₃) lo hi hB
  have h_step_hyp_29610 := hE _ hz₂
  have h_eq_hyp_5152 := hE _ h_eq_hyp_4970
  have h_step_hyp_45128 : ∀ y ∈ Icc (Fin.tail lo) (Fin.tail hi), (#{t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ,
      p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        #(Icc (lo 0) (hi 0)) / (4 * ((b : ℝ) + 1)) := by
    intro y hy
    rw [mem_Icc] at hy
    have h_step_hyp_50516 : ∀ i, |(y i : ℝ)| ≤ X := by
      intro i
      obtain ⟨h1, h2, -⟩ := hB i.succ
      have h3 : (lo i.succ : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h4 : (y i : ℝ) ≤ hi i.succ := by exact_mod_cast hy.2 i
      rw [abs_le]
      constructor <;> linarith
    by_cases h0 : MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff = 0
    · have hempty : ({t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ, p.Prime ∧
          z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
            MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁}) = ∅ := by
        apply filter_false_of_mem
        rintro t - ⟨p, -, -, hnd, -⟩
        exact hnd (h0 ▸ dvd_zero _)
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    have hlc : MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ≠ 0 :=
      right_ne_zero_of_mul h0
    have h_mvpoly_poly_eq_hyp_46 : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).leadingCoeff =
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff :=
      leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc
    have core_arithmetic_eq_zero_lem_46 : (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) ≠ 0 := by
      intro h
      rw [h, leadingCoeff_zero] at h_mvpoly_poly_eq_hyp_46
      exact hlc h_mvpoly_poly_eq_hyp_46.symm
    have IsPolyCoeffNatDegLePred6 : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).natDegree ≤ e :=
      natDegree_map_le.trans (by
        rw [MvPolynomial.natDegree_finSuccEquiv]
        exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hsF.1)
    have hcoeff : ∀ i, |(((MvPolynomial.finSuccEquiv ℤ n F₁).map
        (MvPolynomial.eval y)).coeff i : ℝ)| ≤ (X + 1) ^ (e + 1) := by
      intro i
      rw [Polynomial.coeff_map]
      calc _ ≤ ((e : ℝ) + 1) ^ n * IsDiffOnDiffNormMemPred * X ^ e :=
            mvpoly_poly_abs_le_lem_10 _ (mvpoly_poly_coeff_prop_lem_4 hsF i) y (by linarith) h_step_hyp_50516
        _ ≤ X * X ^ e := by gcongr
        _ = X ^ (e + 1) := by ring
        _ ≤ (X + 1) ^ (e + 1) := by gcongr; linarith
    have coreArithmeticDef_2274 : U.map (MvPolynomial.eval y) *
        (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) +
        V.map (MvPolynomial.eval y) *
          derivative ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)) =
        Polynomial.C (MvPolynomial.eval y D) := by
      rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hUV,
        Polynomial.map_C]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ t : ℤ, ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).eval t =
        MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁ :=
      fun t => (MvPolynomial.eval_eq_eval_mv_eval' y t F₁).symm
    obtain ⟨ha0, polynomial_rings_eq_lem_496, hw0⟩ := hB 0
    have h_lt_hyp_1032 : (0 : ℝ) ≤ 1 / ((a : ℝ) + 1) := by positivity
    have h_le_hyp_6070 : 1 / ((a : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    have h_step_hyp_5164 : (0 : ℝ) ≤ X ^ (1 / ((a : ℝ) + 1)) := Real.rpow_nonneg (by linarith) _
    have hab : lo 0 ≤ hi 0 := by
      have : (0 : ℝ) ≤ ((hi 0 - lo 0 : ℤ) : ℝ) := h_step_hyp_5164.trans hw0
      have : (0 : ℤ) ≤ hi 0 - lo 0 := by exact_mod_cast this
      omega
    obtain ⟨CoreArithmeticNs1670, h_step_hyp_47006⟩ : ∃ CoreArithmeticNs1670 : ℕ, #(Icc (lo 0) (hi 0)) = CoreArithmeticNs1670 := ⟨_, rfl⟩
    have hH : (CoreArithmeticNs1670 : ℤ) = hi 0 - lo 0 + 1 := by
      rw [← h_step_hyp_47006, Int.card_Icc_of_le _ _ (by omega)]
      ring
    have h_ne_zero_hyp_174 : (CoreArithmeticNs1670 : ℝ) = (hi 0 : ℝ) - lo 0 + 1 := by
      have := congrArg (fun w : ℤ => (w : ℝ)) hH
      push_cast at this
      exact this
    have h_card_eq_hyp_50 : Icc (lo 0) (hi 0) = Ioc (lo 0 - 1) (lo 0 - 1 + CoreArithmeticNs1670) := by
      ext t
      simp only [mem_Icc, mem_Ioc]
      omega
    have deriv_coeff_nat_deg_le_lem_6 : (X + 1) ^ (1 / ((a : ℝ) + 1)) ≤ (CoreArithmeticNs1670 : ℝ) := by
      calc (X + 1) ^ (1 / ((a : ℝ) + 1)) ≤ X ^ (1 / ((a : ℝ) + 1)) + 1 :=
            polynomial_rings_le_lem_816 (by linarith) h_lt_hyp_1032 h_le_hyp_6070
        _ ≤ ((hi 0 - lo 0 : ℤ) : ℝ) + 1 := by linarith
        _ = CoreArithmeticNs1670 := by rw [h_ne_zero_hyp_174]; push_cast; ring
    have key := h_step_hyp_16146 e (e + 1) a (4 * b + 3) z h_step_hyp_30032 (X + 1)
      (by have := h_le_hyp_470 _ h_eq_hyp_2896; linarith)
      ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y))
      (U.map (MvPolynomial.eval y)) (V.map (MvPolynomial.eval y)) (MvPolynomial.eval y D)
      (lo 0 - 1) CoreArithmeticNs1670 core_arithmetic_eq_zero_lem_46 IsPolyCoeffNatDegLePred6 hcoeff coreArithmeticDef_2274 (by push_cast; linarith)
      (by rw [h_ne_zero_hyp_174]; push_cast; linarith) deriv_coeff_nat_deg_le_lem_6
    rw [h_step_hyp_38566] at key
    rw [h_step_hyp_47006]
    refine le_trans ?_ key
    exact_mod_cast card_le_card (by
      rw [h_card_eq_hyp_50]
      intro t
      simp only [mem_filter]
      rintro ⟨ht, p, hp, h_norm_lt_hyp_2, hnd, hd⟩
      refine ⟨ht, p, hp, h_norm_lt_hyp_2, by rwa [h_mvpoly_poly_eq_hyp_46], ?_⟩
      rwa [matrix_linear_eq_of_mvpoly_poly_lem_12])
  have h_prime_abs_exists_hyp : (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    calc _ ≤ ((∑ y ∈ Icc (Fin.tail lo) (Fin.tail hi), #{t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ,
            p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℕ) : ℝ) := by
          refine Nat.cast_le.2 (abs_sum_le_lem_192 lo hi (fun t y => ∃ p : ℕ, p.Prime ∧
            z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁))
      _ ≤ ∑ y ∈ Icc (Fin.tail lo) (Fin.tail hi),
            (#(Icc (lo 0) (hi 0)) : ℝ) / (4 * ((b : ℝ) + 1)) := by
          push_cast
          exact sum_le_sum h_step_hyp_45128
      _ = #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul, hBc]
          ring
  have hsplit := abs_le_lem_858 (Icc lo hi)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ c * F₁))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (![MvPolynomial.rename Fin.succ c, F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x
      (![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁)
    (by
      rintro x - ⟨p, hp, h_norm_lt_hyp_2, hdvd⟩
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hrc : MvPolynomial.eval x (MvPolynomial.rename Fin.succ c) =
          MvPolynomial.eval (Fin.tail x) c := by
        rw [MvPolynomial.eval_rename]
        rfl
      have h_finrank_le_hyp_54 : MvPolynomial.eval x (MvPolynomial.rename Fin.succ
          ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)) =
          MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff := by
        rw [MvPolynomial.eval_rename, map_mul, mul_comm]
        rfl
      rw [map_mul, hrc] at hdvd
      by_cases hpc : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) c
      · by_cases h_step_hyp_43114 : (p : ℤ) ∣ MvPolynomial.eval x F₁
        · refine Or.inl (Or.inl (Or.inr ⟨p, hp, h_norm_lt_hyp_2, ?_⟩))
          intro i
          fin_cases i
          · simpa [hrc] using hpc
          · simpa using h_step_hyp_43114
        · exact Or.inl (Or.inl (Or.inl ⟨p, hp, h_norm_lt_hyp_2, hp'.pow_dvd_of_dvd_mul_right 2 h_step_hyp_43114 hdvd⟩))
      · have hp2 : (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F₁ := hp'.pow_dvd_of_dvd_mul_left 2 hpc hdvd
        by_cases h_nat_deg_hyp : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff
        · refine Or.inl (Or.inr ⟨p, hp, h_norm_lt_hyp_2, ?_⟩)
          intro i
          fin_cases i
          · change (p : ℤ) ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ
              ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D))
            rw [h_finrank_le_hyp_54]
            exact h_nat_deg_hyp
          · simpa using (dvd_pow_self (p : ℤ) two_ne_zero).trans hp2
        · refine Or.inr ⟨p, hp, h_norm_lt_hyp_2, h_nat_deg_hyp, ?_⟩
          rwa [Fin.cons_self_tail])
  unfold mvpolyPolyDef_798 at hS₂ h_mvpoly_poly_eq_hyp_42
  have h_step_hyp_22218 := (Nat.cast_le (α := ℝ)).2 hsplit
  push_cast at h_step_hyp_22218
  have hq : (#(Icc lo hi) : ℝ) / (4 * ((b : ℝ) + 1)) = #(Icc lo hi) / ((b : ℝ) + 1) / 4 := by
    rw [div_div, mul_comm]
  linarith

end Corollaries.ArtinGaloisNs2296
