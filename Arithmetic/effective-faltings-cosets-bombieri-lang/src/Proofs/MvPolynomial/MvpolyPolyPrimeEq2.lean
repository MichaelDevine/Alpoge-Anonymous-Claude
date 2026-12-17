module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset

variable {n : ℕ}

private theorem aux_eq_lem_3697 (a b : Fin (n + 1) → ℤ) :
    #(Icc a b) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  simp only [Pi.card_Icc, Fin.prod_univ_succ, Fin.tail]

open Classical in
private theorem sum_le_lem_347 (a b : Fin (n + 1) → ℤ) (P : ℤ → (Fin n → ℤ) → Prop) :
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
private theorem aux_le_lem_5891 (a b : Fin (n + 1) → ℤ) (Q : (Fin n → ℤ) → Prop) :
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
private theorem le_of_finset_lem_49 {α : Type*} (s : Finset α) (P P₁ P₂ P₃ P₄ : α → Prop)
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

private theorem eval_le_lem_15 (P : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X)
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

private theorem aux_le_lem_8643 (P : MvPolynomial (Fin n) ℤ) {e : ℕ} (hP : P.totalDegree ≤ e) :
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

private theorem mvpoly_eval_le_lem_4 (P : MvPolynomial (Fin n) ℤ) {e K : ℕ} (hP : AuxNs5898 e K P)
    (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |(MvPolynomial.eval y P : ℝ)| ≤ ((e : ℝ) + 1) ^ n * K * X ^ e := by
  refine (eval_le_lem_15 P y hX hy).trans ?_
  have hsum : ∑ m ∈ P.support, |(P.coeff m : ℝ)| ≤ #P.support * (K : ℝ) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun m _ => ?_
    exact_mod_cast hP.2 m
  have hcard : (#P.support : ℝ) ≤ ((e : ℝ) + 1) ^ n := by
    exact_mod_cast aux_le_lem_8643 P hP.1
  calc (∑ m ∈ P.support, |(P.coeff m : ℝ)|) * X ^ P.totalDegree
      ≤ (#P.support * (K : ℝ)) * X ^ e :=
        mul_le_mul hsum (pow_le_pow_right₀ hX hP.1) (by positivity) (by positivity)
    _ ≤ ((e : ℝ) + 1) ^ n * K * X ^ e := by gcongr

private theorem mvpoly_lem_3 {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f) {e K : ℕ}
    {P : MvPolynomial σ ℤ} (hP : AuxNs5898 e K P) : AuxNs5898 e K (MvPolynomial.rename f P) := by
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, fun s => ?_⟩
  by_cases h : (MvPolynomial.rename f P).coeff s = 0
  · rw [h, abs_zero]
    exact Int.natCast_nonneg K
  · obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero f P s h
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact hP.2 u

private theorem AuxNs5898.of_mvpoly_lem_193 {σ : Type*} {e e' K K' : ℕ} {P : MvPolynomial σ ℤ}
    (hP : AuxNs5898 e K P) (he : e ≤ e') (hK : K ≤ K') : AuxNs5898 e' K' P :=
  ⟨hP.1.trans he, fun s => (hP.2 s).trans (by exact_mod_cast hK)⟩

private theorem mvpoly_coeff_lem_4 {e K : ℕ} {G : MvPolynomial (Fin (n + 1)) ℤ}
    (hG : AuxNs5898 e K G) (i : ℕ) : AuxNs5898 e K ((MvPolynomial.finSuccEquiv ℤ n G).coeff i) := by
  refine ⟨?_, fun m => ?_⟩
  · by_cases h : (MvPolynomial.finSuccEquiv ℤ n G).coeff i = 0
    · rw [h, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le e
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le G i h
      have := hG.1
      omega
  · rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact hG.2 _

private theorem aux_le_lem_8269 (e K : ℕ) : K ≤ auxDef_2278 n e K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact Nat.zero_le _
  unfold auxDef_2278 auxDef_10940
  have h1 : 1 ≤ (e + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos e)
  have h2 : 1 ≤ ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * K) ^ (2 * e + 1) :=
    Nat.one_le_pow _ _ (by positivity)
  calc K = 1 * K * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2

private theorem aux_le_lem_2335 {A B C D z : ℕ} (h : z = A + B + C + D) :
    A ≤ z ∧ B ≤ z ∧ C ≤ z ∧ D ≤ z := by
  omega

private theorem aux_le_lem_7826 {A B C D E G z : ℕ} (h : z = A + B + C + D + E + G) :
    A ≤ z ∧ B ≤ z ∧ C ≤ z ∧ D ≤ z ∧ E ≤ z ∧ G ≤ z := by
  omega

private theorem aux_le_lem_4395 {X η : ℝ} (hX : 0 ≤ X) (h_step_25833 : 0 ≤ η) (h_step_21851 : η ≤ 1) :
    (X + 1) ^ η ≤ X ^ η + 1 := by
  have h := NNReal.coe_le_coe.2 (NNReal.rpow_add_le_add_rpow (Real.toNNReal X) 1 h_step_25833 h_step_21851)
  simpa only [NNReal.coe_rpow, NNReal.coe_add, Real.coe_toNNReal _ hX, NNReal.coe_one,
    Real.one_rpow] using h

theorem aux_lem_14504 : auxDef_1395 := by
  classical
  intro C h_step_42044 h_step_14236 h_step_17978 h_step_7988 n h_step_11902 F hF e H hsize a b X hX lo hi hB
  obtain ⟨c, F₁, rfl, hc, hF₁, hcF, hprim, aux_sym_9897, hsF⟩ := h_step_17978 n F e H hF hsize
  have hT : auxDef_4746 C (n + 1) e H a b =
      auxDef_4746 C n e (auxDef_13239 (n + 1) e H) a (4 * b + 3) +
      auxDef_13697 (n + 1) 2 e (auxDef_13239 (n + 1) e H) a (auxDef_1188 (n + 1) e H a b) +
      auxDef_13697 (n + 1) 2 (auxDef_10125 e) (auxDef_2278 n e (auxDef_13239 (n + 1) e H)) a
        (auxDef_1188 (n + 1) e H a b) +
      auxDef_9796 C e (e + 1) a (4 * b + 3) (auxDef_1188 (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * auxDef_13239 (n + 1) e H + 2 := by
    rw [auxDef_4746]
  have hL : auxDef_1188 (n + 1) e H a b =
      auxDef_1188 n e (auxDef_13239 (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * auxDef_10225 (n + 1) 2 e (auxDef_13239 (n + 1) e H) a +
      4 * (b + 1) * auxDef_10225 (n + 1) 2 (auxDef_10125 e)
        (auxDef_2278 n e (auxDef_13239 (n + 1) e H)) a +
      auxDef_12503 e (4 * b + 3) := by
    rw [auxDef_1188]
  unfold aux_sym_4560
  obtain ⟨z, hz⟩ : ∃ z, auxDef_1188 (n + 1) e H a b = z := ⟨_, rfl⟩
  obtain ⟨aux_sym_9083, h_step_13707⟩ : ∃ aux_sym_9083, auxDef_13239 (n + 1) e H = aux_sym_9083 := ⟨_, rfl⟩
  rw [hz] at hT hL ⊢
  rw [h_step_13707] at hT hL aux_sym_9897 hsF
  obtain ⟨U, V, D, -, hUV, hDF, h_step_33768⟩ := h_step_7988 n F₁ e aux_sym_9083 hF₁ hprim hsF
  obtain ⟨hX₁, hX₂, hX₃, h_step_16705, h_step_6463, -⟩ := aux_le_lem_7826 hT
  obtain ⟨hz₁, hz₂, h_step_28786, h_step_26520⟩ := aux_le_lem_2335 hL
  have h_step_1663 : ∀ m : ℕ, m ≤ auxDef_4746 C (n + 1) e H a b → (m : ℝ) ≤ X :=
    fun m hm => le_trans (by exact_mod_cast hm) hX
  have hX2 : (2 : ℝ) ≤ X := h_step_1663 2 (by omega)
  have h_step_42629 : ((e : ℝ) + 1) ^ n * aux_sym_9083 ≤ X := by
    have h : (e + 1) ^ n * aux_sym_9083 ≤ auxDef_4746 C (n + 1) e H a b :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos e) (Nat.le_succ n))).trans h_step_6463
    exact_mod_cast h_step_1663 _ h
  have aux_sym_8118 : 1 ≤ auxDef_12503 e (4 * b + 3) := by
    unfold auxDef_12503
    exact Nat.succ_le_of_lt (by positivity)
  have aux_sym_10234 : 1 ≤ z := aux_sym_8118.trans h_step_26520
  have hzpos : (0 : ℝ) < z := by exact_mod_cast aux_sym_10234
  have hB0 : (0 : ℝ) ≤ #(Icc lo hi) := Nat.cast_nonneg _
  have h_step_34045 : (((4 * b + 3 : ℕ) : ℝ) + 1) = 4 * ((b : ℝ) + 1) := by push_cast; ring
  have hBc : (#(Icc lo hi) : ℝ) = #(Icc (lo 0) (hi 0)) * #(Icc (Fin.tail lo) (Fin.tail hi)) := by
    exact_mod_cast aux_eq_lem_3697 lo hi
  have hBt : auxDef_13122 X (1 / ((a : ℝ) + 1)) (Fin.tail lo) (Fin.tail hi) := fun i => hB i.succ
  have hS₁ : (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ) ≤
        #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    have h := h_step_11902 c hc e aux_sym_9083 aux_sym_9897 a (4 * b + 3) X (h_step_1663 _ hX₁) _ _ hBt
    rw [h_step_34045] at h
    have hmono : #{y ∈ Icc (Fin.tail lo) (Fin.tail hi) | ∃ p : ℕ, p.Prime ∧ z < p ∧
        (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} ≤
          aux_sym_4560 c (auxDef_1188 n e aux_sym_9083 a (4 * b + 3)) (Fin.tail lo) (Fin.tail hi) := by
      unfold aux_sym_4560
      apply card_le_card
      intro y
      simp only [mem_filter]
      rintro ⟨hy, p, hp, h_step_2415, hd⟩
      exact ⟨hy, p, hp, by omega, hd⟩
    calc (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ)
        ≤ ((#(Icc (lo 0) (hi 0)) * #{y ∈ Icc (Fin.tail lo) (Fin.tail hi) | ∃ p : ℕ, p.Prime ∧
            z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} : ℕ) : ℝ) :=
          Nat.cast_le.2 (aux_le_lem_5891 lo hi (fun y => ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval y c))
      _ ≤ #(Icc (lo 0) (hi 0)) * (#(Icc (Fin.tail lo) (Fin.tail hi)) / (4 * ((b : ℝ) + 1))) := by
          push_cast
          gcongr
          exact (Nat.cast_le.2 hmono).trans h
      _ = #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by rw [hBc]; ring
  have hE : ∀ E : ℕ, 4 * (b + 1) * E ≤ z →
      (E : ℝ) / z * #(Icc lo hi) ≤ #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    intro E h_step_4522
    have h_step_42058 : (4 * ((b : ℝ) + 1)) * E ≤ z := by exact_mod_cast h_step_4522
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    nlinarith
  have hS₂ := h_step_42044 (n + 1) 2 ![MvPolynomial.rename Fin.succ c, F₁] e aux_sym_9083 hcF
    (Fin.forall_fin_two.2 ⟨mvpoly_lem_3 (Fin.succ_injective n) aux_sym_9897, hsF⟩) a z aux_sym_10234 X
    (h_step_1663 _ hX₂) lo hi hB
  have h_step_40384 := h_step_42044 (n + 1) 2 ![MvPolynomial.rename Fin.succ
      ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] (auxDef_10125 e)
    (auxDef_2278 n e aux_sym_9083) hDF
    (Fin.forall_fin_two.2 ⟨mvpoly_lem_3 (Fin.succ_injective n) h_step_33768,
      hsF.of_mvpoly_lem_193 (by unfold auxDef_10125 auxDef_2175; omega) (aux_le_lem_8269 e aux_sym_9083)⟩)
    a z aux_sym_10234 X (h_step_1663 _ hX₃) lo hi hB
  have h_step_26162 := hE _ hz₂
  have h_step_29921 := hE _ h_step_28786
  have h_step_39849 : ∀ y ∈ Icc (Fin.tail lo) (Fin.tail hi), (#{t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ,
      p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        #(Icc (lo 0) (hi 0)) / (4 * ((b : ℝ) + 1)) := by
    intro y hy
    rw [mem_Icc] at hy
    have h_step_44705 : ∀ i, |(y i : ℝ)| ≤ X := by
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
    have h_step_50747 : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).leadingCoeff =
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff :=
      leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc
    have aux_sym_706 : (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) ≠ 0 := by
      intro h
      rw [h, leadingCoeff_zero] at h_step_50747
      exact hlc h_step_50747.symm
    have aux_sym_8921 : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).natDegree ≤ e :=
      natDegree_map_le.trans (by
        rw [MvPolynomial.natDegree_finSuccEquiv]
        exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hsF.1)
    have hcoeff : ∀ i, |(((MvPolynomial.finSuccEquiv ℤ n F₁).map
        (MvPolynomial.eval y)).coeff i : ℝ)| ≤ (X + 1) ^ (e + 1) := by
      intro i
      rw [Polynomial.coeff_map]
      calc _ ≤ ((e : ℝ) + 1) ^ n * aux_sym_9083 * X ^ e :=
            mvpoly_eval_le_lem_4 _ (mvpoly_coeff_lem_4 hsF i) y (by linarith) h_step_44705
        _ ≤ X * X ^ e := by gcongr
        _ = X ^ (e + 1) := by ring
        _ ≤ (X + 1) ^ (e + 1) := by gcongr; linarith
    have aux_sym_8526 : U.map (MvPolynomial.eval y) *
        (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) +
        V.map (MvPolynomial.eval y) *
          derivative ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)) =
        Polynomial.C (MvPolynomial.eval y D) := by
      rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hUV,
        Polynomial.map_C]
    have aux_sym_398 : ∀ t : ℤ, ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).eval t =
        MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁ :=
      fun t => (MvPolynomial.eval_eq_eval_mv_eval' y t F₁).symm
    obtain ⟨ha0, aux_sym_989, hw0⟩ := hB 0
    have h_step_25833 : (0 : ℝ) ≤ 1 / ((a : ℝ) + 1) := by positivity
    have h_step_21851 : 1 / ((a : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    have h_step_4548 : (0 : ℝ) ≤ X ^ (1 / ((a : ℝ) + 1)) := Real.rpow_nonneg (by linarith) _
    have hab : lo 0 ≤ hi 0 := by
      have : (0 : ℝ) ≤ ((hi 0 - lo 0 : ℤ) : ℝ) := h_step_4548.trans hw0
      have : (0 : ℤ) ≤ hi 0 - lo 0 := by exact_mod_cast this
      omega
    obtain ⟨aux_sym_4292, h_step_41540⟩ : ∃ aux_sym_4292 : ℕ, #(Icc (lo 0) (hi 0)) = aux_sym_4292 := ⟨_, rfl⟩
    have hH : (aux_sym_4292 : ℤ) = hi 0 - lo 0 + 1 := by
      rw [← h_step_41540, Int.card_Icc_of_le _ _ (by omega)]
      ring
    have h_step_5067 : (aux_sym_4292 : ℝ) = (hi 0 : ℝ) - lo 0 + 1 := by
      have := congrArg (fun w : ℤ => (w : ℝ)) hH
      push_cast at this
      exact this
    have h_step_32804 : Icc (lo 0) (hi 0) = Ioc (lo 0 - 1) (lo 0 - 1 + aux_sym_4292) := by
      ext t
      simp only [mem_Icc, mem_Ioc]
      omega
    have aux_sym_5406 : (X + 1) ^ (1 / ((a : ℝ) + 1)) ≤ (aux_sym_4292 : ℝ) := by
      calc (X + 1) ^ (1 / ((a : ℝ) + 1)) ≤ X ^ (1 / ((a : ℝ) + 1)) + 1 :=
            aux_le_lem_4395 (by linarith) h_step_25833 h_step_21851
        _ ≤ ((hi 0 - lo 0 : ℤ) : ℝ) + 1 := by linarith
        _ = aux_sym_4292 := by rw [h_step_5067]; push_cast; ring
    have key := h_step_14236 e (e + 1) a (4 * b + 3) z h_step_26520 (X + 1)
      (by have := h_step_1663 _ h_step_16705; linarith)
      ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y))
      (U.map (MvPolynomial.eval y)) (V.map (MvPolynomial.eval y)) (MvPolynomial.eval y D)
      (lo 0 - 1) aux_sym_4292 aux_sym_706 aux_sym_8921 hcoeff aux_sym_8526 (by push_cast; linarith)
      (by rw [h_step_5067]; push_cast; linarith) aux_sym_5406
    rw [h_step_34045] at key
    rw [h_step_41540]
    refine le_trans ?_ key
    exact_mod_cast card_le_card (by
      rw [h_step_32804]
      intro t
      simp only [mem_filter]
      rintro ⟨ht, p, hp, h_step_2415, hnd, hd⟩
      refine ⟨ht, p, hp, h_step_2415, by rwa [h_step_50747], ?_⟩
      rwa [aux_sym_398])
  have h_step_28270 : (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    calc _ ≤ ((∑ y ∈ Icc (Fin.tail lo) (Fin.tail hi), #{t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ,
            p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℕ) : ℝ) := by
          refine Nat.cast_le.2 (sum_le_lem_347 lo hi (fun t y => ∃ p : ℕ, p.Prime ∧
            z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁))
      _ ≤ ∑ y ∈ Icc (Fin.tail lo) (Fin.tail hi),
            (#(Icc (lo 0) (hi 0)) : ℝ) / (4 * ((b : ℝ) + 1)) := by
          push_cast
          exact sum_le_sum h_step_39849
      _ = #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul, hBc]
          ring
  have hsplit := le_of_finset_lem_49 (Icc lo hi)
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
      rintro x - ⟨p, hp, h_step_2415, hdvd⟩
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hrc : MvPolynomial.eval x (MvPolynomial.rename Fin.succ c) =
          MvPolynomial.eval (Fin.tail x) c := by
        rw [MvPolynomial.eval_rename]
        rfl
      have h_step_16192 : MvPolynomial.eval x (MvPolynomial.rename Fin.succ
          ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)) =
          MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff := by
        rw [MvPolynomial.eval_rename, map_mul, mul_comm]
        rfl
      rw [map_mul, hrc] at hdvd
      by_cases hpc : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) c
      · by_cases h_step_38071 : (p : ℤ) ∣ MvPolynomial.eval x F₁
        · refine Or.inl (Or.inl (Or.inr ⟨p, hp, h_step_2415, ?_⟩))
          intro i
          fin_cases i
          · simpa [hrc] using hpc
          · simpa using h_step_38071
        · exact Or.inl (Or.inl (Or.inl ⟨p, hp, h_step_2415, hp'.pow_dvd_of_dvd_mul_right 2 h_step_38071 hdvd⟩))
      · have hp2 : (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F₁ := hp'.pow_dvd_of_dvd_mul_left 2 hpc hdvd
        by_cases h_step_5827 : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff
        · refine Or.inl (Or.inr ⟨p, hp, h_step_2415, ?_⟩)
          intro i
          fin_cases i
          · change (p : ℤ) ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ
              ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D))
            rw [h_step_16192]
            exact h_step_5827
          · simpa using (dvd_pow_self (p : ℤ) two_ne_zero).trans hp2
        · refine Or.inr ⟨p, hp, h_step_2415, h_step_5827, ?_⟩
          rwa [Fin.cons_self_tail])
  unfold aux_sym_5866 at hS₂ h_step_40384
  have h_step_19651 := (Nat.cast_le (α := ℝ)).2 hsplit
  push_cast at h_step_19651
  have hq : (#(Icc lo hi) : ℝ) / (4 * ((b : ℝ) + 1)) = #(Icc lo hi) / ((b : ℝ) + 1) / 4 := by
    rw [div_div, mul_comm]
  linarith

end AuxNs3019.AuxNs5030
