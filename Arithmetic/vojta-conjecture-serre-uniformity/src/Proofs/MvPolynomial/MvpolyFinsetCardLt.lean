module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48
public import Proofs.MvPolynomial.MvpolyRingHomAevalEq2

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs986
open MvPolynomial aux_sym_5167.V.aux_sym_309 aux_sym_5167.V.aux_sym_309.AuxNs5257

section h_step_47625

variable {G : ℕ → ℕ}

theorem aux_lt_lem_1121 (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (aux_lt_lem_1121 hG b).le) h b

theorem aux_sym_582 (hG : aux_sym_8606 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (aux_lt_lem_1121 hG _))

theorem aux_le_lem_11 (hG : aux_sym_8606 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (aux_le_lem_5421 hG h b)

theorem aux_le_lem_181 (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem aux_sym_266 (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (aux_le_lem_181 hG (aux_le_lem_11 hG hx (le_max_left i j))
    (aux_le_lem_11 hG hy (le_max_right i j))).1

theorem aux_sym_351 (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (aux_le_lem_181 hG (aux_le_lem_11 hG hx (le_max_left i j))
    (aux_le_lem_11 hG hy (le_max_right i j))).2.1

theorem aux_sym_32 (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (aux_le_lem_181 hG (aux_le_lem_11 hG hx (le_max_left i j))
    (aux_le_lem_11 hG hy (le_max_right i j))).2.2

theorem aux_le_lem_55 (hG : aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (aux_le_lem_181 hG hx hx).2.2

theorem aux_le_lem_6 (hG : aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem aux_le_lem_5661 (hG : aux_sym_8606 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ aux_sym_1727 G b :=
  aux_le_lem_5421 hG (hi.trans (aux_sym_582 hG 99 b)) b

end h_step_47625

section Norms

variable {σ τ : Type*}

def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_eq_of_mvpoly_lem_5 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : mvpolyCoeffSumDef_22 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem le_of_mvpoly_lem_175 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_5 support_add,
    coeff_sum_eq_of_mvpoly_lem_5 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_mvpoly_lem_5 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem eq_of_mvpoly_lem_107 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (-P) = mvpolyCoeffSumDef_22 P := by
  simp [mvpolyCoeffSumDef_22, support_neg]

theorem le_of_mvpoly_lem_135 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P - Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  rw [sub_eq_add_neg, ← eq_of_mvpoly_lem_107 Q]
  exact le_of_mvpoly_lem_175 P (-Q)

theorem sum_le_of_mvpoly_finset_lem_10 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) :=
  Finset.le_sum_of_subadditive mvpolyCoeffSumDef_22 (by simp [mvpolyCoeffSumDef_22]) le_of_mvpoly_lem_175 s f

theorem aux_le_lem_10512 (a : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_22 (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_5 support_monomial_subset]
  simp [coeff_monomial]

theorem le_of_mvpoly_lem_18 (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (monomial a c * Q) ≤ c.natAbs * mvpolyCoeffSumDef_22 Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact aux_le_lem_10512 _ _

theorem le_of_mvpoly_lem_62 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (sum_le_of_mvpoly_finset_lem_10 _ _).trans ((Finset.sum_le_sum fun a _ =>
    le_of_mvpoly_lem_18 _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem le_of_mvpoly_lem_68 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (rename f P) ≤ mvpolyCoeffSumDef_22 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact aux_le_lem_10512 _ _

theorem mvpoly_le_lem_271 (i : σ) (m : ℕ) : mvpolyCoeffSumDef_22 (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact aux_le_lem_10512 _ _

theorem mvpoly_le_lem_101 (i : σ) : mvpolyCoeffSumDef_22 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using mvpoly_le_lem_271 i 1

end Norms

section Relations

variable {γ α β σ μ : Type}

theorem of_mvpoly_lem_261 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (h_step_52434 : a + E ≤ g)
    (hκ : κ ≤ g) (h_step_16576 : ∀ i, (mon i).degree = κ) (hden : aux_sym_388 g den)
    (hnum : ∀ l, aux_sym_388 g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    aux_sym_388 (g + 1) (mvpolyDef_288 den num e u a E mon q) := by
  have aux_sym_5406 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hpos : 2 ≤ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h_step_37235 : ∀ v, (X v : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ).totalDegree = 1 := totalDegree_X
  have h_step_49382 : ∀ v, mvpolyCoeffSumDef_22 (X v : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ) ≤ 1 := mvpoly_le_lem_101
  have hrd : ∀ P : MvPolynomial (γ ⊕ α) ℤ, aux_sym_388 g P →
      (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ auxDef_117 α β μ) P).totalDegree ≤ g ∧
      mvpolyCoeffSumDef_22 (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ auxDef_117 α β μ) P) ≤ 2 ^ g :=
    fun P hP => ⟨(totalDegree_rename_le _ _).trans hP.1, (le_of_mvpoly_lem_68 _ _).trans hP.2⟩
  obtain ⟨d1, n1⟩ := hrd den hden
  have hX : ∀ v : γ ⊕ auxDef_117 α β μ, (X v : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ).totalDegree = 1 ∧
      mvpolyCoeffSumDef_22 (X v : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ) ≤ 1 := fun v => ⟨h_step_37235 v, h_step_49382 v⟩
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvpolyDef_288]
    obtain ⟨d2, aux_sym_6544⟩ := hrd (num l) (hnum l)
    obtain ⟨aux_sym_3501, aux_sym_8270⟩ := hX (.inr (.inl (.inr l)))
    refine ⟨(totalDegree_sub _ _).trans ?_, (le_of_mvpoly_lem_135 _ _).trans ?_⟩
    · have := totalDegree_mul (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ)
      omega
    · have h1 := (le_of_mvpoly_lem_62 (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ)).trans
        (Nat.mul_le_mul n1 aux_sym_8270)
      omega
  · obtain ⟨d0, n0⟩ := hX (.inr (.inr (.inl 0)))
    obtain ⟨h_step_15848, h_step_19918⟩ := hX (.inr (.inr (.inl 1)))
    obtain ⟨d2, aux_sym_6544⟩ := hX (.inr (.inr (.inl 2)))
    cases b
    · simp only [mvpolyDef_288]
      refine ⟨(totalDegree_sub _ _).trans ?_, (le_of_mvpoly_lem_135 _ _).trans ?_⟩
      · have := totalDegree_mul (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        omega
      · have h1 := (le_of_mvpoly_lem_62
          (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)).trans (Nat.mul_le_mul n0 n1)
        omega
    · simp only [mvpolyDef_288]
      refine ⟨(totalDegree_sub _ _).trans ?_, (le_of_mvpoly_lem_135 _ _).trans ?_⟩
      · have := totalDegree_mul
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inl (Sum.inl u)) :
          γ ⊕ auxDef_117 α β μ) a
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inr (Sum.inl 1)) :
          γ ⊕ auxDef_117 α β μ) E
        omega
      · have h1 := (le_of_mvpoly_lem_62
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)).trans
          (Nat.mul_le_mul (mvpoly_le_lem_271 _ a) (mvpoly_le_lem_271 _ E))
        omega
  · simp only [mvpolyDef_288]
    set aux_sym_1403 : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ :=
      rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1)
    have aux_sym_3558 : aux_sym_1403.totalDegree ≤ κ := by
      refine (totalDegree_rename_le _ _).trans ?_
      rw [totalDegree_monomial _ one_ne_zero]
      exact (h_step_16576 i).le
    have nm : mvpolyCoeffSumDef_22 aux_sym_1403 ≤ 1 := (le_of_mvpoly_lem_68 _ _).trans (aux_le_lem_10512 _ _)
    set x₁ : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, true)))))
    set x₂ : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ := X (.inr (.inr (.inr (.inl b))))
    set x₃ : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ := X (.inr (.inr (.inl 3)))
    set x₄ : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, false)))))
    have e1 : x₁.totalDegree = 1 := h_step_37235 _
    have e2 : x₂.totalDegree = 1 := h_step_37235 _
    have aux_sym_7858 : x₃.totalDegree = 1 := h_step_37235 _
    have aux_sym_755 : x₄.totalDegree = 1 := h_step_37235 _
    have f1 : mvpolyCoeffSumDef_22 x₁ ≤ 1 := h_step_49382 _
    have f2 : mvpolyCoeffSumDef_22 x₂ ≤ 1 := h_step_49382 _
    have aux_sym_2616 : mvpolyCoeffSumDef_22 x₃ ≤ 1 := h_step_49382 _
    have aux_sym_9157 : mvpolyCoeffSumDef_22 x₄ ≤ 1 := h_step_49382 _
    refine ⟨(totalDegree_sub x₁ (x₂ * aux_sym_1403 + x₃ * x₄)).trans ?_,
      (le_of_mvpoly_lem_135 x₁ (x₂ * aux_sym_1403 + x₃ * x₄)).trans ?_⟩
    · have := totalDegree_add (x₂ * aux_sym_1403) (x₃ * x₄)
      have := totalDegree_mul x₂ aux_sym_1403
      have := totalDegree_mul x₃ x₄
      omega
    · have := le_of_mvpoly_lem_175 (x₂ * aux_sym_1403) (x₃ * x₄)
      have h1 := (le_of_mvpoly_lem_62 x₂ aux_sym_1403).trans (Nat.mul_le_mul f2 nm)
      have h2 := (le_of_mvpoly_lem_62 x₃ x₄).trans (Nat.mul_le_mul aux_sym_2616 aux_sym_9157)
      omega

end Relations

abbrev auxDef_3300 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem card_le_lem_298 (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem aux_lem_27651 (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have h_step_2235 : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have h_step_54523 : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, h_step_54523]
        ring

end aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs986
