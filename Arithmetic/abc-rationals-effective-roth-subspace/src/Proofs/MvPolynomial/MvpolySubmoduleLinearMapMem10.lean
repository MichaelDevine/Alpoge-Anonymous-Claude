import Proofs.WittVector.WittMvpolyMatrixLe7
import Proofs.WittVector.WittMvpolySubmoduleEq49
import Proofs.MvPolynomial.MvpolyNnrealFinsetLe3
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe16

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem aux_mem_lem_1096 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : AuxStruct4 K dep} (h₁ : P ∈ submoduleDef_45 p dep K ω₁ a)
    (h₂ : P ∈ submoduleDef_45 p dep K ω₂ b) : P ∈ submoduleDef_45 p dep K ω (x * a + y * b) := aux_sym_6919.2 fun m hm => by
  have e : ∀ m : aux_sym_87 dep,
      aux_sym_377 p (fun l => x * ω₁ l + y * ω₂ l) m = x * aux_sym_377 p ω₁ m + y * aux_sym_377 p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [aux_sym_377]
    | add a b ha hb => rw [aux_lem_25787, aux_lem_25787, aux_lem_25787, ha, hb]; ring
    | single v c => simp only [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (aux_lem_31732 h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 h₂ m hm) hy

private theorem aux_mem_lem_2257 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω x := by
  refine aux_sym_319.aux_lem_27139 hx ?_
  simpa using aux_mem_lem_1507 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0

end Degrees

private theorem aux_mono_lem_37 {ι κ φ : Type} {p : ℕ} {K : Type} [Field K] {n k : ℕ}
    {r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → AuxStruct4 K fun _ : ι => n} :
    Monotone (aux_sym_5167.null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem aux_le_lem_7097 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ}
    (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    auxDef_1418 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ auxDef_1843 n k := by
  have h1 : ⌈(auxDef_4315 n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 <| by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [auxDef_4315]
    push_cast
    ring
  have aux_sym_9569 : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := aux_sym_9569 4 (by norm_num)
  have h3 := aux_sym_9569 3 (by norm_num)
  have h4 := aux_sym_9569 1 (by norm_num)
  have e : auxDef_1843 n k = 12 * ((n + 1) * k ^ 5) := by rw [auxDef_1843, auxDef_4315]; ring
  have aux_sym_7858 : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [auxDef_1418, e, aux_sym_7858]
  omega

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem mem_of_mvpoly_prime_lem_2 (hn : 0 < n) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hnk : n ≤ k) (hs : s ≤ k)
    {aux_sym_10966 : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (aux_sym_5952 : 0 < J)
    (hC : aux_sym_5167.aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ) (p : ℕ) [Fact p.Prime] {i : ℕ} (hi : i <
        s)
    {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n}
    (hP : P ∈ aux_sym_319.submodulePrimeIInfDef p n k (mvpolyAevalDef_69 p n ρ) τ γ (mvpolyDef_299 p n u g) i) :
    aux_sym_9237 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ P ∈
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_7156 (s := s) n k τ) (auxDef_1418 n k γ i) ∧
      auxDef_6793 (s := s) p (aux_sym_1256.aux_sym_7932 p) n k hn τ (auxDef_1418 n k γ i)
          (aux_sym_9237 (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ P) ∈
        aux_sym_5167.null p (aux_sym_1256.aux_sym_7932 p) n (auxDef_12524 k) (mvpolyAevalDef_36 (s := s) p n k τ ρ u)
          (mvpolyDef_167 (s := s) n k τ u) (auxDef_2740 k γ) (mvpolyDef_111 (s := s) p n g) (i + 1) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_step_32796, h_step_24289, aux_sym_7388⟩ := le_of_mvpoly_card_lem_3 hφ hn hnk aux_sym_5952 hC
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨(h_step_32796 l).1, (hC.1 l).2⟩
  have hρ : ∀ i, (ρ i).totalDegree ≤ k := fun i => (hC.2.1 i).1.1
  have h_step_37805 : 4 * (auxDef_1843 n k : ℝ) + 2 * k ≤ auxDef_12524 k := by exact_mod_cast aux_sym_7388
  have aux_sym_5270 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have aux_sym_5432 : (0 : ℝ) ≤ auxDef_1843 n k := Nat.cast_nonneg _
  have mul : ∀ {a b : ℕ} {F G : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_6520 ι φ s => n},
      F ∈ submoduleDef_45 p _ _ (aux_sym_7156 n k τ) a → G ∈ submoduleDef_45 p _ _ (aux_sym_7156 n k τ) b →
      auxDef_6793 p _ n k hn τ (a + b) (F * G) =
        auxDef_6793 p _ n k hn τ a F * auxDef_6793 p _ n k hn τ b G := fun hF hG => by
    rw [auxDef_6793, mul_add]
    exact aux_lem_890 ((aux_iff_lem_1394 _ _).1 hF) ((aux_iff_lem_1394 _ _).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_6520 ι φ s => n},
      F ∈ submoduleDef_45 p _ _ 1 d → auxDef_6793 p _ n k hn τ a F ∈ submoduleDef_45 p _ _ 1 (d + a) :=
    fun a d F hF => by
    have := aux_mem_lem_1869 (hn := hn) (k := k) (τ := τ) (N := p ^ (n - 1) * a) hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  set Φ := aux_sym_9237 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ
  have cof : ∀ A ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k,
      Φ A ∈ submoduleDef_45 p _ _ (aux_sym_7156 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧
        Φ A ∈ submoduleDef_45 p _ _ 1 (n * k) := fun A hA => by
    have h2 := aux_mem_lem_1149 (s := s) (φ := φ) k τ hn hA (aux_mem_lem_1096
      (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (h_step_32796 l).2.2)
      hA hA)
    refine ⟨aux_sym_319.aux_lem_27139 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  induction i using Nat.strong_induction_on generalizing P with
  | _ i ih =>
  obtain ⟨-, -, d1, d2, d3⟩ := h_step_24289 i hi
  have h_step_21240 : (n : ℝ) * k + auxDef_1418 n k γ i ≤ auxDef_1843 n k := by exact_mod_cast d2
  have wt : Φ P ∈ submoduleDef_45 p _ _ (aux_sym_7156 n k τ) (auxDef_1418 n k γ i) := by
    refine aux_sym_319.aux_lem_27139 ?_ (aux_mem_lem_1149 k τ hn hP.1.1 (aux_mem_lem_1096
      (Nat.cast_nonneg (auxDef_4315 n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (h_step_32796 l).2.1) hP.1.2 hP.1.1)).1
    linarith
  have aux_sym_2935 := aux_sym_319.aux_lem_27139 h_step_21240 (dg (auxDef_1418 n k γ i) (cof P hP.1.1).2)
  refine ⟨wt, ?_⟩
  rw [aux_sym_319.aux_lem_6107]
  refine Submodule.mem_sup_right ⟨⟨aux_sym_319.aux_lem_27139 (by linarith) aux_sym_2935, ?_⟩,
    (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : auxDef_6793 p _ n k hn τ (auxDef_1418 n k γ i) (Φ P) ∈
        submoduleDef_45 p _ _ (aux_sym_7156 n k τ) (auxDef_1418 n k γ i) :=
      (aux_iff_lem_1394 _ _).2 fun a ha =>
        le_of_eq (aux_mem_lem_2697 ((aux_iff_lem_1394 _ _).1 wt) ha)
    have h3 := aux_mem_lem_1150 (hn := hn) (k := k) (τ := τ)
      (N := p ^ (n - 1) * auxDef_1418 n k γ i)
      (aux_mem_lem_597 (p := p) (s := s) (φ := φ) k τ P)
    have t0 : 0 ≤ auxDef_7826 n k := by
      unfold auxDef_7826 auxDef_11171 auxDef_4985; positivity
    refine aux_sym_319.aux_lem_27139 (by linarith) (aux_mem_lem_1096
      (y := ∑ l, |mvpolyDef_167 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun l => |mvpolyDef_167 (s := s) n k τ u l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [mvpolyDef_167, aux_sym_7156, aux_sym_4783]; ring)
    · exact le_of_eq (by simp only [mvpolyDef_167, aux_sym_7156, aux_sym_4783]; ring)
    · simpa only [aux_sym_7156, aux_sym_4783, mul_zero, mul_one, zero_add] using h4
  set S := Submodule.span _ {mvpolyDef_111 (s := s) p n g i f} ⊔
    aux_sym_5167.aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (auxDef_12524 k) (mvpolyAevalDef_36 (s := s) p n k τ ρ u) ⊔
    aux_sym_5167.null p (aux_sym_1256.aux_sym_7932 p) n (auxDef_12524 k) (mvpolyAevalDef_36 (s := s) p n k τ ρ u)
      (mvpolyDef_167 (s := s) n k τ u) (auxDef_2740 k γ) (mvpolyDef_111 (s := s) p n g) i
  have s1 : Submodule.span _ {mvpolyDef_111 (s := s) p n g i f} ⊔
      aux_sym_5167.aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (auxDef_12524 k) (mvpolyAevalDef_36 (s := s) p n k τ ρ u) ≤
          S :=
    le_sup_left
  have s2 : aux_sym_5167.null p (aux_sym_1256.aux_sym_7932 p) n (auxDef_12524 k) (mvpolyAevalDef_36 (s := s) p n k τ ρ u)
      (mvpolyDef_167 (s := s) n k τ u) (auxDef_2740 k γ) (mvpolyDef_111 (s := s) p n g) i ≤ S :=
    le_sup_right
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n), ∀ X,
      X ∈ Z ↔ auxDef_6793 p _ n k hn τ (auxDef_1843 n k) (Φ X) ∈
        S * submoduleDef_45 p _ _ 1 (2 * (auxDef_1843 n k : ℝ)) :=
    ⟨(S * submoduleDef_45 p _ _ 1 (2 * (auxDef_1843 n k : ℝ))).comap
      (({ toFun := auxDef_6793 p _ n k hn τ (auxDef_1843 n k)
          map_add' := aux_lem_17306 _
          map_smul' := aux_eq_lem_14415 _ } : _ →ₗ[aux_sym_1256.aux_sym_7932 p] _) ∘ₗ Φ.toLinearMap),
      fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, aux_sym_3824, -⟩ := (hC.2.2 i hi).1 f
  have aux_sym_6542 : ∀ j ≤ i, aux_sym_5167.null p _ n k (mvpolyAevalDef_69 p n ρ) τ γ (mvpolyDef_299 p n u g) j *
      submoduleDef_45 p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j h_step_37141 =>
      rw [aux_sym_319.aux_lem_6107, Submodule.sup_mul]
      refine sup_le (h_step_37141 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) hQ
      have aux_sym_7415 := aux_le_lem_7097 (n := n) hk (h_step_24289 j (by omega)).2.1
      obtain ⟨b, hb⟩ : ∃ b, auxDef_1843 n k = auxDef_1418 n k γ j + b :=
        Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * auxDef_1843 n k := by
        exact_mod_cast (show n * k + b ≤ 2 * auxDef_1843 n k by omega)
      have e := mul w (aux_sym_319.aux_lem_27139 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [aux_sym_5944, map_mul, e]
      exact Submodule.mul_mem_mul (s2 (aux_mono_lem_37 hj hw))
        (aux_sym_319.aux_lem_27139 hb' (dg b (cof A hA).2))
  have aux_sym_7269 : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hP.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (aux_sym_6542 i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((aux_sym_5944 _).2
        (mul_le_mul' s1 le_rfl (submodule_mem_of_mvpoly_prime_lem hn hnk ρ p hτ hi f du aux_sym_3824 hA).2))
    · exact (aux_sym_5944 _).2
        (mul_le_mul' (le_sup_right.trans s1) le_rfl (mem_of_mvpoly_prime_lem_7 hn hnk ρ u p hτ hρ hc hA).2)
  obtain ⟨a, ha⟩ : ∃ a, auxDef_1843 n k = auxDef_1418 n k γ i + a :=
    Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ auxDef_1843 n k := Nat.cast_le.2 (by omega)
  have h_step_11730 : (g i f : ℝ) ≤ k := Nat.cast_le.2 aux_sym_3824
  have e := mul wt (aux_mem_lem_2257 (Nat.cast_nonneg a))
  have e1 : auxDef_6793 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) n k hn τ a 1 =
      auxDef_12350 p _ n hn ^ a := by
    rw [auxDef_12350, ← pow_mul]
    exact aux_eq_lem_13152 _
  rw [← ha, mul_one, e1] at e
  rw [aux_sym_5944, e] at aux_sym_7269
  obtain ⟨α, β, γ', hα, hβ, hγ, aux_sym_3753⟩ := aux_eq_lem_8232 (k := k) hn τ ρ u p ⟨i, hi⟩ f a (g i f)
  have aux_sym_1384 : mvpolyDef_111 (ι := ι) (s := s) p n g i f =
      aux_sym_2528 p _ _ (X (auxDef_11943 ⟨i, hi⟩ f 0)) ^ g i f := by
    simp only [mvpolyDef_111, auxDef_7279, hi, ↓reduceDIte, map_X]
  rw [← aux_sym_1384] at aux_sym_3753
  have hb := coeff_mem_of_mvpoly_prime_lem hn hk τ ρ u p (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize auxDef_6793 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (auxDef_1418 n k γ i) (Φ P) = T at aux_sym_7269 aux_sym_2935 ⊢
  rw [← mul_one T, aux_sym_3753, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul aux_sym_7269 hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (aux_sym_319.aux_le_lem_7943.trans (aux_sym_319.aux_lem_27139
        (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (aux_sym_319.aux_lem_27139 (by linarith) (aux_sym_3570 aux_sym_2935 hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
      (aux_sym_319.aux_lem_27139 (by linarith) (aux_sym_3570 aux_sym_2935 hγ))

end aux_sym_4781.AuxNs1107
