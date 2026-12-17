module
public import Proofs.WittVector.WittMvpolySubmoduleEq36
public import Proofs.MvPolynomial.MvpolyPrimeFinsetMem2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section fld_951
variable {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K]

private theorem coeff_eq_lem_75 {n : ℕ} (l : ι) {j : ℕ} (h : j < n) :
    (aux_sym_3790 p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), h⟩ : aux_sym_384 fun _ : ι => n) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos h]
  rfl

private theorem coeff_eq_lem_179 {S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : aux_sym_3628 p ι S) (l : ι) {j : ℕ} (h : j < n) :
    ev K (fun _ : ι => n) z (X (⟨(l, j), h⟩ : aux_sym_384 fun _ : ι => n)) = (z l).coeff j :=
  aeval_X _ _

private theorem aux_mem_lem_440 {dep : ι → ℕ} (v : aux_sym_384 dep) : (X v : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K 1 (aux_sym_3308 p v) := by
  refine aux_iff_lem_956.2 fun a ha => ?_
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), aux_sym_377, Finsupp.weight_single]
  simp

private theorem prod_mem_lem_31 {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → AuxStruct4 K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDef_45 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ submoduleDef_45 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine aux_sym_6919.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [aux_sym_377]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_sym_3570 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem sum_prod_mem_of_finset_lem_20 {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → AuxStruct4 K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDef_85 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ submoduleDef_85 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine aux_iff_lem_956.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [aux_sym_377]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_mem_lem_745 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem aux_sym_3449 {dep : ι → ℕ} {Q : AuxStruct4 K dep} {γ γ' : ℝ} (h : Q ∈ submoduleDef_45 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ submoduleDef_45 p dep K 1 γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hγ

private def auxDef_12001 (n : ℕ) (l : ι) : {v : aux_sym_384 (fun _ : ι => n) // v.1.1 = l} ≃ Fin n where
  toFun v := ⟨v.1.1.2, v.1.2⟩
  invFun j := ⟨⟨(l, j), j.2⟩, rfl⟩
  left_inv v := by
    obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
    dsimp only at hl
    subst hl
    rfl
  right_inv _ := rfl

private theorem prod_eq_lem_7 [Fintype ι] [DecidableEq ι] {M : Type} [CommMonoid M] (n : ℕ) (l : ι)
    (f : aux_sym_384 (fun _ : ι => n) → M) :
    ∏ v, f v = (∏ j : Fin n, f ⟨(l, j), j.2⟩) * ∏ v : {v : aux_sym_384 (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : aux_sym_384 (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.prod_equiv (auxDef_12001 n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem sum_eq_lem_264 [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (f : aux_sym_384 (fun _ : ι => n) → ℝ) :
    ∑ v, f v = (∑ j : Fin n, f ⟨(l, j), j.2⟩) + ∑ v : {v : aux_sym_384 (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : aux_sym_384 (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.sum_equiv (auxDef_12001 n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem sum_eq_lem_461 [Fintype ι] {dep : ι → ℕ} (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p ω a = ∑ v, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v) := by
  rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul]

private theorem prod_eq_lem_135 [Fintype ι] {dep : ι → ℕ} (a : aux_sym_87 dep) :
    (monomial a (1 : K) : AuxStruct4 K dep) = ∏ v, X v ^ a v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private theorem coeff_prod_eq_lem_5 [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (a : aux_sym_87 fun _ : ι => n) :
    (monomial a (1 : K) : AuxStruct4 K fun _ : ι => n) =
      (∏ j : Fin n, (aux_sym_3790 p (fun _ : ι => n) K l).coeff j ^ a ⟨(l, (j : ℕ)), j.2⟩) *
        ∏ v : {v : aux_sym_384 (fun _ : ι => n) // ¬ v.1.1 = l}, X v.1 ^ a v.1 := by
  rw [prod_eq_lem_135, prod_eq_lem_7 n l]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [coeff_eq_lem_75 l j.2]
  exact rfl

private theorem aux_eq_lem_15383 {n : ℕ} (hn : 1 ≤ n) (l : ι) {j : ℕ} (h : j < n) :
    aux_sym_3308 p (dep := fun _ : ι => n) ⟨(l, j), h⟩ = (p : ℝ) ^ j / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

end fld_951

private theorem eq_of_prime_lem_156 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n = (p : ℝ) ^ i / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

private theorem mvpoly_submodule_mem_of_prime_lem_2 (hW : idealPrimeCoeffDef) {p : ℕ} [Fact p.Prime] {n k R : ℕ}
    (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R) (E : ℝ) (hn : 1 ≤ n) (h_step_19626 : ((e : ℕ) + 1 : ℝ) * E ≤ k)
    (a : aux_sym_87 fun _ : auxDef_7383 R => n) (h_step_52434 : aux_sym_377 p 1 a ≤ E) (h_step_30175 : (g : ℝ) + 1 ≤ aux_sym_377 p (auxDef_5544 R) a) :
    (monomial a (1 : aux_sym_1256.aux_sym_7932 p) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n) ∈
      (Submodule.span (aux_sym_1256.aux_sym_7932 p)
          {aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (auxDef_7383 R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F)) * submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := pow_pos hp0 _
  set W := (aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inr (e, 0))) ^ (e : ℕ) *
    aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inr (e, 1)) with h_step_33335
  set ρ := aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inl 2) - W with h_step_44124
  have hrel : mvpolyPrimeAevalDef_18 p n R F (Sum.inr e) = ρ := by
    rw [h_step_44124, h_step_33335]
    simp [mvpolyPrimeAevalDef_18, mvpolyDef_196]
  have h_step_50687 : W + ρ = aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inl 2) := by
    rw [h_step_44124]; ring
  set N : ℕ := ∑ j : Fin n, a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ * p ^ (j : ℕ) with h_step_50861
  set aux_sym_2682 : ℝ := ∑ v : {v : aux_sym_384 (fun _ : auxDef_7383 R => n) // ¬ v.1.1 = Sum.inl 2}, (a v.1 : ℝ) * aux_sym_3308 p v.1
    with h_step_13239
  have h_step_38299 : ∑ j : Fin n, (a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ : ℝ) * aux_sym_3308 p (dep := fun _ : auxDef_7383 R => n)
      ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [h_step_50861]; push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aux_eq_lem_15383 hn]; ring
  have aux_sym_8921 : aux_sym_377 p 1 a = (N : ℝ) / (p : ℝ) ^ (n - 1) + aux_sym_2682 := by
    rw [sum_eq_lem_461, sum_eq_lem_264 n (Sum.inl 2), ← h_step_38299, h_step_13239]
    simp
  have h_step_14490 : aux_sym_377 p (auxDef_5544 R) a = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [sum_eq_lem_461, sum_eq_lem_264 n (Sum.inl 2), ← h_step_38299]
    have h2 : ∑ v : {v : aux_sym_384 (fun _ : auxDef_7383 R => n) // ¬ v.1.1 = Sum.inl 2},
        (a v.1 : ℝ) * (auxDef_5544 R v.1.1.1 * aux_sym_3308 p v.1) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [auxDef_5544, v.2]
    rw [h2, add_zero]
    simp [auxDef_5544]
  have hdR : 0 ≤ aux_sym_2682 := Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (aux_lt_lem_377 (p := p) v.1).le
  have hDE : (N : ℝ) / (p : ℝ) ^ (n - 1) + aux_sym_2682 ≤ E := aux_sym_8921 ▸ h_step_52434
  have h_step_26496 : (g : ℝ) + 1 ≤ (N : ℝ) / (p : ℝ) ^ (n - 1) := h_step_14490 ▸ h_step_30175
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have he0 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
  have h_step_4308 : 0 ≤ E := by linarith
  have h_step_1651 : ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1) + aux_sym_2682) ≤ k :=
    (mul_le_mul_of_nonneg_left hDE (by linarith)).trans h_step_19626
  have h_step_43852 : E ≤ k := by nlinarith
  have h_step_43032 : (g + 1) * p ^ (n - 1) ≤ N := by
    have h1 := (le_div_iff₀ hs0).1 h_step_26496
    exact_mod_cast h1
  have h_step_33571 : ∀ b' : Fin n → ℕ, ∏ i : Fin n, W.coeff i ^ b' i ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n)
      (aux_sym_1256.aux_sym_7932 p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro b'
    refine aux_sym_3449 (prod_mem_lem_31 Finset.univ _ (fun i : Fin n => (b' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => aux_mem_lem_1507 (coeff_mem_of_prime_lem_3 n _ _ _ i) (b' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, eq_of_prime_lem_156 hn]
    ring
  have h_step_50812 : ∀ c' : Fin n → ℕ, ∏ i : Fin n, ρ.coeff i ^ c' i ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n)
      (aux_sym_1256.aux_sym_7932 p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro c'
    refine aux_sym_3449 (prod_mem_lem_31 Finset.univ _ (fun i : Fin n => (c' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => aux_mem_lem_1507 (coeff_mem_of_prime_lem_2 n _ _ _ _ i) (c' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, eq_of_prime_lem_156 hn]
    ring
  set aux_sym_6930 := ∏ v : {v : aux_sym_384 (fun _ : auxDef_7383 R => n) // ¬ v.1.1 = Sum.inl 2},
    (X v.1 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n) ^ a v.1 with h_step_36903
  have h_step_33797 : aux_sym_6930 ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 aux_sym_2682 :=
    prod_mem_lem_31 _ _ _ fun v _ => aux_mem_lem_1507 (aux_sym_6919.2 fun b hb => (aux_iff_lem_956.1 (aux_mem_lem_440 v.1) b hb).le) (a v.1)
  have hmono : (monomial a (1 : aux_sym_1256.aux_sym_7932 p) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n) =
      (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) * aux_sym_6930 := by
    rw [h_step_50687, h_step_36903]
    exact coeff_prod_eq_lem_5 n (Sum.inl 2) a
  have h_step_26873 := submodule_coeff_eq_of_witt_lem (K := aux_sym_1256.aux_sym_7932 p) n W ρ
    (fun j : Fin n => a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩)
  have aux_sym_10642 : 0 < n := by omega
  have h_step_36098 : aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p)
      (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (auxDef_7383 R) ℤ)) =
      X (⟨(Sum.inr (e, 0), 0), aux_sym_10642⟩ : aux_sym_384 fun _ : auxDef_7383 R => n) ^ p ^ (n - 1) := by
    simp only [aux_sym_2528, map_X, aeval_X]
    rw [coeff_eq_lem_75 (Sum.inr (e, 0)) aux_sym_10642] <;> exact rfl
  rw [h_step_36098, hmono]
  revert h_step_26873
  generalize (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) = z
  intro hz
  induction hz using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem z hz =>
    obtain ⟨b, c, hbc, rfl⟩ := hz
    have hsum : (∑ i : Fin n, b i * p ^ (i : ℕ)) + ∑ i : Fin n, c i * p ^ (i : ℕ) = N := by
      rw [h_step_50861, ← hbc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * aux_sym_6930 =
        (∏ i : Fin n, ρ.coeff i ^ c i) * ((∏ i : Fin n, W.coeff i ^ b i) * aux_sym_6930) := by
      rw [Finset.prod_mul_distrib]; ring
    have h_step_36819 : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * aux_sym_6930 ∈
        submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
      rw [hsplit]
      refine aux_sym_3449 (aux_sym_3570 (h_step_50812 c) (aux_sym_3570 (h_step_33571 b) h_step_33797)) ?_
      refine le_trans ?_ h_step_1651
      have hN' : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) + ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) = N := by
        exact_mod_cast hsum
      have key : ((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) +
          (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) + aux_sym_2682) =
          ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1)) + aux_sym_2682 := by
        rw [← hN', add_div]; ring
      have h3 : aux_sym_2682 ≤ ((e : ℕ) + 1 : ℝ) * aux_sym_2682 := by nlinarith
      rw [key]; nlinarith
    by_cases hc : p ^ (n - 1) ≤ ∑ i : Fin n, c i * p ^ (i : ℕ)
    ·
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right ?_) ?_
      · set finsuppDef_31 := ∏ i : Fin n, (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ : aux_sym_384 fun _ : auxDef_9981 R => n) :
          AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_9981 R => n) ^ c i with h_step_22633
        have aux_sym_398 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_9981 R => n) (mvpolyPrimeAevalDef_18 p n R F) finsuppDef_31 =
            ∏ i : Fin n, ρ.coeff i ^ c i := by
          rw [h_step_22633, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow, coeff_eq_lem_179, hrel]
        have hrm := sum_prod_mem_of_finset_lem_20 (p := p) Finset.univ (fun i : Fin n => (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ :
          aux_sym_384 fun _ : auxDef_9981 R => n) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_9981 R => n) ^ c i)
          (fun i => (c i : ℝ) * aux_sym_3308 p (dep := fun _ : auxDef_9981 R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩)
          fun i _ => aux_mem_lem_1686 (aux_mem_lem_440 _) (c i)
        have hγ : ∑ i : Fin n, (c i : ℝ) * aux_sym_3308 p (dep := fun _ : auxDef_9981 R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩ =
            ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := by
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [aux_eq_lem_15383 hn]; ring
        have hc' : (p : ℝ) ^ (n - 1) ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast hc
        have h_step_7475 : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_left _ _)
        have aux_sym_1561 : 1 ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := (one_le_div hs0).2 hc'
        have hle : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ k := by
          have := div_le_div_of_nonneg_right h_step_7475 hs0.le
          linarith
        rw [← aux_sym_398]
        refine Submodule.mem_map_of_mem (f := (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_9981 R => n)
          (mvpolyPrimeAevalDef_18 p n R F)).toLinearMap) (Submodule.mem_inf.2 ⟨?_, ?_⟩)
        · exact aux_iff_lem_1923.2 fun x hx => by rw [aux_iff_lem_956.1 hrm x hx, hγ]; exact aux_sym_1561
        · exact aux_sym_6919.2 fun x hx => by rw [aux_iff_lem_956.1 hrm x hx, hγ]; exact hle
      · refine aux_sym_3449 (aux_sym_3570 (h_step_33571 b) h_step_33797) ?_
        refine le_trans ?_ h_step_1651
        have h_step_20824 : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_right _ _)
        have h4 := div_le_div_of_nonneg_right h_step_20824 hs0.le
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (e : ℕ) + 1 by linarith)
        have h3 : aux_sym_2682 ≤ ((e : ℕ) + 1 : ℝ) * aux_sym_2682 := by nlinarith
        nlinarith
    ·
      push_neg at hc
      have hwb : g * p ^ (n - 1) ≤ ∑ i : Fin n, b i * p ^ (i : ℕ) := by nlinarith
      set v0 : aux_sym_384 (fun _ : auxDef_7383 R => n) := ⟨(Sum.inr (e, 0), 0), aux_sym_10642⟩ with h_step_54819
      have hdvd : (X v0 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n) ^ (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)) ∣
          ∏ i : Fin n, W.coeff i ^ b i := by
        by_cases hμ : (e : ℕ) ≤ n - 1
        · rw [Nat.sub_eq_zero_of_le hμ, zero_mul, mul_zero, pow_zero]
          exact one_dvd _
        · push_neg at hμ
          have hdi : ∀ i : Fin n, (X v0 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ)) ∣ W.coeff i := fun i => by
            have h1 := hW p (auxDef_7383 R) (fun _ => n) (Sum.inr (e, 0)) (Sum.inr (e, 1)) e i i.2 (by omega)
            rw [Ideal.mem_span_singleton] at h1
            exact dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_right _ (by omega))) h1
          have h2 := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
            (fun i : Fin n => (X v0 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i))
            (fun i : Fin n => W.coeff i ^ b i) fun i _ => by rw [pow_mul]; exact pow_dvd_pow_of_dvd (hdi i) _
          rw [Finset.prod_pow_eq_pow_sum] at h2
          refine dvd_trans (pow_dvd_pow _ ?_) h2
          rw [show ∑ i : Fin n, ((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i =
              ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          calc p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g) = ((e : ℕ) - (n - 1)) * (g * p ^ (n - 1)) := by ring
            _ ≤ ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) := Nat.mul_le_mul_left _ hwb
      obtain ⟨t, ht⟩ := hdvd
      have hfac : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * aux_sym_6930 =
          (X v0 ^ p ^ (n - 1)) ^ (((e : ℕ) - (n - 1)) * g) * (t * (∏ i : Fin n, ρ.coeff i ^ c i) * aux_sym_6930) := by
        rw [hsplit, ht, ← pow_mul]; ring
      rw [hfac]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine mem_of_prime_lem_53 (a := Finsupp.single v0 (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)))
        (fun _ => zero_le_one) ?_
      rw [← X_pow_eq_monomial, pow_mul, ← hfac]
      exact h_step_36819

theorem aux_lem_13373 (hW : idealPrimeCoeffDef) : mvpolySubmodulePrimeDef_2 := by
  intro p _ n k R F g e E P hn h_step_19626 hP
  classical
  obtain ⟨h_step_36498, h_step_38128⟩ := Submodule.mem_inf.1 hP
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : aux_sym_1256.aux_sym_7932 p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _
    (mvpoly_submodule_mem_of_prime_lem_2 hW F g e E hn h_step_19626 a (aux_sym_6919.1 h_step_36498 a ha) (aux_iff_lem_1923.1 h_step_38128 a ha))

end aux_sym_5167.AuxNs191
