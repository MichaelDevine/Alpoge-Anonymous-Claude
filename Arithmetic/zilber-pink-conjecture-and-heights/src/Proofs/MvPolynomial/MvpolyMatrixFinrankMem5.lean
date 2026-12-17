import Proofs.MvPolynomial.MvpolyMatrixSubmodule73
import Proofs.MvPolynomial.MvpolyMatrixTraceIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.AuxNs5612.H
export aux_sym_6671.aux_sym_7303 (aux_sym_1830 AuxNs173 finrankSubmoduleComplexDef_6 AuxNs188 aux_sym_10453 auxDef_3761 auxDef_502 traceSubmoduleDef auxDef_388 submoduleRingHomComplexDef_3 aux_sym_9070 AuxNs223 AuxNs2654 complexDef_293 auxDef_12252 auxDef_8730 auxDef_6616 AuxStruct302 auxDef_1129 detDef_6 auxDef_12462 linIndepComplexDef_14)
open MvPolynomial Matrix W W.AuxNs3346 aux_sym_7188.A aux_sym_10278.AuxNs3009
variable {A κ ι : Type} {β β' : ℝ} {d d' : ℕ}
theorem sum_of_complex_lem_25 (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, aux_sym_1830 β (f i)) (c : s.card ≤ Real.exp β') : aux_sym_1830 (β' + β) (∑ i ∈ s, f i) := by
  simpa using aux_sym_7303.P.aux_sym_378 s 1 f h (by simpa using c)
theorem of_complex_lem_708 {x y : ℂ} (a : aux_sym_1830 β x) (b : aux_sym_1830 β y) : aux_sym_1830 (2 + β) (x - y) := by
  have := sum_of_complex_lem_25 (β := β) (β' := 2) Finset.univ (f := fun c : Bool => cond c x ((-1) ^ 1 * y))
    (fun i _ => by cases i; exacts [aux_sym_7303.P.aux_sym_6061 b 1, a]) (by simpa using ex 2)
  simpa [sub_eq_add_neg] using this
theorem card_sum_of_complex_lem {σ τ : Type} [Fintype ι] [Nonempty ι] {t : σ → ℂ} (t0 : t ≠ 0) {u : ι → τ → ℂ} (h : ∀ q, AuxNs173 β (Sum.elim t (u q))) :
    AuxNs173 (Fintype.card ι + Fintype.card ι * β) (Sum.elim t (∑ q, u q)) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  replace hi : t i ≠ 0 := hi
  choose s s0 s1 using fun q => (h q).2
  have k : ∀ q x, aux_sym_1830 β (s q * x) → aux_sym_1830 (Fintype.card ι * β) ((∏ q, s q * t i) / t i * x) := fun q x hx => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), mul_right_comm, mul_div_cancel_right₀ _ hi, mul_right_comm]
    refine aux_sym_7303.P.mono (aux_sym_7303.P.mul hx (aux_sym_7303.P.aux_decl_100 _ _ (fun _ => β) fun q _ => s1 q (.inl i))) (le_of_eq ?_)
    rw [Finset.add_sum_erase _ (fun _ => β) (Finset.mem_univ q)]
    simp
  refine ⟨fun e => hi (congrFun e (.inl i)), _, div_ne_zero ((Finset.prod_ne_zero_iff (s := .univ)).2 fun q _ => mul_ne_zero (s0 q) hi) hi, ?_⟩
  rintro (j | j)
  · exact aux_sym_7303.P.mono (k (Classical.arbitrary ι) _ (s1 _ (.inl j))) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [Sum.elim_inr, Finset.sum_apply, Finset.mul_sum]
    exact sum_of_complex_lem_25 _ (fun q _ => k q _ (s1 q (.inr j))) (ex _)
theorem of_complex_lem_125 {σ τ : Type} {t t' : σ → ℂ} (t0 : t ≠ 0) (t1 : t' ≠ 0) {u : τ → ℂ} {J : ℂ} (aux_sym_9461 : J ≠ 0) (k : ℕ)
    (h : AuxNs173 β (Sum.elim (fun i => t' i ^ k) u)) (h' : AuxNs173 β' (Sum.elim t' (J • t))) :
    AuxNs173 (β + k * β') (Sum.elim (fun i => t i ^ k) fun j => u j / J ^ k) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 t1
  obtain ⟨-, s, s0, s1⟩ := h
  obtain ⟨-, r, aux_sym_6612, r1⟩ := h'
  refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), s * (t' i' * r * J) ^ k,
    mul_ne_zero s0 (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hi' aux_sym_6612) aux_sym_9461)), ?_⟩
  rintro (j | j)
  · convert aux_sym_7303.P.mul (s1 (.inl i')) (aux_sym_7303.P.pow (r1 (.inr j)) k) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    ring
  · convert aux_sym_7303.P.mul (s1 (.inr j)) (aux_sym_7303.P.pow (r1 (.inl i')) k) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, mul_pow]
    field_simp

def aux_sym_8288 (β : ℝ) (d : ℕ) (P : MvPolynomial κ ℂ) : Prop := P.IsHomogeneous d ∧ ∀ (b : ℝ) x, (∀ i, aux_sym_1830 b (x i)) → aux_sym_1830 (β + d * b) (eval x P)
variable {P P' : MvPolynomial κ ℂ}
theorem aux_sym_8288.mono (h : aux_sym_8288 β d P) (l : β ≤ β') : aux_sym_8288 β' d P := by
  exact ⟨h.1, fun b x hx => aux_sym_7303.P.mono (h.2 b x hx) (by linarith)⟩
theorem aux_sym_8288.pow (h : aux_sym_8288 β d P) (n : ℕ) : aux_sym_8288 (n * β) (n * d) (P ^ n) := by
  refine ⟨mul_comm d n ▸ h.1.pow n, fun b x hx => ?_⟩
  rw [map_pow]
  exact aux_sym_7303.P.mono (aux_sym_7303.P.pow (h.2 b x hx) n) (le_of_eq (by push_cast; ring))
theorem sum_of_mvpoly_complex_lem_2 [Fintype ι] {u : ι → MvPolynomial κ ℂ} (h : ∀ i, aux_sym_8288 0 d (u i)) {c : ι → ℂ} (hc : ∀ i, aux_sym_1830 β (c i))
    (l : Fintype.card ι ≤ Real.exp β') : aux_sym_8288 (β' + β) d (∑ i, c i • u i) := by
  refine ⟨(homogeneousSubmodule κ ℂ d).sum_mem fun i _ => Submodule.smul_mem _ _ (h i).1, fun b x hx => ?_⟩
  simp only [map_sum, smul_eval]
  exact aux_sym_7303.P.mono (sum_of_complex_lem_25 _ (fun i _ => aux_sym_7303.P.mul (hc i) ((h i).2 b x hx)) l) (le_of_eq (by ring))
variable [Fintype κ]
theorem aux_lem_1797 [DecidableEq κ] (μ : aux_sym_10920 κ d) : aux_sym_8288 0 d (aux_sym_1403 μ) := by
  refine ⟨aux_lem_21225 μ, fun b x hx => ?_⟩
  rw [aux_sym_1403, eval_monomial, one_mul, Finsupp.prod_pow]
  refine aux_sym_7303.P.mono (aux_sym_7303.P.aux_decl_100 _ _ (fun o => μ.1 o * b) fun o _ => aux_sym_7303.P.pow (hx o) _) ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_eq_lem_648, zero_add]
theorem card_of_coeff_lem (h : P.IsHomogeneous d) (c : ∀ μ, aux_sym_1830 β (P.coeff μ)) : aux_sym_8288 (Fintype.card κ * d + β) d P := by
  classical
  obtain ⟨v, rfl⟩ := complex_eq_of_mvpoly_lem_2 h
  refine sum_of_mvpoly_complex_lem_2 aux_lem_1797 (fun μ => ?_) ?_
  · convert c μ.1
    rw [G, coeff_sum, Finset.sum_eq_single μ (fun ν _ hν => ?_) (by simp)]
    · simp [aux_sym_1403]
    · rw [aux_sym_1403, coeff_smul, coeff_monomial, ite_eq_right fun e => hν (Subtype.ext e), smul_zero]
  · rw [Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast card_le_lem_83 κ d) (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp d) _)

theorem aux_sym_6351 {Y : Set A} {z : A → κ → ℂ} {e Δ Q m ρ : ℕ} {B : ℝ} (h : aux_sym_10453 Y 1 z e Δ Q B) (aux_sym_9577 : 0 ≤ B) (aux_sym_3389 : 0 ≤ β) (hQ : d' + d ≤ Q)
    {E : Fin m → MvPolynomial κ ℂ} (hE : ∀ j, aux_sym_8288 β d (E j)) (hρ : (m + 1) * (Δ * (d' + 1) ^ e) ≤ ρ) :
    ∃ N ≤ ρ, ∃ R : Fin N → Fin m → MvPolynomial κ ℂ, (∀ t j, aux_sym_8288 (ρ + ρ * (2 + (β + Q * B) + ρ)) d' (R t j)) ∧
      (∀ t i j, ∀ y ∈ Y, eval (z y) (R t i * E j - R t j * E i) = 0) ∧ ∀ R' : Fin m → MvPolynomial κ ℂ,
        (∀ j, (R' j).IsHomogeneous d') → (∀ i j, ∀ y ∈ Y, eval (z y) (R' i * E j - R' j * E i) = 0) →
          ∃ c : Fin N → ℂ, ∀ j, ∀ y ∈ Y, eval (z y) (R' j) = ∑ t, c t * eval (z y) (R t j) := by
  classical
  obtain ⟨S, sY, s1, s2⟩ := h.aux_sym_8060
  choose! l aux_sym_7933 l1 using s1
  obtain ⟨r, r1, I, ⟨J, aux_sym_7167⟩, aux_sym_4350⟩ := complex_sum_ne_zero_of_lin_indep_lem (fun (y : Y) (μ : aux_sym_10920 κ d') => eval (z y) (aux_sym_1403 μ)) (Δ * (d' + 1) ^ e) fun r J aux_sym_5952 =>
    h.deg d' r (fun i => aux_sym_1403 (J i)) (fun i => aux_lem_21225 _) aux_sym_5952
  choose w hw using aux_sym_4350 J aux_sym_7167
  let R : (Fin m × Fin r → ℂ) → Fin m → MvPolynomial κ ℂ := fun x j => ∑ a, x (j, a) • aux_sym_1403 (J a)
  have aux_sym_2058 : ∀ x j, (R x j).IsHomogeneous d' := fun x j =>
    (homogeneousSubmodule κ ℂ d').sum_mem fun i _ => Submodule.smul_mem _ _ (aux_lem_21225 _)
  have re : ∀ x j p, eval p (R x j) = ∑ a, x (j, a) * eval p (aux_sym_1403 (J a)) := fun x j p => by simp only [R, map_sum, smul_eval]
  have r2 : ∀ x i j, (R x i * E j - R x j * E i).IsHomogeneous (d' + d) := fun x i j =>
    ((aux_sym_2058 x i).mul (hE j).1).sub ((aux_sym_2058 x j).mul (hE i).1)
  let a : S × Fin m × Fin m → Fin m × Fin r → ℂ := fun p q =>
    (if q.1 = p.2.1 then eval (l p.1 • z p.1) (aux_sym_1403 (J q.2)) * eval (l p.1 • z p.1) (E p.2.2) else 0) -
      if q.1 = p.2.2 then eval (l p.1 • z p.1) (aux_sym_1403 (J q.2)) * eval (l p.1 • z p.1) (E p.2.1) else 0
  have a1 : ∀ p x, a p ⬝ᵥ x = l p.1 ^ (d' + d) * eval (z p.1) (R x p.2.1 * E p.2.2 - R x p.2.2 * E p.2.1) := fun p x => by
    rw [← aux_eq_lem_10476 (r2 x _ _), map_sub, map_mul, map_mul, re, re]
    simp only [a, dotProduct, Fintype.sum_prod_type_right, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have a2 : ∀ (y : S) μ j (c : Prop) [Decidable c], aux_sym_1830 (β + Q * B)
      (if c then eval (l y • z y) (aux_sym_1403 (d := d') μ) * eval (l y • z y) (E j) else 0) := fun y μ j c _ => by
    have k : ∀ i, aux_sym_1830 B ((l y • z y) i) := fun i => by simpa using l1 y y.2 i
    split_ifs
    · refine aux_sym_7303.P.mono (aux_sym_7303.P.mul ((aux_lem_1797 μ).2 B _ k) ((hE j).2 B _ k)) ?_
      have : ((d' + d : ℕ) : ℝ) * B ≤ Q * B := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) aux_sym_9577
      push_cast at this
      linarith
    · exact aux_sym_7303.P.aux_sym_256
  have c1 : Fintype.card (Fin m × Fin r) ≤ ρ := by
    simpa using (Nat.mul_le_mul m.le_succ r1).trans hρ
  have fr : ∀ V : Submodule ℂ (Fin m × Fin r → ℂ), Module.finrank ℂ V ≤ ρ := fun V =>
    (Submodule.finrank_le _).trans ((Module.finrank_fintype_fun_eq_card ℂ).le.trans c1)
  have sp := aux_sym_7303.P.aux_sym_6646 _ _ a _ ρ (by positivity) (fun p q => of_complex_lem_708 (a2 _ _ _ _) (a2 _ _ _ _)) (fr _)
  obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, aux_sym_1830 (ρ * (2 + (β + Q * B) + ρ)) (v j)}
  refine ⟨_, fr _, fun t => R (v t), fun t j => sum_of_mvpoly_complex_lem_2 (fun _ => aux_lem_1797 _) (fun _ => (v1 t).2 _) (le_trans ?_ (ex _)),
    fun t i j => s2 _ hQ _ (r2 _ i j) fun y hy => ?_, fun R' h1 h2 => ?_⟩
  · rw [Fintype.card_fin]
    exact Nat.cast_le.2 (r1.trans ((Nat.le_mul_of_pos_left _ m.succ_pos).trans hρ))
  · exact (mul_eq_zero.1 ((a1 (⟨y, hy⟩, i, j) _).symm.trans ((v1 t).1 _))).resolve_left (pow_ne_zero _ (aux_sym_7933 y hy))
  · choose u hu using fun j => complex_eq_of_mvpoly_lem_2 (h1 j)
    let x : Fin m × Fin r → ℂ := fun q => ∑ μ, u q.1 μ * w μ q.2
    have x1 : ∀ j, ∀ y ∈ Y, eval (z y) (R' j) = eval (z y) (R x j) := fun j y hy => by
      rw [← hu, eval_eq_of_complex_lem_8, re]
      simp only [x, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      beta_reduce
      rw [hw μ ⟨y, hy⟩, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (v2.ge (sp x fun p => by
      have := h2 p.2.1 p.2.2 _ (sY p.1.2)
      rw [a1]
      simp only [map_sub, map_mul, x1 _ _ (sY p.1.2)] at this ⊢
      rw [this, mul_zero]))
    refine ⟨c, fun j y hy => ?_⟩
    rw [x1 j y hy, ← hc]
    simp only [re, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

end aux_sym_6671.aux_sym_10278.AuxNs5612.H
