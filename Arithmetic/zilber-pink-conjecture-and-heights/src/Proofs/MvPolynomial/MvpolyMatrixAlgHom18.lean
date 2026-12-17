import Proofs.NumberField.NumberFieldMvpolyMatrix119

set_option autoImplicit false
noncomputable section
namespace AuxNs893.AuxNs643.MvpolyMatrixNs12
open Matrix Complex aux_sym_9078 aux_sym_2832 Filter Topology
open MvPolynomial (aeval X rename)
open aux_sym_3620 (aux_sym_6058 aux_sym_8248 Le)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_9930 aux_sym_3795 aux_decl_452)
open aux_sym_2832.aux_sym_7288.aux_sym_2880
open AuxNs893.H (aux_sym_135)

theorem of_complex_lem_135 {γ γ' ν ν' : Type} [Fintype ν] [Fintype ν'] {Y Y' : ℕ} {κ : γ → ℂ} {κ' : γ' → ℂ} {x v : ν' → ℂ}
    (h : AuxNs4853 Y' κ' x v) (l : Y ≤ Y') (hκ : ∀ i, ∃ j, κ' j = κ i) (e : ν → ν') : AuxNs4853 Y κ (x ∘ e) (v ∘ e) := by
  obtain ⟨y, a1, a2, a3, aux_sym_6438⟩ := h
  choose b hb using hκ
  have k : ∀ w : ν' → ℂ, Sum.elim κ' w ∘ Sum.map b e = Sum.elim κ (w ∘ e) := fun w => by
    rw [Sum.elim_comp_map, show κ' ∘ b = κ from funext hb]
  refine ⟨fun s => y s ∘ e, analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 a1 (e i), congrArg (· ∘ e) a2,
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 a3 (e i), fun f s h0 => ?_⟩
  simpa only [MvPolynomial.aeval_rename, k] using
    aux_sym_6438 _ (of_mvpoly_lem_49 (s.mono l) (Sum.map b e)) (by rwa [MvPolynomial.aeval_rename, k])

variable {ι κ : Type} [Fintype ι] {Y : ℕ}
theorem aux_mem_lem_1065 {k : AuxStruct297} {z v : ι → k} (h : v ∈ submoduleFinsetAevalDef Y z) : aux_sym_135 v ∈ submoduleFinsetAevalDef Y (aux_sym_135 z) := fun f s h0 =>
  (aeval_eq_of_mvpoly_ring_hom_lem_30 (algebraMap k ℂ) f).2.symm.trans ((congrArg _ (h f s ((algebraMap k ℂ).injective
    ((aeval_eq_of_mvpoly_ring_hom_lem_30 (v := v) (algebraMap k ℂ) f).1.trans (h0.trans (map_zero _).symm))))).trans (map_zero _))

variable {z v : ι → ℂ}
theorem aux_lem_13938 {j : ι} (h : z j ≠ 0) (a : ℕ) : aux_sym_3308 z v (X j ^ a) = z j ^ a * (a * ((z j)⁻¹ * v j)) := by
  induction a with
  | zero => simpa using aux_lem_13682 (z := z) (v := v) 1
  | succ a ih =>
    rw [pow_succ, aux_lem_28156, ih, aux_lem_24532, map_pow, MvPolynomial.aeval_X]
    push_cast; field_simp; ring
theorem sum_prod_eq_of_finset_lem_33 (s : Finset κ) {m : κ → ι} (h : ∀ i, z (m i) ≠ 0) (a : κ → ℕ) :
    aux_sym_3308 z v (∏ i ∈ s, X (m i) ^ a i) = (∏ i ∈ s, z (m i) ^ a i) * ∑ i ∈ s, a i * ((z (m i))⁻¹ * v (m i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using aux_lem_13682 (z := z) (v := v) 1
  | cons i s hi ih =>
    simp only [Finset.prod_cons, Finset.sum_cons, aux_lem_28156, ih, aux_lem_13938 (h i), map_pow, map_prod, MvPolynomial.aeval_X]
    ring
omit [Fintype ι] in
theorem aux_lem_8133 (s : Finset κ) (m : κ → ι) (a : κ → ℕ) : aux_sym_4958 (∏ i ∈ s, X (m i) ^ a i) (∑ i ∈ s, a i) 1 := by
  induction s using Finset.cons_induction with
  | empty => exact aux_sym_4958.aux_sym_62
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (((aux_sym_4958.X _).pow _).mul ih).mono (by simp) (by simp)

theorem aux_sym_8121 [Fintype κ] (h : v ∈ submoduleFinsetAevalDef Y z) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (hn : ∀ i, (n i).natAbs ≤ N)
    (l : Fintype.card κ * N + 1 ≤ Y) (h0 : ∀ i, z (m i) ≠ 0) (e : ∏ i, z (m i) ^ n i = 1) :
    ∑ i, n i * ((z (m i))⁻¹ * v (m i)) = 0 := by
  have p : ∀ a : κ → ℕ, (∀ i, a i ≤ N) → aux_sym_4958 (∏ i, X (m i) ^ a i) Y 1 := fun a ha => (aux_lem_8133 _ m a).mono
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ha i).trans (Nat.le_of_succ_le l)) le_rfl
  have q : ∏ i, z (m i) ^ (n i).toNat = ∏ i, z (m i) ^ (-n i).toNat := by
    rw [← one_mul (∏ i, z (m i) ^ (-n i).toNat), ← e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (h0 i)]; congr 1; omega
  have := h _ (((p (fun i => (n i).toNat) fun i => by have := hn i; omega).aux_sym_60
    (p (fun i => (-n i).toNat) fun i => by have := hn i; omega)).mono le_rfl
      (one_add_one_eq_two.le.trans (le_self_pow₀ one_le_two (by omega))))
    (by simp only [map_sub, map_prod, map_pow, MvPolynomial.aeval_X, q, sub_self])
  rw [aux_lem_14961, sum_prod_eq_of_finset_lem_33 _ h0, sum_prod_eq_of_finset_lem_33 _ h0, q, ← mul_sub, ← Finset.sum_sub_distrib] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)))
  rw [← sub_mul]
  congr 1
  exact_mod_cast (Int.toNat_sub_toNat_neg (n i)).symm
theorem sum_eq_of_card_prod_lem [Fintype κ] (h : v ∈ submoduleFinsetAevalDef Y z) (j : ι) (a : ℤ) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (ha : a.natAbs ≤ N)
    (hn : ∀ i, (n i).natAbs ≤ N) (l : (Fintype.card κ + 1) * N + 1 ≤ Y) (hj : z j ≠ 0) (h0 : ∀ i, z (m i) ≠ 0)
    (e : z j ^ a = ∏ i, z (m i) ^ n i) : a * ((z j)⁻¹ * v j) = ∑ i, n i * ((z (m i))⁻¹ * v (m i)) := by
  have := aux_sym_8121 h (fun o : Option κ => o.elim j m) (fun o => o.elim (-a) n) (N := N)
    (Option.forall.2 ⟨(Int.natAbs_neg a).le.trans ha, hn⟩) (by rwa [Fintype.card_option]) (Option.forall.2 ⟨hj, h0⟩) (by
      simp only [Fintype.prod_option, Option.elim, ← e, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero a hj)])
  simp only [Fintype.sum_option, Option.elim, Int.cast_neg] at this
  linear_combination -this

theorem sum_prod_eq_of_finset_lem_13 {x : ℂ} (h : x ≠ 0) (s : Finset κ) (e : κ → ℤ) : x ^ ∑ i ∈ s, e i = ∏ i ∈ s, x ^ e i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ h, ih]

variable {g r M : ℕ}
theorem eq_of_complex_lem_302 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {c₀ c₁ : aux_sym_6119 g M} {z : Fin g → ℂ} (w : Fin g → ℂ) (h0 : aux_sym_3795 M τ c₀ z ≠ 0)
    (h1 : aux_sym_3795 M τ c₁ z ≠ 0) (e : aux_sym_6119 g M) :
    aux_decl_452 M τ c₀ z w e = aux_sym_3795 M τ e z / aux_sym_3795 M τ c₁ z * aux_decl_452 M τ c₀ z w c₁ + aux_sym_3795 M τ c₁ z / aux_sym_3795 M τ c₀ z * aux_decl_452 M τ c₁ z w e := by
  have k : ∀ c e : aux_sym_6119 g M, aux_sym_3795 M τ c z ≠ 0 → aux_decl_452 M τ c z w e = (deriv (fun s : ℂ => aux_sym_3795 M τ e (z + s • w)) 0 * aux_sym_3795 M τ c z -
      aux_sym_3795 M τ e z * deriv (fun s : ℂ => aux_sym_3795 M τ c (z + s • w)) 0) / aux_sym_3795 M τ c z ^ 2 := fun c e hc => by
    have := ((complex_deriv_lem_195 h e z w 0).hasDerivAt.fun_div (complex_deriv_lem_195 h c z w 0).hasDerivAt (by rwa [zero_smul, add_zero])).deriv
    rwa [zero_smul, add_zero] at this
  rw [k _ _ h0, k _ _ h0, k _ _ h1]
  field_simp
  ring
theorem aux_eq_zero_lem_391 {Δ : aux_sym_3628 (g + r)} {S : aux_sym_3628 r} (h : Δ.IsSymm) (h0 : aux_sym_358 Δ = 0) (hS : S.IsSymm) :
    (Δ + aux_sym_161 g S).IsSymm ∧ aux_sym_358 (Δ + aux_sym_161 g S) = 0 ∧ ∀ o, aux_sym_2814 (Δ + aux_sym_161 g S) o = aux_sym_2814 Δ o ∧
      aux_decl_238 (Δ + aux_sym_161 g S) o = aux_decl_238 Δ o + aux_sym_154 S o := by
  have a2 : aux_sym_5578 (Δ + aux_sym_161 g S) = aux_sym_5578 Δ := by ext i j; simp [aux_sym_5578, aux_sym_161]
  have a3 : (Δ + aux_sym_161 g S).submatrix (Fin.natAdd g) (Fin.natAdd g) = Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + S := by
    ext i j; simp [aux_sym_161]
  refine ⟨h.add ((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _), ?_, fun o => ⟨by rw [aux_sym_2814, a2, aux_sym_2814], ?_⟩⟩
  · rw [← h0]; ext i j; simp [aux_sym_358, aux_sym_161]
  · simp only [aux_decl_238, a3, aux_sym_154, add_mulVec, dotProduct_add, add_div]

theorem aux_lem_12728 (aux_sym_9548 : auxDef_8815) : auxDef_10400 := by
  classical
  intro g r M k _ 𝒳 α γ _ _ _ D N κ ok hκ X' Y hN st v aux_sym_6589
  have hx : ∀ c j, aux_sym_135 D.x (c, j) = aux_sym_10007 c.1 D.e D.T j := ok.x
  obtain ⟨Δ, d1, d2, d3⟩ := ok.tan (aux_sym_135 v ∘ fun p => (D.c₀, .inl p)) (by
    have := of_complex_lem_135 (κ := fun o : Option (aux_sym_6119 g M) => o.elim (aux_sym_7288.aux_sym_9820 M) (aux_sym_177 M (D.c₀.1 none) (aux_sym_358 D.T)))
      (aux_sym_9548 _ _ k X' Y κ D.x st v aux_sym_6589) (hN.trans ((aux_sym_3620.aux_le_lem_8309 4 X').trans st.le)) (Option.forall.2
        ⟨(hκ ⟨.inr none, rfl⟩).imp fun j e => (congrArg Subtype.val e).trans ok.ζ,
          fun c => (hκ ⟨.inr (some (0, c)), rfl⟩).imp fun j e => (congrArg Subtype.val e).trans (ok.u c)⟩)
      fun p => (D.c₀, .inl p)
    rwa [show (aux_sym_135 D.x ∘ fun p => (D.c₀, .inl p)) = fun p => aux_sym_2832.co M D.T p / aux_sym_2832.co M D.T (p.1, D.c₀.1 p.1) from
      funext fun p => hx _ _] at this)
  have aux_sym_5955 : aux_sym_135 v ∈ submoduleFinsetAevalDef (aux_sym_8248 4 X') (aux_sym_135 D.x) := aux_mem_lem_1065 (aux_mem_lem_1408 (aux_iff_lem_1940.1 aux_sym_6589) Sum.inr)
  have aux_sym_5630 : ∀ (c : aux_sym_2711 M D.T) o, aux_sym_3795 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o) ≠ 0 := fun c o =>
    left_ne_zero_of_mul (aux_sym_2649 (M := M) ok.mem.1 o _ ▸ c.2 o)
  have x1 : ∀ (c : aux_sym_2711 M D.T) o b, aux_sym_135 D.x (c, .inl (o, b)) =
      aux_sym_3795 M (aux_sym_358 D.T) b (aux_sym_2814 D.T o) / aux_sym_3795 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o) := fun c o b => by
    rw [hx, aux_sym_10007, Sum.elim_inl, aux_sym_2649 ok.mem.1, aux_sym_2649 ok.mem.1, mul_div_mul_right _ _ (AuxNs6879.aux_ne_zero_lem_866 _)]
  have aux_sym_9368 : ∀ (c : aux_sym_2711 M D.T) χ, aux_sym_135 D.x (c, .inr χ) = ∏ o, aux_sym_2832.co M D.T (o, c.1 o) ^ D.e χ o := fun c χ => hx c _
  have aux_sym_9616 : ∀ (c : aux_sym_2711 M D.T) χ, aux_sym_135 D.x (c, .inr χ) ≠ 0 := fun c χ =>
    aux_sym_9368 c χ ▸ Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o)
  have aux_sym_3759 : 65536 ≤ N := ok.aux_sym_7269
  have h_step_42461 : Fintype.card (aux_sym_6554 r) ≤ N := (Fintype.card_le_of_injective (β := α ⊕ AuxNs4034 g r M 𝒳)
    (fun o => .inr (.inl (o, true, none))) fun a b e => by simpa using e).trans ((Nat.le_add_left _ _).trans ok.card)
  have sz : (N + 2) * N + 1 ≤ aux_sym_8248 4 X' := (Le.add (Le.mul (Le.add (Le.aux_decl_256 hN) Le.aux_sym_373) (Le.aux_decl_256 hN)) Le.aux_sym_373 : Le 4 X' _) st.aux_sym_7269
  have sz' : ∀ a ≤ N + 1, (a + 1) * N + 1 ≤ aux_sym_8248 4 X' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_right N (Nat.succ_le_succ h))).trans sz
  obtain ⟨n, s, b, n0, n1, aux_sym_6544⟩ := ok.cons
  obtain ⟨f, hf⟩ : ∃ f : aux_sym_2711 M D.T → 𝒳 → ℂ, ∀ c χ, f c χ = (aux_sym_135 D.x (c, .inr χ))⁻¹ * aux_sym_135 v (c, .inr χ) := ⟨_, fun _ _ => rfl⟩
  have A : ∀ c χ, f c χ = f D.c₀ χ + ∑ o, D.e χ o * (aux_sym_2217 M D.T Δ (c.1 o) o 0 0 - aux_sym_2217 M D.T Δ (D.c₀.1 o) o 0 0) := fun c χ => by
    have := sum_eq_of_card_prod_lem aux_sym_5955 (c, .inr χ) 1 (fun o : Option (aux_sym_6554 r) => o.elim (D.c₀, .inr χ) fun o => (D.c₀, .inl (o, c.1 o)))
      (fun o => o.elim 1 (D.e χ)) (N := N) (le_trans (by norm_num) aux_sym_3759)
      (Option.forall.2 ⟨le_trans (by norm_num) aux_sym_3759, (ok.e χ).2⟩)
      (sz' _ (Fintype.card_option.le.trans (Nat.succ_le_succ h_step_42461))) (aux_sym_9616 c χ)
      (Option.forall.2 ⟨aux_sym_9616 _ χ, fun o => (x1 _ o _).trans_ne (div_ne_zero (aux_sym_5630 c o) (aux_sym_5630 _ o))⟩) (by
        rw [Fintype.prod_option]
        simp only [Option.elim_none, Option.elim_some, zpow_one, aux_sym_9368]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun o _ => by rw [← mul_zpow, hx, aux_sym_10007, Sum.elim_inl, mul_div_cancel₀ _ (D.c₀.2 o)])
    rw [Fintype.sum_option] at this
    simp only [Option.elim_none, Option.elim_some, Int.cast_one, one_mul, ← hf] at this
    refine this.trans (congrArg _ (Finset.sum_congr rfl fun o _ => congrArg _ ?_))
    have l := eq_of_complex_lem_15 ok.mem.2 (aux_sym_2814 D.T o) (aux_sym_2814 Δ o) (s := 0) (c₁ := D.c₀.1 o) (e := c.1 o)
      (by rw [zero_smul, add_zero]; exact aux_sym_5630 _ o) (by rw [zero_smul, add_zero]; exact aux_sym_5630 c o)
    rw [zero_smul, add_zero] at l
    rw [x1, show aux_sym_135 v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), aux_sym_2217, aux_sym_2217, add_sub_add_right_eq_sub]
    exact l
  have B : ∀ χ, n * f D.c₀ χ = ∑ μ ∈ s, D.e χ (some μ) * f D.c₀ (b μ) := fun χ => by
    have := sum_eq_of_card_prod_lem aux_sym_5955 (D.c₀, .inr χ) n (fun μ : s => (D.c₀, .inr (b μ))) (fun μ => D.e χ (some μ)) n1 (fun _ => (ok.e χ).2 _)
      (sz' _ ((Fintype.card_le_of_injective (β := aux_sym_6554 r) (fun μ : s => some μ.1)
        fun a b e => Subtype.ext (Option.some.inj e)).trans (h_step_42461.trans N.le_succ))) (aux_sym_9616 _ _) (fun _ => aux_sym_9616 _ _) (by
        rw [Finset.prod_coe_sort s fun μ => aux_sym_135 D.x (D.c₀, .inr (b μ)) ^ D.e χ (some μ)]
        simp only [aux_sym_9368, ← Finset.prod_zpow, ← _root_.zpow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun o _ => ?_
        rw [mul_comm, aux_sym_6544, sum_prod_eq_of_finset_lem_13 (D.c₀.2 o)]
        exact Finset.prod_congr rfl fun μ _ => by rw [mul_comm])
    simp only [← hf] at this
    exact this.trans (Finset.sum_coe_sort s fun μ => (D.e χ (some μ) : ℂ) * f D.c₀ (b μ))
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝒳 → ℂ, ∀ χ, φ χ = f D.c₀ χ - ∑ o, D.e χ o * aux_sym_2217 M D.T Δ (D.c₀.1 o) o 0 0 := ⟨_, fun _ => rfl⟩
  have C : ∀ χ, n * φ χ = ∑ μ ∈ s, D.e χ (some μ) * φ (b μ) := fun χ => by
    simp only [hφ, mul_sub, B, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, aux_sym_6544, Int.cast_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  obtain ⟨S, s1, s2⟩ := eq_of_complex_lem_194 (fun o : aux_sym_6554 r => o.elim 0 fun μ => if μ ∈ s then φ (b μ) / (n * (2 * Real.pi * I)) else 0) rfl
  have F : ∀ χ, ∑ o, D.e χ o * (2 * Real.pi * I * aux_sym_154 S o) = φ χ := fun χ => by
    have n' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n0
    have := two_pi_I_ne_zero
    refine mul_left_cancel₀ n' ?_
    rw [C, Fintype.sum_option, s2, Option.elim_none, mul_zero, mul_zero, zero_add, Finset.mul_sum,
      ← Finset.sum_subset s.subset_univ fun μ _ h => by rw [s2, Option.elim_some, if_neg h]; ring]
    refine Finset.sum_congr rfl fun μ h => ?_
    rw [s2, Option.elim_some, if_pos h]
    generalize 2 * (Real.pi : ℂ) * I = p at this ⊢
    field_simp
  obtain ⟨e1, e2, aux_sym_7858⟩ := aux_eq_zero_lem_391 d1 d2 s1
  refine ⟨_, e1, e2, fun c => ⟨fun ⟨o, p⟩ => ?_, fun χ => ?_⟩⟩
  · have := aux_sym_5955 (X (c, .inl (o, p)) * X (D.c₀, .inl (o, c.1 o)) - X (D.c₀, .inl (o, p)))
      (aux_sym_10453.mono (Y := 2) ((((aux_sym_4958.X _).mul (aux_sym_4958.X _)).aux_sym_60 ((aux_sym_4958.X _).mono one_le_two le_rfl)).mono le_rfl (by norm_num))
        (le_trans (by nlinarith) sz))
      (by simp only [map_sub, map_mul, MvPolynomial.aeval_X, x1, div_mul_div_cancel₀ (aux_sym_5630 c o), sub_self])
    rw [aux_lem_14961, aux_lem_28156, aux_lem_24532, aux_lem_24532, aux_lem_24532, MvPolynomial.aeval_X, MvPolynomial.aeval_X, x1, x1,
      show aux_sym_135 v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), show aux_sym_135 v (D.c₀, .inl (o, p)) = _ from d3 (o, p)] at this
    rw [(aux_sym_7858 _).1]
    refine mul_left_cancel₀ (div_ne_zero (aux_sym_5630 c o) (aux_sym_5630 D.c₀ o)) ?_
    have q := eq_of_complex_lem_302 (show aux_sym_358 D.T ∈ aux_sym_5808 g from ok.mem.2) (aux_sym_2814 Δ o) (aux_sym_5630 D.c₀ o) (aux_sym_5630 c o) p
    change _ * aux_sym_135 v (c, .inl (o, p)) = _
    dsimp only at this ⊢
    linear_combination this + q
  · have l : ∀ o, aux_sym_2217 M D.T (Δ + aux_sym_161 g S) (c.1 o) o 0 0 = aux_sym_2217 M D.T Δ (c.1 o) o 0 0 + 2 * Real.pi * I * aux_sym_154 S o := fun o => by
      rw [aux_sym_2217, aux_sym_2217, (aux_sym_7858 o).1, (aux_sym_7858 o).2]; ring
    refine (hf c χ).symm.trans ?_
    simp only [A c χ, l, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, F, hφ]
    ring

end AuxNs893.AuxNs643.MvpolyMatrixNs12
