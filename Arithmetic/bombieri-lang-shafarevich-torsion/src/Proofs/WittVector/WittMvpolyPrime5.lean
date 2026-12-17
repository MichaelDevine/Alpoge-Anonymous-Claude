module
public import Proofs.WittVector.WittMvpolyFinrankLt
public import Foundations.MvPolynomial.MvpolyPolyPrimeLe

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4345
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def aux_sym_2124 (v : aux_sym_384 fun _ : Fin d => n) : aux_sym_6310.V d := v.1

theorem aux_injective_lem_179 : Function.Injective (aux_sym_2124 : aux_sym_384 (fun _ : Fin d => n) → aux_sym_6310.V d) := Subtype.val_injective

theorem finset_eq_lem_42 {ι : Type} [Fintype ι] [DecidableEq ι] : aux_sym_5845 (Finset.univ : Finset ι) = 1 := by
  funext l
  simp [aux_sym_5845]

theorem aux_eq_lem_8657 (a : aux_sym_87 fun _ : Fin d => n) :
    (Finsupp.weight (aux_sym_6310.auxDef_11020 p) (a.mapDomain aux_sym_2124) : ℝ) = aux_sym_377 p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := finsupp_eq_of_finset_lem_6 (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have e : Finsupp.weight (aux_sym_6310.auxDef_11020 p) (a.mapDomain aux_sym_2124) = Finsupp.weight (aux_sym_6278 p n Finset.univ) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj aux_injective_lem_179]
    simp [aux_sym_6278, aux_sym_6310.auxDef_11020, aux_sym_2124]
  rw [e, ← mul_div_assoc, ← finset_eq_lem_42, ← h, mul_div_cancel_right₀ _ hp]

variable {K : Type} [Field K]

theorem aux_eq_lem_3679 {Q : AuxStruct4 K fun _ : Fin d => n} {b : aux_sym_6310.V d →₀ ℕ} (hb : b ∈ (rename aux_sym_2124 Q).support) :
    ∃ a ∈ Q.support, b = a.mapDomain aux_sym_2124 := by
  classical
  rw [support_rename_of_injective aux_injective_lem_179, Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩

theorem aux_lem_18610 {N : ℝ} {Q : AuxStruct4 K fun _ : Fin d => n} (hQ : Q ∈ submoduleDef_45 p _ K 1 N) :
    aux_sym_6310.AuxNs5760 (aux_sym_6310.auxDef_11020 p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename aux_sym_2124 Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := aux_eq_lem_3679 hb
  refine Nat.le_floor ?_
  rw [aux_eq_lem_8657]
  exact mul_le_mul_of_nonneg_right (aux_sym_6919.1 hQ a ha) (by positivity)

theorem aux_lem_25591 {θ : ℝ} (hθ : 0 < θ) {Q : AuxStruct4 K fun _ : Fin d => n} (hQ : Q ∈ submoduleDef_80 p _ K 1 θ) :
    aux_sym_6310.AuxNs3256 (aux_sym_6310.auxDef_11020 p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename aux_sym_2124 Q) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro b hb
  obtain ⟨a, ha, rfl⟩ := aux_eq_lem_3679 hb
  refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  rw [aux_eq_lem_8657]
  exact mul_lt_mul_of_pos_right (aux_iff_lem_549.1 hQ a ha) (by positivity)

theorem aux_lt_lem_1211 (Q : AuxStruct4 K fun _ : Fin d => n) :
    rename aux_sym_2124 Q ∈ supported K {v : aux_sym_6310.V d | aux_sym_6310.auxDef_2928 v < n * d} := by
  classical
  rw [mem_supported]
  intro v aux_sym_6589
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename aux_sym_2124 Q (Finset.mem_coe.1 aux_sym_6589))
  have h1 : u.1.2 + 1 ≤ n := u.2
  have h2 := u.1.1.2
  have h3 := Nat.mul_le_mul_right d h1
  change u.1.2 * d + u.1.1 < n * d
  rw [add_mul] at h3
  omega

theorem aux_eq_lem_1144 (z : aux_sym_3628 p (Fin d) K) (Q : AuxStruct4 K fun _ : Fin d => n) :
    aux_sym_6310.trans z (rename aux_sym_2124 Q) = rename aux_sym_2124 (aux_sym_79 _ K z Q) := by
  have e : aux_sym_6310.trans z (rename aux_sym_2124 Q) =
      ev K (fun _ : Fin d => n) (fun i => aux_sym_6310.aux_sym_2745 p K (MvPolynomial (aux_sym_6310.V d) K) (z i) + aux_sym_6310.aux_sym_3790 p K i) Q := by
    rw [aux_sym_6310.trans, aux_sym_6310.ev, aeval_rename]
    rfl
  rw [e, aux_sym_79, aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun i => ?_) Q
  rw [aux_sym_3628.eq_of_ring_hom_lem_9, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [aux_sym_3628.map, aux_sym_6310.aux_sym_2745]
  · refine TruncatedWittVector.ext fun j => ?_
    have hX := rename_X (R := K) aux_sym_2124 (⟨(i, j), j.2⟩ : aux_sym_384 fun _ : Fin d => n)
    refine Eq.trans ?_ (hX.symm.trans ?_) <;> simp [WittVector.coeff_truncate, aux_sym_3628.map, aux_sym_3790, aux_sym_6310.aux_sym_3790, j.2, aux_sym_2124]

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_1360 [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K} (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) : H = 0 := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range (D + 1) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' : a < D + 1 := by simpa using ha
    have hb' : b < D + 1 := by simpa using hb
    exact CharP.natCast_injOn_Iio K p (show a < p by omega) (show b < p by omega) hab
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image fun k : ℕ => (k : K))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    have := h (fun i => k i) fun i => by
      have := Finset.mem_range.1 (hk i)
      omega
    simpa [hkx] using this

theorem aux_sym_7090 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : AuxStruct4 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ submoduleDef_45 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleComapDef _ K (wittDef_21 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := aux_sym_6310.mvpoly_alg_hom_ne_zero_lem_2 (n * d) M
  refine ⟨D, fun p _ h_step_13365 K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra h_step_17208
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h_step_38299 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, h_step_9457, h_step_4272⟩ := hD (aux_sym_6310.aux_lem_11559 (p := p) (n := d) (k := K)) (rename aux_sym_2124 Q) _ _
    (fun h => h_step_17208 (rename_injective aux_sym_2124 aux_injective_lem_179 (by simpa using h))) (aux_lt_lem_1211 Q) (aux_lem_18610 hQ)
    (Nat.succ_pos _) h_step_38299
  obtain ⟨H₀, rfl, aux_sym_8921⟩ := aux_sym_6310.MvpolyPolyNs66.aux_lem_29844 h_step_13365 h_step_9457
  refine hH ?_
  rw [aux_eq_zero_lem_1360 h_step_13365 aux_sym_8921 fun ω h => ?_, map_zero]
  have h2 := h_step_4272 (aux_sym_6310.trans (wittDef_21 p K ω)) (aux_sym_6310.of_witt_lem_56 _) (aux_sym_6310.of_witt_lem_57 _) (by
    rw [aux_eq_lem_1144]
    exact aux_lem_25591 hθ (hω ω h))
  rw [aux_sym_6310.eq_of_witt_mvpoly_lem_7, aux_sym_6310.ev, aeval_rename] at h2
  simpa [Function.comp_def, coeff_eq_lem_134, aeval_eq_eval] using h2

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4345
