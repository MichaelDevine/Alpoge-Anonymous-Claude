module
public import Proofs.WittVector.WittMvpolyFinrankLt2
public import Foundations.MvPolynomial.MvpolyPolyPrimeLe2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4345
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def aux_sym_2124 (v : aux_sym_384 fun _ : Fin d => n) : aux_sym_6310.V d := v.1

theorem aux_injective_lem_179 : Function.Injective (aux_sym_2124 : aux_sym_384 (fun _ : Fin d => n) → aux_sym_6310.V d) :=
  fun _ _ h => Subtype.ext h

theorem finset_eq_lem_42 {ι : Type} [Fintype ι] [DecidableEq ι] : aux_sym_5845 (Finset.univ : Finset ι) = 1 :=
  funext fun l => if_pos (Finset.mem_univ l)

theorem aux_eq_lem_8657 (a : aux_sym_87 fun _ : Fin d => n) :
    (Finsupp.weight (aux_sym_6310.auxDef_11020 p) (a.mapDomain aux_sym_2124) : ℝ) = aux_sym_377 p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : Finsupp.weight (aux_sym_6310.auxDef_11020 p) (a.mapDomain aux_sym_2124) =
      Finsupp.weight (aux_sym_6278 p n Finset.univ) a := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
    | single v k =>
      rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
      simp only [aux_sym_6278, Finset.mem_univ, if_true, Nat.sub_self, add_zero, aux_sym_6310.auxDef_11020, aux_sym_2124]
  have h := finsupp_eq_of_finset_lem_6 (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  rw [finset_eq_lem_42] at h
  rw [e, mul_div_assoc', eq_div_iff hp, h]

variable {K : Type} [Field K]

theorem aux_eq_lem_3679 {Q : AuxStruct4 K fun _ : Fin d => n} {b : aux_sym_6310.V d →₀ ℕ}
    (hb : b ∈ (rename aux_sym_2124 Q).support) : ∃ a ∈ Q.support, b = a.mapDomain aux_sym_2124 := by
  classical
  rw [support_rename_of_injective aux_injective_lem_179] at hb
  exact (Finset.mem_image.1 hb).imp fun a ⟨ha, e⟩ => ⟨ha, e.symm⟩

theorem aux_lem_18610 {N : ℝ} {Q : AuxStruct4 K fun _ : Fin d => n} (hQ : Q ∈ submoduleDef_45 p _ K 1 N) :
    aux_sym_6310.AuxNs5760 (aux_sym_6310.auxDef_11020 p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename aux_sym_2124 Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := aux_eq_lem_3679 hb
  apply Nat.le_floor
  rw [aux_eq_lem_8657]
  gcongr
  exact aux_sym_6919.1 hQ a ha

theorem aux_lem_25591 {θ : ℝ} (hθ : 0 < θ) {Q : AuxStruct4 K fun _ : Fin d => n} (hQ : Q ∈ submoduleDef_80 p _ K 1 θ) :
    aux_sym_6310.AuxNs3256 (aux_sym_6310.auxDef_11020 p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename aux_sym_2124 Q) := by
  have hc : (0 : ℝ) < (p : ℝ) ^ n / p := by have := (Fact.out : p.Prime).pos; positivity
  intro b hb
  obtain ⟨a, ha, rfl⟩ := aux_eq_lem_3679 hb
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity), aux_eq_lem_8657]
  gcongr
  exact aux_iff_lem_549.1 hQ a ha

theorem aux_lt_lem_1211 (Q : AuxStruct4 K fun _ : Fin d => n) :
    rename aux_sym_2124 Q ∈ supported K {v : aux_sym_6310.V d | aux_sym_6310.auxDef_2928 v < n * d} := by
  classical
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename aux_sym_2124 Q)).trans ?_
  intro v aux_sym_6589
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 aux_sym_6589)
  show u.1.2 * d + (u.1.1 : ℕ) < n * d
  have h := Nat.mul_le_mul_right d (show u.1.2 + 1 ≤ n from u.2)
  rw [add_mul] at h
  have := u.1.1.2
  omega

theorem aux_eq_lem_1144 (z : aux_sym_3628 p (Fin d) K) (Q : AuxStruct4 K fun _ : Fin d => n) :
    aux_sym_6310.trans z (rename aux_sym_2124 Q) = rename aux_sym_2124 (aux_sym_79 _ K z Q) := by
  rw [aux_sym_79, aux_eq_lem_16167, aux_sym_6310.trans, aux_sym_6310.ev, aeval_rename]
  change ev K (fun _ : Fin d => n) (fun i => aux_sym_6310.aux_sym_2745 p K _ (z i) + aux_sym_6310.aux_sym_3790 p K i) Q = _
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun i => ?_) Q
  rw [aux_sym_3628.eq_of_ring_hom_lem_9, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [aux_sym_3628.map, aux_sym_6310.aux_sym_2745]
  · refine TruncatedWittVector.ext fun j => ?_
    simp [WittVector.coeff_truncate, aux_sym_3628.map, aux_sym_3790, aux_sym_6310.aux_sym_3790, j.2, aux_sym_2124]
    exact (rename_X (R := K) aux_sym_2124 (⟨(i, j), j.2⟩ : aux_sym_384 fun _ : Fin d => n)).symm

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_1360 [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K}
    (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) :
    H = 0 := by
  classical
  let S : Finset K := (Finset.range (D + 1)).image Nat.cast
  have hS : S.card = D + 1 := by
    rw [Finset.card_image_of_injOn fun a ha b hb => CharP.natCast_injOn_Iio K p
      (show a < p by simp at ha; omega) (show b < p by simp at hb; omega), Finset.card_range]
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => S) (fun i => ?_) fun x hx => ?_
  · rw [hS]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    convert h (fun i => (k i : ℤ)) (fun i => by have := Finset.mem_range.1 (hk i); omega) using 3
    exact funext fun i => by simp [hkx]

theorem aux_sym_7090 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : AuxStruct4 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ submoduleDef_45 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleComapDef _ K (wittDef_21 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨B, hB⟩ := aux_sym_6310.mvpoly_alg_hom_ne_zero_lem_2 (n * d) M
  refine ⟨B, fun p _ h_step_44554 K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra h_step_17208
  have h_step_38299 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    apply Nat.floor_le_of_le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := by gcongr
      _ = M * (θ * ((p : ℝ) ^ n / p)) := by ring
      _ ≤ M * ((⌊θ * ((p : ℝ) ^ n / p)⌋₊ : ℝ) + 1) := by gcongr; exact (Nat.lt_floor_add_one _).le
      _ = ((M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) : ℕ) : ℝ) := by push_cast; ring
  have h_step_37700 : rename aux_sym_2124 Q ≠ 0 := fun h =>
    h_step_17208 (rename_injective aux_sym_2124 aux_injective_lem_179 (h.trans (map_zero _).symm))
  obtain ⟨H, h_step_8519, h_step_9457, h_step_4272⟩ := hB (aux_sym_6310.aux_lem_11559 (p := p) (n := d) (k := K)) (rename aux_sym_2124 Q) _ _
    h_step_37700 (aux_lt_lem_1211 Q) (aux_lem_18610 hQ) (Nat.succ_pos _) h_step_38299
  obtain ⟨H₀, rfl, aux_sym_8921⟩ := aux_sym_6310.MvpolyPolyNs66.aux_lem_29844 h_step_44554 h_step_9457
  apply h_step_8519
  suffices hz : H₀ = 0 by rw [hz, map_zero]
  refine aux_eq_zero_lem_1360 h_step_44554 aux_sym_8921 fun ω h_step_48518 => ?_
  have key := h_step_4272 (aux_sym_6310.trans (wittDef_21 p K ω)) (aux_sym_6310.of_witt_lem_56 _) (aux_sym_6310.of_witt_lem_57 _) (by
    rw [aux_eq_lem_1144]
    exact aux_lem_25591 hθ (hω ω h_step_48518))
  rw [aux_sym_6310.eq_of_witt_mvpoly_lem_7, aux_sym_6310.ev, aeval_rename] at key
  simpa [Function.comp_def, coeff_eq_lem_134, aeval_eq_eval] using key

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4345
