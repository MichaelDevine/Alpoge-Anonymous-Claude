import Proofs.MvPolynomial.MvpolyPolyPowerSeriesDefs3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3605.aux_sym_6501
open Filter Topology Finset
variable {p : ℕ} [Fact p.Prime] {S : AuxNs2746 p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ} {γ g : S.G} {x : S.Λ} {r : ℝ}
  {N : Subgroup S.G}
theorem aux_decl_233 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
theorem aux_decl_421 : (0 : ℝ) < p := one_pos.trans aux_decl_233
theorem aux_decl_43 (g h : S.G) (x : S.Λ) : S.a (g * h) x = S.a g (S.a h x) := by rw [map_mul]; rfl
theorem aux_decl_362 (x : S.Λ) : S.a 1 x = x := by rw [map_one]; rfl
theorem aux_sym_3742 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} (h : ‖a‖ ≤ r) (h' : ‖b‖ ≤ r) : ‖a - b‖ ≤ r :=
  (sub_eq_add_neg a b).symm ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ((norm_neg b).trans_le h'))
theorem aux_sym_6700 {ι : Type} {s : Finset ι} {f : ι → S.Λ} (aux_sym_6612 : 0 ≤ r) (h : ∀ i, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg aux_sym_6612 fun i _ => h i
def AuxNs313 (p : ℕ) [Fact p.Prime] : Prop := ∀ z w : ℚ_[p], ‖z - 1‖ < 1 → z ≠ 1 → ‖w - 1‖ ≤ ‖z - 1‖ → ∀ ε : ℝ, 0 < ε →
  ∃ k : ℕ, ‖z ^ k - w‖ ≤ ε
theorem den (aux_sym_6360 : matrixPrimeNormDef) (h : 2 < p) : AuxNs313 p := fun z w a b c ε d =>
  (aux_sym_6360 p ⟨ℚ_[p], Unit, 1, 1, ∅⟩ Empty 1 z (inferInstanceAs (CompleteSpace ℚ_[p])) h (fun i => i.elim) a b).2 w ε c d
def aux_sym_78 (S : AuxNs2746 p) (g : S.G) : ℚ_[p] := (S.χ g : ℤ_[p])
theorem aux_eq_lem_1884 (k : ℕ) : aux_sym_78 S (γ ^ k) = aux_sym_78 S γ ^ k := by simp [aux_sym_78]
theorem aux_eq_lem_2985 (g : S.G) : S.z g = aux_sym_78 S g - 1 := rfl
theorem aux_lem_6948 (h : S.χ γ ≠ 1) : aux_sym_78 S γ ≠ 1 := fun e => h (Units.ext (Subtype.ext e))
def aux_sym_10453 (S : AuxNs2746 p) : AddSubgroup S.Λ where
  carrier := {x | ∃ ε : ℝ, 0 < ε ∧ ∀ g, ‖S.z g‖ ≤ ε → S.a g x = x}
  zero_mem' := ⟨1, one_pos, fun _ _ => map_zero _⟩
  add_mem' := fun ⟨ε, a, b⟩ ⟨ε', a', b'⟩ => ⟨_, lt_min a a', fun g h => by
    rw [map_add, b g (h.trans (min_le_left _ _)), b' g (h.trans (min_le_right _ _))]⟩
  neg_mem' := fun ⟨ε, a, b⟩ => ⟨ε, a, fun g h => by rw [map_neg, b g h]⟩
theorem aux_sym_10453.aux_decl_371 (h : x ∈ aux_sym_10453 S) : S.aux_sym_4831 S.χ.ker x := fun g u => h.elim fun _ b => b.2 g (by
  rw [AuxNs2746.z, MonoidHom.mem_ker.1 u]; simpa using b.1.le)
def aux_sym_9652 (ζ : ℕ → S.Λ) (A : Subalgebra ℚ_[p] S.Λ) (r : ℝ) : AddSubgroup S.Λ :=
  .closure {w | ∃ c ∈ A, ∃ j i, S.aux_sym_4831 ⊤ c ∧ ‖c‖ ≤ r ∧ w = c * ζ j ^ i}
theorem aux_lem_14133 (c : ℚ_[p]) {r' : ℝ} (e : ‖c‖ * r ≤ r') (h : x ∈ aux_sym_9652 ζ A r) : c • x ∈ aux_sym_9652 ζ A r' :=
  (AddSubgroup.closure_le ((aux_sym_9652 ζ A r').comap (DistribSMul.toAddMonoidHom S.Λ c))).2 (by
    rintro _ ⟨d, a, j, i, f, n, rfl⟩
    exact AddSubgroup.subset_closure ⟨c • d, A.smul_mem a c, j, i, fun g u => by rw [map_smul, f g u],
      (norm_smul c d).trans_le ((mul_le_mul_of_nonneg_left n (norm_nonneg _)).trans e), (smul_mul_assoc c d _).symm⟩) h
def aux_sym_79 (N : Subgroup S.G) (x : S.Λ) : S.Λ := ∑ᶠ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x
theorem aux_eq_lem_12 (h : S.aux_sym_4831 (N ⊓ S.χ.ker) x) (u : S.χ.ker) : S.a (u : S.χ.ker ⧸ N.subgroupOf S.χ.ker).out.1 x = S.a u.1 x := by
  obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf S.χ.ker) u
  rw [e, Subgroup.coe_mul, aux_decl_43, h n.1.1 ⟨n.2, n.1.2⟩]
theorem aux_lem_2277 {y : S.Λ} (h : S.aux_sym_4831 N x) (h' : S.aux_sym_4831 N y) : S.aux_sym_4831 N (x * y) := fun g u => by rw [map_mul, h g u, h' g u]

variable (T : S.aux_sym_6951 ζ A)
include T
theorem aux_sym_1771 (g : S.G) : Continuous (S.a g) := (AddMonoidHomClass.isometry_of_norm (S.a g) (T.iso g)).continuous
theorem aux_decl_54 (j k : ℕ) : ζ (k + j) ^ p ^ j = ζ k := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, ← add_assoc, (T.aux_sym_638.2.2 _).1, ih]
theorem aux_sym_47 {j n : ℕ} (h : ‖aux_sym_78 S g - n‖ ≤ (p : ℝ) ^ (-j : ℤ)) : S.a g (ζ j) = ζ j ^ n := by
  have o : ζ j ^ p ^ j = 1 := by simpa [T.aux_sym_638.1] using aux_decl_54 T j 0
  have a := (PadicInt.norm_le_pow_iff_mem_span_pow _ j).2 ((S.χ g).1.appr_spec j)
  have b : ‖(S.χ g).1 - n‖ ≤ (p : ℝ) ^ (-j : ℤ) := h
  have : (S.χ g).1.appr j ≡ n [MOD p ^ j] := (Nat.modEq_iff_dvd).2 (by
    rw [Nat.cast_pow, ← PadicInt.norm_int_le_pow_iff_dvd]
    simpa using aux_sym_3742 a b)
  rw [(T.aux_sym_638.2.2 j).2.2, pow_eq_pow_mod _ o, this, ← pow_eq_pow_mod _ o]
theorem aux_lem_20215 (aux_sym_6612 : 0 ≤ r) (h : x ∈ aux_sym_9652 ζ A r) : x ∈ aux_sym_10453 S ∧ ‖x‖ ≤ r ∧ ∀ g, S.a g x ∈ aux_sym_9652 ζ A r := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, a, j, i, f, n, rfl⟩ := h
    exact ⟨⟨_, zpow_pos aux_decl_421 (-j : ℤ), fun g u => by rw [map_mul, map_pow, f g trivial, aux_sym_47 T (n := 1) (by simpa [aux_eq_lem_2985] using u), pow_one]⟩,
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ((norm_pow_le _ _).trans
        (pow_le_one₀ (norm_nonneg _) (T.aux_sym_638.2.2 j).2.1))).trans n), fun g => AddSubgroup.subset_closure
      ⟨c, a, j, _, f, n, by rw [map_mul, map_pow, f g trivial, (T.aux_sym_638.2.2 j).2.2, ← pow_mul]⟩⟩
  | zero => exact ⟨zero_mem _, norm_zero.trans_le aux_sym_6612, fun g => (map_zero (S.a g)).symm ▸ zero_mem _⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2.1 b.2.1),
      fun g => (map_add (S.a g) _ _).symm ▸ add_mem (a.2.2 g) (b.2.2 g)⟩
  | neg _ _ a => exact ⟨neg_mem a.1, (norm_neg _).trans_le a.2.1, fun g => (map_neg (S.a g) _).symm ▸ neg_mem (a.2.2 g)⟩
theorem mem_of_norm_lem_7 (a : x ∈ A) (f : S.aux_sym_4831 S.χ.ker x) (n : ‖x‖ ≤ r) : x ∈ aux_sym_9652 ζ A (p ^ 2 * r) := by
  rcases n.eq_or_lt' |>.imp_right id, eq_or_ne x 0 with ⟨-, rfl | z⟩
  · exact zero_mem _
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 z) (aux_decl_233 (p := p))
  have c0 : (p : ℚ_[p]) ^ (k + 1) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [← inv_smul_smul₀ c0 x]
  refine aux_lem_14133 _ ?_ (T.cyc _ (A.smul_mem a _) (fun g u => by rw [map_smul, f g u]) ?_)
  · rw [norm_inv, Padic.norm_p_zpow, zpow_neg, inv_inv, zpow_add_one₀ aux_decl_421.ne', mul_assoc, ← pow_two, mul_comm]
    exact mul_le_mul_of_nonneg_left (aux_sym_5336.le.trans n) (by positivity)
  · rw [norm_smul, Padic.norm_p_zpow, zpow_neg, inv_mul_le_one₀ (zpow_pos aux_decl_421 _)]
    exact aux_sym_5555
theorem aux_sym_256 {w : S.Λ} (h : w ∈ aux_sym_10453 S) (f : S.a γ (S.a γ w - w) = S.a γ w - w) : S.a γ w - w = 0 := by
  obtain ⟨ε, e, h⟩ := h
  obtain ⟨N, n, q⟩ := T.aux_sym_4076 ε e
  obtain ⟨_, i, -⟩ := T.aux_sym_9307 N n
  have k : ∀ k : ℕ, S.a (γ ^ k) w = w + (k : ℚ_[p]) • (S.a γ w - w) := fun k => by
    induction k with
    | zero => rw [pow_zero, aux_decl_362, Nat.cast_zero, zero_smul, add_zero]
    | succ k ih => rw [pow_succ', aux_decl_43, ih, map_add, map_smul, f, Nat.cast_succ]; module
  have := k N.index
  rw [h _ (q _ (N.pow_index_mem γ)), left_eq_add] at this
  exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 i.index_ne_zero)
theorem norm_sum_le_lem_24 (n : N ∈ S.𝒪) : ∃ _ : Fintype (S.χ.ker ⧸ N.subgroupOf S.χ.ker), (∀ x, aux_sym_79 N x = ∑ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x) ∧
    (∀ x, ‖aux_sym_79 N x‖ ≤ ‖x‖) ∧ ∀ x, S.aux_sym_4831 (N ⊓ S.χ.ker) x → S.aux_sym_4831 S.χ.ker (aux_sym_79 N x) ∧ ∀ γ ∈ N, S.a γ (aux_sym_79 N x) = aux_sym_79 N (S.a γ x) := by
  obtain ⟨nm, i, -⟩ := T.aux_sym_9307 N n
  letI := Fintype.ofFinite (S.χ.ker ⧸ N.subgroupOf S.χ.ker)
  have e : ∀ x, aux_sym_79 N x = ∑ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x := fun x => finsum_eq_sum_of_fintype _
  refine ⟨this, e, fun x => e x ▸ aux_sym_6700 (norm_nonneg _) fun c => (T.iso _ x).le, fun x f => ⟨fun g u => ?_, fun γ u => ?_⟩⟩
  · rw [e, map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨g, u⟩ : S.χ.ker)) _ _ fun c => ?_
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, aux_eq_lem_12 f, ← aux_decl_43]
    rfl
  · rw [e, e, map_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← aux_decl_43, ← aux_decl_43, show γ * c.out.1 = c.out.1 * γ * (γ⁻¹ * (c.out.1⁻¹ * γ * c.out.1)) by group, aux_decl_43 _ (_ * _), f _
      (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem u) (nm.conj_mem' _ u _), by simp [MonoidHom.mem_ker]⟩)]
theorem aux_lem_168 (f : S.aux_sym_4831 S.χ.ker x) {ε : ℝ} (e : 0 < ε) : ∃ y ∈ A, S.aux_sym_4831 S.χ.ker y ∧ ‖x - y‖ ≤ ε := by
  obtain ⟨y, a, d⟩ := T.aux_sym_10448.1.exists_dist_lt x (div_pos e (aux_decl_421 (p := p)))
  obtain ⟨N, n, q⟩ := (T.aux_sym_10448.2 y a).2
  obtain ⟨_, _, _, α, b, -, t⟩ := T.bas N n
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := b α (.inl rfl)
  obtain ⟨_, t1, t2, aux_sym_9222⟩ := norm_sum_le_lem_24 T n
  refine ⟨aux_sym_79 N (α * y), t1 _ ▸ sum_mem fun c _ => (T.aux_sym_10448.2 _ (mul_mem aux_sym_8407 a)).1 _, (aux_sym_9222 _ (aux_lem_2277 aux_sym_6691 fun g u => q g u.1)).1, ?_⟩
  rw [show x - aux_sym_79 N (α * y) = aux_sym_79 N (α * (x - y)) by
    refine (congrArg (· - _) ((one_mul x).symm.trans (congrArg (· * x) (show aux_sym_79 N α = 1 from t).symm))).trans ?_
    rw [t1, t1, t1, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by rw [mul_sub, map_sub, map_mul _ α x, f _ c.out.2]]
  refine (t2 _).trans ((norm_mul_le _ _).trans ((mul_le_mul aux_sym_5404 ((dist_eq_norm x y).ge.trans d.le) (norm_nonneg _) aux_decl_421.le).trans_eq ?_))
  exact mul_div_cancel₀ _ aux_decl_421.ne'
variable (aux_sym_9054 : AuxNs313 p) (aux_sym_7014 : ‖S.z γ‖ < 1) (z0 : S.χ γ ≠ 1)
include aux_sym_9054 aux_sym_7014 z0
theorem aux_sym_35 (n : N ∈ S.𝒪 ∨ N = ⊤) (u : γ ∈ N) (f : S.aux_sym_4831 (N ⊓ S.χ.ker) x) (h : S.a γ x = x) (v : g ∈ N) (l : ‖S.z g‖ ≤ ‖S.z γ‖) :
    S.a g x = x := sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => by
  obtain ⟨y, a, d⟩ := T.aux_sym_10448.1.exists_dist_lt x e
  obtain ⟨N₁, n₁, q⟩ := (T.aux_sym_10448.2 y a).2
  obtain ⟨N₂, n₂, le⟩ : ∃ N₂ ∈ S.𝒪, N₂ ≤ N₁ ⊓ N := n.elim ((T.aux_sym_9307 N₁ n₁).2.2.1 N) fun n => ⟨N₁, n₁, by simp [n]⟩
  obtain ⟨δ, d0, s⟩ := (T.aux_sym_9307 N₂ n₂).2.2.2
  obtain ⟨k, hk⟩ := aux_sym_9054 _ (aux_sym_78 S g) aux_sym_7014 (aux_lem_6948 z0) l δ d0
  obtain ⟨g', m, e'⟩ := s (S.χ (g * (γ ^ k)⁻¹)) (by
    rw [← mul_one ‖_‖, ← PadicInt.norm_units (S.χ (γ ^ k)), ← norm_mul, sub_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right,
      one_mul, norm_sub_rev]
    exact (congrArg (‖· - _‖) (aux_eq_lem_1884 k)).trans_le hk)
  have aux_sym_9569 : ∀ k : ℕ, S.a (γ ^ k) x = x := fun k => by
    induction k with
    | zero => rw [pow_zero, aux_decl_362]
    | succ k ih => rw [pow_succ, aux_decl_43, h, ih]
  rw [show g = g' * (g'⁻¹ * (g * (γ ^ k)⁻¹) * γ ^ k) by group, aux_decl_43, aux_decl_43, aux_sym_9569, f _ (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem
    (Subgroup.mem_inf.1 (le m)).2) (mul_mem v (inv_mem (pow_mem u k))), by
      rw [MonoidHom.mem_ker, map_mul, ← e', map_inv, inv_mul_cancel]⟩), zero_add,
    show S.a g' x - x = S.a g' (x - y) - (x - y) by rw [map_sub, q _ (le m).1]; ring]
  rw [dist_eq_norm] at d
  exact aux_sym_3742 ((T.iso _ _).trans_le d.le) d.le))
theorem aux_decl_456 (aux_sym_6612 : 0 ≤ r) (h : x ∈ aux_sym_9652 ζ A r) :
    ∃ x₀ ∈ aux_sym_9652 ζ A r, ∃ y ∈ aux_sym_9652 ζ A (p * r), S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) := by
  induction h using AddSubgroup.closure_induction with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, map_zero _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨_, a1, y, a2, a3, rfl⟩ := a
    obtain ⟨_, aux_sym_8407, y', aux_sym_6691, aux_sym_5404, rfl⟩ := b
    exact ⟨_, add_mem a1 aux_sym_8407, _, add_mem a2 aux_sym_6691, by rw [map_add, a3, aux_sym_5404], by rw [map_add]; ring⟩
  | neg _ _ a =>
    obtain ⟨_, a1, y, a2, a3, rfl⟩ := a
    exact ⟨_, neg_mem a1, _, neg_mem a2, by rw [map_neg, a3], by rw [map_neg]; ring⟩
  | mem _ h =>
  obtain ⟨c, a, j, i, f, n, rfl⟩ := h
  have m : ∀ j i, c * ζ j ^ i ∈ aux_sym_9652 ζ A r := fun j i => AddSubgroup.subset_closure ⟨c, a, j, i, f, n, rfl⟩
  have hp : p.Prime := Fact.out
  induction j generalizing i with
  | zero => exact ⟨_, m 0 i, 0, zero_mem _, by rw [T.aux_sym_638.1, one_pow, mul_one, f _ trivial], by simp⟩
  | succ j ih =>
  by_cases d : p ∣ i
  · obtain ⟨i, rfl⟩ := d
    rw [pow_mul, (T.aux_sym_638.2.2 j).1]
    exact ih i
  by_cases l : ‖S.z γ‖ < (p : ℝ) ^ (-j : ℤ)
  · refine ⟨_, m (j + 1) i, 0, zero_mem _, ?_, by simp⟩
    rw [map_mul, map_pow, f _ trivial, aux_sym_47 T (n := 1) (j := j + 1) ((Padic.norm_le_pow_iff_norm_lt_pow_add_one _ _).2 (by simpa [aux_eq_lem_2985] using l)), pow_one]
  obtain ⟨k, hk⟩ := aux_sym_9054 (aux_sym_78 S γ) (1 + p ^ j : ℕ) aux_sym_7014 (aux_lem_6948 z0) (by simpa [aux_eq_lem_2985] using l) _ (zpow_pos (aux_decl_421 (p := p)) (-(j + 1 : ℕ) : ℤ))
  have e1 : ζ (j + 1) ^ p ^ j = ζ 1 := add_comm 1 j ▸ aux_decl_54 T j 1
  have e0 : ζ 1 ^ p = 1 := (T.aux_sym_638.2.2 0).1.trans T.aux_sym_638.1
  have aux_sym_3336 : j ≠ 0 := fun e => l (by simpa [e] using aux_sym_7014)
  have b := aux_sym_47 T (aux_eq_lem_1884 (γ := γ) k ▸ hk)
  rw [pow_add, pow_one, e1] at b
  have b' : S.a (γ ^ k) (ζ 1) = ζ 1 := by
    rw [← e1, map_pow, b, mul_pow, ← Nat.succ_pred_eq_of_ne_zero aux_sym_3336, pow_succ' p, pow_mul (ζ 1), e0, one_pow, mul_one]
  have id : ∀ (η : S.Λ) (q : ℕ), (η - 1) * ∑ s ∈ range q, s • η ^ s = q • η ^ q - η * ∑ s ∈ range q, η ^ s := fun η q => by
    induction q with
    | zero => simp
    | succ q ih => rw [sum_range_succ, sum_range_succ, mul_add, ih]; simp only [nsmul_eq_mul]; push_cast; ring
  have pc : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have s0 : ∑ s ∈ range p, (ζ 1 ^ i) ^ s = 0 := by
    obtain ⟨i', -, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hp.coprime_iff_not_dvd.2 d).symm hp.one_lt
    obtain ⟨t, ht⟩ := sub_one_dvd_pow_sub_one (ζ 1 ^ i) i'
    have q := id (ζ 1) p
    rw [← pow_mul, pow_eq_pow_mod _ e0, e, pow_one] at ht
    rw [T.aux_sym_638.2.1, e0, mul_zero, sub_zero] at q
    refine (smul_eq_zero.1 (?_ : (p : ℚ_[p]) • (_ : S.Λ) = 0)).resolve_left pc
    rw [Nat.cast_smul_eq_nsmul, ← mul_one (∑ s ∈ range p, _), ← mul_smul_comm, ← q]
    conv_lhs => congr; rfl; congr; rw [ht]
    rw [mul_assoc, ← mul_assoc, geom_sum_mul, pow_right_comm, e0, one_pow, sub_self, zero_mul]
  have aux_sym_3129 : (p : ℚ_[p])⁻¹ • ∑ s ∈ range p, s • (c * ζ (j + 1) ^ i * (ζ 1 ^ i) ^ s) ∈ aux_sym_9652 ζ A (p * r) :=
    aux_lem_14133 _ (by rw [norm_inv, Padic.norm_p, inv_inv]) (sum_mem fun s _ => nsmul_mem (by
      rw [← e1, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]; exact m _ _) _)
  refine ⟨0, zero_mem _, _, sum_mem (t := range k) fun s _ => (aux_lem_20215 T (mul_nonneg aux_decl_421.le aux_sym_6612) aux_sym_3129).2.2 (γ ^ s), map_zero _, ?_⟩
  rw [zero_add, map_sum, ← sum_sub_distrib]
  simp only [← aux_decl_43, ← pow_succ']
  rw [sum_range_sub (fun s => S.a (γ ^ s) _), pow_zero, aux_decl_362, map_smul, ← smul_sub, eq_inv_smul_iff₀ pc]
  simp only [map_sum, map_nsmul, map_mul, map_pow (S.a (γ ^ k)), b, b', f _ trivial, ← mul_smul_comm, ← mul_sum]
  have q := id (ζ 1 ^ i) p
  rw [s0, pow_right_comm, e0, one_pow, mul_zero, sub_zero] at q
  rw [Nat.cast_smul_eq_nsmul, mul_pow, nsmul_eq_mul]
  rw [nsmul_eq_mul] at q
  linear_combination -(c * ζ (j + 1) ^ i) * q
theorem aux_sym_3679 (a : x ∈ A) (f : S.aux_sym_4831 S.χ.ker x) (n : ‖S.a γ x - x‖ ≤ r) : ∃ y ∈ aux_sym_9652 ζ A (p * (p ^ 2 * r)), S.a γ (x - y) = x - y := by
  have aux_sym_6612 := mul_nonneg (sq_nonneg (p : ℝ)) ((norm_nonneg _).trans n)
  have s := aux_lem_20215 T (by positivity) (mem_of_norm_lem_7 T a f le_rfl)
  obtain ⟨v, -, y, b, c, d⟩ := aux_decl_456 T aux_sym_9054 aux_sym_7014 z0 aux_sym_6612 (mem_of_norm_lem_7 T (sub_mem ((T.aux_sym_10448.2 x a).1 γ) a)
    (aux_sym_10453.aux_decl_371 (sub_mem (aux_lem_20215 T (by positivity) (s.2.2 γ)).1 s.1)) n)
  have e : S.a γ (x - y) - (x - y) = v := by rw [map_sub]; linear_combination d
  exact ⟨y, b, sub_eq_zero.1 (aux_sym_256 T (sub_mem s.1 (aux_lem_20215 T (mul_nonneg aux_decl_421.le aux_sym_6612) b).1) (by rw [e, c]))⟩
theorem aux_sym_9019 (f : S.aux_sym_4831 S.χ.ker x) (h : S.a γ (S.a γ x - x) = S.a γ x - x) : S.a γ x = x :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => by
  have q : (1 : ℝ) ≤ p * p ^ 2 := one_le_mul_of_one_le_of_one_le aux_decl_233.le (one_le_pow₀ aux_decl_233.le)
  obtain ⟨x', a, f', d⟩ := aux_lem_168 T f (div_pos e (one_pos.trans_le q))
  have s := aux_lem_20215 T (by positivity) (mem_of_norm_lem_7 T a f' le_rfl)
  have d1 := aux_sym_3742 ((T.iso γ _).trans_le d) d
  obtain ⟨y, b, c⟩ := aux_sym_3679 T aux_sym_9054 aux_sym_7014 z0 (sub_mem ((T.aux_sym_10448.2 x' a).1 γ) a) (aux_sym_10453.aux_decl_371 (sub_mem (aux_lem_20215 T (by positivity) (s.2.2 γ)).1 s.1))
    (le_of_eq_of_le (congrArg norm (by simp only [map_sub] at h ⊢; linear_combination h)) (aux_sym_3742 d1 ((T.iso γ _).trans_le d1)))
  rw [← mul_assoc, mul_div_cancel₀ _ (one_pos.trans_le q).ne'] at b
  obtain ⟨y₀, aux_sym_3389, y', aux_sym_8407, c0, c1⟩ := aux_decl_456 T aux_sym_9054 aux_sym_7014 z0 e.le b
  have k : S.a γ (x' - y') - (x' - y') = S.a γ x' - x' - y + y₀ := by rw [map_sub]; linear_combination c1
  have := aux_sym_256 T (γ := γ) (sub_mem s.1 (aux_lem_20215 T (mul_nonneg aux_decl_421.le e.le) aux_sym_8407).1) (by rw [k, map_add, c, c0])
  rw [zero_add, show S.a γ x - x = S.a γ (x - x') - (x - x') - (y₀ - y) by rw [map_sub]; linear_combination this - k]
  exact aux_sym_3742 (d1.trans (div_le_self e.le q)) (aux_sym_3742 (aux_lem_20215 T e.le aux_sym_3389).2.1 (aux_lem_20215 T e.le b).2.1)))
theorem aux_sym_162 [CompleteSpace S.Λ] (f : S.aux_sym_4831 S.χ.ker x) : ∃ x₀ y, S.aux_sym_4831 S.χ.ker y ∧ S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) ∧
    ‖x₀‖ ≤ p ^ 3 * ‖x‖ ∧ ‖y‖ ≤ p ^ 3 * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | z
  · exact ⟨0, 0, f, map_zero _, by simp, by simp, by simp⟩
  have o : ∀ n : ℕ, 0 < ‖x‖ * 2⁻¹ ^ n := fun n => mul_pos (norm_pos_iff.2 z) (by positivity)
  have : ∀ n : ℕ, ∃ y ∈ A, S.aux_sym_4831 S.χ.ker y ∧ ‖x - y‖ ≤ ‖x‖ * 2⁻¹ ^ n ∧ (n = 0 → y = 0) := fun n => n.casesOn
    ⟨0, zero_mem _, fun _ _ => map_zero _, by simp, fun _ => rfl⟩ fun n => (aux_lem_168 T f (o _)).imp fun _ h => ⟨h.1, h.2.1, h.2.2, nofun⟩
  choose u a f' d u0 using this
  choose v _ y b c e using fun n => aux_decl_456 T aux_sym_9054 aux_sym_7014 z0 (mul_nonneg (sq_nonneg _) (o n).le) (mem_of_norm_lem_7 T (sub_mem (a (n + 1)) (a n))
    (fun g w => by rw [map_sub, f' _ g w, f' _ g w]) (le_of_eq_of_le (congrArg norm (by ring)) (aux_sym_3742 (d n) ((d (n + 1)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ) (norm_nonneg _))))))
  have b' := fun n => aux_lem_20215 T (mul_nonneg aux_decl_421.le (mul_nonneg (sq_nonneg _) (o n).le)) (b n)
  have n1 : ∀ n, ‖y n‖ ≤ p ^ 3 * ‖x‖ * 2⁻¹ ^ n := fun n => (b' n).2.1.trans_eq (by ring)
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun n => ∑ i ∈ range n, y i) 2⁻¹ _ (by norm_num)
    fun n => by rw [dist_comm, dist_eq_norm, sum_range_succ, add_sub_cancel_left]; exact n1 n)
  have aux_sym_6544 : ‖Y‖ ≤ p ^ 3 * ‖x‖ := le_of_tendsto' hY.norm fun n => aux_sym_6700 (by positivity) fun i =>
    (n1 i).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  have aux_sym_8463 : Tendsto u atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (norm_sub_rev _ _).trans_le (d n)) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul ‖x‖))
  have t0 : Tendsto (fun n => ∑ i ∈ range n, v i) atTop (𝓝 (x - (S.a γ Y - Y))) :=
    (aux_sym_8463.sub ((((aux_sym_1771 T γ).tendsto Y).comp hY).sub hY)).congr fun n => by
      rw [Function.comp_apply, map_sum, ← sub_zero (u n), ← u0 0 rfl, ← sum_range_sub u, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [e i]; ring
  exact ⟨_, Y, fun g w => tendsto_nhds_unique ((((aux_sym_1771 T g).tendsto Y).comp hY).congr fun n =>
      aux_sym_10453.aux_decl_371 (sum_mem fun i _ => (b' i).1) g w) hY,
    tendsto_nhds_unique ((((aux_sym_1771 T γ).tendsto _).comp t0).congr fun n => (map_sum _ _ _).trans (sum_congr rfl fun i _ => c i)) t0,
    by ring, aux_sym_3742 (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ aux_decl_233.le)) (aux_sym_3742 ((T.iso _ _).trans_le aux_sym_6544) aux_sym_6544), aux_sym_6544⟩

end aux_sym_6671.AuxNs3605.aux_sym_6501
