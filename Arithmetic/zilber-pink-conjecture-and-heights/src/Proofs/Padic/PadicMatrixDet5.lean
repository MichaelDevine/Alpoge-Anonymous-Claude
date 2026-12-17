import Proofs.Polynomial.PolyMatrixTraceEqZero2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {K : Type} [Field K] {A : Subalgebra K (Matrix ι ι K)}
def aux_sym_9224 (A : Subalgebra K (Matrix ι ι K)) : Subalgebra K (Matrix ι ι K) := A ⊓ Subalgebra.centralizer K (A : Set (Matrix ι ι K))
theorem det_trace_eq_of_matrix_lem_4 {e : Matrix ι ι K} (h : e * e = e) : ∃ d : ℕ, e.trace = d ∧ ∀ c : K, (c • e + (1 - e)).det = c ^ d := by
  have p : LinearMap.IsProj (LinearMap.range e.toLin') e.toLin' :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  refine ⟨_, by rw [← p.trace, trace_toLin'_eq], fun c => ?_⟩
  have : (c • e + (1 - e)).toLin' = (Submodule.prodEquivOfIsCompl _ _ p.isCompl).conj ((c • LinearMap.id).prodMap LinearMap.id) := by
    rw [map_add, map_sub, map_smul, toLin'_one, ← (Submodule.prodEquivOfIsCompl _ _ p.isCompl).conj_id]
    refine (congrArg (fun f => c • f + (_ - f)) p.eq_conj_prodMap).trans ?_
    rw [← map_smul, ← map_sub, ← map_add]
    congr 1; ext <;> simp
  rw [← LinearMap.det_toLin', this, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap]
  simp
def AuxNs51 (A : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) : Prop :=
  e ∈ aux_sym_9224 A ∧ e * e = e ∧ e ≠ 0 ∧ ∀ f ∈ aux_sym_9224 A, f * f = f → f * e = 0 ∨ f * e = e
theorem aux_decl_110 [CharZero K] (k : ℕ) : ∀ e ∈ aux_sym_9224 A, e * e = e → e ≠ 0 → e.trace = k → ∃ (Λ : Type) (_ : Fintype Λ)
    (ε : Λ → Matrix ι ι K), Fintype.card Λ ≤ k ∧ ∑ i, ε i = e ∧ (∀ i, AuxNs51 A (ε i) ∧ ε i * e = ε i) ∧
      Pairwise fun i j => ε i * ε j = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro e e1 e2 e0 aux_sym_7858
  by_cases p : AuxNs51 A e
  · obtain ⟨a, a0, -, a1⟩ := trace_card_le_of_matrix_lem_6 e2 e0
    exact ⟨Unit, inferInstance, fun _ => e, by rwa [← Nat.cast_injective (a1.symm.trans aux_sym_7858)], by simp, fun _ => ⟨p, e2⟩,
      Subsingleton.pairwise⟩
  simp only [AuxNs51, e1, e2, true_and, not_and, not_forall, not_or] at p
  obtain ⟨f, f1, f2, aux_sym_2616, aux_sym_9157⟩ := p e0
  have c := e1.2 f f1.1
  have g1 : f * e * (f * e) = f * e := by linear_combination (norm := noncomm_ring) f2 * e * e + f * e2 - f * c * e
  have aux_sym_8244 : f * e * e = f * e := by rw [mul_assoc, e2]
  have m := mul_mem f1 e1
  generalize f * e = u at *
  have aux_sym_10718 : e * u = u := (m.2 e e1.1).trans aux_sym_8244
  have g2 : (e - u) * (e - u) = e - u := by linear_combination (norm := noncomm_ring) e2 + g1 - aux_sym_8244 - aux_sym_10718
  obtain ⟨a, a0, -, a1⟩ := trace_card_le_of_matrix_lem_6 g1 aux_sym_2616
  obtain ⟨b, aux_sym_3389, -, aux_sym_8407⟩ := trace_card_le_of_matrix_lem_6 g2 (sub_ne_zero.2 (Ne.symm aux_sym_9157))
  obtain rfl : k = a + b := Nat.cast_injective (R := K) (by rw [Nat.cast_add, ← aux_sym_7858, ← a1, ← aux_sym_8407, trace_sub, add_sub_cancel])
  obtain ⟨Λ, _, ε, h1, h2, h3, h4⟩ := ih a (by omega) u m g1 aux_sym_2616 a1
  obtain ⟨Λ', _, ε', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := ih b (by omega) _ (sub_mem e1 m) g2 (sub_ne_zero.2 (Ne.symm aux_sym_9157)) aux_sym_8407
  have o : ∀ i j, ε i * ε' j = 0 := fun i j => by
    rw [← (h3 i).2, ← (aux_sym_3657 j).2, ← (aux_sym_3657 j).1.1.2 _ (sub_mem e1 m).1, mul_assoc, ← mul_assoc u, mul_sub, aux_sym_8244, g1]; simp
  refine ⟨Λ ⊕ Λ', inferInstance, Sum.elim ε ε', by rw [Fintype.card_sum]; omega, by simp [h2, aux_sym_5555], ?_, ?_⟩
  · rintro (i | i)
    · exact ⟨(h3 i).1, show ε i * e = ε i by rw [← (h3 i).2, mul_assoc, aux_sym_8244]⟩
    · exact ⟨(aux_sym_3657 i).1, show ε' i * e = ε' i by rw [← (aux_sym_3657 i).2, mul_assoc, sub_mul, aux_sym_8244, e2]⟩
  · rintro (i | i) (j | j) n
    exacts [h4 fun z => n (congrArg _ z), o i j, ((h3 j).1.1.2 _ (aux_sym_3657 i).1.1.1).trans (o j i), aux_sym_9236 fun z => n (congrArg _ z)]
variable {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι K} (d : aux_sym_574 A.toSubmodule b b') {e : Matrix ι ι K} (p : AuxNs51 A e)
include d p
theorem AuxNs51.aux_decl_130 {x : Matrix ι ι K} (m : x ∈ aux_sym_9224 A) (n : x * e ≠ 0) : ∃ y ∈ aux_sym_9224 A, y * x = e := by
  obtain ⟨f, y, f1, aux_sym_2778, -, f2, aux_sym_2616, y2⟩ := d.aux_sym_1480 m.1 m.2
  refine ⟨e * y, mul_mem p.1 aux_sym_2778, ?_⟩
  rw [mul_assoc, y2, mul_sub, f1.2 e p.1.1, (p.2.2.2 f f1 f2).resolve_right fun z => n (by
    rw [← z, ← mul_assoc, aux_sym_2616, zero_mul]), mul_one, sub_zero]
theorem AuxNs51.aux_decl_50 [CharZero K] {x y : Matrix ι ι K} (m : x ∈ A) (x1 : x * e = x) (aux_sym_2778 : e * y = y) (h : ∀ a ∈ A, x * a * y = 0) :
    x = 0 ∨ y = 0 := by
  obtain ⟨w, aux_sym_3055, -, aux_sym_9490⟩ := d.aux_sym_2279
  refine or_iff_not_imp_right.2 fun n => d.aux_sym_115 m fun a k => ?_
  have c : ∑ j, b j * (w * a * x) * b' j ∈ aux_sym_9224 A :=
    ⟨sum_mem fun j _ => mul_mem (mul_mem (d.m' j).1 (mul_mem (mul_mem aux_sym_3055 k) m)) (d.m' j).2, fun _ k => d.aux_sym_5619 k _⟩
  have := d.aux_sym_8235 (w * a * x) e p.1.2
  have z0 : (∑ j, b j * (w * a * x) * b' j) * e = 0 := by_contra fun z => n (by
    obtain ⟨u, -, k⟩ := p.aux_decl_130 d c z
    rw [← aux_sym_2778, ← k, mul_assoc, Finset.sum_mul]
    simp only [mul_assoc, ← mul_assoc x, h _ (d.m' _).2, mul_zero, Finset.sum_const_zero])
  rw [z0, trace_zero, ← mul_assoc, mul_assoc _ x, x1, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 aux_sym_9490, one_mul, trace_mul_comm] at this
  exact this.symm
end
variable {l : ℕ} [Fact l.Prime] {x y n n' e : Matrix ι ι ℚ_[l]}
abbrev padicMatrixSubringDef (l : ℕ) [Fact l.Prime] : Subring (Matrix ι ι ℚ_[l]) := (PadicInt.subring l).matrix
def aux_sym_9445 (a : ℤ) (x : Matrix ι ι ℚ_[l]) : Prop := (l : ℚ_[l]) ^ a • x ∈ padicMatrixSubringDef l
theorem aux_sym_7933 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem aux_sym_261 {a : ℤ} {c : ℚ_[l]} (h : c ≠ 0) : (l : ℚ_[l]) ^ a * c ∈ PadicInt.subring l ↔ 0 ≤ a + c.valuation := by
  rw [PadicInt.mem_subring_iff, Padic.norm_le_one_iff_val_nonneg, Padic.valuation_mul (zpow_ne_zero _ aux_sym_7933) h,
    Padic.valuation_zpow, Padic.valuation_p, mul_one]
theorem aux_iff_lem_204 {a : ℤ} : aux_sym_9445 a x ↔ ∀ i j, x i j ≠ 0 → 0 ≤ a + (x i j).valuation := forall₂_congr fun i j =>
  ⟨fun h n => (aux_sym_261 n).1 h, fun h => (em (x i j = 0)).elim (fun z => by simp [z]) fun n => (aux_sym_261 n).2 (h n)⟩
theorem aux_lem_25928 {a b : ℤ} (h : aux_sym_9445 a x) (k : a ≤ b) : aux_sym_9445 b x := aux_iff_lem_204.2 fun i j n => by have := aux_iff_lem_204.1 h i j n; omega
theorem aux_lem_1410 : aux_sym_9445 0 x ↔ x ∈ padicMatrixSubringDef l := by rw [aux_sym_9445, _root_.zpow_zero, one_smul]
theorem aux_iff_lem_202 {a b : ℤ} : aux_sym_9445 a ((l : ℚ_[l]) ^ b • x) ↔ aux_sym_9445 (a + b) x := by rw [aux_sym_9445, aux_sym_9445, smul_smul, zpow_add₀ aux_sym_7933]
theorem aux_lem_11898 {a b : ℤ} (h : aux_sym_9445 a x) (k : aux_sym_9445 b y) : aux_sym_9445 (a + b) (x * y) := by
  have := mul_mem h k; rwa [smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add₀ aux_sym_7933] at this
theorem aux_lem_20411 {a : ℤ} (h : aux_sym_9445 a x) (k : aux_sym_9445 a y) : aux_sym_9445 a (x + y) := by rw [aux_sym_9445, smul_add]; exact add_mem h k
theorem exists_of_matrix_lem_5 (x : Matrix ι ι ℚ_[l]) : ∃ a : ℕ, aux_sym_9445 a x := by
  obtain ⟨a, h⟩ := (Set.finite_range fun p : ι × ι => (x p.1 p.2).valuation.natAbs).bddAbove
  exact ⟨a, aux_iff_lem_204.2 fun i j _ => by have : (x i j).valuation.natAbs ≤ a := h ⟨(i, j), rfl⟩; omega⟩
theorem aux_exists_lem_359 (h : x ≠ 0) : ∃ a, aux_sym_9445 a x ∧ ¬aux_sym_9445 (a - 1) x := by
  obtain ⟨i, k⟩ := Function.ne_iff.1 h
  obtain ⟨j, k⟩ := Function.ne_iff.1 k
  obtain ⟨a, b, c⟩ := Int.exists_least_of_bdd (P := fun a => aux_sym_9445 a x) ⟨-(x i j).valuation, fun a z => by
    have := aux_iff_lem_204.1 z i j k; omega⟩ ((exists_of_matrix_lem_5 x).elim fun a z => ⟨a, z⟩)
  exact ⟨a, b, fun z => by have := c _ z; omega⟩
theorem matrix_lem_58 (a : ℤ) : IsClopen {x : Matrix ι ι ℚ_[l] | aux_sym_9445 a x} := by
  have : {x : Matrix ι ι ℚ_[l] | aux_sym_9445 a x} = ⋂ i, ⋂ j, (fun x => (l : ℚ_[l]) ^ a * x i j) ⁻¹' Metric.closedBall 0 1 := by
    ext x; simp only [Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff]; rfl
  rw [this]
  exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).preimage (by fun_prop)
theorem det_card_le_lem_2 {a : ℤ} (h : aux_sym_9445 a x) (n : x.det ≠ 0) : 0 ≤ a * Fintype.card ι + x.det.valuation := by
  rw [← aux_sym_261 n, _root_.zpow_mul, _root_.zpow_natCast, ← det_smul, det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
def aux_sym_5800 (x : Matrix ι ι ℚ_[l]) : Prop := ∃ s : ℕ, ∀ k, aux_sym_9445 s (x ^ k)
def aux_sym_3087 (e n : Matrix ι ι ℚ_[l]) : ℤ := (n * e + (1 - e)).det.valuation
variable {A : Subalgebra ℚ_[l] (Matrix ι ι ℚ_[l])} (p : AuxNs51 A e)
section
include p
theorem aux_lem_4168 (m : y ∈ A) : x * y * e + (1 - e) = (x * e + (1 - e)) * (y * e + (1 - e)) := by
  linear_combination (norm := noncomm_ring) (x - 1) * p.1.2 y m * e + (x - 1 - x * y + y) * p.2.1
theorem aux_ne_zero_lem_551 (m : y ∈ A) (h : x * y * e = e) : (x * e + (1 - e)).det ≠ 0 ∧ (y * e + (1 - e)).det ≠ 0 := by
  rw [← mul_ne_zero_iff, ← det_mul, ← aux_lem_4168 p m, h]; simp
theorem aux_lem_7907 (m : y ∈ A) (a : (x * e + (1 - e)).det ≠ 0) (b : (y * e + (1 - e)).det ≠ 0) :
    aux_sym_3087 e (x * y) = aux_sym_3087 e x + aux_sym_3087 e y := by rw [aux_sym_3087, aux_lem_4168 p m, det_mul, Padic.valuation_mul a b]; rfl
theorem aux_eq_zero_lem_894 (m : y ∈ A) (h : x * y * e = e) : aux_sym_3087 e x + aux_sym_3087 e y = 0 := by
  rw [← aux_lem_7907 p m (aux_ne_zero_lem_551 p m h).1 (aux_ne_zero_lem_551 p m h).2, aux_sym_3087, h]; simp
theorem det_trace_ne_zero_lem : ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card ι ∧ e.trace = d ∧ ∀ (a : ℤ), ∀ y ∈ A, (y * e + (1 - e)).det ≠ 0 →
    ((l : ℚ_[l]) ^ a • y * e + (1 - e)).det ≠ 0 ∧ aux_sym_3087 e ((l : ℚ_[l]) ^ a • y) = a * d + aux_sym_3087 e y := by
  obtain ⟨d, d1, d2⟩ := det_trace_eq_of_matrix_lem_4 p.2.1
  obtain ⟨c, c0, c1, c2⟩ := trace_card_le_of_matrix_lem_6 p.2.1 p.2.2.1
  obtain rfl : c = d := Nat.cast_injective (c2.symm.trans d1)
  refine ⟨c, c0, c1, c2, fun a y m n => ?_⟩
  have z := pow_ne_zero c (zpow_ne_zero a (aux_sym_7933 (l := l)))
  rw [aux_sym_3087, ← smul_one_mul _ y, aux_lem_4168 p m, det_mul, smul_one_mul, d2, Padic.valuation_mul z n, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p, mul_one, mul_comm a]
  exact ⟨mul_ne_zero z n, rfl⟩
theorem le_of_det_lem_15 (m : x ∈ A) (a : (x * e + (1 - e)).det ≠ 0) (h : aux_sym_5800 x) : 0 ≤ aux_sym_3087 e x := by
  obtain ⟨s, h⟩ := h
  obtain ⟨t, t1⟩ := exists_of_matrix_lem_5 e
  obtain ⟨u, u1⟩ := exists_of_matrix_lem_5 (1 - e)
  have k : ∀ k, x ^ k * e + (1 - e) = (x * e + (1 - e)) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, aux_lem_4168 p m, ih]
  have := det_card_le_lem_2 (a := (s + t + u : ℕ)) (aux_lem_20411 (aux_lem_25928 (aux_lem_11898 (h ((s + t + u) * Fintype.card ι + 1)) t1) (by omega))
    (aux_lem_25928 u1 (by omega))) (by rw [k, det_pow]; exact pow_ne_zero _ a)
  rw [k, det_pow, Padic.valuation_pow, ← Nat.cast_mul] at this
  generalize (s + t + u) * Fintype.card ι = j at this
  by_contra! c
  rw [aux_sym_3087] at c
  push_cast at this; nlinarith
theorem aux_lem_4388 {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ_[l]} (d : aux_sym_574 A.toSubmodule b b') {O : Set (Matrix ι ι ℚ_[l])}
    (o : A.toSubmodule = Submodule.span ℚ_[l] O) (s₀ : ℕ) : ∃ s : ℕ, ∀ n ∈ A, ∀ n' ∈ A, n * n' = 1 →
      (∀ a ∈ O, aux_sym_9445 s₀ (n * a * n')) →
      0 ≤ aux_sym_3087 e n → aux_sym_9445 s (n * e) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ({x | aux_sym_9445 0 x} \ {x | aux_sym_9445 (-1) x}) ∩ ((A.toSubmodule : Set _) ∩ {x | x * e = x}) := ⟨_, rfl⟩
  have c : IsCompact S := (isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι =>
    isCompact_closedBall (0 : ℚ_[l]) 1).of_isClosed_subset (hS ▸ ((matrix_lem_58 0).diff (matrix_lem_58 _)).isClosed.inter
      (A.toSubmodule.closed_of_finiteDimensional.inter (isClosed_eq (by fun_prop) continuous_id)))
    fun x h i _ j _ => mem_closedBall_zero_iff.2 (aux_lem_1410.1 (hS ▸ h).1.1 i j)
  obtain ⟨t, ht⟩ := (c.prod c).elim_directed_cover (fun t : ℕ => ⋃ a ∈ O, (fun q => q.1 * a * q.2) ⁻¹' {x | aux_sym_9445 (-t) x}ᶜ)
    (fun t => isOpen_biUnion fun a _ => (matrix_lem_58 _).compl.isOpen.preimage (by fun_prop)) (fun q ⟨h, h'⟩ => by
      rw [hS] at h h'
      obtain ⟨a, m, z⟩ : ∃ a ∈ O, q.1 * a * q.2 ≠ 0 := by
        by_contra! z
        refine (p.aux_decl_50 d h.2.1 h.2.2 ((p.1.2 _ h'.2.1).symm.trans h'.2.2) fun a m => Submodule.span_le (p := LinearMap.ker
          (LinearMap.mulRight _ q.2 ∘ₗ LinearMap.mulLeft _ q.1)).2 z (o.le m)).elim (fun k => h.1.2 ?_) fun k => h'.1.2 ?_ <;>
          simp [k, aux_sym_9445]
      obtain ⟨t, -, k⟩ := aux_exists_lem_359 z
      exact Set.mem_iUnion.2 ⟨(t - 1).natAbs, Set.mem_biUnion m fun u => k (aux_lem_25928 u (by omega))⟩)
    (Monotone.directed_le fun s t h => Set.iUnion₂_mono fun a _ q k u => k (aux_lem_25928 u (by omega)))
  obtain ⟨s, s1⟩ := exists_of_matrix_lem_5 e
  obtain ⟨u, u1⟩ := exists_of_matrix_lem_5 (1 - e)
  obtain ⟨r, aux_sym_6612, -, -, r1⟩ := det_trace_ne_zero_lem p
  have k : ∀ n ∈ A, ∀ n', n' * n = 1 → ∃ a : ℤ, (l : ℚ_[l]) ^ a • n * e ∈ S := fun n m n' h => by
    obtain ⟨a, a1, a2⟩ := aux_exists_lem_359 (x := n * e) fun z => p.2.2.1 (by rw [← one_mul e, ← h, mul_assoc, z, mul_zero])
    refine ⟨a, hS ▸ ⟨?_, A.mul_mem (A.smul_mem m _) p.1.1, (mul_assoc _ _ _).trans (congrArg _ p.2.1)⟩⟩
    rw [smul_mul_assoc]
    exact ⟨aux_lem_1410.2 a1, fun z => a2 (by simpa only [neg_add_eq_sub] using aux_iff_lem_202.1 z)⟩
  refine ⟨t + (s₀ + s) + u * Fintype.card ι, fun n m n' m' h i v => ?_⟩
  obtain ⟨a, a1⟩ := k n m n' (mul_eq_one_comm.1 h)
  obtain ⟨a', a2⟩ := k n' m' n h
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := Set.mem_iUnion₂.1 (ht (Set.mk_mem_prod a1 a2))
  rw [hS] at a1 a2
  have h' : n * n' * e = e := by rw [h, one_mul]
  have f := det_card_le_lem_2 (aux_lem_20411 (aux_lem_25928 a2.1.1 (by omega)) u1) (r1 a' n' m' (aux_ne_zero_lem_551 p m' h').2).1
  rw [← aux_sym_3087, (r1 a' n' m' (aux_ne_zero_lem_551 p m' h').2).2] at f
  have g := aux_eq_zero_lem_894 p m' h'
  have : a + a' - t < s₀ + s := by_contra fun z => aux_sym_2416 (by
    have : (l : ℚ_[l]) ^ a • n * e * w * ((l : ℚ_[l]) ^ a' • n' * e) = (l : ℚ_[l]) ^ a' • (l : ℚ_[l]) ^ a • (n * w * n' * e) := by
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [mul_assoc n e, ← p.1.2 w (o.ge (Submodule.subset_span aux_sym_3055)), p.1.2 n' m', mul_assoc (n * w), p.1.2 n' m']
      simp only [mul_assoc, ← mul_assoc e e, p.2.1]
    change aux_sym_9445 _ (_ * w * _)
    rw [this, aux_iff_lem_202, aux_iff_lem_202]
    exact aux_lem_25928 (aux_lem_11898 (i w aux_sym_3055) s1) (by omega))
  have q := a1.1.1
  rw [smul_mul_assoc] at q
  refine aux_lem_25928 (aux_iff_lem_202.1 q) ?_
  have : -(u * Fintype.card ι : ℤ) ≤ a' := by_contra fun z => by
    have : (0 : ℤ) ≤ u * Fintype.card ι := by positivity
    nlinarith [mul_nonneg (show 0 ≤ -a' by linarith) (show (0 : ℤ) ≤ r - 1 by omega)]
  push_cast; omega
end

end aux_sym_6671.aux_sym_4958
