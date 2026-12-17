module
public import Proofs.MvPolynomial.MvpolySubmoduleAlgHom10

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : AuxStruct4 K dep}

theorem aux_mem_lem_966 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ submoduleDef_45 p dep K ω' γ) : Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => ((aux_lem_31732 hω a).trans (aux_sym_6919.1 h a ha)).trans hγ

theorem aux_mem_lem_696 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ submoduleDef_41 p dep K ω' γ) : Q ∈ submoduleDef_41 p dep K ω γ' :=
  aux_iff_lem_1151.2 fun a ha => ((aux_lem_31732 hω a).trans_lt (aux_iff_lem_1151.1 h a ha)).trans_le hγ

theorem aux_mem_lem_736 (h : Q ∈ submoduleDef_41 p dep K ω γ) : Q ∈ submoduleDef_45 p dep K ω γ :=
  aux_sym_6919.2 fun a ha => (aux_iff_lem_1151.1 h a ha).le

theorem aux_mem_lem_382 (h : Q ∈ submoduleDef_85 p dep K ω γ) : Q ∈ submoduleDef_45 p dep K ω γ :=
  aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 h a ha).le

theorem aux_mem_lem_633 (h : Q ∈ submoduleDef_85 p dep K ω γ) : Q ∈ submoduleDef_52 p dep K ω γ :=
  aux_iff_lem_1923.2 fun a ha => (aux_iff_lem_956.1 h a ha).ge

theorem aux_mem_lem_2193 (hγ : γ' < γ) (h : Q ∈ submoduleDef_52 p dep K ω γ) : Q ∈ submoduleDef_80 p dep K ω γ' :=
  aux_iff_lem_549.2 fun a ha => hγ.trans_le (aux_iff_lem_1923.1 h a ha)

theorem aux_mem_lem_2170 (hω : ∀ l, 0 ≤ ω l) (Q : AuxStruct4 K dep) : Q ∈ submoduleDef_52 p dep K ω 0 :=
  aux_iff_lem_1923.2 fun a _ => aux_le_lem_931 hω a

theorem aux_mem_lem_440 (ω : ι → ℝ) (v : aux_sym_384 dep) : (X v : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω (ω v.1.1 * aux_sym_3308 p v) :=
  aux_iff_lem_956.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, aux_sym_377, Finsupp.weight_apply]

omit [Fact p.Prime] in
theorem aux_eq_lem_14080 (τ : ℝ) (a : aux_sym_87 dep) : aux_sym_377 p (fun _ => τ) a = τ * aux_sym_377 p 1 a := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

variable [DecidableEq ι]

theorem aux_le_lem_303 (T : Finset ι) (l : ι) : 0 ≤ aux_sym_5845 T l := by
  unfold aux_sym_5845; split_ifs <;> norm_num

theorem le_of_finset_lem_17 (T : Finset ι) (l : ι) : aux_sym_5845 T l ≤ (1 : ι → ℝ) l := by
  unfold aux_sym_5845; split_ifs <;> norm_num

theorem finset_eq_lem_42 [Fintype ι] : aux_sym_5845 (Finset.univ : Finset ι) = 1 := by
  funext l; simp [aux_sym_5845]

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_164 (n : ℕ) (T : Finset ι) (a : aux_sym_87 dep) :
    Finsupp.weight (fun v => (aux_sym_6278 p n T v : ℤ)) a = (Finsupp.weight (aux_sym_6278 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_23 (n : ℕ) (T : Finset ι) (a : aux_sym_87 dep) :
    Finsupp.weight (fun v => -(aux_sym_6278 p n T v : ℤ)) a = -(Finsupp.weight (aux_sym_6278 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

theorem aux_mem_lem_2684 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ} (h : Q ∈ (auxDef_1737 p dep K n T).F k) :
    Q ∈ submoduleDef_45 p dep K (aux_sym_5845 T) (k * p / (p : ℝ) ^ n) := aux_sym_6919.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
  rw [finsupp_eq_lem_164] at h1
  have h2 : ((Finsupp.weight (aux_sym_6278 p n T) a : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), ← finsupp_eq_of_finset_lem_6 hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem aux_mem_lem_2005 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : aux_sym_3628 p ι K} {k : ℤ}
    (h : Q ∈ (ringHomFinsetComapDef dep K n T y).F (-k)) :
    aux_sym_79 dep K y Q ∈ submoduleDef_52 p dep K (aux_sym_5845 T) (k * p / (p : ℝ) ^ n) := aux_iff_lem_1923.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
  rw [finsupp_eq_lem_23, neg_le_neg_iff] at h1
  have h2 : (k : ℝ) ≤ ((Finsupp.weight (aux_sym_6278 p n T) a : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ (pow_pos hp n), ← finsupp_eq_of_finset_lem_6 hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

section point
variable {d m : ℕ}

theorem aux_mem_lem_2644 {S : Type} [CommRing S] [Algebra K S] {Φ : aux_sym_6310.aux_sym_6440 S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : aux_sym_3628 p (Fin d) S} {g : ℤ} (hz : ∀ l, aux_sym_6310.aux_sym_3264 Φ g m (z l))
    (I : aux_sym_87 (auxDef_2553 d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (aux_sym_8248 p I l : ℤ)) :=
  mem_of_alg_hom_coeff_lem_2 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem sum_eq_lem_176 (g : ℤ) (I : aux_sym_87 (auxDef_2553 d (m + 1))) :
    ((g * ∑ l, (aux_sym_8248 p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * aux_sym_377 p 1 I := by
  rw [sum_eq_lem_677]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem aux_mem_lem_1575 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : aux_sym_3628 p (Fin d) (AuxStruct4 K dep)} {g : ℤ}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p dep K (m + 1) T) g m (z l)) (I : aux_sym_87 (auxDef_2553 d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ submoduleDef_45 p dep K (aux_sym_5845 T) (g * aux_sym_377 p 1 I) := by
  rw [← sum_eq_lem_176]
  exact aux_mem_lem_2684 hn (aux_mem_lem_2644 (Φ := auxDef_1737 p dep K (m + 1) T) (aux_sym_6310.aux_mono_lem_153 _)
    (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) hz I c)

theorem aux_mem_lem_1242 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : aux_sym_3628 p (Fin d) (AuxStruct4 K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p dep K (m + 1) T) g m (z l)) {A : AuxStruct4 K (auxDef_2553 d (m + 1))}
    (hA : A ∈ submoduleDef_45 p _ K 1 γ) : ev K _ z A ∈ submoduleDef_45 p dep K (aux_sym_5845 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => aux_mem_lem_966 (fun _ => le_rfl) ?_ (aux_mem_lem_1575 hn hz a _)
  exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 hA a ha) (by exact_mod_cast hg)

theorem mem_of_finset_lem_42 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : aux_sym_3628 p ι K} {z : aux_sym_3628 p (Fin d) (AuxStruct4 K dep)}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef dep K (m + 1) T y) (-1) m (z l)) {I : aux_sym_87 (auxDef_2553 d (m + 1))} (hI : γ < aux_sym_377 p 1 I) :
    ev K _ z (monomial I 1) ∈ submoduleComapDef dep K y (aux_sym_5845 T) γ := by
  have h := aux_mem_lem_2644 (K := K) (Φ := ringHomFinsetComapDef dep K (m + 1) T y)
    (fun _ _ hxy _ hP => aux_sym_6310.aux_mono_lem_153 _ hxy hP)
    (fun c => by
      show aux_sym_79 dep K y (algebraMap K _ c) ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K _).F 0
      rw [AlgHom.commutes]
      exact aux_sym_6310.aux_mem_lem_2219 _ c) hz I 1
  rw [neg_mul] at h
  have h' := aux_mem_lem_2005 hn h
  rw [sum_eq_lem_176, Int.cast_one, one_mul] at h'
  exact aux_mem_lem_2193 hI h'
end point

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845
