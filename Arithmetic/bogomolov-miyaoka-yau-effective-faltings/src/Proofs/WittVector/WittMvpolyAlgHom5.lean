module
public import Proofs.WittVector.WittMvpolyFinrankLt

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {h_step_5712 : κ → ℕ} {K : Type} [CommRing K]

def aux_decl_674 (φ : κ → ι) (h : ∀ k, h_step_5712 k = dep (φ k)) (v : aux_sym_384 h_step_5712) : aux_sym_384 dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, h_step_5712 k = dep (φ k))

omit [Fact p.Prime] in
theorem aux_lem_6972 : ev K h_step_5712 (fun k => aux_sym_3790 p dep K (φ k)) = rename (aux_decl_674 φ h) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  have aux_sym_6589 : v.1.2 < dep (φ v.1.1) := h v.1.1 ▸ v.2
  rw [aux_lem_23598, rename_X, aux_sym_3790, WittVector.coeff_mk, dite_eq_left aux_sym_6589]
  rfl

theorem witt_alg_hom_lem (k : κ) :
    WittVector.map (rename (aux_decl_674 φ h) : AuxStruct4 K h_step_5712 →ₐ[K] AuxStruct4 K dep).toRingHom (aux_sym_3790 p h_step_5712 K k) = aux_sym_3790 p dep K (φ k) := by
  ext1 j
  rw [WittVector.map_coeff, aux_sym_3790, aux_sym_3790, WittVector.coeff_mk, WittVector.coeff_mk]
  by_cases hj : j < h_step_5712 k
  · rw [dite_eq_left hj, dite_eq_left (h k ▸ hj)]
    exact rename_X _ _
  · rw [dite_eq_right hj, dite_eq_right (h k ▸ hj), map_zero]

omit [Fact p.Prime] in
theorem aux_eq_lem_12973 (ω : ι → ℝ) (a : aux_sym_87 h_step_5712) :
    aux_sym_377 p ω (Finsupp.mapDomain (aux_decl_674 φ h) a) = aux_sym_377 p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb => rw [Finsupp.mapDomain_add, aux_sym_377, aux_sym_377, map_add, map_add]; exact congrArg₂ _ ha hb
  | single v c =>
    rw [Finsupp.mapDomain_single, aux_sym_377, aux_sym_377, Finsupp.weight_single, Finsupp.weight_single]
    simp only [aux_decl_674, aux_sym_3308, h]

omit [Fact p.Prime] in
theorem aux_mem_lem_1915 {ω : ι → ℝ} {γ : ℝ} {Q : AuxStruct4 K h_step_5712} (hQ : Q ∈ submoduleDef_45 p h_step_5712 K (fun k => ω (φ k)) γ) :
    rename (aux_decl_674 φ h) Q ∈ submoduleDef_45 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show aux_sym_377 p ω _ ≤ γ
  rw [aux_eq_lem_12973]
  exact hQ (mem_support_iff.2 hb)

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K dep}

omit [Fact p.Prime] in
theorem finsupp_eq_lem_38 (v : aux_sym_384 dep) (k : ℕ) : aux_sym_377 p ω (Finsupp.single v k) = k * (ω v.1.1 * aux_sym_3308 p v) := by
  rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]

theorem aux_mem_lem_684 (v : aux_sym_384 dep) (k : ℕ) : (X v ^ k : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω (k * (ω v.1.1 * aux_sym_3308 p v)) := by
  classical
  rw [aux_iff_lem_956, X_pow_eq_monomial]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsupp_eq_lem_38]

theorem aux_mem_lem_382 (hQ : Q ∈ submoduleDef_85 p dep K ω γ) : Q ∈ submoduleDef_45 p dep K ω γ :=
  aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 hQ a ha).le

theorem aux_mem_lem_633 (hQ : Q ∈ submoduleDef_85 p dep K ω γ) : Q ∈ submoduleDef_52 p dep K ω γ :=
  aux_iff_lem_1923.2 fun a ha => (aux_iff_lem_956.1 hQ a ha).ge

theorem aux_mem_lem_2193 (hQ : Q ∈ submoduleDef_52 p dep K ω γ) (hγ : γ' < γ) : Q ∈ submoduleDef_80 p dep K ω γ' :=
  aux_iff_lem_549.2 fun a ha => hγ.trans_le (aux_iff_lem_1923.1 hQ a ha)

theorem aux_mem_lem_1460 (hQ : Q ∈ submoduleDef_45 p dep K ω γ) (hγ : γ < γ') : Q ∈ submoduleDef_41 p dep K ω γ' :=
  aux_iff_lem_1151.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans_lt hγ

theorem aux_mem_lem_1283 (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ submoduleDef_80 p dep K ω γ) (R : AuxStruct4 K dep) : Q * R ∈ submoduleDef_80 p dep K ω γ := by
  simpa using aux_mem_lem_1528 hQ (aux_iff_lem_1923.2 fun a _ => aux_le_lem_931 hω a : R ∈ submoduleDef_52 p dep K ω 0)

theorem aux_mem_lem_901 {v : aux_sym_384 dep} {k : ℕ} (hQ : X v ^ k * Q ∈ submoduleDef_41 p dep K ω γ) :
    Q ∈ submoduleDef_41 p dep K ω (γ - k * (ω v.1.1 * aux_sym_3308 p v)) := by
  refine aux_iff_lem_1151.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := aux_iff_lem_1151.1 hQ _ hm
  rw [aux_lem_25787, finsupp_eq_lem_38] at this
  linarith

theorem of_mvpoly_lem_226 {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ} (hA : ∀ a ∈ A.support, k ≤ a v) :
    X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  refine Finset.dvd_sum fun a ha => monomial_dvd_monomial.2 ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.2 (hA a ha)

theorem aux_le_lem_303 [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ aux_sym_5845 T l := by
  unfold aux_sym_5845; split_ifs <;> norm_num

theorem finset_eq_lem_42 [Fintype ι] [DecidableEq ι] : aux_sym_5845 (Finset.univ : Finset ι) = 1 := by
  funext l; simp [aux_sym_5845]

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

omit [Fact p.Prime] in
theorem aux_mono_lem_158 : Monotone (auxDef_1737 p dep K n T).F := aux_sym_6310.aux_mono_lem_153 _

omit [Fact p.Prime] in
theorem alg_hom_mem_lem_33 (c : K) : algebraMap K (AuxStruct4 K dep) c ∈ (auxDef_1737 p dep K n T).F 0 := aux_sym_6310.aux_mem_lem_2219 _ c

theorem aux_mono_lem_84 (y : aux_sym_3628 p ι K) : Monotone (ringHomFinsetComapDef dep K n T y).F :=
  fun _ _ hx _ hQ => aux_sym_6310.aux_mono_lem_153 (R := K) (fun v : aux_sym_384 dep => -(aux_sym_6278 p n T v : ℤ)) hx hQ

theorem alg_hom_mem_lem_63 (y : aux_sym_3628 p ι K) (c : K) : algebraMap K (AuxStruct4 K dep) c ∈ (ringHomFinsetComapDef dep K n T y).F 0 := by
  show aux_sym_79 dep K y (algebraMap K (AuxStruct4 K dep) c) ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 dep => -(aux_sym_6278 p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact aux_sym_6310.aux_mem_lem_2219 _ c

theorem aux_mem_lem_2684 (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (auxDef_1737 p dep K n T).F x) :
    Q ∈ submoduleDef_45 p dep K (aux_sym_5845 T) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine aux_sym_6919.2 fun a ha => ?_
  have h1 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 hQ a ha
  rw [aux_sym_6310.finsupp_eq_lem_164] at h1
  have h2 : ((Finsupp.weight (aux_sym_6278 p n T) a : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), ← finsupp_eq_of_finset_lem_6 hn]
  gcongr

theorem aux_mem_lem_2005 (hn : ∀ l, dep l ≤ n) {y : aux_sym_3628 p ι K} {s : ℕ} (hQ : Q ∈ (ringHomFinsetComapDef dep K n T y).F (-s)) :
    aux_sym_79 dep K y Q ∈ submoduleDef_52 p dep K (aux_sym_5845 T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine aux_iff_lem_1923.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (aux_sym_6278 p n T) a := aux_sym_6310.iff_of_mvpoly_lem_40.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (aux_sym_6278 p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← finsupp_eq_of_finset_lem_6 hn]
  gcongr

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem aux_eq_lem_14175 (a : aux_sym_87 fun _ : κ => m + 1) :
    aux_sym_377 p 1 a = (∑ l, aux_sym_8248 p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  rw [sum_eq_lem_677, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp

theorem aux_mem_lem_1242 (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : aux_sym_3628 p κ (AuxStruct4 K dep)}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p dep K (m + 1) Finset.univ) c m (z l)) {A : AuxStruct4 K fun _ : κ => m + 1}
    (hA : A ∈ submoduleDef_45 p _ K 1 γ) : ev K _ z A ∈ submoduleDef_45 p dep K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := mem_of_alg_hom_coeff_lem_2 (Q := A) (auxDef_1737 p dep K (m + 1) Finset.univ) aux_mono_lem_158 alg_hom_mem_lem_33 (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := aux_sym_6919.1 hA a ha
      rw [aux_eq_lem_14175, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp, ← Finset.mul_sum]
      push_cast at h2 ⊢
      rw [mul_assoc, mul_assoc]
      gcongr
  have h3 := aux_mem_lem_2684 hn h1
  rw [finset_eq_lem_42] at h3
  refine aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

omit [Fintype ι] in
theorem aux_mem_lem_1066 (hn : ∀ l, dep l ≤ m + 1) {y : aux_sym_3628 p ι K} {η : aux_sym_3628 p κ (AuxStruct4 K dep)}
    (hη : ∀ l, aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef dep K (m + 1) T y) (-1) m (η l)) (I : aux_sym_87 fun _ : κ => m + 1) :
    aux_sym_79 dep K y (ev K _ η (monomial I 1)) ∈ submoduleDef_52 p dep K (aux_sym_5845 T) (aux_sym_377 p 1 I) := by
  classical
  rw [aux_eq_lem_14175]
  refine aux_mem_lem_2005 hn (mem_of_alg_hom_coeff_lem_2 _ (aux_mono_lem_84 y) (alg_hom_mem_lem_63 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270
