import Proofs.MatrixLinear.WittSubspaceNs130WittSubspaceMemPart2

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem witt_subspace_le_lem_1046 {n N t T c mvpoly_poly_card_le_lem_30 : ℕ} (hT : 2 ≤ T) (h_mvpoly_poly_mem_hyp_4 : mvpoly_poly_card_le_lem_30 ≤ T)
    (hc : (t + 1) * (4 * (n + 1) * (n * N + 1) * T + n * N + N + 1) ≤ c) :
    2 * ((n * N + 1) * mvpoly_poly_card_le_lem_30 + 1) ≤ c ∧ n * mvpoly_poly_card_le_lem_30 * N ≤ (n * N + 1) * mvpoly_poly_card_le_lem_30 + 1 ∧
    2 * ((n * N + 1) * mvpoly_poly_card_le_lem_30 + 1) + n * N * (2 * ((n * N + 1) * mvpoly_poly_card_le_lem_30 + 1)) + (n * N + 1) * T ≤
        2 * c ^ 2 ∧
    (n * N + 1) * T + (n * mvpoly_poly_card_le_lem_30 + n * (2 * ((n * N + 1) * mvpoly_poly_card_le_lem_30 + 1) - 1)) * N ≤ 2 * c ^ 2 ∧
    n * (2 * ((n * N + 1) * mvpoly_poly_card_le_lem_30 + 1)) + n * mvpoly_poly_card_le_lem_30 ≤ c ∧ (n * N + 1) * T ≤ c ∧
        (n * N + 1) * T * t ≤ c := by
  have e1 : n * mvpoly_poly_card_le_lem_30 * N = n * N * mvpoly_poly_card_le_lem_30 := by ring
  have e2 : (n * mvpoly_poly_card_le_lem_30 + n * (2 * ((n * N + 1) * mvpoly_poly_card_le_lem_30 + 1) - 1)) * N ≤
      n * N * (mvpoly_poly_card_le_lem_30 + 2 * ((n * N + 1) * mvpoly_poly_card_le_lem_30 + 1)) := by
    generalize 2 * ((n * N + 1) * mvpoly_poly_card_le_lem_30 + 1) = x
    have h1 : n * (x - 1) ≤ n * x := Nat.mul_le_mul_left n (Nat.sub_le x 1)
    calc (n * mvpoly_poly_card_le_lem_30 + n * (x - 1)) * N ≤ (n * mvpoly_poly_card_le_lem_30 + n * x) * N := Nat.mul_le_mul_right _ (by omega)
      _ = n * N * (mvpoly_poly_card_le_lem_30 + x) := by ring
  have matrix_linear_eq_lem_9940 : 4 * (n + 1) * (n * N + 1) * T =
      n * (4 * ((n * N + 1) * T)) + 4 * ((n * N + 1) * T) := by ring
  rw [e1]
  rw [matrix_linear_eq_lem_9940] at hc
  refine (fun h => ?_) e2
  clear e2
  generalize n * N = u at hc h ⊢
  have hB : u * mvpoly_poly_card_le_lem_30 + mvpoly_poly_card_le_lem_30 = (u + 1) * mvpoly_poly_card_le_lem_30 := by ring
  have hb : (u + 1) * mvpoly_poly_card_le_lem_30 ≤ (u + 1) * T := Nat.mul_le_mul_left _ h_mvpoly_poly_mem_hyp_4
  have hX : T ≤ (u + 1) * T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : u + 1 ≤ (u + 1) * T := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : 2 * (u + 1) ≤ (u + 1) * T := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hT
  have h_exp_le_hyp_126 : n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1 ≤ c :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hc
  have hc1 : u + 1 ≤ c := by omega
  have norm_le_lem_26 : 2 * ((u + 1) * mvpoly_poly_card_le_lem_30 + 1) + T ≤ c := by omega
  have hcc : c * c ≤ 2 * c ^ 2 := by rw [sq]; omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, by omega, ?_⟩
  · have : 2 * ((u + 1) * mvpoly_poly_card_le_lem_30 + 1) + u * (2 * ((u + 1) * mvpoly_poly_card_le_lem_30 + 1)) + (u + 1) * T =
        (u + 1) * (2 * ((u + 1) * mvpoly_poly_card_le_lem_30 + 1) + T) := by ring
    rw [this]
    exact (Nat.mul_le_mul hc1 norm_le_lem_26).trans hcc
  · have h3 : mvpoly_poly_card_le_lem_30 + 2 * ((u + 1) * mvpoly_poly_card_le_lem_30 + 1) ≤ c := by omega
    have h4 := Nat.mul_le_mul_left u h3
    have h5 : u * c + c = (u + 1) * c := by ring
    have core_arithmetic_eq_lem_23628 := Nat.mul_le_mul_right c hc1
    omega
  · have h3 : 2 * ((u + 1) * mvpoly_poly_card_le_lem_30 + 1) + mvpoly_poly_card_le_lem_30 ≤ 4 * ((u + 1) * T) := by omega
    have h4 := Nat.mul_le_mul_left n h3
    have h5 : n * (2 * ((u + 1) * mvpoly_poly_card_le_lem_30 + 1)) + n * mvpoly_poly_card_le_lem_30 = n * (2 * ((u + 1) * mvpoly_poly_card_le_lem_30 + 1) + mvpoly_poly_card_le_lem_30) := by ring
    omega
  · have h3 : (u + 1) * T * t ≤ (t + 1) *
        (n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    omega

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

open Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

private def IsMatrixLinearPropPred (j : ℕ) : Submodule (AlgClosureLoc6 p) D.Field where
  carrier := {y | ∃ Q : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α, algebraMap _ D.Field Q =
      algebraMap _ D.Field D.coeffDef_80 ^ D.artinGaloisDef_1110 * y ∧
    D.mvpolyPolyDef_1170 Q ∈ (D.log_exp_le_of_norm_lem_12 j ⊔ D.submoduleDef_74) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (D.c ^ 2 : ℕ)}
  add_mem' := by
    rintro y y' ⟨Q, hQ, hl⟩ ⟨Q', hQ', hl'⟩
    exact ⟨Q + Q', by rw [map_add, hQ, hQ', mul_add], by rw [map_add]; exact add_mem hl hl'⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro r y ⟨Q, hQ, hl⟩
    refine ⟨r • Q, ?_, by rw [map_smul]; exact Submodule.smul_mem _ r hl⟩
    simp only [Algebra.smul_def, map_mul, hQ, ← IsScalarTower.algebraMap_apply]
    ring

private theorem matrix_linear_le_lem_2304 (j : ℕ) : D.log_exp_le_of_norm_lem_12 j ≤ D.log_exp_le_of_norm_lem_12 (j + 1) := by
  simp only [log_exp_le_of_norm_lem_12, submoduleMvpolyPolyDef_8, Arithmetic2.null]
  exact le_sup_left

private theorem matrix_linear_le_lem_2114 (a : ℕ) : D.log_exp_le_of_norm_lem_12 (3 * a) ≤ D.log_exp_le_of_norm_lem_12 (3 * (a + 1)) := by
  rw [show 3 * (a + 1) = 3 * a + 1 + 1 + 1 by ring]
  exact (D.matrix_linear_le_lem_2304 _).trans ((D.matrix_linear_le_lem_2304 _).trans (D.matrix_linear_le_lem_2304 _))

private theorem submodule_abs_le_lem_2 {b : ℝ} (m : ℕ) : D.submodule_abs_le_of_matrix_lem b ^ m ≤ D.submodule_abs_le_of_matrix_lem (m * b) := by
  induction m with
  | zero => simpa using Submodule.one_le.2 D.witt_subspace_le_lem_1236
  | succ m ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((D.witt_submodule_le_lem _ _).trans (D.matrix_linear_le_lem_10 ?_))
    push_cast
    linarith

private theorem matrix_linear_le_of_submodule_lem_70 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    𝒞 a ⊔ D.primePrimeDef ≤ D.submodule_abs_le_of_matrix_lem ((D.N + 1) * D.k : ℕ) := by
  refine sup_le ?_ (D.witt_subspace_le_lem_104.trans (D.matrix_linear_le_lem_10 (Nat.cast_le.2 (by nlinarith))))
  cases a with
  | zero => rw [h𝒞.1]; exact bot_le
  | succ a => exact (h𝒞.2.1 a (by omega)).1.trans (D.matrix_linear_le_lem_10 (Nat.cast_le.2 (by nlinarith)))

private theorem submodule_le_lem_274 : (D.N + 1) * D.k + D.k ≤ D.core_arithmetic_eq_lem_70 := by
  unfold core_arithmetic_eq_lem_70
  nlinarith

private theorem matrix_linear_le_of_submodule_lem_2 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞) {a : ℕ}
    (ha : a ≤ D.len) : (𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k ≤ D.submodule_abs_le_of_matrix_lem D.core_arithmetic_eq_lem_70 :=
  (mul_le_mul' (D.matrix_linear_le_of_submodule_lem_70 𝒞 h𝒞 ha) le_rfl).trans ((D.witt_submodule_le_lem _ _).trans
    (D.matrix_linear_le_lem_10 (by exact_mod_cast D.submodule_le_lem_274)))

private theorem matrix_linear_exists_lem_690 {y : D.Field} (hy : y ∈ D.submodule_abs_le_of_matrix_lem D.wittSubspaceDef_246) :
    ∃ Q ∈ IsSubmoduleAbsLePred p (fun _ : α => D.n) (AlgClosureLoc6 p) 1 ((D.n * D.N + 1) * D.wittSubspaceDef_246 : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_80 ^ D.artinGaloisDef_1110 * y :=
  D.mvpoly_poly_exists_of_coeff_lem hy

private theorem mvpoly_poly_sum_eq_lem_44 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞) {a : ℕ}
    (ha : a < D.len)
    {q : D.Field} (hq : q ∈ 𝒞 (a + 1) ⊔ D.primePrimeDef) :
    ∃ (P R : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β)) (o v : D.Field),
      (P ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.k ∧
          R ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.k ∧
        D.submoduleDef_28 (P - coeffDef_60 p (AlgClosureLoc6 p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k) ∧
      o ∈ D.submodule_abs_le_of_matrix_lem D.k ∧ v ∈ (𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k ∧ q = D.submoduleDef_28 P * o + v := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨P, R, h1, h2, h3, h4, h5⟩ := (h𝒞.2.1 a ha).2 y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 h4
  obtain ⟨o, ho, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy₁
  refine ⟨P, R, o, y₂ + z, ⟨h1, h2, h3, h5⟩, ho, add_mem hy₂ ?_, by ring⟩
  simpa using Submodule.mul_mem_mul (Submodule.mem_sup_right hz)
    (D.matrix_linear_le_lem_10 (Nat.cast_nonneg D.k) D.witt_subspace_le_lem_1236)

private theorem witt_subspace_eq_lem_2046 (F : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) : D.wittSubspaceDef_156 (pull p (AlgClosureLoc6 p) D.n .inl F) =
    D.mvpolyPolyDef_1170 F := by
  have h1 : pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (AlgClosureLoc6 p) _ (fun s => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => D.n) (AlgClosureLoc6 p) (Sum.inl s)) F := rfl
  rw [wittSubspaceDef_156, mvpolyPolyDef_1170, h1, Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_eq_lem_22]
  simp only [Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_eq_lem_182]
  rfl

private theorem matrix_linear_mem_lem_2694 : D.mvpolyPolyDef_1170 D.coeffDef_80 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.N := by
  have : CharP (AlgClosureLoc6 p) p := inferInstance
  rw [← D.witt_subspace_eq_lem_2046, D.witt_subspace_eq_lem_3476]
  exact (D.prime_prop_lem_34 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 _ _
    (by rw [Pi.one_comp]; exact Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.artin_galois_prop_of_witt_mvpoly_lem_20
          (β := β) D.core_arithmetic_le_lem_538 D.tot_deg_le_fld_6)

private theorem matrix_linear_mem_lem_1226 {ω : (α ⊕ β) ⊕ Bool → ℝ} {b : ℝ} {Q : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α}
    (hQ : Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) (ω ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool)) b) :
    D.mvpolyPolyDef_1170 Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω b :=
  (D.prime_prop_lem_34 (fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
    (Sum.inl_injective.comp Sum.inl_injective)).1 ω b Q hQ

private theorem matrix_linear_mem_lem_956 {ι : Type} {ω : ι → ℝ} {t b : ℝ} (ht : 0 ≤ t) (hω : ∀ l, ω l ≤ t)
    {Q : MatrixLinearNs166 (AlgClosureLoc6 p) D.n ι} (h : Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 b) : Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (b * t) := by
  refine supp_iff_lem_50.2 fun m hm => (sum_le_lem_1482 (ω' := fun _ => t) hω m).trans ?_
  have e : deg_ne_lem p (fun _ : ι => t) m = deg_ne_lem p 1 m * t := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Pi.one_apply, one_mul,
        nsmul_eq_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (supp_iff_lem_50.1 h m hm) ht

private theorem sum_prod_mem_lem_224 {ι : Type} (s : Finset ι) (f : ι → MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β)) {b : ℝ}
    (h : ∀ i ∈ s, f i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 b) : ∏ i ∈ s, f i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_580 (p := p) (K := AlgClosureLoc6 p) (ω := 1)
               (dep := fun _ : α ⊕ β => D.n) le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182
      (witt_subspace_mem_lem_190 (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    push_cast
    ring

private theorem finrank_coeff_nat_deg_eq_zero_lem_2 (m : ℕ) : (m : Submodule (AlgClosureLoc6 p) D.Field) ≤ 1 := by
  induction m with
  | zero => rw [Nat.cast_zero, Submodule.zero_eq_bot]; exact bot_le
  | succ m ih => rw [Nat.cast_succ, Submodule.add_eq_sup]; exact sup_le ih le_rfl

private theorem matrix_linear_le_of_submodule_lem_16 {A B : Submodule (AlgClosureLoc6 p) D.Field} {x y : ℝ} (hA : A ≤ D.submodule_abs_le_of_matrix_lem x)
    (hB : B ≤ D.submodule_abs_le_of_matrix_lem y) :
    A * B ≤ D.submodule_abs_le_of_matrix_lem (x + y) :=
  (mul_le_mul' hA hB).trans (D.witt_submodule_le_lem x y)

private def ConvexMeasureNs1540 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (a : ℕ) (P : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β)) : Prop :=
  ∃ R : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β), P ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.k ∧
    R ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.k ∧ D.submoduleDef_28 (P - coeffDef_60 p (AlgClosureLoc6 p) D.n (D.u a) * R) ∈
        (𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k

private def submoduleAbsSubmoduleDef (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (a : ℕ) : Submodule (AlgClosureLoc6 p) D.Field :=
  Submodule.span (AlgClosureLoc6 p) (D.submoduleDef_28 '' {P | D.ConvexMeasureNs1540 𝒞 a P})

private def IsSubmoduleAbsProdExistsPred (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (a j : ℕ) : Submodule (AlgClosureLoc6 p) D.Field :=
  Submodule.span (AlgClosureLoc6 p)
    {y | ∃ P : Fin j → MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β), (∀ i, D.ConvexMeasureNs1540 𝒞 a (P i)) ∧ y =
        D.submoduleDef_28 (∏ i, P i)}

private theorem matrix_linear_le_of_submodule_lem_14 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (a : ℕ) :
    D.submoduleAbsSubmoduleDef 𝒞 a ≤ D.submodule_abs_le_of_matrix_lem ((D.N + 1) * D.k : ℕ) :=
  Submodule.span_le.2 (by rintro _ ⟨P, ⟨R, -, hP, -, -⟩, rfl⟩; exact D.witt_subspace_mem_lem_466 hP)

private theorem matrix_linear_le_of_submodule_lem_88 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (a j : ℕ) :
    D.submoduleAbsSubmoduleDef 𝒞 a ^ j ≤ D.IsSubmoduleAbsProdExistsPred 𝒞 a j := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ j ih =>
    rw [pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [submoduleAbsSubmoduleDef, IsSubmoduleAbsProdExistsPred, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨P₀, hP₀, rfl⟩, _, ⟨P, hP, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Fin.cons P₀ P, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hP₀
      · simpa using hP i
    · rw [Fin.prod_univ_succ, map_mul]
      simp

private theorem matrix_linear_le_of_submodule_lem_54 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    (𝒞 a ⊔ D.primePrimeDef) ^ ((D.H + 2) ^ a) * D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 a) ≤ D.submodule_abs_le_of_matrix_lem D.wittSubspaceDef_246 := by
  refine (D.matrix_linear_le_of_submodule_lem_16 ((pow_le_pow_left' (D.matrix_linear_le_of_submodule_lem_70 𝒞 h𝒞 ha) _).trans (D.submodule_abs_le_lem_2 _))
    le_rfl).trans (D.matrix_linear_le_lem_10 ?_)
  have h := D.polynomial_rings_le_lem_1636 ha
  have h' : (((D.H + 2) ^ a * ((D.N + 1) * D.k) + D.mvpolyPolyMvpolyDef_354 a : ℕ) : ℝ) ≤ D.wittSubspaceDef_246 := by
    exact_mod_cast (by omega : (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.mvpolyPolyMvpolyDef_354 a ≤ D.wittSubspaceDef_246)
  push_cast at h' ⊢
  linarith

private theorem matrix_linear_le_of_submodule_lem_66 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞) {a : ℕ}
    (ha : a ≤ D.len)
    (h_step_hyp_3924 : D.MatrixLinearNs1690 𝒞 a) :
    (𝒞 a ⊔ D.primePrimeDef) ^ ((D.H + 2) ^ a) * D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 a) ≤ D.IsMatrixLinearPropPred (3 * a) := by
  intro y hy
  obtain ⟨Q, -, hQ⟩ := D.matrix_linear_exists_lem_690 (D.matrix_linear_le_of_submodule_lem_54 𝒞 h𝒞 ha hy)
  exact ⟨Q, hQ, h_step_hyp_3924 y hy Q hQ⟩

private theorem abelian_heights_prop_lem_482 {i j : ℕ} (h : D.log_exp_le_of_norm_lem_12 i ≤ D.log_exp_le_of_norm_lem_12 j) : D.IsMatrixLinearPropPred i ≤ D.IsMatrixLinearPropPred j := by
  rintro y ⟨Q, hQ, hl⟩
  exact ⟨Q, hQ, mul_le_mul' (sup_le_sup_right h _) le_rfl hl⟩

private theorem prod_mem_of_submodule_lem_2 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞) {a : ℕ}
    (ha : a < D.len)
    (h_step_hyp_3924 : D.MatrixLinearNs1690 𝒞 a) (P : Fin ((D.H + 1) * (D.H + 2) ^ a) → MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β))
    (hP : ∀ i, D.ConvexMeasureNs1540 𝒞 a (P i)) {z : D.Field} {combinatoricsGraphDef_40 : ℕ} (hz : z ∈ D.submodule_abs_le_of_matrix_lem combinatoricsGraphDef_40)
    (hb : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) + combinatoricsGraphDef_40 ≤ D.wittSubspaceDef_246) :
    D.submoduleDef_28 (∏ i, P i) * z ∈ D.IsMatrixLinearPropPred (3 * (a + 1)) := by
  choose R hR using hP
  have combinatoricsGraphDef_90 : ∏ i, P i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (((D.H + 1) * (D.H + 2) ^ a * D.k : ℕ) : ℝ) := by
    have := D.sum_prod_mem_lem_224 Finset.univ P fun i _ => (hR i).2.1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hgA := D.witt_subspace_mem_lem_466 combinatoricsGraphDef_90
  have hy : D.submoduleDef_28 (∏ i, P i) * z ∈ D.submodule_abs_le_of_matrix_lem D.wittSubspaceDef_246 :=
    D.matrix_linear_le_lem_10 (by exact_mod_cast hb) (D.witt_submodule_le_lem _ _ (Submodule.mul_mem_mul hgA hz))
  have hz' : z ∈ D.submodule_abs_le_of_matrix_lem D.wittSubspaceDef_246 := D.matrix_linear_le_lem_10
      (by exact_mod_cast (show combinatoricsGraphDef_40 ≤ D.wittSubspaceDef_246 by omega)) hz
  obtain ⟨Q, h_step_hyp_19510, hQ⟩ := D.matrix_linear_exists_lem_690 hy
  obtain ⟨O, h_step_hyp_55274, hO⟩ := D.matrix_linear_exists_lem_690 hz'
  obtain ⟨MatrixLinearNs900, h_step_hyp_22104, h_le_hyp_8790⟩ := D.mvpoly_poly_exists_of_coeff_lem hgA
  refine ⟨Q, hQ, ?_⟩
  have val_fld_6406 : 2 ≤ D.wittSubspaceDef_246 := by
    have hh : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
    have hw : 1 ≤ D.core_arithmetic_eq_lem_70 := Nat.mul_pos (by omega) (by omega)
    unfold wittSubspaceDef_246
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw) hh
  obtain ⟨hn1, hn2, hn3, h_le_hyp_8176, h_le_hyp_11738, h_le_hyp_11416, h_le_hyp_9664⟩ := witt_subspace_le_lem_1046 (t := D.t) val_fld_6406
    (show (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) ≤ D.wittSubspaceDef_246 by omega) D.polynomial_rings_le_lem_1676
  set mvpoly_poly_card_le_lem_30 := (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) with h_mvpoly_poly_mem_hyp_4
  set b := (D.n * D.N + 1) * mvpoly_poly_card_le_lem_30 + 1 with hb'
  have hrel : MatrixLinearNs900 * O = D.coeffDef_80 ^ (D.n * mvpoly_poly_card_le_lem_30) * Q := by
    apply IsFractionRing.injective (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field
    rw [map_mul, map_mul, map_pow, h_le_hyp_8790, hO, hQ, show D.artinGaloisDef_1110 = D.n * D.wittSubspaceDef_246 from rfl]
    ring
  have hst : D.wittSubspaceDef_156 (D.T (∏ i, P i)) ∈ D.log_exp_le_of_norm_lem_12 (3 * a + 2) :=
    D.prod_mem_of_submodule_lem_10 𝒞 h𝒞 ha h_step_hyp_3924 P R hR
  have h_le_hyp_774 : 2 * b ≤ D.k' :=
    hn1.trans ((Nat.le_self_pow (by norm_num) _ : D.c ≤ D.c ^ 3).trans D.prop_fld_1734)
  have h_log_hyp_526 : ∏ i, P i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (b : ℝ) := by
    have h1 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ mvpoly_poly_card_le_lem_30 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : mvpoly_poly_card_le_lem_30 ≤ (D.n * D.N + 1) * mvpoly_poly_card_le_lem_30 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ b := by omega
    exact Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182 combinatoricsGraphDef_90 (by exact_mod_cast h3)
  have h_mem_hyp_974 : MatrixLinearNs900 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (b : ℝ) :=
    Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182 h_step_hyp_22104
        (by exact_mod_cast (show (D.n * D.N + 1) * mvpoly_poly_card_le_lem_30 ≤ b by omega))
  have matrix_linear_mem_lem_1702 := D.transfer (by omega) h_le_hyp_774 hn2 h_log_hyp_526 h_mem_hyp_974 h_le_hyp_8790.symm
  have h_sum_hyp_324 : D.mvpolyPolyDef_1170 MatrixLinearNs900 * D.mvpolyPolyDef_1170 O = D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (D.n * mvpoly_poly_card_le_lem_30) * D.mvpolyPolyDef_1170 Q := by
    rw [← map_mul, hrel, map_mul, map_pow]
  have coreArithmeticDef_2274 : D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (D.n * (2 * b) + D.n * mvpoly_poly_card_le_lem_30) * D.mvpolyPolyDef_1170 Q =
      D.wittSubspaceDef_156 (D.T (∏ i, P i)) * (D.mvpolyPolyDef_1170 O * D.mvpolyPolyDef_1170
          D.coeffDef_80 ^ (D.n * mvpoly_poly_card_le_lem_30 + D.n * (2 * b - 1))) -
        (D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (D.n * mvpoly_poly_card_le_lem_30 + D.n * (2 * b - 1)) * D.wittSubspaceDef_156 (D.T (∏ i, P i)) -
          D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (D.n * (2 * b)) * D.mvpolyPolyDef_1170 MatrixLinearNs900) * D.mvpolyPolyDef_1170 O := by
    linear_combination (-(D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (D.n * (2 * b)))) * h_sum_hyp_324
  have h_mem_hyp_1744 : D.mvpolyPolyDef_1170 O ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (((D.n * D.N + 1) * D.wittSubspaceDef_246 : ℕ) : ℝ) :=
    D.matrix_linear_mem_lem_1226 (by rw [Pi.one_comp]; exact h_step_hyp_55274)
  have h_step_hyp_6248 := witt_subspace_mem_lem_190 h_mem_hyp_1744 (abs_mem_lem_232 D.matrix_linear_mem_lem_2694 (D.n * mvpoly_poly_card_le_lem_30 + D.n * (2 * b - 1)))
  have hmem : D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (D.n * (2 * b) + D.n * mvpoly_poly_card_le_lem_30) * D.mvpolyPolyDef_1170 Q ∈
      (D.log_exp_le_of_norm_lem_12 (3 * a + 2) ⊔ D.submoduleDef_74) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    rw [coreArithmeticDef_2274]
    refine sub_mem ?_ ?_
    · refine matrix_linear_mem_of_submodule_lem_132 le_rfl ?_ (Submodule.mul_mem_mul (Submodule.mem_sup_left hst) h_step_hyp_6248)
      exact_mod_cast h_le_hyp_8176
    · refine matrix_linear_mem_of_submodule_lem_132 le_sup_right ?_ (matrix_linear_mem_of_submodule_lem_122 matrix_linear_mem_lem_1702 h_mem_hyp_1744)
      exact_mod_cast hn3
  have hB : D.mvpolyPolyDef_1170 Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (D.c : ℝ) :=
    Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182 (D.matrix_linear_mem_lem_1226 (by rw [Pi.one_comp]; exact h_step_hyp_19510))
      (by exact_mod_cast h_le_hyp_11416)
  have h_mem_hyp_868 : D.mvpolyPolyDef_1170 Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) D.τ (D.c : ℝ) :=
    Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182 (D.matrix_linear_mem_lem_1226
      (D.matrix_linear_mem_lem_956 (ω := D.τ ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
          (t := D.t)
        (Nat.cast_nonneg _) (fun l => (D.prop_fld_636 _).2) h_step_hyp_19510)) (by exact_mod_cast h_le_hyp_9664)
  have hcan := D.witt_subspace_mem_lem_278 (j := 3 * a + 2) (by omega) h_le_hyp_11738 le_rfl hB h_mem_hyp_868 hmem
  rw [show 3 * (a + 1) = 3 * a + 2 + 1 by ring]
  have h1 : D.mvpolyPolyDef_1170 Q * 1 ∈ (D.log_exp_le_of_norm_lem_12 (3 * a + 2 + 1) ⊔ D.submoduleDef_74) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1
      ((D.c ^ 2 : ℕ) : ℝ) :=
    Submodule.mul_mem_mul (Submodule.mem_sup_left hcan) (witt_subspace_mem_lem_580 (by positivity))
  rwa [mul_one] at h1

theorem matrix_linear_prop_of_submodule_lem_78 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞) {a : ℕ} (ha : a < D.len)
    (h_step_hyp_3924 : D.MatrixLinearNs1690 𝒞 a) : D.MatrixLinearNs1690 𝒞 (a + 1) := by
  intro y hy Q hQ
  suffices hg : y ∈ D.IsMatrixLinearPropPred (3 * (a + 1)) by
    obtain ⟨Q', hQ', hl⟩ := hg
    have : Q = Q' := IsFractionRing.injective (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field (hQ.trans hQ'.symm)
    subst this
    exact hl
  have hM : (D.H + 2) ^ (a + 1) = (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a := by
    rw [pow_succ]; ring
  have h_eq_hyp_4600 : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.core_arithmetic_eq_lem_70 + D.mvpolyPolyMvpolyDef_354 (a + 1) ≤
      D.mvpolyPolyMvpolyDef_354 a := by
    have h := D.polynomial_rings_le_lem_606 ha
    have : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.core_arithmetic_eq_lem_70 ≤
        D.core_arithmetic_eq_lem_70 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [← hM, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  have h_le_hyp_11346 : D.mvpolyPolyMvpolyDef_354 a ≤ D.wittSubspaceDef_246 := by
    have := D.polynomial_rings_le_lem_1636 ha.le; omega
  have h_le_hyp_5788 : (D.N + 1) * D.k + D.k ≤ D.core_arithmetic_eq_lem_70 := D.submodule_le_lem_274
  have h_mem_hyp_4330 : D.submodule_abs_le_of_matrix_lem D.k ≤ D.submodule_abs_le_of_matrix_lem D.k := le_rfl
  have h_mvpoly_poly_hyp_44 : D.submoduleAbsSubmoduleDef 𝒞 a * D.submodule_abs_le_of_matrix_lem D.k ≤ D.submodule_abs_le_of_matrix_lem D.core_arithmetic_eq_lem_70 :=
    (D.matrix_linear_le_of_submodule_lem_16 (D.matrix_linear_le_of_submodule_lem_14 𝒞 a) h_mem_hyp_4330).trans (D.matrix_linear_le_lem_10 (by exact_mod_cast h_le_hyp_5788))
  have h_step_hyp_40744 : (𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k ≤ D.submodule_abs_le_of_matrix_lem D.core_arithmetic_eq_lem_70 := D.matrix_linear_le_of_submodule_lem_2 𝒞 h𝒞 ha.le
  have h_eq_hyp_6708 : ∀ {Z : Submodule (AlgClosureLoc6 p) D.Field} {x : ℕ}, Z ≤ D.submodule_abs_le_of_matrix_lem x → ∀ j : ℕ, Z ^ j ≤
      D.submodule_abs_le_of_matrix_lem (j * x : ℕ) :=
    fun IsConvexMeasureExistsPred82 j => (pow_le_pow_left' IsConvexMeasureExistsPred82 j).trans ((D.submodule_abs_le_lem_2 j).trans (by push_cast; exact le_rfl))
  have hsup : 𝒞 (a + 1) ⊔ D.primePrimeDef ≤
      D.submoduleAbsSubmoduleDef 𝒞 a * D.submodule_abs_le_of_matrix_lem D.k ⊔ (𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k := by
    intro q hq
    obtain ⟨P, R, o, v, hPR, ho, core_arithmetic_eq_lem_15176, rfl⟩ := D.mvpoly_poly_sum_eq_lem_44 𝒞 h𝒞 ha hq
    exact Submodule.mem_sup.2 ⟨_, Submodule.mul_mem_mul
        (Submodule.subset_span ⟨P, ⟨R, hPR⟩, rfl⟩) ho, v, core_arithmetic_eq_lem_15176, rfl⟩
  refine ((mul_le_mul' (pow_le_pow_left' hsup _) le_rfl).trans ?_) hy
  rw [← Submodule.add_eq_sup, add_pow, Finset.sum_mul, hM]
  refine Finset.sum_induction _ (· ≤ D.IsMatrixLinearPropPred (3 * (a + 1)))
    (fun A B hA hB => by rw [Submodule.add_eq_sup]; exact sup_le hA hB)
    (by rw [Submodule.zero_eq_bot]; exact bot_le) fun j hj => ?_
  have h_step_hyp_31540 : j ≤ (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine (mul_le_mul' (mul_le_mul' le_rfl (D.finrank_coeff_nat_deg_eq_zero_lem_2 _)) le_rfl).trans ?_
  rw [mul_one]
  generalize hL : (D.H + 1) * (D.H + 2) ^ a = L at h_step_hyp_31540 h_eq_hyp_4600 ⊢
  generalize hm : (D.H + 2) ^ a = m at h_step_hyp_31540 h_eq_hyp_4600 ⊢
  rcases le_or_gt j L with h_lt_hyp_4 | h_lt_hyp_4
  ·
    obtain ⟨r, hr⟩ : ∃ r, m + L - j = m + r := ⟨L - j, by omega⟩
    have e : (D.submoduleAbsSubmoduleDef 𝒞 a * D.submodule_abs_le_of_matrix_lem D.k) ^ j *
        ((𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k) ^ (m + L - j) *
        D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 (a + 1)) = (𝒞 a ⊔ D.primePrimeDef) ^ m * (D.submodule_abs_le_of_matrix_lem D.k ^ m *
          ((𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k) ^ r * (D.submoduleAbsSubmoduleDef 𝒞 a * D.submodule_abs_le_of_matrix_lem D.k) ^ j *
            D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 (a + 1))) := by
      rw [hr, pow_add, mul_pow]; ring
    rw [e]
    refine (mul_le_mul' le_rfl ?_).trans
        ((show (𝒞 a ⊔ D.primePrimeDef) ^ m * D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 a) ≤ D.IsMatrixLinearPropPred (3 * a) by
      rw [← hm]; exact D.matrix_linear_le_of_submodule_lem_66 𝒞 h𝒞 ha.le h_step_hyp_3924).trans
      (D.abelian_heights_prop_lem_482 (D.matrix_linear_le_lem_2114 a)))
    refine (D.matrix_linear_le_of_submodule_lem_16 (D.matrix_linear_le_of_submodule_lem_16 (D.matrix_linear_le_of_submodule_lem_16 (h_eq_hyp_6708 h_mem_hyp_4330 m) (h_eq_hyp_6708 h_step_hyp_40744 r)) (h_eq_hyp_6708 h_mvpoly_poly_hyp_44 j))
        le_rfl).trans
      (D.matrix_linear_le_lem_10 ?_)
    have : m * D.k + r * D.core_arithmetic_eq_lem_70 + j * D.core_arithmetic_eq_lem_70 + D.mvpolyPolyMvpolyDef_354 (a + 1) ≤ D.mvpolyPolyMvpolyDef_354 a := by
      have h1 : m * D.k ≤ m * D.core_arithmetic_eq_lem_70 := Nat.mul_le_mul_left _ (by omega)
      have h2 : r * D.core_arithmetic_eq_lem_70 + j * D.core_arithmetic_eq_lem_70 = L * D.core_arithmetic_eq_lem_70 := by rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.core_arithmetic_eq_lem_70 = m * D.core_arithmetic_eq_lem_70 + L * D.core_arithmetic_eq_lem_70 := Nat.add_mul _ _ _
      omega
    exact_mod_cast this
  ·
    obtain ⟨s, rfl⟩ : ∃ s, j = L + s := ⟨j - L, by omega⟩
    have e : (D.submoduleAbsSubmoduleDef 𝒞 a * D.submodule_abs_le_of_matrix_lem D.k) ^ (L + s) *
        ((𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k) ^ (m + L - (L + s)) *
        D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 (a + 1)) = D.submoduleAbsSubmoduleDef 𝒞 a ^ L * (D.submodule_abs_le_of_matrix_lem D.k ^ L *
          (D.submoduleAbsSubmoduleDef 𝒞 a * D.submodule_abs_le_of_matrix_lem D.k) ^ s * ((𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k) ^ (m - s) *
            D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 (a + 1))) := by
      rw [show m + L - (L + s) = m - s by omega, pow_add, mul_pow]; ring
    rw [e]
    have h_step_hyp_5808 : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) +
        (L * D.k + s * D.core_arithmetic_eq_lem_70 + (m - s) * D.core_arithmetic_eq_lem_70 + D.mvpolyPolyMvpolyDef_354 (a + 1)) ≤ D.wittSubspaceDef_246 := by
      rw [hL]
      have h1 : (D.N + 1) * (L * D.k) + L * D.k ≤ L * D.core_arithmetic_eq_lem_70 := by
        have := Nat.mul_le_mul_left L h_le_hyp_5788
        have e1 : L * ((D.N + 1) * D.k + D.k) = (D.N + 1) * (L * D.k) + L * D.k := by ring
        omega
      have h2 : s * D.core_arithmetic_eq_lem_70 + (m - s) * D.core_arithmetic_eq_lem_70 = m * D.core_arithmetic_eq_lem_70 := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.core_arithmetic_eq_lem_70 = m * D.core_arithmetic_eq_lem_70 + L * D.core_arithmetic_eq_lem_70 := Nat.add_mul _ _ _
      omega
    have h_mem_hyp_2074 : D.submodule_abs_le_of_matrix_lem D.k ^ L * (D.submoduleAbsSubmoduleDef 𝒞 a * D.submodule_abs_le_of_matrix_lem D.k) ^ s *
        ((𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k) ^ (m - s) * D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 (a + 1)) ≤
          D.submodule_abs_le_of_matrix_lem (L * D.k + s * D.core_arithmetic_eq_lem_70 + (m - s) * D.core_arithmetic_eq_lem_70 + D.mvpolyPolyMvpolyDef_354 (a + 1) : ℕ) :=
      (D.matrix_linear_le_of_submodule_lem_16 (D.matrix_linear_le_of_submodule_lem_16 (D.matrix_linear_le_of_submodule_lem_16 (h_eq_hyp_6708 h_mem_hyp_4330 L) (h_eq_hyp_6708 h_mvpoly_poly_hyp_44 s)) (h_eq_hyp_6708 h_step_hyp_40744 (m - s)))
          le_rfl).trans
        (D.matrix_linear_le_lem_10 (by push_cast; exact le_rfl))
    refine (mul_le_mul' (D.matrix_linear_le_of_submodule_lem_88 𝒞 a L) h_mem_hyp_2074).trans ?_
    refine Submodule.mul_le.2 fun x hx z hz => ?_
    refine Submodule.span_induction (p := fun x _ => x * z ∈ D.IsMatrixLinearPropPred (3 * (a + 1))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨P, hP, rfl⟩
      subst hL
      exact D.prod_mem_of_submodule_lem_2 𝒞 h𝒞 ha h_step_hyp_3924 P hP hz h_step_hyp_5808
    · rw [zero_mul]; exact (D.IsMatrixLinearPropPred (3 * (a + 1))).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]; exact add_mem hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130
