module
public import Proofs.WittSubspace.FieldWittSubspaceExists
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41
public import Proofs.CoreArithmetic.CoreArithmeticNs3168CoreArithmeticMemPart2
public import Proofs.WittSubspace.WittSubspaceNs806MatrixSumLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem matrix_dvd_of_ideal_lem_2 {P N : ℕ} {a b : O} (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ matrixDef_8 ω (a • (1 : Matrix κ κ O)) k i - matrixDef_8 ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [matrixDef_8, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem witt_subspace_le_lem_352 (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') : matrixDef_708 T ω a S ≤ matrixDef_708 T ω a S' :=
  CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h

theorem witt_subspace_eq_lem_2700 (a : O) (S S' : T.Sub (κ × D)) :
    matrixDef_708 T ω a (S ⊔ S') = matrixDef_708 T ω a S ⊔ matrixDef_708 T ω a S' :=
  CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _

theorem matrix_eq_zero_lem_260 (S : T.Sub (κ × D)) : matrixDef_708 T ω (0 : O) S = ⊥ := by
  have e : matrixDef_8 ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [matrixDef_8]
  simp only [matrixDef_708, matrixMatrixDef_244, e, CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54]

theorem witt_subspace_eq_lem_2726 (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_708 T ω a (matrixDef_708 T ω b S) = matrixDef_708 T ω (a * b) S := by
  classical
  have e : matrixDef_8 ω (a • (1 : Matrix κ κ O)) * matrixDef_8 ω (b • (1 : Matrix κ κ O)) = matrixDef_8 ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← matrix_linear_prop_lem_2382, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [matrixDef_708, matrixMatrixDef_244, CoreArithmeticNs170.Sub.matrix_eq_lem_46, e]

theorem witt_subspace_le_lem_738 (a b : O) (hab : a + b = 1) (X : T.Sub (κ × D)) :
    X ≤ matrixDef_708 T ω a X ⊔ matrixDef_708 T ω b X := by
  classical
  have h1 : matrixDef_8 ω (a • (1 : Matrix κ κ O)) + matrixDef_8 ω (b • (1 : Matrix κ κ O)) = 1 := by
    rw [← matrix_linear_prop_lem_726, ← add_smul, hab, one_smul, polynomial_rings_le_lem_974]
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580]
  intro x hx
  refine CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.mpr ⟨_, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mpr ⟨x, hx, rfl⟩, _, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mpr ⟨x, hx, rfl⟩, ?_⟩
  letI : Module ℤ T.W := T.mod
  rw [← matrix_eq_zero_lem_80, h1, core_arithmetic_eq_lem_248]

theorem padic_val_eq_of_prime_lem_22 (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem witt_subspace_le_lem_168 {P : ℕ} {ε : ℕ → O} (hε : IsIdealMemPred8 P ε) : IsIdealMemPred8 P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · convert (hε N).1 using 1; ring
  · convert neg_mem (hε N).2 using 1; ring

theorem witt_subspace_eq_lem_1508 {ι : Type} [Fintype ι] {X Z : T.Sub ι} (Y : T.Sub ι) (h : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right))
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580]
  intro x hx
  obtain ⟨hxy, hz⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.mp hxy
  have h_step_hyp_47588 : b ∈ Z.1 := by
    have := sub_mem hz ((CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.mp h) a ha)
    rwa [add_sub_cancel_left] at this
  exact CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.mpr ⟨a, ha, b, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.mpr ⟨hb, h_step_hyp_47588⟩, rfl⟩

theorem witt_subspace_le_of_ideal_prime_lem_2 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {η : ℕ → O}
    {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (core_arithmetic_eq_lem_15176 : CoreArithmeticStruct310 T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_708 T ω a (v κ) ≤ T.tensorPower N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ matrixDef_708 T ω (η N) (T.o.pow (κ × D)) ⊔ T.tensorPower N (T.o.pow (κ × D)) := by
    rw [← ((core_arithmetic_eq_lem_15176 κ).2 N)]; exact le_sup_left
  refine (witt_subspace_le_lem_352 T ω a h1).trans ?_
  rw [witt_subspace_eq_lem_2700, witt_subspace_eq_lem_2726]
  refine sup_le ?_ (CoreArithmeticNs3168.core_arithmetic_le_of_matrix_lem_88 (T := T) (N : ℝ) (matrixDef_8 ω (a • (1 : Matrix κ κ O))))
  have h2 := WittSubspaceNs806.padic_val_le_of_matrix_lem (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := matrixDef_8 ω ((a * η N) • (1 : Matrix κ κ O))) (t' := matrixDef_8 ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => matrix_dvd_of_ideal_lem_2 ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [padic_val_eq_of_prime_lem_22] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := matrix_eq_zero_lem_260 T ω (T.o.pow (κ × D))
  simp only [matrixDef_708, matrixMatrixDef_244] at h3
  rw [h3]
  exact bot_le

theorem witt_subspace_le_of_ideal_prime_lem_10 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {η η' : ℕ → O}
    (hsum : ∀ N, η N + η' N = 1) (mvpoly_poly_tot_deg_le_lem_206 : ∀ N, η N * η' N ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {v v' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (core_arithmetic_eq_lem_15176 : CoreArithmeticStruct310 T ω η v)
    (hv' : CoreArithmeticStruct310 T ω η' v') (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_hyp_4196 : IsMatrixLePred38 T ω S) :
    (S ⊔ v' κ) ⊓ v κ ≤ S := by
  have hmem : (S ⊔ v' κ) ⊓ v κ ∈ T.C (κ × D) :=
    (T.C _).inf_mem ((T.C _).sup_mem hS (hv' κ).1) (core_arithmetic_eq_lem_15176 κ).1
  refine Closed2.convex_measure_le_lem_3230 hmem hS fun N => ?_
  refine (witt_subspace_le_lem_738 T ω (η N) (η' N) (hsum N) _).trans (sup_le ?_ ?_)
  · refine (witt_subspace_le_lem_352 T ω _ inf_le_left).trans ?_
    rw [witt_subspace_eq_lem_2700]
    exact sup_le_sup (h_mem_hyp_4196 _) (witt_subspace_le_of_ideal_prime_lem_2 T ω hT hv' _ N (mvpoly_poly_tot_deg_le_lem_206 N))
  · exact ((witt_subspace_le_lem_352 T ω _ inf_le_right).trans
      (witt_subspace_le_of_ideal_prime_lem_2 T ω hT core_arithmetic_eq_lem_15176 _ N (by rw [mul_comm]; exact mvpoly_poly_tot_deg_le_lem_206 N))).trans le_sup_right

theorem witt_subspace_eq_lem_110 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u)
    (hu' : CoreArithmeticStruct310 T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_hyp_4196 : IsMatrixLePred38 T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    S = (S ⊓ u κ) ⊔ (S ⊓ u' κ) := by
  have p1 : ∀ N, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    convert neg_mem (hε N).1 using 1; ring
  have hA := witt_subspace_le_of_ideal_prime_lem_10 T ω hT (η := ε) (η' := fun N => 1 - ε N)
    (fun N => add_sub_cancel _ _) p1 hu hu' S hS h_mem_hyp_4196
  have hB := witt_subspace_le_of_ideal_prime_lem_10 T ω hT (η := fun N => 1 - ε N) (η' := ε)
    (fun N => sub_add_cancel _ _) (fun N => by rw [mul_comm]; exact p1 N) hu' hu S hS h_mem_hyp_4196
  have hc : (u κ ⊔ u' κ).1 = (T.o.pow (κ × D)).1 :=
    congrArg Subtype.val (witt_subspace_eq_of_prime_lem_26 T ω hT hε hu hu' (κ := κ)).1
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580]
  intro x hx
  have hxo : x ∈ (u κ ⊔ u' κ).1 := by
    rw [hc]; exact hSo hx
  obtain ⟨y, hy, z, hz, rfl⟩ := CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.mp hxo
  have hyS : y ∈ S.1 := hA (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.mpr
    ⟨CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.mpr ⟨y + z, hx, -z, neg_mem hz, by abel⟩, hy⟩)
  have h_step_hyp_3496 : z ∈ S.1 := hB (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.mpr
    ⟨CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.mpr ⟨y + z, hx, -y, neg_mem hy, by abel⟩, hz⟩)
  exact CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.mpr ⟨y, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.mpr ⟨hyS, hy⟩, z, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.mpr ⟨h_step_hyp_3496, hz⟩, rfl⟩

theorem matrix_linear_le_lem_2066 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u)
    (hu' : CoreArithmeticStruct310 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_hyp_4196 : IsMatrixLePred38 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_step_hyp_50418 : IsMatrixLePred38 T ω S') (h_le_hyp_3102 : S' ≤ T.o.pow (κ × D)) :
    (S ⊔ S') ⊓ u κ = (S ⊓ u κ) ⊔ (S' ⊓ u κ) := by
  have hc := witt_subspace_eq_of_prime_lem_26 T ω hT hε hu hu' (κ := κ)
  have e1 := witt_subspace_eq_lem_110 T ω hT hε hu hu' S hS h_mem_hyp_4196 hSo
  have e2 := witt_subspace_eq_lem_110 T ω hT hε hu hu' S' hS' h_step_hyp_50418 h_le_hyp_3102
  have hX : (S ⊓ u κ) ⊔ (S' ⊓ u κ) ≤ u κ := sup_le inf_le_right inf_le_right
  have hY : ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) ⊓ u κ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans
      (le_of_eq (by rw [inf_comm, hc.2])))
  have matrix_linear_eq_lem_9940 : S ⊔ S' = ((S ⊓ u κ) ⊔ (S' ⊓ u κ)) ⊔ ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) := by
    conv_lhs => rw [e1, e2]
    exact sup_sup_sup_comm _ _ _ _
  rw [matrix_linear_eq_lem_9940, witt_subspace_eq_lem_1508 T _ hX, hY, sup_bot_eq]

theorem witt_subspace_eq_of_matrix_prime_lem {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u)
    (hu' : CoreArithmeticStruct310 T ω (fun N => 1 - ε N) u')
    (t : Matrix κ' κ O) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_hyp_4196 : IsMatrixLePred38 T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    matrixMatrixDef_244 T ω t S ⊓ u κ' = matrixMatrixDef_244 T ω t (S ⊓ u κ) := by
  have hc := witt_subspace_eq_of_prime_lem_26 T ω hT hε hu hu' (κ := κ')
  have e1 := witt_subspace_eq_lem_110 T ω hT hε hu hu' S hS h_mem_hyp_4196 hSo
  have hX : matrixMatrixDef_244 T ω t (S ⊓ u κ) ≤ u κ' :=
    (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans (witt_subspace_le_of_matrix_prime_lem_4 T ω hT hε hu t)
  have hY : matrixMatrixDef_244 T ω t (S ⊓ u' κ) ≤ u' κ' :=
    (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans (witt_subspace_le_of_matrix_prime_lem_4 T ω hT (witt_subspace_le_lem_168 hε) hu' t)
  have e2 : matrixMatrixDef_244 T ω t S = matrixMatrixDef_244 T ω t (S ⊓ u κ) ⊔ matrixMatrixDef_244 T ω t (S ⊓ u' κ) := by
    conv_lhs => rw [e1]
    exact CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _
  have matrix_linear_eq_lem_9940 : matrixMatrixDef_244 T ω t (S ⊓ u' κ) ⊓ u κ' = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ hY).trans (le_of_eq (by rw [inf_comm, hc.2])))
  rw [e2, witt_subspace_eq_lem_1508 T _ hX, matrix_linear_eq_lem_9940, sup_bot_eq]

theorem witt_subspace_eq_of_prime_lem_24 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u)
    (hu' : CoreArithmeticStruct310 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_hyp_4196 : IsMatrixLePred38 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_step_hyp_50418 : IsMatrixLePred38 T ω S') (h_le_hyp_3102 : S' ≤ T.o.pow (κ × D)) (hle : S' ≤ S) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hc := (witt_subspace_eq_of_prime_lem_26 T ω hT hε hu hu' (κ := κ)).2
  have sum_eq_lem_1946 : ∀ {A B : T.Sub (κ × D)}, A ≤ u κ → B ≤ u' κ → A ⊓ B = ⊥ := fun hA hB =>
    eq_bot_iff.mpr ((inf_le_inf hA hB).trans (le_of_eq hc))
  have h_step_hyp_30444 : S' ⊓ u κ ≤ S ⊓ u κ := inf_le_inf_right _ hle
  have h_step_hyp_18690 : S' ⊓ u' κ ≤ S ⊓ u' κ := inf_le_inf_right _ hle
  have h_eq_hyp_7618 : (S ⊓ u' κ) ⊓ (S ⊓ u κ) = ⊥ := by rw [inf_comm]; exact sum_eq_lem_1946 inf_le_right inf_le_right
  have h_eq_hyp_4924 : (S' ⊓ u κ) ⊓ (S ⊓ u' κ) = ⊥ := sum_eq_lem_1946 inf_le_right inf_le_right
  have e1 := witt_subspace_eq_lem_110 T ω hT hε hu hu' S hS h_mem_hyp_4196 hSo
  have e2 := witt_subspace_eq_lem_110 T ω hT hε hu hu' S' hS' h_step_hyp_50418 h_le_hyp_3102
  have a1 : (S ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u κ) ⊔ ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) := by
    rw [← sup_assoc, sup_eq_left.mpr h_step_hyp_30444]
  have a2 : (S' ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u' κ) ⊔ ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
    rw [sup_left_comm, sup_eq_left.mpr h_step_hyp_18690]
  have c1 : T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) = T.rel (S ⊓ u κ) (S' ⊓ u κ) := by
    rw [a1, MatrixLinearNs938.matrix_linear_eq_lem_12718]
    refine MatrixLinearNs938.matrix_linear_le_lem_34 _ ?_
    rw [inf_comm, witt_subspace_eq_lem_1508 T _ h_step_hyp_30444, h_eq_hyp_7618, sup_bot_eq, inf_eq_right.mpr h_step_hyp_30444]
  have c2 : T.rel ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) =
      T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
    rw [a2, MatrixLinearNs938.matrix_linear_eq_lem_12718]
    refine MatrixLinearNs938.matrix_linear_le_lem_34 _ ?_
    rw [inf_comm, sup_comm, witt_subspace_eq_lem_1508 T _ h_step_hyp_18690, h_eq_hyp_4924, sup_bot_eq, inf_eq_right.mpr h_step_hyp_18690]
  calc T.rel S S' = T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
        rw [← e1, ← e2]
    _ = _ := T.rel_add (sup_le_sup_left h_step_hyp_18690 _) (sup_le_sup_right h_step_hyp_30444 _)
    _ = _ := by rw [c1, c2]

theorem witt_subspace_eq_of_prime_lem_8 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u)
    (hu' : CoreArithmeticStruct310 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_hyp_4196 : IsMatrixLePred38 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_step_hyp_50418 : IsMatrixLePred38 T ω S') (h_le_hyp_3102 : S' ≤ T.o.pow (κ × D)) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hI : S ⊓ S' ∈ T.C (κ × D) := (T.C _).inf_mem hS hS'
  have hIs : IsMatrixLePred38 T ω (S ⊓ S') := fun a =>
    (CoreArithmeticNs170.Sub.matrix_le_lem _ S S').trans (inf_le_inf (h_mem_hyp_4196 a) (h_step_hyp_50418 a))
  have abelianHeightsDef_526 : T.rel S S' = T.rel S (S ⊓ S') := MatrixLinearNs938.matrix_linear_le_lem_34 _ (by rw [← inf_assoc, inf_idem])
  have r1 : ∀ v : T.Sub (κ × D), T.rel (S ⊓ v) (S' ⊓ v) = T.rel (S ⊓ v) ((S ⊓ S') ⊓ v) := fun v =>
    MatrixLinearNs938.matrix_linear_le_lem_34 _ (by rw [inf_assoc S S' v, ← inf_assoc (S ⊓ v) S, inf_right_comm S v S, inf_idem])
  rw [abelianHeightsDef_526, r1 (u κ), r1 (u' κ)]
  exact witt_subspace_eq_of_prime_lem_24 T ω hT hε hu hu' S (S ⊓ S') hS h_mem_hyp_4196 hSo hI hIs (inf_le_left.trans hSo) inf_le_left

end AnalyticZeroFree.Field
