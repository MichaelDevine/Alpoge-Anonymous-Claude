import Proofs.NumberField.NumberFieldMatrixFinrank42

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

namespace AuxNs4677

private theorem aux_sym_1172 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : aux_sym_9362 R (s * t) = aux_sym_9362 R s * aux_sym_9362 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem matrix_eq_lem_242 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    aux_sym_9362 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem aux_sym_4279 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : aux_sym_9362 R (aux_sym_10991 ℤ f) =
    aux_sym_10991 R f :=
  aux_sym_10754 (Int.castRingHom R) f

private theorem matrix_eq_lem_141 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    aux_sym_9362 R (Matrix.transpose (aux_sym_10991 ℤ f)) = Matrix.transpose (aux_sym_10991 R f) := by
  show (Matrix.transpose (aux_sym_10991 ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (aux_sym_4279 R f)

private theorem aux_eq_lem_1272 (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β]
    (e : α ≃ β) :
    aux_sym_10991 R e.symm * aux_sym_10991 R e = 1 := by
  rw [aux_eq_lem_16193, e.self_comp_symm, aux_eq_lem_6557]

private theorem aux_eq_lem_9265 (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α]
    (e : α ≃ β) :
    aux_sym_10991 R e * aux_sym_10991 R e.symm = 1 := by
  rw [aux_eq_lem_16193, e.symm_comp_self, aux_eq_lem_6557]

private theorem eq_of_matrix_lem_693 (A : aux_sym_279) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (aux_sym_1270 : t * s = 1)
    (X : A.M.Sub ι) :
    A.red P (X.map (aux_sym_9362 ℚ t)) = (A.red P X).map (aux_sym_9362 _ t) := by
  refine le_antisymm ?_ (A.aux_sym_8319 P t X).1
  have h := (A.aux_sym_8319 P s (X.map (aux_sym_9362 ℚ t))).1
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← aux_sym_1172, hst, matrix_eq_lem_242, AuxStruct26.Sub.aux_lem_78] at h
  calc A.red P (X.map (aux_sym_9362 ℚ t))
      = ((A.red P (X.map (aux_sym_9362 ℚ t))).map (aux_sym_9362 _ s)).map (aux_sym_9362 _ t) := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, ← aux_sym_1172, aux_sym_1270, matrix_eq_lem_242, AuxStruct26.Sub.aux_lem_78]
    _ ≤ (A.red P X).map (aux_sym_9362 _ t) := AuxStruct26.Sub.aux_lem_91 _ h

private theorem aux_eq_lem_16307 (A : aux_sym_279) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.aux_sym_254 (aux_sym_10991 ℚ e)) = (A.red P Z).aux_sym_254 (aux_sym_10991 _ e) := by
  classical
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_882 (aux_eq_lem_1272 ℚ e) (aux_eq_lem_9265 ℚ e),
    ← AuxStruct26.Sub.eq_of_matrix_lem_882 (aux_eq_lem_1272 _ e) (aux_eq_lem_9265 _ e), ← aux_sym_4279,
    eq_of_matrix_lem_693 A P (aux_eq_lem_9265 ℤ e) (aux_eq_lem_1272 ℤ e), aux_sym_4279]

private theorem aux_lem_7946 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : aux_decl_46 b (aux_sym_10991 S f) =
        aux_sym_10991 R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [aux_decl_46, aux_sym_10991]
    · simp [aux_decl_46, aux_sym_10991, h', Ne.symm h']
  · simp [aux_decl_46, aux_sym_10991, h]

private theorem sum_eq_of_number_field_finrank_lem_2 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (aux_sym_7243 π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : aux_sym_47 W (matrixDef_132 ω π ι) x i = ∑ j,
        π.aux_sym_81 (ω j) • x (i, j) := by
  classical
  rw [aux_sym_9294, Fintype.sum_prod_type]
  simp [matrixDef_132, ite_smul]

private theorem sum_eq_of_number_field_finrank_lem {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : aux_sym_7243 π.1) * π.aux_sym_81 (ω a) = π.aux_sym_81 y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]

private theorem aux_lem_11185 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    matrixDef_132 ω π κ * aux_sym_9362 (aux_sym_7243 π.1) (aux_decl_46 ω t) = t.map π.aux_sym_81 * matrixDef_132 ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [matrixDef_132, aux_decl_46, aux_sym_9362, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← sum_eq_of_number_field_finrank_lem ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem eq_of_matrix_lem_38 {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) {ι κ : Type}
        [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : aux_decl_46 E.b (aux_sym_137 t) = aux_sym_9362 ℚ (aux_decl_46 ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [aux_decl_46, aux_sym_137, aux_sym_9362, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

private theorem matrix_eq_lem_323 {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    aux_sym_47 W (Matrix.transpose (aux_sym_10991 R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [aux_sym_9294]
  by_cases h : j' = j
  · subst h; simp [aux_sym_10991, Matrix.transpose_apply]
  · simp [aux_sym_10991, Matrix.transpose_apply, h]

private theorem aux_eq_lem_15439 (A : aux_sym_279) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J]
    (U : A.M.Sub ι) :
    A.red P (AuxStruct26.Sub.aux_decl_151 fun _ : J => U) = AuxStruct26.Sub.aux_decl_151 fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine AuxStruct26.Sub.aux_sym_46.2 fun j => ?_
    have hU : (AuxStruct26.Sub.aux_decl_151 fun _ : J => U).map (aux_sym_10991 ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [aux_eq_lem_8387]
      exact AuxStruct26.Sub.aux_sym_46.1 hy j
    have hle : (A.red P (AuxStruct26.Sub.aux_decl_151 fun _ : J => U)).map (aux_sym_10991 _ fun i : ι => (i, j)) ≤
        A.red P U := by
      rw [← aux_sym_4279]
      refine le_trans (A.aux_sym_8319 P _ _).1 ((A.red P).monotone ?_)
      rwa [aux_sym_4279]
    have := hle ⟨x, hx, rfl⟩
    rwa [aux_eq_lem_8387] at this
  · intro x hx
    have hx' : x = ∑ j, aux_sym_47 (A.res P).M.W (Matrix.transpose (aux_sym_10991 (aux_sym_7243 P) fun i : ι => (i, j)))
        (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, matrix_eq_lem_323]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (aux_sym_10991 ℚ fun i : ι => (i, j))) ≤ AuxStruct26.Sub.aux_decl_151 fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine AuxStruct26.Sub.aux_sym_46.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [matrix_eq_lem_323] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [matrix_eq_lem_323, h]
    have hle : (A.red P U).map (Matrix.transpose (aux_sym_10991 _ fun i : ι => (i, j))) ≤
        A.red P (AuxStruct26.Sub.aux_decl_151 fun _ : J => U) := by
      rw [← matrix_eq_lem_141]
      refine le_trans (A.aux_sym_8319 P _ _).1 ((A.red P).monotone ?_)
      rwa [matrix_eq_lem_141]
    exact hle ⟨_, AuxStruct26.Sub.aux_sym_46.1 hx j, rfl⟩

private theorem finrank_eq_of_number_field_lem_4 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : AuxStruct26.{0} (aux_sym_7243 π.1)} (V : M.Sub Unit) :
    (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (finrank ℚ 𝔽) => V).map (matrixDef_132 ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : aux_sym_47 M.W (matrixDef_132 ω π Unit) x = ∑ j, π.aux_sym_81 (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [sum_eq_of_number_field_finrank_lem_2]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (AuxStruct26.Sub.aux_sym_46.1 hx j)
  · intro v aux_sym_6589
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : aux_sym_7243 π.1) • v p.1, AuxStruct26.Sub.aux_sym_46.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : aux_sym_7243 π.1) aux_sym_6589
    · funext i
      rw [sum_eq_of_number_field_finrank_lem_2]
      calc ∑ j, π.aux_sym_81 (ω j) • ((ω.repr 1 j : ℤ) : aux_sym_7243 π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : aux_sym_7243 π.1) * π.aux_sym_81 (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [sum_eq_of_number_field_finrank_lem, map_one, one_smul]

private theorem aux_sym_1430 {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) (π : Pair 𝔽)
    {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.aux_sym_27 π (S.aux_sym_6126 S' : E.B.M.Sub (ι ⊕ κ)) = (E.aux_sym_27 π S).aux_sym_6126 (E.aux_sym_27 π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.aux_sym_6126 S') = ((E.st.e ι S).aux_sym_6126 (E.st.e κ S')).aux_sym_254 (aux_sym_10991 ℚ e) := by
    rw [AuxStruct26.Sub.aux_eq_lem_12568, map_inf, E.st.comap, E.st.comap, aux_lem_7946, aux_lem_7946]
    ext x
    simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_iff_lem_1132]
    rfl
  simp only [AuxNs3692.aux_sym_27]
  rw [hY, aux_eq_lem_16307, A.aux_sym_1430]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := AuxStruct26.Sub.aux_iff_lem_1132.1 (AuxStruct26.Sub.aux_iff_lem_777.1 hx)
    refine AuxStruct26.Sub.aux_iff_lem_1132.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [sum_eq_of_number_field_finrank_lem_2, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', aux_sym_6589, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact AuxStruct26.Sub.aux_iff_lem_777.2 (AuxStruct26.Sub.aux_iff_lem_1132.2 ⟨hu, aux_sym_6589⟩)
    · funext s
      rcases s with i | k
      · calc _ = aux_sym_47 _ (matrixDef_132 ω π ι) u i := by rw [sum_eq_of_number_field_finrank_lem_2, sum_eq_of_number_field_finrank_lem_2]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = aux_sym_47 _ (matrixDef_132 ω π κ) u' k := by rw [sum_eq_of_number_field_finrank_lem_2, sum_eq_of_number_field_finrank_lem_2]; rfl
          _ = y (Sum.inr k) := congrFun hv' k

end AuxNs4677

open AuxNs4677 in
theorem aux_lem_33155 : auxDef_1555 := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => aux_sym_1430 E π S S', fun ι κ _ _ t S => ?_,
      fun U => ?_⟩
  · simp only [AuxNs3692.aux_sym_27]
    rw [E.act, A.aux_sym_510, ← ((A.res π.1).act.hom g).aux_sym_2216]
  · simp only [AuxNs3692.aux_sym_27]
    rw [E.st.map, eq_of_matrix_lem_38]
    calc ((A.red π.1 (E.st.e ι S)).map (matrixDef_132 ω π ι)).map (t.map π.aux_sym_81)
        = ((A.red π.1 (E.st.e ι S)).map (aux_sym_9362 _ (aux_decl_46 ω t))).map (matrixDef_132 ω π κ) := by
          rw [AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, aux_lem_11185]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (aux_sym_9362 ℚ (aux_decl_46 ω t)))).map (matrixDef_132 ω π κ) :=
          AuxStruct26.Sub.aux_lem_91 _ (A.aux_sym_8319 π.1 _ _).1
  · simp only [AuxNs3692.aux_sym_27]
    rw [E.aux_sym_2495, aux_eq_lem_15439, finrank_eq_of_number_field_lem_4]

end aux_sym_5167.aux_sym_10058
