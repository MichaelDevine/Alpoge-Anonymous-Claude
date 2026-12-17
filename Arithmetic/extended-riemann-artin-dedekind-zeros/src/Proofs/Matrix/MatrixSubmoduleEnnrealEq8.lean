module

public import Proofs.Polynomial.PolyMatrixIdealLe

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs5911

open aux_sym_4249 aux_sym_4249.aux_sym_279 Matrix
open scoped ENNReal

variable {A : aux_sym_279} {ι J κ : Type} [Fintype ι] [Fintype J] [Fintype κ] [DecidableEq ι] [DecidableEq J]

theorem aux_eq_lem_5294 (v : J) :
    aux_sym_10991 ℤ (fun i : ι => (i, v)) * (aux_sym_10991 ℤ (fun i : ι => (i, v)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, v)]
  · by_cases h : i = i' <;> simp [aux_sym_10991, Matrix.transpose_apply, h]
  · intro b _ hb
    simp [aux_sym_10991, Matrix.transpose_apply, hb]
  · simp

theorem of_matrix_lem_261 (c : ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 ℚ (c • t) = (c : ℚ) • aux_sym_9362 ℚ t := by
  ext i j
  simp [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply]

theorem aux_eq_lem_8391 {μ : Type} (f : μ → ι) : aux_sym_9362 ℚ (aux_sym_10991 ℤ f) = aux_sym_10991 ℚ f := by
  ext i j
  by_cases h : j = f i <;> simp [aux_sym_9362, aux_sym_10991, h]

theorem eq_of_matrix_lem_904 {μ : Type} (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    aux_sym_9362 ℚ (s * t) = aux_sym_9362 ℚ s * aux_sym_9362 ℚ t := by
  ext i j
  simp [aux_sym_9362, Matrix.mul_apply]

theorem aux_le_lem_10008 (c : ℤ) (v : J) (T : J → A.M.Sub ι) :
    (AuxStruct26.Sub.aux_decl_151 T).map (aux_sym_9362 ℚ (c • aux_sym_10991 ℤ (fun i : ι => (i, v)))) ≤ T v := by
  rw [of_matrix_lem_261, aux_eq_lem_8391, AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [aux_eq_lem_12521, aux_eq_lem_8387]
  exact (T v).1.smul_mem _ (AuxStruct26.Sub.aux_sym_46.1 hx v)

theorem aux_le_lem_3167 (v : J) (T : J → A.M.Sub ι) :
    (T v).map (aux_sym_9362 ℚ (aux_sym_10991 ℤ (fun i : ι => (i, v)))ᵀ) ≤ AuxStruct26.Sub.aux_decl_151 T := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  refine AuxStruct26.Sub.aux_sym_46.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [aux_sym_9294, Finset.sum_eq_single i]
    · simp [aux_sym_9362, aux_sym_10991, Matrix.transpose_apply, Matrix.map_apply]
    · intro b _ hb
      simp [aux_sym_9362, aux_sym_10991, Matrix.transpose_apply, Matrix.map_apply, Ne.symm hb]
    · simp
  · have h0 : (fun i => aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_10991 ℤ (fun i : ι => (i, v)))ᵀ) x (i, j)) = 0 := by
      funext i
      rw [aux_sym_9294]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [aux_sym_9362, aux_sym_10991, Matrix.transpose_apply, Matrix.map_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem le_of_matrix_lem_68 (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0) (v : J)
    (hQ : Q * P = c • aux_sym_10991 ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) :
    (AuxStruct26.Sub.aux_decl_151 T).map (aux_sym_9362 ℚ P) ⊓ (T' v).aux_sym_254 (aux_sym_9362 ℚ Q) ≤ (AuxStruct26.Sub.aux_decl_151 T').map (aux_sym_9362 ℚ P) := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  rw [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf] at hy
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy1
  refine AuxStruct26.Sub.aux_sym_206.2 ⟨x, ?_, rfl⟩
  have h2 := AuxStruct26.Sub.iff_of_matrix_lem.1 hy2
  rw [← aux_sym_10662, ← eq_of_matrix_lem_904, hQ, of_matrix_lem_261, aux_eq_lem_8391, aux_eq_lem_12521, aux_eq_lem_8387] at h2
  have h_step_9736 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have h3 : x ∘ (fun i : ι => (i, v)) ∈ (T' v).1 := by
    have h4 := (T' v).1.smul_mem ((c : ℚ)⁻¹) h2
    rwa [smul_smul, inv_mul_cancel₀ h_step_9736, one_smul] at h4
  refine AuxStruct26.Sub.aux_sym_46.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    exact h3
  · rw [hoff j hj]
    exact AuxStruct26.Sub.aux_sym_46.1 hx j

theorem iff_of_submodule_lem_25 {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p q : Submodule R N}
    {x : N} : x ∈ p ⊔ q ↔ ∃ y ∈ p, ∃ z ∈ q, y + z = x :=
  Submodule.mem_sup

theorem mem_of_submodule_lem_37 {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p : Submodule R N} {x y : N}
    (hx : x ∈ p) (hy : y ∈ p) : x - y ∈ p :=
  p.sub_mem hx hy

theorem aux_le_lem_5168 (T : aux_sym_223) {U U' V : T.Sub ι} (h : U ≤ U') : T.rel U V ≤ T.rel U' V := by
  have h1 := AuxStruct318.aux_le_lem_8682 _ U' V U
  rwa [inf_eq_right.2 h, inf_comm, T.fld_2898] at h1

theorem aux_le_lem_9646 (T : aux_sym_223) {U V V' : T.Sub ι} (h : V ≤ V') : T.rel U V' ≤ T.rel U V := by
  calc T.rel U V' ≤ T.rel U V + T.rel V V' := AuxStruct318.aux_le_lem_7259 _ _ _ _
    _ = T.rel U V := by rw [T.aux_sym_7315 h, add_zero]

theorem ennreal_le_of_matrix_lem_2 (ℓ : Nat.Primes) (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0)
    (v : J) (hQ : Q * P = c • aux_sym_10991 ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.matrixEnnrealNnrealDef_2 ℓ P (AuxStruct26.Sub.aux_decl_151 T) ≤ A.matrixEnnrealNnrealDef_2 ℓ P (AuxStruct26.Sub.aux_decl_151 T') +
      ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (aux_sym_3844.aux_sym_6360 (T v) - aux_sym_3844.aux_sym_6360 (T' v))) := by
  classical
  have h_step_23329 : AuxStruct26.Sub.aux_decl_151 T' ≤ AuxStruct26.Sub.aux_decl_151 T := AuxStruct26.Sub.aux_le_lem_84 fun w => by
    by_cases hw : w = v
    · subst hw
      exact hle
    · rw [hoff w hw]
  set aux_sym_3296 := (A.pl ℓ).T with h_step_13241
  set X := A.aux_sym_2528 ℓ ((AuxStruct26.Sub.aux_decl_151 T).map (aux_sym_9362 ℚ P)) with hX
  set X' := A.aux_sym_2528 ℓ ((AuxStruct26.Sub.aux_decl_151 T').map (aux_sym_9362 ℚ P)) with hX'
  set aux_sym_10729 := (A.aux_sym_2528 ℓ (AuxStruct26.Sub.aux_decl_151 T)).map P with hB1
  set h_step_31841 := (A.aux_sym_2528 ℓ (AuxStruct26.Sub.aux_decl_151 T')).map P with h_step_46224
  set C := A.aux_sym_2528 ℓ (T' v) with hC
  set aux_sym_10369 := A.aux_sym_2528 ℓ (T v) with h_step_52567
  set D := aux_sym_10729.map Q ⊔ C with hD
  have h_step_7041 : aux_sym_10729 ≤ X := A.aux_sym_6195 ℓ P _
  have h_step_6696 : h_step_31841 ≤ aux_sym_10729 := AuxStruct26.Sub.aux_lem_91 P ((A.aux_sym_2528 ℓ).monotone h_step_23329)
  have h2 : aux_sym_3296.rel (aux_sym_10729 ⊔ X') aux_sym_10729 ≤ aux_sym_3296.rel X' h_step_31841 := by
    have e1 : aux_sym_3296.rel (aux_sym_10729 ⊔ X') aux_sym_10729 = aux_sym_3296.rel X' aux_sym_10729 := by
      have h := aux_sym_3296.rel_map (1 : Matrix κ κ ℤ) X' aux_sym_10729
      rw [AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_27450] at h
      rw [sup_comm]
      exact h
    rw [e1]
    exact aux_le_lem_9646 aux_sym_3296 h_step_6696
  have h_step_2030 : X ⊓ D.aux_sym_254 Q ≤ aux_sym_10729 ⊔ X' := by
    rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    rw [AuxStruct26.Sub.aux_eq_lem_33] at hx
    obtain ⟨h_step_51427, hxD⟩ := hx
    have h_step_36541 := AuxStruct26.Sub.iff_of_matrix_lem.1 hxD
    rw [hD, AuxStruct26.Sub.aux_eq_lem_241] at h_step_36541
    obtain ⟨y, hy, z, hz, hyz⟩ := (iff_of_submodule_lem_25 _).1 h_step_36541
    obtain ⟨b, hb, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
    have hxb : x - b ∈ (X ⊓ C.aux_sym_254 Q).1 := by
      rw [AuxStruct26.Sub.aux_eq_lem_33]
      refine ⟨mem_of_submodule_lem_37 _ h_step_51427 (AuxStruct26.Sub.aux_iff_lem_16.1 h_step_7041 hb), ?_⟩
      refine AuxStruct26.Sub.iff_of_matrix_lem.2 ?_
      rw [map_sub]
      convert hz using 1
      rw [← hyz]
      abel
    have hXC : X ⊓ C.aux_sym_254 Q ≤ X' := by
      rw [hX, hC, ← A.aux_sym_4424 ℓ Q]
      exact (A.aux_sym_2528 ℓ).monotone (le_of_matrix_lem_68 P Q hc v hQ T T' hoff)
    rw [AuxStruct26.Sub.aux_eq_lem_241]
    exact (iff_of_submodule_lem_25 _).2 ⟨b, hb, x - b, AuxStruct26.Sub.aux_iff_lem_16.1 hXC hxb, by abel⟩
  have h_step_25363 : C ≤ aux_sym_10369 := (A.aux_sym_2528 ℓ).monotone hle
  have h_step_3155 : X.map Q ≤ aux_sym_10369 := by
    refine (A.aux_sym_6195 ℓ Q _).trans ?_
    rw [AuxStruct26.Sub.aux_eq_lem_195, ← eq_of_matrix_lem_904, hQ]
    exact (A.aux_sym_2528 ℓ).monotone (aux_le_lem_10008 c v T)
  have h_step_3690 : aux_sym_10729.map Q ≤ aux_sym_10369 := by
    rw [hB1, AuxStruct26.Sub.aux_eq_lem_195, hQ]
    exact (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone (aux_le_lem_10008 c v T))
  have h_step_47533 : aux_sym_10369 ∈ aux_sym_3296.C ι := (A.fld_288 ℓ (T v)).1.1
  have h_step_27643 : C ∈ aux_sym_3296.C ι := (A.fld_288 ℓ (T' v)).1.1
  have hE : aux_sym_3296.aux_sym_9569 (padicValInt ℓ c) aux_sym_10369 ≤ aux_sym_10729.map Q := by
    rw [← A.aux_sym_3447 ℓ aux_sym_10369 h_step_47533 c hc]
    have hm : c • (1 : Matrix ι ι ℤ) = Q * (P * (aux_sym_10991 ℤ (fun i : ι => (i, v)))ᵀ) := by
      rw [← Matrix.mul_assoc, hQ, Matrix.smul_mul, aux_eq_lem_5294]
    rw [hm, ← AuxStruct26.Sub.aux_eq_lem_195, ← AuxStruct26.Sub.aux_eq_lem_195]
    refine AuxStruct26.Sub.aux_lem_91 Q (AuxStruct26.Sub.aux_lem_91 P ?_)
    exact (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone (aux_le_lem_3167 v T))
  have h3 : aux_sym_3296.rel X (aux_sym_10729 ⊔ X') ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (aux_sym_3844.aux_sym_6360 (T v) - aux_sym_3844.aux_sym_6360 (T' v))) := by
    calc aux_sym_3296.rel X (aux_sym_10729 ⊔ X') ≤ aux_sym_3296.rel X (X ⊓ D.aux_sym_254 Q) := aux_le_lem_9646 aux_sym_3296 h_step_2030
      _ = aux_sym_3296.rel X (D.aux_sym_254 Q) := aux_sym_3296.fld_2898 X _
      _ = aux_sym_3296.rel (X.map Q ⊔ D) D := (aux_sym_3296.rel_map Q X D).symm
      _ ≤ aux_sym_3296.rel aux_sym_10369 D := aux_le_lem_5168 aux_sym_3296 (sup_le h_step_3155 (sup_le h_step_3690 h_step_25363))
      _ ≤ aux_sym_3296.rel aux_sym_10369 (C ⊔ aux_sym_3296.aux_sym_9569 (padicValInt ℓ c) aux_sym_10369) :=
          aux_le_lem_9646 aux_sym_3296 (by rw [sup_comm, hD]; exact sup_le_sup_right hE C)
      _ ≤ (padicValInt ℓ c : ℝ≥0∞) * aux_sym_3296.rel aux_sym_10369 (C ⊔ aux_sym_3296.aux_sym_9569 1 aux_sym_10369) := aux_sym_10207.aux_sym_4778.aux_le_lem_2913 aux_sym_3296 h_step_27643 h_step_47533 h_step_25363 _
      _ = (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (aux_sym_3296.aux_sym_332 aux_sym_10369 - aux_sym_3296.aux_sym_332 C) := by
          rw [aux_sym_10207.aux_sym_4778.ennreal_eq_lem_14 aux_sym_3296 (A.fld_288 ℓ (T' v)).1 (A.fld_288 ℓ (T v)).1 h_step_25363]
      _ = ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (aux_sym_3844.aux_sym_6360 (T v) - aux_sym_3844.aux_sym_6360 (T' v))) := by
          rw [(A.fld_288 ℓ (T v)).2, (A.fld_288 ℓ (T' v)).2, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  show aux_sym_3296.rel X aux_sym_10729 ≤ aux_sym_3296.rel X' h_step_31841 + _
  calc aux_sym_3296.rel X aux_sym_10729 ≤ aux_sym_3296.rel X (aux_sym_10729 ⊔ X') + aux_sym_3296.rel (aux_sym_10729 ⊔ X') aux_sym_10729 := AuxStruct318.aux_le_lem_7259 _ _ _ _
    _ ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (aux_sym_3844.aux_sym_6360 (T v) - aux_sym_3844.aux_sym_6360 (T' v))) + aux_sym_3296.rel X' h_step_31841 :=
        add_le_add h3 h2
    _ = _ := add_comm _ _

end aux_sym_10207.aux_sym_4778.AuxNs5911
