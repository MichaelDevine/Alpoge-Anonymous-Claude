module

public import Proofs.Matrix.MatrixSubmoduleEnnrealEq

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
namespace AuxNs4840
variable {A : aux_sym_279} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def AuxNs199 (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, aux_decl_290 e S = S'

theorem aux_eq_lem_14786 {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : aux_decl_290 e S = S' :=
  aux_eq_lem_3783 fun x => (aux_iff_lem_1709 e S x).trans (h x)

theorem aux_iff_lem_447 {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : aux_decl_290 e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  rw [← h, aux_iff_lem_1709]

theorem AuxNs199.aux_sym_169 (S : A.M.Sub ι) : AuxNs199 S S := ⟨.refl ι, aux_eq_lem_14786 _ fun _ => Iff.rfl⟩

theorem AuxNs199.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : AuxNs199 S S') : AuxNs199 S' S := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, aux_eq_lem_14786 _ fun x => ?_⟩
  rw [← aux_iff_lem_447 h]
  simp

theorem AuxNs199.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : AuxNs199 S S') (h' : AuxNs199 S' S'') :
    AuxNs199 S S'' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.trans e', aux_eq_lem_14786 _ fun x => ?_⟩
  rw [← aux_iff_lem_447 h', ← aux_iff_lem_447 h]
  rfl

theorem AuxNs199.aux_decl_764 {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : AuxNs199 S S') (h' : AuxNs199 T T') :
    AuxNs199 (aux_decl_764 S T) (aux_decl_764 S' T') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.sumCongr e', aux_eq_lem_14786 _ fun x => ?_⟩
  rw [aux_iff_lem_229, aux_iff_lem_229, ← aux_iff_lem_447 h', ← aux_iff_lem_447 h]
  rfl

theorem AuxNs199.aux_sym_5050 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : AuxNs199 S S') (n : ℕ) : AuxNs199 (aux_sym_5050 n S) (aux_sym_5050 n S') := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.prodCongr (.refl _), aux_eq_lem_14786 _ fun x => ?_⟩
  rw [aux_sym_46, aux_sym_46]
  refine forall_congr' fun j => ?_
  rw [← aux_iff_lem_447 h]
  rfl

theorem aux_lem_6525 (S : A.M.Sub ι) (T : A.M.Sub κ) : AuxNs199 (aux_decl_764 S T) (aux_decl_764 T S) :=
  ⟨Equiv.sumComm ι κ, aux_eq_lem_14786 _ fun x => by rw [aux_iff_lem_229, aux_iff_lem_229, and_comm]; rfl⟩

theorem aux_lem_3147 (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    AuxNs199 (aux_decl_764 (aux_decl_764 S T) V) (aux_decl_764 S (aux_decl_764 T V)) :=
  ⟨Equiv.sumAssoc ι κ μ, aux_eq_lem_14786 _ fun x => by simp only [aux_iff_lem_229, and_assoc]; rfl⟩

theorem aux_lem_13587 [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : AuxNs199 (aux_decl_764 S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, aux_eq_lem_14786 _ fun x => ?_⟩
  rw [aux_iff_lem_229, Subsingleton.elim (fun k => x (Equiv.sumEmpty ι κ (.inr k))) 0]
  exact and_iff_left T.1.zero_mem

theorem aux_lem_28009 (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    AuxNs199 (aux_sym_5050 n (aux_decl_764 S T)) (aux_decl_764 (aux_sym_5050 n S) (aux_sym_5050 n T)) :=
  ⟨Equiv.sumProdDistrib ι κ _, aux_eq_lem_14786 _ fun x => by simp only [aux_iff_lem_229, aux_sym_46, forall_and]; rfl⟩

theorem aux_eq_lem_4634 (n : ℕ) (U : ι → A.M.Sub Unit) :
    aux_sym_5050 n (aux_sym_10033.aux_sym_3244 U) = aux_sym_10033.aux_sym_3244 fun p : ι × Fin n => U p.1 :=
  aux_eq_lem_3783 fun x => by
    simp only [aux_sym_46, aux_iff_lem_857, Prod.forall]
    exact forall_comm

theorem aux_lem_21995 (m n : ℕ) (S : A.M.Sub ι) : AuxNs199 (aux_sym_5050 m (aux_sym_5050 n S)) (aux_sym_5050 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr finProdFinEquiv), aux_eq_lem_14786 _ fun x => ?_⟩
  simp only [aux_sym_46]
  rw [forall_comm, ← finProdFinEquiv.forall_congr_right, Prod.forall]
  rfl

def auxDef_5891 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem aux_eq_lem_16362 {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    aux_decl_290 (auxDef_5891 ι n) (aux_decl_764 (S 0) (AuxStruct26.Sub.aux_decl_151 fun j : Fin n => S j.succ)) = AuxStruct26.Sub.aux_decl_151 S :=
  aux_eq_lem_14786 _ fun x => by
    rw [aux_iff_lem_229, aux_sym_46, aux_sym_46, Fin.forall_fin_succ]
    rfl

theorem aux_lem_26501 (n : ℕ) (S : A.M.Sub ι) : AuxNs199 (aux_decl_764 S (aux_sym_5050 n S)) (aux_sym_5050 (n + 1) S) :=
  ⟨auxDef_5891 ι n, aux_eq_lem_16362 fun _ => S⟩

theorem eq_of_matrix_lem_379 {t : Matrix κ ι ℚ} (ht : Function.Injective (aux_sym_47 A.M.W t)) (S : A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.map t S : A.M.Sub κ) = aux_sym_3844.aux_sym_6360 S := by
  have hk : S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ = ⊥ := aux_eq_lem_3783 fun x => by
    rw [aux_iff_lem_49, iff_of_matrix_lem, aux_sym_334, aux_sym_334, map_eq_zero_iff _ ht]
    exact and_iff_right_of_imp fun h => h ▸ S.1.zero_mem
  rw [aux_sym_3844.eq_of_matrix_lem_354 t S, hk, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]

theorem AuxNs199.aux_sym_9251 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : AuxNs199 S S') : aux_sym_3844.aux_sym_6360 S = aux_sym_3844.aux_sym_6360 S' := by
  obtain ⟨e, rfl⟩ := h
  refine (eq_of_matrix_lem_379 (fun x y h => ?_) S).symm
  rw [aux_eq_lem_9130, aux_eq_lem_9130] at h
  ext i
  simpa using congrFun h (e i)

theorem aux_eq_zero_lem_1321 [IsEmpty ι] (S : A.M.Sub ι) : aux_sym_3844.aux_sym_6360 S = 0 := by
  have : S = ⊥ := aux_eq_lem_3783 fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [this, aux_sym_3844.aux_eq_zero_lem_1398]

theorem sum_eq_lem_946 {n : ℕ} (S : Fin n → A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × Fin n)) = ∑ j, aux_sym_3844.aux_sym_6360 (S j) := by
  induction n with
  | zero => simp [aux_eq_zero_lem_1321]
  | succ n ih => rw [← AuxNs199.aux_sym_9251 ⟨_, aux_eq_lem_16362 S⟩, aux_sym_3844.aux_eq_lem_431, ih, Fin.sum_univ_succ]

theorem aux_eq_lem_15610 (n : ℕ) (S : A.M.Sub ι) : aux_sym_3844.aux_sym_6360 (aux_sym_5050 n S) = n * aux_sym_3844.aux_sym_6360 S := by
  simp [sum_eq_lem_946]

theorem sum_eq_lem_866 (U : ι → A.M.Sub Unit) : aux_sym_3844.aux_sym_6360 (aux_sym_10033.aux_sym_3244 U) = ∑ j, aux_sym_3844.aux_sym_6360 (U j) := by
  let e := (Fintype.equivFin ι).symm
  have : AuxNs199 (AuxStruct26.Sub.aux_decl_151 (fun j => U (e j)) : A.M.Sub (Unit × Fin _)) (aux_sym_10033.aux_sym_3244 U) :=
    ⟨(Equiv.uniqueProd _ _).trans e, aux_eq_lem_14786 _ fun x => by
      rw [aux_sym_46, aux_iff_lem_857, ← e.forall_congr_right]
      rfl⟩
  rw [← this.aux_sym_9251, sum_eq_lem_946, e.sum_comp fun j => aux_sym_3844.aux_sym_6360 (U j)]

theorem aux_eq_lem_12018 (S : A.M.Sub (ι ⊕ κ)) : aux_sym_3844.aux_sym_6360 (flat S) + aux_sym_3844.aux_sym_6360 (aux_sym_8652 S) = aux_sym_3844.aux_sym_6360 S := by
  have hk : S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) ⊥ = aux_sym_4418 (aux_sym_8832 ι κ) (flat S) := aux_eq_lem_3783 fun x => by
    rw [aux_iff_lem_49, iff_of_matrix_lem, aux_sym_334, aux_sym_206, aux_eq_lem_11123]
    constructor
    · rintro ⟨hx, h0⟩
      have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        ext (i | k)
        · exact (congrFun h0 i).symm
        · rfl
      exact ⟨fun k => x (.inr k), by rwa [aux_iff_lem_1693, e], by rwa [aux_eq_lem_13923]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [aux_eq_lem_13923]
      exact ⟨(aux_iff_lem_1693 S y).1 hy, rfl⟩
  have hi : Function.Injective (aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι κ))) := fun x y h => by
    rw [aux_eq_lem_13923, aux_eq_lem_13923] at h
    ext k
    exact congrFun h (.inr k)
  rw [aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) S, hk, eq_of_matrix_lem_379 hi, add_comm]

omit [Fintype κ] in
theorem aux_sym_10662 (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    aux_sym_47 A.M.W (s * t) x = aux_sym_47 A.M.W s (aux_sym_47 A.M.W t x) := by
  ext k
  simp only [aux_sym_9294, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem injective_of_matrix_lem_2 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (aux_sym_47 A.M.W (aux_sym_9362 ℚ g)) := by
  classical
  have hq : Function.Injective (aux_sym_9362 ℚ g).mulVec := by
    rw [Matrix.mulVec_injective_iff] at hg ⊢
    have e : (aux_sym_9362 ℚ g).col = fun i => algebraMap ℤ ℚ ∘ g.col i := by
      ext i k
      simp
    rw [e]
    exact linearIndependent_algebraMap_comp_iff.2 hg
  obtain ⟨s, hs⟩ := (Matrix.toLin' (aux_sym_9362 ℚ g)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hq)
  have h1 : LinearMap.toMatrix' s * aux_sym_9362 ℚ g = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hs, Matrix.toLin'_one]
  have h2 (x : ι → A.M.W) : aux_sym_47 A.M.W (LinearMap.toMatrix' s) (aux_sym_47 A.M.W (aux_sym_9362 ℚ g) x) = x := by
    rw [← aux_sym_10662, h1]
    ext i
    simp [aux_sym_9294, Matrix.one_apply]
  exact Function.LeftInverse.injective h2

theorem eq_of_matrix_lem_280 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (aux_sym_4418 g S) = aux_sym_3844.aux_sym_6360 S := eq_of_matrix_lem_379 (injective_of_matrix_lem_2 hg) S

theorem aux_le_lem_7086 (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (aux_sym_3844.aux_sym_6360 U) :=
  Real.binEntropy_nonneg ENNReal.toReal_nonneg ((aux_sym_3844.aux_sym_4351.monotone le_top).trans A.mass.le)

end AuxNs4840
end aux_sym_279
end aux_sym_4249
