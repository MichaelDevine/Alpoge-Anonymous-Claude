module
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq6

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
namespace AuxNs4840
variable {A : aux_sym_279} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def AuxNs199 (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, aux_decl_290 e S = S'

theorem aux_eq_lem_14786 {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : aux_decl_290 e S = S' := by
  refine aux_eq_lem_3783 fun x => ?_
  rw [aux_iff_lem_1709]
  exact h x

theorem aux_iff_lem_447 {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : aux_decl_290 e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  subst h
  exact (aux_iff_lem_1709 e S x).symm

theorem AuxNs199.aux_sym_169 (S : A.M.Sub ι) : AuxNs199 S S := ⟨Equiv.refl ι, aux_eq_lem_14786 _ fun _ => Iff.rfl⟩

theorem AuxNs199.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : AuxNs199 S S') : AuxNs199 S' S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, aux_eq_lem_14786 _ fun x => ?_⟩
  have key := aux_iff_lem_447 he (fun k => x (e.symm k))
  simp only [Equiv.symm_apply_apply] at key
  exact key.symm

theorem AuxNs199.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : AuxNs199 S S') (h' : AuxNs199 S' S'') :
    AuxNs199 S S'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, aux_eq_lem_14786 _ fun x => (aux_iff_lem_447 he fun k => x (f k)).trans (aux_iff_lem_447 hf x)⟩

theorem AuxNs199.aux_decl_764 {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : AuxNs199 S S') (h' : AuxNs199 T T') :
    AuxNs199 (aux_decl_764 S T) (aux_decl_764 S' T') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.sumCongr f, aux_eq_lem_14786 _ fun x => ?_⟩
  simp only [aux_iff_lem_229, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  exact and_congr (aux_iff_lem_447 he fun k => x (.inl k)) (aux_iff_lem_447 hf fun k => x (.inr k))

theorem AuxNs199.aux_sym_5050 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : AuxNs199 S S') (n : ℕ) : AuxNs199 (aux_sym_5050 n S) (aux_sym_5050 n S') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.prodCongr (Equiv.refl _), aux_eq_lem_14786 _ fun x => ?_⟩
  simp only [aux_sym_46, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  exact forall_congr' fun j => aux_iff_lem_447 he fun k => x (k, j)

theorem aux_lem_6525 (S : A.M.Sub ι) (T : A.M.Sub κ) : AuxNs199 (aux_decl_764 S T) (aux_decl_764 T S) := ⟨Equiv.sumComm ι κ, aux_eq_lem_14786 _ fun x => by simp [aux_iff_lem_229, and_comm]⟩

theorem aux_lem_3147 (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    AuxNs199 (aux_decl_764 (aux_decl_764 S T) V) (aux_decl_764 S (aux_decl_764 T V)) := ⟨Equiv.sumAssoc ι κ μ, aux_eq_lem_14786 _ fun x => by simp [aux_iff_lem_229, and_assoc]⟩

theorem aux_lem_13587 [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : AuxNs199 (aux_decl_764 S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, aux_eq_lem_14786 _ fun x => ?_⟩
  have h0 : (fun k : κ => x (Equiv.sumEmpty ι κ (.inr k))) = 0 := funext fun k => isEmptyElim k
  rw [aux_iff_lem_229, h0]
  simp only [Equiv.sumEmpty_apply_inl]
  exact and_iff_left T.1.zero_mem

theorem aux_lem_28009 (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    AuxNs199 (aux_sym_5050 n (aux_decl_764 S T)) (aux_decl_764 (aux_sym_5050 n S) (aux_sym_5050 n T)) := ⟨Equiv.sumProdDistrib ι κ (Fin n), aux_eq_lem_14786 _ fun x => by
  simp [aux_sym_5050, aux_sym_46, aux_iff_lem_229, forall_and]⟩

theorem aux_eq_lem_4634 (n : ℕ) (U : ι → A.M.Sub Unit) :
    aux_sym_5050 n (aux_sym_10033.aux_sym_3244 U) = aux_sym_10033.aux_sym_3244 fun p : ι × Fin n => U p.1 := by
  refine aux_eq_lem_3783 fun x => ?_
  simp only [aux_sym_5050, aux_sym_46, aux_iff_lem_857, Prod.forall]
  exact forall_comm

theorem aux_lem_21995 (m n : ℕ) (S : A.M.Sub ι) : AuxNs199 (aux_sym_5050 m (aux_sym_5050 n S)) (aux_sym_5050 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc ι (Fin n) (Fin m)).trans ((Equiv.refl ι).prodCongr finProdFinEquiv),
    aux_eq_lem_14786 _ fun x => ?_⟩
  simp only [aux_sym_5050, aux_sym_46, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply]
  constructor
  · intro hx k
    have hk := hx (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hk
    exact hk
  · intro hx j j'
    exact hx _

def auxDef_5891 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem aux_eq_lem_16362 {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    aux_decl_290 (auxDef_5891 ι n) (aux_decl_764 (S 0) (AuxStruct26.Sub.aux_decl_151 fun j : Fin n => S j.succ)) = AuxStruct26.Sub.aux_decl_151 S := by
  refine aux_eq_lem_3783 fun x => ?_
  simp only [aux_iff_lem_1709, aux_iff_lem_229, aux_sym_46, Fin.forall_fin_succ (P := fun j => (fun i => x (i, j)) ∈ (S j).1)]
  rfl

theorem aux_lem_26501 (n : ℕ) (S : A.M.Sub ι) : AuxNs199 (aux_decl_764 S (aux_sym_5050 n S)) (aux_sym_5050 (n + 1) S) := ⟨auxDef_5891 ι n, aux_eq_lem_16362 fun _ => S⟩

theorem eq_of_matrix_lem_379 {t : Matrix κ ι ℚ} (ht : Function.Injective (aux_sym_47 A.M.W t)) (S : A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.map t S : A.M.Sub κ) = aux_sym_3844.aux_sym_6360 S := by
  have hk : AuxStruct26.Sub.aux_sym_254 t (⊥ : A.M.Sub κ) = ⊥ := aux_eq_lem_3783 fun x => by
    rw [iff_of_matrix_lem, aux_sym_334, aux_sym_334]
    exact ⟨fun hx => ht (hx.trans (map_zero _).symm), fun hx => hx ▸ map_zero _⟩
  rw [aux_sym_3844.eq_of_matrix_lem_354 t S, hk, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]

theorem AuxNs199.aux_sym_9251 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : AuxNs199 S S') : aux_sym_3844.aux_sym_6360 S = aux_sym_3844.aux_sym_6360 S' := by
  obtain ⟨e, rfl⟩ := h
  refine (eq_of_matrix_lem_379 (fun x y hxy => ?_) S).symm
  rw [aux_eq_lem_9130, aux_eq_lem_9130] at hxy
  funext i
  simpa using congrFun hxy (e i)

theorem aux_eq_zero_lem_1321 [IsEmpty ι] (S : A.M.Sub ι) : aux_sym_3844.aux_sym_6360 S = 0 := by
  have hS : S = ⊥ := aux_eq_lem_3783 fun x => by
    have hx : x = 0 := funext fun i => isEmptyElim i
    subst hx
    exact iff_of_true S.1.zero_mem (⊥ : A.M.Sub ι).1.zero_mem
  rw [hS, aux_sym_3844.aux_eq_zero_lem_1398]

theorem sum_eq_lem_946 {n : ℕ} (S : Fin n → A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × Fin n)) = ∑ j, aux_sym_3844.aux_sym_6360 (S j) := aux_sym_3844.sum_eq_lem_443 S

theorem aux_eq_lem_15610 (n : ℕ) (S : A.M.Sub ι) : aux_sym_3844.aux_sym_6360 (aux_sym_5050 n S) = n * aux_sym_3844.aux_sym_6360 S := by
  rw [aux_sym_5050, aux_sym_3844.sum_eq_lem_443]
  simp

theorem sum_eq_lem_866 (U : ι → A.M.Sub Unit) : aux_sym_3844.aux_sym_6360 (aux_sym_10033.aux_sym_3244 U) = ∑ j, aux_sym_3844.aux_sym_6360 (U j) := by
  rw [aux_eq_lem_5026, ← AuxNs199.aux_sym_9251 ⟨Equiv.uniqueProd ι Unit, rfl⟩, aux_sym_3844.sum_eq_lem_443]

theorem aux_eq_lem_12018 (S : A.M.Sub (ι ⊕ κ)) : aux_sym_3844.aux_sym_6360 (flat S) + aux_sym_3844.aux_sym_6360 (aux_sym_8652 S) = aux_sym_3844.aux_sym_6360 S := by
  have aux_sym_5181 : S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) ⊥ = AuxStruct26.Sub.map (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) (flat S) := by
    refine aux_eq_lem_3783 fun x => ?_
    rw [aux_iff_lem_49, iff_of_matrix_lem, aux_eq_lem_11123, aux_sym_334, aux_sym_206]
    constructor
    · rintro ⟨hx, h0⟩
      have hx' : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        funext z
        cases z with
        | inl i => exact (congrFun h0 i).symm
        | inr k => rfl
      refine ⟨fun k => x (.inr k), ?_, ?_⟩
      · rw [aux_iff_lem_1693, hx']
        exact hx
      · rw [aux_eq_lem_13923, hx']
    · rintro ⟨y, hy, rfl⟩
      rw [aux_iff_lem_1693] at hy
      rw [aux_eq_lem_13923]
      exact ⟨hy, rfl⟩
  have hinj : Function.Injective (aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι κ))) := fun y y' h_step_17688 => by
    rw [aux_eq_lem_13923, aux_eq_lem_13923] at h_step_17688
    funext k
    exact congrFun h_step_17688 (.inr k)
  rw [aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) S, aux_sym_5181, eq_of_matrix_lem_379 hinj, add_comm]

omit [Fintype κ] in
theorem aux_sym_10662 (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    aux_sym_47 A.M.W (s * t) x = aux_sym_47 A.M.W s (aux_sym_47 A.M.W t x) := aux_sym_4249.aux_sym_10662 s t x

theorem injective_of_matrix_lem_2 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (aux_sym_47 A.M.W (aux_sym_9362 ℚ g)) := by
  classical
  have hq : ∀ u : ι → ℚ, (aux_sym_9362 ℚ g).mulVec u = 0 → u = 0 := by
    intro u hu
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ u
    choose z hz using fun i => hb i (Finset.mem_univ i)
    have h_step_5611 : g.mulVec z = 0 := by
      funext k
      have hk := congrFun hu k
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mulVec, dotProduct, aux_sym_9362, Matrix.map_apply, Pi.zero_apply] at hk ⊢
      push_cast
      simp only [algebraMap_int_eq, eq_intCast] at hz
      simp only [hz, zsmul_eq_mul]
      rw [← mul_zero ((b : ℤ) : ℚ), ← hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h_step_18726 : z = 0 := hg (h_step_5611.trans (Matrix.mulVec_zero g).symm)
    funext i
    have hi := hz i
    rw [h_step_18726, Pi.zero_apply, map_zero, zsmul_eq_mul] at hi
    have aux_sym_989 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
    exact (mul_eq_zero.mp hi.symm).resolve_left aux_sym_989
  have hinj : Function.Injective (Matrix.toLin' (aux_sym_9362 ℚ g)) := fun v w hvw => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hvw
    exact sub_eq_zero.mp (hq _ (by rw [Matrix.mulVec_sub, hvw, sub_self]))
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  have hs : LinearMap.toMatrix' h * aux_sym_9362 ℚ g = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (aux_sym_9362 ℚ g), ← LinearMap.toMatrix'_comp, hh, LinearMap.toMatrix'_id]
  intro x y hxy
  have key := congrArg (aux_sym_47 A.M.W (LinearMap.toMatrix' h)) hxy
  rwa [← aux_sym_4249.aux_sym_10662, ← aux_sym_4249.aux_sym_10662, hs, aux_sym_4249.aux_sym_324, aux_sym_4249.aux_sym_324] at key

theorem eq_of_matrix_lem_280 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (aux_sym_4418 g S) = aux_sym_3844.aux_sym_6360 S := eq_of_matrix_lem_379 (injective_of_matrix_lem_2 hg) S

theorem aux_le_lem_7086 (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (aux_sym_3844.aux_sym_6360 U) := by
  have h0 : 0 ≤ aux_sym_3844.aux_sym_6360 U := ENNReal.toReal_nonneg
  refine Real.binEntropy_nonneg h0 ((aux_sym_3844.aux_sym_4351.monotone (le_top : U ≤ ⊤)).trans ?_)
  rw [aux_sym_3844.aux_eq_lem_930, A.mass]
  simp

end AuxNs4840
end aux_sym_279
end aux_sym_4249
