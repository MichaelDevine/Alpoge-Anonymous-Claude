module
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249

section derivationAlgHomCoeffDef
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L) {ι κ : Type}

theorem alg_hom_eq_of_matrix_lem_11 (t : Matrix κ ι ℚ) (p : κ × D) (q : ι × D) :
    aux_decl_305 b (t.map (algebraMap ℚ L)) p q = if q.2 = p.2 then t p.1 q.1 else 0 := by
  simp only [aux_decl_305, Matrix.map_apply, ← Algebra.smul_def, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem alg_hom_eq_of_matrix_lem_18 [Fintype D] [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℚ W] (t : Matrix κ ι ℚ) (y : ι × D → W)
    (k : κ) (d : D) :
    aux_sym_47 W (aux_decl_305 b (t.map (algebraMap ℚ L))) y (k, d) = aux_sym_47 W t (fun i => y (i, d)) k := by
  rw [aux_sym_9294, aux_sym_9294, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [alg_hom_eq_of_matrix_lem_11, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end derivationAlgHomCoeffDef

section Pi
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L) {M : AuxStruct26.{0} ℚ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem alg_hom_eq_of_matrix_lem (t : Matrix κ ι ℚ) (U : M.Sub ι) :
    (AuxStruct26.Sub.aux_decl_151 fun _ : D => U).map (aux_decl_305 b (t.map (algebraMap ℚ L))) = AuxStruct26.Sub.aux_decl_151 fun _ : D => U.map t := by
  apply Subtype.ext
  ext x
  change x ∈ (AuxStruct26.Sub.aux_decl_151 fun _ : D => U).1.map (aux_sym_47 M.W _) ↔ x ∈ (AuxStruct26.Sub.aux_decl_151 fun _ : D => U.map t).1
  rw [Submodule.mem_map, AuxStruct26.Sub.aux_sym_46]
  constructor
  · rintro ⟨y, hy, rfl⟩ d
    rw [AuxStruct26.Sub.aux_sym_46] at hy
    have h : (fun k => aux_sym_47 M.W (aux_decl_305 b (t.map (algebraMap ℚ L))) y (k, d)) = aux_sym_47 M.W t (fun i => y (i, d)) :=
      funext fun k => alg_hom_eq_of_matrix_lem_18 b t y k d
    rw [h]
    exact Submodule.mem_map_of_mem (hy d)
  · intro hx
    choose z hz hzx using fun d => Submodule.mem_map.1 (hx d)
    refine ⟨fun p => z p.2 p.1, AuxStruct26.Sub.aux_sym_46.2 fun d => hz d, ?_⟩
    funext p
    rw [alg_hom_eq_of_matrix_lem_18]
    exact congrFun (hzx p.2) p.1

theorem alg_hom_eq_of_matrix_lem_7 (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (AuxStruct26.Sub.aux_decl_151 fun _ : D => B).aux_sym_254 (aux_decl_305 b (t.map (algebraMap ℚ L))) = AuxStruct26.Sub.aux_decl_151 fun _ : D => B.aux_sym_254 t := by
  apply Subtype.ext
  ext x
  change aux_sym_47 M.W _ x ∈ (AuxStruct26.Sub.aux_decl_151 fun _ : D => B).1 ↔ x ∈ (AuxStruct26.Sub.aux_decl_151 fun _ : D => B.aux_sym_254 t).1
  rw [AuxStruct26.Sub.aux_sym_46, AuxStruct26.Sub.aux_sym_46]
  refine forall_congr' fun d => ?_
  have h : (fun k => aux_sym_47 M.W (aux_decl_305 b (t.map (algebraMap ℚ L))) x (k, d)) = aux_sym_47 M.W t (fun i => x (i, d)) :=
    funext fun k => alg_hom_eq_of_matrix_lem_18 b t x k d
  rw [h]
  exact Iff.rfl

omit [DecidableEq D] in
theorem matrix_sum_eq_lem_11 {W : Type*} [AddCommGroup W] [Module ℚ W] [DecidableEq κ] (y : (κ × D) × D → W) :
    aux_sym_47 W (aux_decl_305 b (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) y =
      ∑ c, aux_sym_47 W (aux_decl_305 b (b c • (1 : Matrix κ κ L))) (fun p => y (p, c)) := by
  funext q
  rw [Finset.sum_apply, aux_sym_9294, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [aux_sym_9294]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [aux_decl_305, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [mul_comm]

end Pi

namespace AuxNs3692
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : aux_sym_279} (aux_sym_6979 : AuxNs3692 L b A) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem aux_eq_lem_82 : aux_sym_6979.ext κ ⊥ = ⊥ := by
  apply aux_sym_6979.e_inj κ
  rw [aux_sym_6979.aux_sym_2495, AuxStruct26.Sub.aux_eq_lem_14133, map_bot]

theorem aux_lem_120 (U V : A.M.Sub κ) : aux_sym_6979.ext κ (U ⊓ V) = aux_sym_6979.ext κ U ⊓ aux_sym_6979.ext κ V := by
  apply aux_sym_6979.e_inj κ
  rw [aux_sym_6979.aux_sym_2495, map_inf, aux_sym_6979.aux_sym_2495, aux_sym_6979.aux_sym_2495]
  exact AuxStruct26.Sub.aux_eq_lem_2226 (fun _ => U) (fun _ => V)

theorem aux_lem_205 (U V : A.M.Sub κ) : aux_sym_6979.ext κ (U ⊔ V) = aux_sym_6979.ext κ U ⊔ aux_sym_6979.ext κ V := by
  apply aux_sym_6979.e_inj κ
  rw [aux_sym_6979.aux_sym_2495, map_sup, aux_sym_6979.aux_sym_2495, aux_sym_6979.aux_sym_2495]
  exact AuxStruct26.Sub.aux_eq_lem_14642 (fun _ => U) (fun _ => V)

theorem alg_hom_eq_of_matrix_lem_20 (t : Matrix κ' κ ℚ) (U : A.M.Sub κ) :
    aux_sym_6979.ext κ' (U.map t) = (aux_sym_6979.ext κ U).map (t.map (algebraMap ℚ L)) := by
  apply aux_sym_6979.e_inj κ'
  rw [aux_sym_6979.aux_sym_2495, aux_sym_6979.e_map, aux_sym_6979.aux_sym_2495, alg_hom_eq_of_matrix_lem]

theorem alg_hom_eq_of_matrix_lem_22 (t : Matrix κ' κ ℚ) (B : A.M.Sub κ') :
    aux_sym_6979.ext κ (B.aux_sym_254 t) = (aux_sym_6979.ext κ' B).aux_sym_254 (t.map (algebraMap ℚ L)) := by
  apply aux_sym_6979.e_inj κ
  rw [aux_sym_6979.aux_sym_2495, aux_sym_6979.matrix_fld_15, aux_sym_6979.aux_sym_2495, alg_hom_eq_of_matrix_lem_7]

theorem aux_lem_19961 (U : A.M.Sub κ) : aux_sym_3844.aux_sym_6360 (aux_sym_6979.ext κ U) = aux_sym_3844.aux_sym_6360 U := by
  have h := aux_sym_6979.card_fld_10 (aux_sym_6979.ext κ U)
  rw [aux_sym_6979.aux_sym_2495, aux_sym_3844.sum_eq_lem_443, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have := b.index_nonempty
  have hD : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_left_cancel₀ hD h).symm

theorem aux_eq_lem_12894 (U V : A.M.Sub κ) : AuxStruct315.aux_decl_247 (aux_sym_6979.ext κ U) (aux_sym_6979.ext κ V) = AuxStruct315.aux_decl_247 U V := by
  simp only [AuxStruct315.aux_decl_247, aux_sym_3844.aux_eq_lem_4150, ← aux_sym_6979.aux_lem_205, ← aux_sym_6979.aux_lem_120, aux_sym_6979.aux_lem_19961]

theorem aux_sym_10175 (S : aux_sym_6979.W.M.Sub κ) (hS : aux_sym_6979.W.AuxNs457 S) : A.AuxNs457 (aux_sym_6979.e κ S) := by
  unfold AuxStruct53.AuxNs457 at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [aux_sym_6979.fld_1952 x a hx, aux_sym_6979.aux_sym_2495]
    refine AuxStruct26.AuxNs457.aux_decl_151 fun _ => AuxStruct26.AuxNs457.gen ?_
    simp only [AuxStruct53.aux_decl_72, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [map_bot]; exact AuxStruct26.AuxNs457.bot _
  | inf _ _ h_step_34693 h_step_53008 => rw [map_inf]; exact AuxStruct26.AuxNs457.inf h_step_34693 h_step_53008
  | sup _ _ h_step_34693 h_step_53008 => rw [map_sup]; exact AuxStruct26.AuxNs457.sup h_step_34693 h_step_53008
  | map t _ ih => rw [aux_sym_6979.e_map]; exact AuxStruct26.AuxNs457.map _ ih
  | comap t _ ih => rw [aux_sym_6979.matrix_fld_15]; exact AuxStruct26.AuxNs457.comap _ ih

theorem aux_sym_11001 (U : A.M.Sub κ) (hU : A.AuxNs457 U) : aux_sym_6979.W.AuxNs457 (aux_sym_6979.ext κ U) := by
  unfold AuxStruct53.AuxNs457 at hU ⊢
  induction hU with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← aux_sym_6979.fld_1952 x a hx]
    refine AuxStruct26.AuxNs457.gen ?_
    simp only [AuxStruct53.aux_decl_72, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [aux_sym_6979.aux_eq_lem_82]; exact AuxStruct26.AuxNs457.bot _
  | inf _ _ h_step_34693 h_step_53008 => rw [aux_sym_6979.aux_lem_120]; exact AuxStruct26.AuxNs457.inf h_step_34693 h_step_53008
  | sup _ _ h_step_34693 h_step_53008 => rw [aux_sym_6979.aux_lem_205]; exact AuxStruct26.AuxNs457.sup h_step_34693 h_step_53008
  | map t _ ih => rw [aux_sym_6979.alg_hom_eq_of_matrix_lem_20]; exact AuxStruct26.AuxNs457.map _ ih
  | comap t _ ih => rw [aux_sym_6979.alg_hom_eq_of_matrix_lem_22]; exact AuxStruct26.AuxNs457.comap _ ih

theorem aux_eq_lem_62 (t : Matrix κ' κ ℤ) (U : A.M.Sub κ) :
    aux_sym_6979.ext κ' (U.map (t.map (Int.castRingHom ℚ))) = (aux_sym_6979.ext κ U).map (t.map (Int.castRingHom L)) := by
  have h : (t.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = t.map (Int.castRingHom L) := by
    ext i j
    simp
  rw [aux_sym_6979.alg_hom_eq_of_matrix_lem_20, h]

theorem matrix_eq_lem_159 [DecidableEq κ] (S : aux_sym_6979.W.M.Sub κ) :
    S = (aux_sym_6979.ext (κ × D) (aux_sym_6979.e κ S)).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0) := by
  apply aux_sym_6979.e_inj κ
  rw [aux_sym_6979.e_map, aux_sym_6979.aux_sym_2495]
  have hX := aux_sym_6979.aux_sym_10776 S
  obtain ⟨c₀⟩ := b.index_nonempty
  apply le_antisymm
  · intro x hx
    let Z : κ × D → A.M.W := aux_sym_47 A.M.W (aux_decl_305 b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x
    refine Submodule.mem_map.2 ⟨fun q => if q.2 = c₀ then Z q.1 else 0, ?_, ?_⟩
    · rw [AuxStruct26.Sub.aux_sym_46]
      intro c
      by_cases hc : c = c₀
      · subst hc
        simp only [ite_true]
        exact hX _ (Submodule.mem_map_of_mem hx)
      · simp only [hc, ite_false]
        exact Submodule.zero_mem _
    · rw [matrix_sum_eq_lem_11, Finset.sum_eq_single c₀]
      · simp only [ite_true]
        show aux_sym_47 A.M.W (aux_decl_305 b (b c₀ • (1 : Matrix κ κ L)))
          (aux_sym_47 A.M.W (aux_decl_305 b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x) = x
        have h1 : (b c₀ • (1 : Matrix κ κ L)) * ((b c₀)⁻¹ • (1 : Matrix κ κ L)) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (b.ne_zero c₀),
            one_smul]
        rw [← aux_sym_10662, ← aux_lem_30819, h1, aux_lem_16731, aux_sym_324]
      · intro c _ hc
        simp only [hc, ite_false]
        exact map_zero _
      · intro h
        exact absurd (Finset.mem_univ c₀) h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    rw [AuxStruct26.Sub.aux_sym_46] at hy
    rw [matrix_sum_eq_lem_11]
    exact sum_mem fun c _ => hX (b c) (Submodule.mem_map_of_mem (hy c))

theorem aux_lem_168 (S : aux_sym_6979.W.M.Sub κ) (ε : ℝ) (hε : 0 < ε) : ∃ S', aux_sym_6979.W.AuxNs457 S' ∧ AuxStruct315.aux_decl_247 S S' < ε := by
  classical
  obtain ⟨X, hX, hd⟩ := A.dense (κ × D) (aux_sym_6979.e κ S) ε hε
  refine ⟨(aux_sym_6979.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0),
    AuxStruct26.AuxNs457.map _ (aux_sym_6979.aux_sym_11001 X hX), ?_⟩
  calc AuxStruct315.aux_decl_247 S _
      = AuxStruct315.aux_decl_247 ((aux_sym_6979.ext (κ × D) (aux_sym_6979.e κ S)).map
          (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0))
        ((aux_sym_6979.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) := by
        rw [← aux_sym_6979.matrix_eq_lem_159 S]
    _ ≤ AuxStruct315.aux_decl_247 (aux_sym_6979.ext (κ × D) (aux_sym_6979.e κ S)) (aux_sym_6979.ext (κ × D) X) := aux_sym_3844.le_of_matrix_lem_186 _ _ _
    _ = AuxStruct315.aux_decl_247 (aux_sym_6979.e κ S) X := aux_sym_6979.aux_eq_lem_12894 _ _
    _ < ε := hd

end AuxNs3692

end aux_sym_9833.Field
