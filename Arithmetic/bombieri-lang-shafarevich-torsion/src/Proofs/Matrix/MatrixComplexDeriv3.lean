import Proofs.Matrix.MatrixSubmoduleSubgroup3

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ}

def matrixComplexDef_35 (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ := (blockDiagonal Ω).submatrix ε ε

def aux_decl_374 {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
theorem sum_eq_lem_163 {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

theorem eq_of_matrix_lem_621 {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R) (x : Fin h → R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k => x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
theorem aux_eq_lem_1065 {R : Type} (x : I → (Fin g → R) × (Fin g → R)) : ∃ a, ∀ i, aux_decl_374 ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [aux_decl_374]⟩

omit [Fintype I] [DecidableEq I] in
theorem aux_iff_lem_298 (a : aux_sym_9092 (Fin h)) : a ∈ AuxStruct291 (Fin h) ↔ ∀ i, aux_decl_374 ε i a ∈ AuxStruct291 (Fin g) := by
  simp only [AuxStruct291, aux_decl_374, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem aux_lem_24725 (h_step_54887 : ∀ i, aux_sym_4990 (Ω i)) : aux_sym_4990 (matrixComplexDef_35 ε Ω) := by
  have hs : (matrixComplexDef_35 ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (h_step_54887 i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (matrixComplexDef_35 ε Ω).map Complex.im = (blockDiagonal fun i => (Ω i).map Complex.im).submatrix ε ε := by
    rw [matrixComplexDef_35, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, sum_eq_lem_163 ε]
  simp only [eq_of_matrix_lem_621]
  refine Finset.sum_pos' (fun i _ => (h_step_54887 i).2.posSemidef.dotProduct_mulVec_nonneg fun k => x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (h_step_54887 _).2.dotProduct_mulVec_pos (x := fun k => x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem sum_eq_lem_785 (a b : aux_sym_9092 (Fin h)) : aux_sym_4960 a b = ∑ i, aux_sym_4960 (aux_decl_374 ε i a) (aux_decl_374 ε i b) := by
  simp only [aux_sym_4960, sum_eq_lem_163 ε a.1, sum_eq_lem_163 ε a.2, Finset.sum_sub_distrib, aux_decl_374]

omit [DecidableEq I] in
theorem sum_eq_lem_427 (a b : V (Fin h)) : sym a b = ∑ i, sym (aux_decl_374 ε i a) (aux_decl_374 ε i b) := by
  simp only [sym, sum_eq_lem_163 ε a.1, sum_eq_lem_163 ε a.2, Finset.sum_sub_distrib, aux_decl_374]

omit [DecidableEq I] in
theorem aux_lem_12981 (t : I → ℂ) : ex (∑ i, t i) = ∏ i, ex (t i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem aux_eq_lem_14074 : ∃ Q : aux_sym_9092 (Fin h) ⧸ AuxStruct291 (Fin h) ≃+ (I → aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g)),
    ∀ (a : aux_sym_9092 (Fin h)) i, Q a i = (aux_decl_374 ε i a : aux_sym_9092 (Fin g)) := by
  let φ : aux_sym_9092 (Fin h) →+ (I → aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (aux_decl_374 ε i a : aux_sym_9092 (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := aux_eq_lem_1065 ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : AuxStruct291 (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [aux_iff_lem_298 ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem prod_lem_97 {F : I → V (Fin g) → ℂ} (hF : ∀ i, AuxNs3529 (Ω i) (AuxStruct291 _) q (F i)) :
    AuxNs3529 (matrixComplexDef_35 ε Ω) (AuxStruct291 _) q fun x => ∏ i, F i (aux_decl_374 ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : V (Fin h)) (i : I) :
      (fun k => aux_sym_5201 (matrixComplexDef_35 ε Ω) a (ε.symm (k, i))) = aux_sym_5201 (Ω i) (aux_decl_374 ε i a) :=
    congrArg (· + aux_sym_822 (aux_decl_374 ε i a).2) (eq_of_matrix_lem_621 ε Ω (aux_sym_822 a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, sum_eq_lem_163 ε (aux_sym_822 a.1), Finset.mul_sum, aux_lem_12981, Finset.prod_mul_distrib]
    rfl
  · simp only [aux_sym_79, sum_eq_lem_427 ε, Complex.ofReal_sum, Finset.mul_sum, aux_lem_12981, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((aux_iff_lem_298 ε l).1 hl i)) (aux_decl_374 ε i a)

omit [DecidableEq I] in
theorem prod_ne_zero_of_complex_lem_2 {F : I → V (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : V (Fin h) => ∏ i, F i (aux_decl_374 ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := aux_eq_lem_1065 ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end AuxNs4304
