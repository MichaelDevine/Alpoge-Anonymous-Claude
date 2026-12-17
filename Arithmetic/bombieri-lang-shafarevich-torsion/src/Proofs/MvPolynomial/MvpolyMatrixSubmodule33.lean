import Proofs.NumberField.NumberFieldDerivationMvpoly17
noncomputable section
open MvPolynomial aux_sym_4033
namespace aux_sym_7646.aux_sym_1455
variable {s N d : ℕ} {A : Type} [CommRing A]
def aux_sym_4184 : aux_sym_6570 s N A →ₐ[A] MvPolynomial (Fin s × Fin N) (aux_sym_123 N A) := aeval fun q => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1
theorem aux_eq_lem_9993 (F : aux_sym_6570 s N A) (β : AuxStruct7 s N d) : aux_sym_6351 d F β = (aux_sym_4184 F).coeff β.1 := rfl
theorem aux_eq_lem_16266 (i : Fin N) : aux_sym_4184 (X (0, i) : aux_sym_6570 s N A) = C (X i) := aeval_X _ _
theorem aux_lem_31441 (l : Fin s) (i : Fin N) : aux_sym_4184 (X (l.succ, i) : aux_sym_6570 s N A) = X (l, i) := aeval_X _ _
theorem aux_eq_lem_16472 (a : A) : aux_sym_4184 (C a : aux_sym_6570 s N A) = C (C a) := aeval_C _ _
def ex (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) : aux_sym_384 s N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun q => Fin.cases (α q.2) (fun l => β (l, q.2)) q.1
theorem aux_sym_8114 (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (i : Fin N) : ex β α (0, i) = α i := rfl
theorem aux_sym_8751 (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (l : Fin s) (i : Fin N) : ex β α (l.succ, i) = β (l, i) := rfl
theorem aux_eq_lem_13232 (γ : aux_sym_384 s N →₀ ℕ) : ∃ β α, ex β α = γ :=
  ⟨Finsupp.equivFunOnFinite.symm fun q => γ (q.1.succ, q.2), Finsupp.equivFunOnFinite.symm fun i => γ (0, i),
    Finsupp.ext fun ⟨l, i⟩ => Fin.cases rfl (fun _ => rfl) l⟩
theorem aux_lem_24159 {β β' : Fin s × Fin N →₀ ℕ} {α α' : Fin N →₀ ℕ} (h : ex β α = ex β' α') : β = β' ∧ α = α' :=
  ⟨Finsupp.ext fun q => DFunLike.congr_fun h (q.1.succ, q.2), Finsupp.ext fun i => DFunLike.congr_fun h (0, i)⟩
theorem aux_eq_lem_5525 (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (c : A) : aux_sym_4184 (monomial (ex β α) c) = monomial β (monomial α c) := by
  simp only [monomial_eq, Finsupp.prod_pow, map_mul, map_prod, map_pow, Fintype.prod_prod_type, Fin.prod_univ_succ, aux_eq_lem_16266, aux_lem_31441, aux_eq_lem_16472, aux_sym_8114, aux_sym_8751,
    mul_assoc]
theorem aux_decl_138 (F : aux_sym_6570 s N A) (β α) : ((aux_sym_4184 F).coeff β).coeff α = F.coeff (ex β α) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial γ c =>
    obtain ⟨β', α', rfl⟩ := aux_eq_lem_13232 γ
    rw [aux_eq_lem_5525, coeff_monomial, coeff_monomial]
    by_cases h : β' = β
    · subst h
      rw [if_pos rfl, coeff_monomial]
      exact if_congr ⟨fun h => h ▸ rfl, fun h => (aux_lem_24159 h).2⟩ rfl rfl
    · rw [if_neg h, if_neg fun e => h (aux_lem_24159 e).1]
      rfl
theorem wt {σ : Type} [Fintype σ] (β : σ →₀ ℕ) : Finsupp.weight (1 : σ → ℕ) β = ∑ i, β i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp
theorem aux_sym_5355 {β : Fin s × Fin N →₀ ℕ} {α : Fin N →₀ ℕ} (h : ex β α ∈ finsetSumDef_19 s N d) : ∑ i, α i = d ∧ ∑ q, β q = s * d := by
  have := (Finset.mem_filter.1 h).2
  refine ⟨this 0, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun l _ => show ∑ i, β (l, i) = d from this l.succ]
  simp
theorem hom {F : aux_sym_6570 s N A} (h : auxDef_4469 d F) : (aux_sym_4184 F).IsHomogeneous (s * d) := fun β n => by
  obtain ⟨α, hα⟩ := ne_zero_iff.1 n
  exact (wt β).trans (aux_sym_5355 (h (mem_support_iff.2 (aux_decl_138 F β α ▸ hα)))).2
theorem aux_sym_251 {F : aux_sym_6570 s N A} (h : (aux_sym_4184 F).IsHomogeneous (s * d)) (T : aux_sym_123 N A →ₐ[A] aux_sym_123 N A) (β) :
    T ((aux_sym_4184 F).coeff β) ∈ Submodule.span A (Set.range fun β => T (aux_sym_6351 d F β)) := by
  by_cases z : (aux_sym_4184 F).coeff β = 0
  · rw [z, map_zero]
    exact zero_mem _
  · exact Submodule.subset_span ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(wt β).symm.trans (h z), Finset.subset_univ _⟩⟩, rfl⟩
def aux_sym_6886 (g : Matrix (Fin N) (Fin N) A) : MvPolynomial (Fin s × Fin N) (aux_sym_123 N A) →ₐ[aux_sym_123 N A] MvPolynomial (Fin s × Fin N) (aux_sym_123 N A) :=
  aeval fun q => map C (∑ j, C (g q.2 j) * X (q.1, j))
theorem coeff_mem_of_mvpoly_matrix_lem (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (aux_sym_123 N A)} {U : Submodule A (aux_sym_123 N A)} (h : ∀ β, Q.coeff β ∈ U) (β) :
    (aux_sym_6886 g Q).coeff β ∈ U := by
  rw [aux_sym_6886, aeval_def, eval₂_eq', coeff_sum]
  refine sum_mem fun γ _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [algebraMap_eq, coeff_C_mul, coeff_map, mul_comm, C_mul']
  exact U.smul_mem _ (h γ)
theorem eq_of_mvpoly_matrix_lem_30 {g h : Matrix (Fin N) (Fin N) A} (e : g * h = 1) (Q : MvPolynomial (Fin s × Fin N) (aux_sym_123 N A)) : aux_sym_6886 h (aux_sym_6886 g Q) = Q := by
  refine AlgHom.congr_fun (φ₁ := (aux_sym_6886 h).comp (aux_sym_6886 g)) (φ₂ := AlgHom.id _ _) (algHom_ext fun q => ?_) Q
  simp only [aux_sym_6886, AlgHom.comp_apply, aeval_X, map_sum, map_mul, map_C, map_X, aeval_C, algebraMap_eq, AlgHom.id_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_mul, ← map_sum, ← Matrix.mul_apply, e, Matrix.one_apply]
  rw [Finset.sum_eq_single q.2 (fun j _ n => by simp [n.symm]) (by simp)]
  simp
theorem of_mvpoly_matrix_lem_20 (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (aux_sym_123 N A)} {n : ℕ} (h : Q.IsHomogeneous n) : (aux_sym_6886 g Q).IsHomogeneous n :=
  one_mul n ▸ h.aeval _ fun q => IsHomogeneous.map (IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _) _
def aux_sym_6682 (g : Matrix (Fin N) (Fin N) A) : aux_sym_123 N A →ₐ[A] aux_sym_123 N A := aeval fun i => ∑ j, C (g i j) * X j
theorem ring_hom_eq_of_matrix_lem (g : Matrix (Fin N) (Fin N) A) (F : aux_sym_6570 s N A) : aux_sym_4184 (aux_sym_6299 g F) = aux_sym_6886 g (map (aux_sym_6682 g : aux_sym_123 N A →+* aux_sym_123 N A) (aux_sym_4184 F)) := by
  unfold aux_sym_6299
  induction F using MvPolynomial.induction_on with
  | C a => simp [aux_eq_lem_16472, aux_sym_6886, aux_sym_6682]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp =>
    obtain ⟨l, i⟩ := q
    simp only [map_mul, hp]
    refine congrArg _ (Fin.cases ?_ (fun l => ?_) l) <;> simp [aux_eq_lem_16266, aux_lem_31441, aux_eq_lem_16472, aux_sym_6886, aux_sym_6682]
theorem aux_lem_16811 (F : aux_sym_6570 s N A) (i : Fin N) (β) : (aux_sym_4184 (pderiv (0, i) F)).coeff β = pderiv i ((aux_sym_4184 F).coeff β) := by
  ext α
  rw [aux_decl_138, coeff_pderiv, coeff_pderiv, aux_decl_138, aux_sym_8114]
  refine congrArg (F.coeff · * _) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [aux_sym_8114, aux_sym_8751, Finsupp.single_apply, (Fin.succ_ne_zero _).symm]
theorem aux_lem_19320 (F : aux_sym_6570 s N A) (l : Fin s) (i : Fin N) (β) :
    (aux_sym_4184 (pderiv (l.succ, i) F)).coeff β = ((β (l, i) : A) + 1) • (aux_sym_4184 F).coeff (β + Finsupp.single (l, i) 1) := by
  ext α
  rw [aux_decl_138, coeff_pderiv, MvPolynomial.coeff_smul, aux_decl_138, aux_sym_8751, smul_eq_mul, mul_comm]
  refine congrArg (_ * F.coeff ·) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [aux_sym_8114, aux_sym_8751, Finsupp.single_apply]
theorem aux_decl_21 : submoduleCoeffDef_2 := by
  classical
  refine fun s N d => ⟨⟨fun β => ex β.1, fun γ h => ?_, fun A _ F β => aux_decl_138 F β.1⟩, fun A _ F h => ⟨fun β α n =>
    (wt α).trans (aux_sym_5355 (h (mem_support_iff.2 (aux_decl_138 F β.1 α ▸ n)))).1, fun g => le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun Y β => ?_⟩⟩
  · obtain ⟨β, α, rfl⟩ := aux_eq_lem_13232 γ
    exact ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(aux_sym_5355 h).2, Finset.subset_univ _⟩⟩, α, rfl⟩
  · rintro _ ⟨β, rfl⟩
    rw [aux_eq_lem_9993, ring_hom_eq_of_matrix_lem]
    exact coeff_mem_of_mvpoly_matrix_lem _ (fun β => by rw [coeff_map]; exact aux_sym_251 (hom h) (aux_sym_6682 g.val) β) _
  · rintro _ ⟨β, rfl⟩
    have := coeff_mem_of_mvpoly_matrix_lem (g⁻¹).val (aux_sym_251 (F := aux_sym_6299 g.val F) (d := d) (ring_hom_eq_of_matrix_lem g.val F ▸ of_mvpoly_matrix_lem_20 _ ((hom h).map _)) (AlgHom.id _ _)) β.1
    rwa [ring_hom_eq_of_matrix_lem, eq_of_mvpoly_matrix_lem_30 g.mul_inv, coeff_map] at this
  · simp only [aux_eq_lem_9993, mvpolyMatrixSumDef_6, aux_sym_47, Fin.sum_univ_succ, map_add, map_sum, map_mul, aux_eq_lem_16472, aux_eq_lem_16266, aux_lem_31441, MvPolynomial.coeff_add, coeff_sum, coeff_C_mul, aux_lem_16811,
      add_sub_cancel_left]
    refine sum_mem fun l _ => sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [C_mul', coeff_X_mul']
    split_ifs
    · rw [aux_lem_19320]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (aux_sym_251 (hom h) (AlgHom.id _ _) _))
    · exact Submodule.smul_mem _ _ (zero_mem _)
end aux_sym_7646.aux_sym_1455
