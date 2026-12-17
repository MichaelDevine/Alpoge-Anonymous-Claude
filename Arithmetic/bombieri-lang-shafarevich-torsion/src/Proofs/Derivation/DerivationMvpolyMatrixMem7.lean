import Proofs.General.AuxDefs6
import Proofs.Derivation.DerivationMvpolyMatrixEq32
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace aux_sym_7646

namespace AuxNs530
variable {s n : ℕ} {k L : Type} [Field k] [Field L] [Algebra k L]

theorem aux_lem_381 (O : ValuationSubring L) (G : aux_sym_6570 s n L) (hG : ∀ α, G.coeff α ∈ O) (i j : Fin n)
    (α : aux_sym_384 s n →₀ ℕ) : (∑ l, X (l, j) * pderiv (l, i) G).coeff α ∈ O := by
  classical
  rw [coeff_sum]
  refine sum_mem fun l _ => ?_
  rw [coeff_X_mul']
  split_ifs
  · rw [coeff_pderiv]
    exact mul_mem (hG _) (add_mem (natCast_mem O _) (one_mem O))
  · exact zero_mem O

theorem mvpoly_coeff_eq_of_matrix_lem (Y : Matrix (Fin n) (Fin n) L) (G : aux_sym_6570 s n L) (α : aux_sym_384 s n →₀ ℕ) :
    (mvpolyMatrixSumDef_6 Y G).coeff α = ∑ r : Fin n × Fin n, (∑ l, X (l, r.2) * pderiv (l, r.1) G).coeff α * Y r.1 r.2 := by
  rw [mvpolyMatrixSumDef_6, Fintype.sum_prod_type, Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, coeff_C_mul, mul_comm]

theorem coeff_sum_mem_of_derivation_lem (D : Derivation k L L) (g : Matrix (Fin n) (Fin n) L) (F : aux_sym_6570 s n L)
    (γ : aux_sym_384 s n →₀ ℕ) : (aux_sym_6299 g (derivationCoeffSumDef D F)).coeff γ =
      ∑ β ∈ F.support, (aux_sym_6299 g (monomial β (1 : L))).coeff γ * D (F.coeff β) := by
  unfold derivationCoeffSumDef aux_sym_6299
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have e : (monomial β (D (F.coeff β)) : aux_sym_6570 s n L) = D (F.coeff β) • monomial β (1 : L) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, coeff_smul, smul_eq_mul, mul_comm]

end AuxNs530

theorem aux_lem_16207 : derivationMvpolyMatrixDef_5 → auxDef_13762 := by
  classical
  intro aux_sym_6682 s n k L _ _ _ O F g I hs hF
  obtain ⟨hg, hc, hd⟩ := hs
  have mem : ∀ P : aux_sym_6570 s n L, (∀ α, P.coeff α ∈ O) → ∀ α, (aux_sym_6299 g.val P).coeff α ∈ O := fun P hP =>
    (aux_sym_6682 s n L P).2.2.2.2.2.2.2.2.1 O.toSubring g.val hP fun i j => (hg i j).1
  have hG := mem F hF
  have hm : ∀ β γ : aux_sym_384 s n →₀ ℕ, (aux_sym_6299 g.val (monomial β (1 : L))).coeff γ ∈ O := fun β => mem _ fun α => by
    rw [coeff_monomial]
    split_ifs
    · exact one_mem O
    · exact zero_mem O
  obtain ⟨U, hU, hUT⟩ := aux_sym_4033.aux_sym_6115.aux_lem_182 O (aux_decl_537 I (aux_sym_6299 g.val F)) (fun q r => AuxNs530.aux_lem_381 O _ hG r.1 r.2 (I q)) hd
  have aux_sym_7769 : ∀ (D : Derivation k L L) (P : aux_sym_6570 s n L) (α : aux_sym_384 s n →₀ ℕ), (derivationCoeffSumDef D P).coeff α = D (P.coeff α) :=
    fun D P => ((aux_sym_6682 s n L P).2.2.2.2.2.2.2.2.2 k D).1
  have d0 : ∀ (D : Derivation k L L) q, (derivationCoeffSumDef D (aux_sym_6299 g.val F)).coeff (I q) = 0 := fun D q => by
    obtain ⟨a, ha⟩ := hc q
    rw [aux_sym_7769, ← ha, Derivation.map_algebraMap]
  have ch : ∀ D : Derivation k L L, derivationCoeffSumDef D (aux_sym_6299 g.val F) =
      aux_sym_6299 g.val (derivationCoeffSumDef D F) + mvpolyMatrixSumDef_6 ((g⁻¹).val * g.val.map D) (aux_sym_6299 g.val F) :=
    fun D => ((aux_sym_6682 s n L F).2.2.2.2.2.2.2.2.2 k D).2.2.2 g
  have hy : ∀ (D : Derivation k L L) (r : Fin n × Fin n), ((g⁻¹).val * g.val.map D) r.1 r.2 =
      -∑ q, U r q * (aux_sym_6299 g.val (derivationCoeffSumDef D F)).coeff (I q) := fun D =>
    aux_sym_4033.aux_sym_6115.solve _ U hUT (fun r => ((g⁻¹).val * g.val.map D) r.1 r.2) (fun q => (aux_sym_6299 g.val (derivationCoeffSumDef D F)).coeff (I q))
      fun q => by
        have := d0 D q
        rw [ch, MvPolynomial.coeff_add, AuxNs530.mvpoly_coeff_eq_of_matrix_lem] at this
        exact this
  refine ⟨fun α => ?_, fun D h0 i j => ?_, fun D Y hY => ?_⟩
  · refine ⟨fun β => (aux_sym_6299 g.val (monomial β (1 : L))).coeff α - ∑ r : Fin n × Fin n,
      (∑ l, X (l, r.2) * pderiv (l, r.1) (aux_sym_6299 g.val F)).coeff α * ∑ q, U r q * (aux_sym_6299 g.val (monomial β (1 : L))).coeff (I q),
      fun β => sub_mem (hm β α) (sum_mem fun r _ => mul_mem (AuxNs530.aux_lem_381 O _ hG r.1 r.2 α)
        (sum_mem fun q _ => mul_mem (hU r q) (hm β _))), fun D => ?_⟩
    rw [← aux_sym_7769, ch, MvPolynomial.coeff_add, AuxNs530.mvpoly_coeff_eq_of_matrix_lem]
    simp only [hy, AuxNs530.coeff_sum_mem_of_derivation_lem, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]
    congr 2
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  · have e : (g⁻¹).val * g.val.map D = 0 := by
      ext a b
      have := hy D (a, b)
      rw [h0] at this
      refine this.trans ?_
      simp [aux_sym_6299]
    have e2 : g.val.map D = 0 := by
      have : g.val * ((g⁻¹).val * g.val.map D) = g.val.map D := by
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      rw [← this, e, Matrix.mul_zero]
    exact congrFun (congrFun e2 i) j
  · have e : ∀ r : Fin n × Fin n, Y r.1 r.2 = 0 := fun r => by
      have := aux_sym_4033.aux_sym_6115.solve _ U hUT (fun r => Y r.1 r.2) (fun _ => 0) (fun q => by
        have := d0 D q
        rw [hY, AuxNs530.mvpoly_coeff_eq_of_matrix_lem] at this
        rw [zero_add]
        exact this) r
      simpa using this
    rw [hY]
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [AuxNs530.mvpoly_coeff_eq_of_matrix_lem]
    exact (Finset.sum_eq_zero fun r _ => by rw [e r, mul_zero]).trans (by simp)

end aux_sym_7646
