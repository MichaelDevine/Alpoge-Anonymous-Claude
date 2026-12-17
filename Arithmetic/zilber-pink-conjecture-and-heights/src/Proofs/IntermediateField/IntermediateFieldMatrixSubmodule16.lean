import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix74
import Proofs.MvPolynomial.MvpolyMatrixDetEq83
import Proofs.Matrix.MatrixTraceSubmoduleEqZero4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.IntermediateFieldMatrixNs5
open aux_sym_6671 Matrix
open AuxNs6498 (aux_sym_3395 aux_decl_38)
theorem aux_sym_2 {F : ℕ → ℕ} (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) (g : AuxStruct114 F) (lin : aux_sym_5021.aux_sym_556 F) : aux_sym_6966 (aux_sym_8270 F) := fun D R e s aux_sym_1889 => by
  classical
  have := g.aux_sym_78 s.1
  have n := s.2.1.1
  obtain ⟨sq, aux_sym_10896, -⟩ := e2 D e aux_sym_1889
  have cm := fun x => (aux_sym_10896 x).1.trans (aux_sym_10896 x).2.symm
  have aux_sym_3644 : ∀ i j, aux_sym_1701 (F R) (e.map Complex.ofReal i j) := fun i j => (aux_sym_6445.AuxNs1170.of_complex_lem_170 s (p := e.map Complex.ofReal)
    ((Matrix.map_mul (f := Complex.ofRealHom)).symm.trans (congrArg (Matrix.map · Complex.ofReal) sq)) (fun x => (cm x).symm) i j).up g.aux_sym_7235
  refine ⟨fun i j => (aux_sym_3644 i j).up, ?_⟩
  generalize e.map Complex.ofReal = E at cm aux_sym_3644
  have c : Fintype.card (Fin D.n × Fin D.n) ≤ F R := by simpa using g.mul R n n
  let M : Matrix (Fin D.n × Fin D.n × Fin D.n) (Fin D.n × Fin D.n) ℂ := of fun q p =>
    (if p.1 = q.2.1 then (D.L.c q.1 p.2 q.2.2 : ℂ) else 0) - (if p.2 = q.2.2 then (D.L.c q.1 q.2.1 p.1 : ℂ) else 0)
  have hM : ∀ x, M *ᵥ x = 0 ↔ ∀ l, of x.curry * (D.L.c l).map Int.cast = (D.L.c l).map Int.cast * of x.curry := fun x => by
    simp [M, funext_iff, ← Matrix.ext_iff, mulVec, dotProduct, Fintype.sum_prod_type, sub_mul, mul_apply, sub_eq_zero, mul_comm (x _)]
  have z : ∀ (p : Prop) [Decidable p] i j k, aux_sym_1701 R (if p then (D.L.c i j k : ℂ) else 0) ∧ (if p then (D.L.c i j k : ℂ) else 0) ∈ (⊥ : Top.aux_sym_6424) :=
    fun p _ i j k => by
      split_ifs
      exacts [⟨AuxNs924.aux_lem_17504 (s.2.1.2 i j k) (by omega), intCast_mem _ _⟩, ⟨AuxNs924.aux_sym_738 (by omega), zero_mem _⟩]
  have h := ((lin (F R) _ _ M 0 ⊥ (show 65536 ≤ F R by omega) c (fun _ _ => g.aux_lem_13541 (z ..).1 (z ..).1) fun _ => AuxNs924.aux_sym_738 (by omega)).1
    fun _ => ⟨zero_mem _, fun _ => sub_mem (z ..).2 (z ..).2⟩).1 (Function.uncurry E) ((hM _).2 fun l => show E * _ = _ * E by
      simpa [ad, Pi.single_apply] using cm (Pi.single l 1))
  obtain ⟨y, aux_sym_2778, y2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ {y | M *ᵥ y = 0 ∧ aux_sym_5021.aux_sym_8288 (F (F R)) y ∧ ∀ j, y j ∈ (⊥ : Top.aux_sym_6424)}
  have k := ((Submodule.finrank_le (Submodule.span ℂ {y | M *ᵥ y = 0 ∧ aux_sym_5021.aux_sym_8288 (F (F R)) y ∧ ∀ j, y j ∈ (⊥ : Top.aux_sym_6424)})).trans_eq
    (Module.finrank_fintype_fun_eq_card ℂ)).trans c
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (y2 ▸ h)
  have mv : ∀ a, (of y)ᵀ *ᵥ a = ∑ i, a i • y i := fun a => funext fun p => by simp [mulVec, dotProduct, mul_comm]
  obtain ⟨a, ha, aux_sym_6198, -⟩ := ((lin (F (F R)) _ _ (of y)ᵀ (Function.uncurry E) ⊤ (show 65536 ≤ F (F R) by omega)
    ((Fintype.card_fin _).trans_le (by omega)) (fun p i => (aux_sym_2778 i).2.1 p) fun p => (aux_sym_3644 p.1 p.2).up).1
      fun _ => ⟨trivial, fun _ => trivial⟩).2 a ((mv a).trans ha)
  choose q hq using fun i p => IntermediateField.mem_bot.1 ((aux_sym_2778 i).2.2 p)
  have aux_sym_3759 : ((F (F R)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hY : ∀ i p, (((((F (F R)).factorial : ℚ) * q i p).num : ℤ) : ℂ) = (F (F R)).factorial * y i p := fun i p => by
    rw [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (aux_eq_lem_4685 (K.P.aux_sym_7484 (algebraMap ℚ ℂ) (hq i p ▸ (aux_sym_2778 i).2.1 p))), ← hq]
    simp
  have l := g.aux_sym_111 (F (F R)) le_rfl
  refine ⟨_, fun i => a i / (F (F R)).factorial, fun i => of fun s t => (((F (F R)).factorial : ℚ) * q i (s, t)).num, fun i =>
    (g.aux_lem_30478 (aux_sym_6198 i) (by simpa using AuxNs924.aux_lem_17504 (K := ℂ) (c := (F (F R)).factorial) (by simpa using l) (by omega))).up, fun i x => ?_,
    Matrix.ext fun s t => ?_⟩
  · rw [ad, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg _ (Matrix.ext fun s t => Int.cast_injective (α := ℂ) ?_)
    have := congrArg (((F (F R)).factorial : ℂ) * ·) (congrFun₂ ((hM _).1 (aux_sym_2778 i).1 j) s t)
    simpa [mul_apply, hY, Finset.mul_sum, mul_assoc, mul_left_comm] using this
  · refine (congrFun ha (s, t)).symm.trans ?_
    rw [mv, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = _ / _ * ((((((F (F R)).factorial : ℚ) * q i (s, t)).num : ℤ) : ℚ) : ℂ)
    rw [Rat.cast_intCast, hY, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ aux_sym_3759]
    rfl
end aux_sym_4729.M.IntermediateFieldMatrixNs5
