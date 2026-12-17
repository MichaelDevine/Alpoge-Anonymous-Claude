import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.NumberField.NumberFieldRingHomComplexEq4
import Proofs.Matrix.MatrixComplexDeriv
import Proofs.Matrix.MatrixLinearMapComplexNeZero
set_option autoImplicit false

theorem aux_sym_3085.P.aux_sym_7934 (he : aux_sym_3085.auxDef_260) (hk : aux_sym_3085.aux_sym_7685) : aux_sym_3085.auxDef_3315 := by
  intro g e W c ε θ aux_sym_5355 R H hR ev aux_sym_7230 L _ _ i y hy
  obtain ⟨κ, hy⟩ := hy
  obtain ⟨j, hj⟩ := aux_sym_7540.ring_hom_aux e i
  choose ζ hζ h_step_6212 using fun b : AuxNs2092.K.aux_sym_6119 (Fin g) R => aux_sym_7540.aux_sym_196 e (by positivity : 0 < 2 * R ^ 2) (AuxNs4304.aux_eq_lem_14490 b)
  have aux_sym_10726 : ∀ b : AuxNs2092.K.aux_sym_6119 (Fin g) R, AuxNs2092.K.aux_sym_283 b = aux_sym_1701.aux_sym_152 (aux_sym_1701.aux_sym_9366 b) := fun b =>
    Prod.ext (funext fun i => by simp [AuxNs2092.K.aux_sym_283, aux_sym_1701.aux_sym_152, aux_sym_1701.aux_sym_9366]) (funext fun i => by simp [AuxNs2092.K.aux_sym_283, aux_sym_1701.aux_sym_152, aux_sym_1701.aux_sym_9366])
  have eq : ∀ b, κ * i (y b) = AuxNs4304.complexDef_561 b * AuxNs2092.K.aux_sym_4578 W (AuxNs2092.K.aux_sym_283 b) := fun b =>
    (congrFun hy b).symm.trans (AuxNs4304.aux_eq_lem_6215 aux_sym_5355.sg.1 b)
  have h_step_15108 : κ ≠ 0 := fun q => AuxNs2092.K.aux_sym_4990.aux_ne_zero_lem_1108 aux_sym_5355.sg ev hR.ne' 0 (funext fun b => by
    have := eq b
    rw [q, zero_mul] at this
    have h0 : AuxNs2092.K.aux_sym_4578 W (AuxNs2092.K.aux_sym_283 b) = 0 := (mul_eq_zero.1 this.symm).resolve_left (Complex.exp_ne_zero _)
    simp only [AuxNs2092.K.aux_sym_317, AuxNs2092.K.aux_sym_79, smul_zero, zero_add, h0, mul_zero, Pi.zero_apply])
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (AuxNs2092.K.aux_sym_6119 (Fin g) R)
  have val : ∀ b, aux_sym_1701.aux_sym_10744 4 ε θ ((1 / 4 : ℚ) • aux_sym_1701.aux_sym_9366 (σ.symm (σ b))) 0 = θ (aux_sym_1701.aux_sym_9366 b) := fun b => by
    have p0 : aux_sym_1701.aux_sym_9366 (0 : AuxNs2092.K.aux_sym_6119 (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [aux_sym_1701.aux_sym_9366]) (funext fun i => by simp [aux_sym_1701.aux_sym_9366])
    have e0 : ε 0 = 1 := e.injective (by rw [aux_sym_5355.ex]; simp [AuxNs2092.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • aux_sym_1701.aux_sym_9366 b = aux_sym_1701.aux_sym_9366 b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : aux_sym_1701.aux_sym_4960 0 (aux_sym_1701.aux_sym_9366 b) = 0 := by simp [aux_sym_1701.aux_sym_4960]
    rw [σ.symm_apply_apply, aux_sym_1701.aux_sym_10744, p0, e1, add_zero, e2, e0, one_mul]
  have hz : aux_sym_3085.ht (fun b => ζ b * θ (aux_sym_1701.aux_sym_9366 b)) ≤ H :=
    ((hk (Fin n × AuxNs2092.K.aux_sym_6119 (Fin g) 4) _ (fun p => aux_sym_1701.aux_sym_10744 4 ε θ ((1 / 4 : ℚ) • aux_sym_1701.aux_sym_9366 (σ.symm p.1)) p.2) fun b => ζ b * θ (aux_sym_1701.aux_sym_9366 b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), ζ b, hζ b, congrArg (ζ b * ·) (val b).symm⟩).trans (aux_sym_7230 n fun k => (1 / 4 : ℚ) • aux_sym_1701.aux_sym_9366 (σ.symm k))
  have hy' : aux_sym_3085.ht (j ∘ y) ≤ H := by
    rcases aux_sym_7540.aux_sym_187 e (y := j ∘ y) (z := fun b => ζ b * θ (aux_sym_1701.aux_sym_9366 b)) (c := c) h_step_15108
      (fun b => by rw [Function.comp_apply, hj, eq, map_mul, h_step_6212, aux_sym_10726, aux_sym_5355.aux_sym_5344]; ring) with q | q
    · exact ((hk _ _ (fun b => ζ b * θ (aux_sym_1701.aux_sym_9366 b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  rw [mul_div_assoc]
  linarith
