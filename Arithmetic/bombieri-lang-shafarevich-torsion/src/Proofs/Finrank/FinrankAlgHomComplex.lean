import Proofs.NumberField.NumberFieldRingHomComplexNeZero
set_option autoImplicit false

open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_3085.P.NumberFieldRingHomNs
open scoped ENNReal NNReal Classical

theorem aux_sym_3085.P.aux_sym_5253 (aux_sym_7934 : aux_sym_3085.auxDef_3315) (am : aux_sym_5167.aux_sym_6953.Dual.matrixAlgHomComplexDef_3) (aux_sym_2578 : aux_sym_5167.aux_sym_6953.Dual.AuxNs2637) (sh : aux_sym_5167.aux_sym_6953.Dual.AuxNs4731) (aux_sym_1545 : aux_sym_5167.aux_sym_6953.Dual.aux_decl_590) (al : aux_sym_5167.aux_sym_6953.Dual.AuxNs2346)
    (aux_sym_1303 : aux_sym_5167.aux_sym_6953.Dual.AuxNs1853) (sl : aux_sym_5167.aux_sym_6953.Dual.AuxNs3966) (cl : aux_sym_5167.aux_sym_6953.Dual.AuxNs6112) (cp : aux_sym_5167.aux_sym_6953.Dual.AuxNs303) (aux_sym_9701 : aux_sym_5167.aux_sym_6953.Dual.AuxNs5233) (aux_sym_4070 : aux_sym_5167.aux_sym_6953.Dual.AuxNs1820)
    (aux_sym_10648 : aux_sym_5167.aux_sym_6953.Dual.aux_sym_183) (aux_sym_5807 : aux_sym_3085.P.NumberFieldRingHomNs.AuxNs1460) : aux_sym_3085.auxDef_4409 := by
  obtain ⟨R, M₂, C₂, aux_sym_10448, hR⟩ := aux_sym_5807
  intro K _ A m c s aux_sym_6713 H aux_sym_7230 ω reg
  obtain ⟨aux_sym_7579, aux_sym_3410, aux_sym_6687, h_step_27860⟩ := hR A.dim
  have aux_sym_8675 : ((C₂ (8 * A.dim) (R A.dim) + 1 : ℕ) : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_le.2 (aux_sym_7269 aux_sym_6713 h_step_27860)
  clear h_step_27860 hR
  generalize ack 31 A.dim = B at aux_sym_8675 ⊢
  have nb := aux_sym_7934 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355 _ H aux_sym_7579 aux_sym_3410 aux_sym_7230
  letI : Algebra aux_sym_7787 ℂ := s.e.toAlgebra
  have g1 : 0 < A.dim := Nat.pos_of_ne_zero aux_sym_6713
  have h_step_39366 : AuxNs1904 s.X.Ω := am _ _ _ s.ε _ s.X.aux_sym_5355
  have aux_sym_9400 : AuxNs1904 s.W := am _ _ _ s.ε _ s.aux_sym_5355
  obtain ⟨n, u, n0, hu, hk⟩ := aux_sym_2578 K s.M A s.ε _ s.X s.π s.un.aux_sym_8675
  obtain ⟨T, hT⟩ := sh _ s.l s.X.Ω s.W s.π.ker s.φ u.ker s.X.aux_sym_5355.sg s.un.sg s.un.iso s.un.aux_sym_1139 s.aux_sym_4519 hu.low hk
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, d, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, d0, aux_sym_7150, aux_sym_9378⟩ := aux_sym_10648 _ n _ aux_sym_7579 K A _ _ u s.W T g1 n0 aux_sym_3410 h_step_39366 aux_sym_9400 hu hT
  obtain ⟨L, _, _, b, y, F', _, _, ρ, ψ', t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, aux_sym_7625, -⟩ := aux_sym_4070 _ _ aux_sym_7579 s.W aux_sym_3410 aux_sym_9400 Ψ x' aux_sym_3657 (Nat.mul_pos (by omega) g1) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ', rfl⟩ := aux_sym_7625 (Finset.mem_insert_self _ _)
  choose z hz using fun j => aux_sym_7625 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ j)))
  obtain rfl : ψ' ∘ z = x₁ := funext hz
  obtain ⟨⟨m', rfl, e⟩, -⟩ := (al L _ _).2 φ' z ((aux_sym_1303 L _ Ψ b ψ' aux_sym_9739 _ φ' z).1.2 aux_sym_9236.1) fun h => aux_sym_9236.2.1 (by rw [h, map_zero])
  obtain rfl : (fun j => (m'.coord j).1) = z := funext e
  have a' := (aux_decl_198 al aux_sym_1303 aux_sym_9739 m').2
  have r' : m'.AuxNs315 := fun σ => by
    obtain ⟨τ, rfl⟩ := (sl L b).2.2.1 σ
    rw [← a']
    exact aux_sym_9236.2.2 τ
  have aux_sym_6682 := (aux_sym_10448 _).2 _ aux_sym_7579 aux_sym_6687 s.W aux_sym_9400.1 L _ y t1 t2 aux_sym_9222 F' ρ aux_sym_8421 m' r' (aux_sym_9701 L _ Ψ b ψ' aux_sym_9739 _ m' aux_sym_4183)
  have hb := nb L _ y t1
  have h0 : 0 ≤ 2 * Height.logHeight y / Module.finrank ℚ L := div_nonneg (mul_nonneg zero_le_two (Height.logHeight_nonneg y)) (Nat.cast_nonneg _)
  obtain ⟨h_step_18508, h_step_3849⟩ := aux_decl_198 al aux_sym_1303 aux_sym_5336 ω
  have n1 : ψ ω.coeff ≠ 0 := (map_ne_zero ψ).2 (aux_sym_65 ω)
  obtain ⟨f, aux_sym_2110⟩ := (aux_sym_5555.2.2 _ _).1 ⟨h_step_18508, n1, fun σ => by rw [h_step_3849]; exact reg _⟩
  have aux_sym_10778 := fun σ => (h_step_3849 σ).symm.trans ((aux_sym_5555.2.2 _ _).2 f h_step_18508 n1 aux_sym_2110 σ)
  have aux_sym_1305 : f ≠ 0 := fun h => (reg _).1.ne' ((aux_sym_10778 s.e).trans (by rw [h]; simp))
  refine mono ?_ (cp K _ F _ ψ aux_sym_5336 L _ Ψ b ψ' aux_sym_9739 _ _ 8 ω m' (f ^ 8 * d) _ (by omega) (mul_ne_zero (pow_ne_zero _ aux_sym_1305) d0) reg r'
    (aux_sym_9701 K _ F _ ψ aux_sym_5336 _ ω (cl.1 F F (AlgHom.id _ _) _ φ₀ x₀ _ _ f aux_sym_5555.2.1 aux_sym_2110)) (fun p => ?_) (fun σ => ?_) aux_sym_6682)
  · push_cast at aux_sym_8675 ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (C₂ (8 * A.dim) (R A.dim))]
  · have e1 : valuationEnnrealNnrealDef p (ψ ω.coeff) (fun j => ψ (ω.coord j)) = p.v f * valuationEnnrealNnrealDef p φ₀ x₀ :=
      Eq.trans (by simp only [valuationEnnrealNnrealDef, aux_sym_2110]) ((aux_sym_1545 F F p _ φ₀ x₀).1 f aux_sym_1305)
    rw [e1, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_assoc]
    exact mul_le_mul' le_rfl (aux_sym_7150 p)
  · rw [aux_sym_10778, ← a', map_mul, map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_pow, mul_assoc, pow_right_comm]
    exact mul_le_mul' le_rfl (aux_sym_9378 σ)
