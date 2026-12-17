import Proofs.Matrix.MatrixTraceSubmodule13
import Proofs.General.AuxModule159
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Polynomial.PolyMatrixDet93
import Proofs.Matrix.MatrixTraceSubmoduleLe4
import Proofs.Matrix.MatrixEq10
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxStruct26
open Matrix Finset NormedSpace Filter Topology
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009 Pair matrixDef_334 AuxNs5263 aux_sym_8415 aux_sym_2678)
open aux_sym_10278 (aux_sym_8639 aux_sym_3395 AuxNs2478 AuxStruct249 auxDef_11276)
open aux_sym_10278.A
variable {D : AuxStruct54} {m : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {z A B : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ}
  {g h : aux_sym_5046 D.n ℝ} {x y : aux_sym_3583 D.n ℝ}
open aux_sym_6529.aux_sym_7990
theorem aux_lem_16863 : auxDef_8851 := by
  intro _ _ aux_sym_10937 _ aux_sym_4473 aux_sym_9570 n m
  obtain ⟨c, hc⟩ := submodule_le_lem_36 aux_sym_10937 aux_sym_4473 n m
  refine ⟨8 * c + 8 * m + (m * m + 2), fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, aux_sym_6886⟩ := R.pair
  obtain ⟨x, d, P, P', N, w, w', Δ, i, aux_sym_1855, int, W⟩ := hc D ρ ψ a z y t e X q l R
  have aux_sym_7502 := fun b => aux_sym_7336 (x := b) (R := aux_sym_833.range) (j := m * m + 1) int
  have lv : ∀ γ ∈ D.aux_sym_5807 3, ∃ G, Lift ρ ψ a (aux_sym_833 γ.1) G ∧ ∀ b ∈ Submodule.span ℤ (aux_sym_9917 ρ a d) ^ (m * m + 1),
      ∃ b' ∈ Submodule.span ℤ (aux_sym_9917 ρ a d) ^ (m * m + 1), G * b * G⁻¹ = b + 3 • b' := fun γ u => by
    obtain ⟨u1, aux_sym_8753⟩ := ((L.aux_lem_8125 D 3).1 γ).1 u
    choose C hC using aux_sym_8753
    have e1 : γ.1 = 1 + 3 • of C := eq_add_of_sub_eq' (Matrix.ext fun i j => (hC i j).trans (by simp))
    obtain ⟨G, v⟩ := aux_lem_5195 p _ (aux_sym_9570 D (aux_sym_3395 γ) 1 R.cut.1 ((L.aux_lem_8125 D 3).2 γ u1) (by norm_num) (by
      convert (Matrix.isIntegral (of C)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
      ext i j
      by_cases k : i = j <;> simp [aux_sym_3395, e1, k]))
    rw [show aux_sym_1372 (aux_sym_3395 γ) = aux_sym_833 γ.1 from aux_eq_lem_4940 _] at v
    have := submodule_eq_lem_35 (k := 1) (r := 3) (d := d) (j := m * m + 1) v (aux_lem_29857 p v).1 (.inl rfl) fun v => ⟨of C *ᵥ v, by
      rw [one_smul, aux_eq_lem_14925, e1, map_add, map_one, map_nsmul, add_mulVec, one_mulVec, smul_mulVec]⟩
    exact ⟨G, v, by simpa only [one_pow, one_smul] using this⟩
  refine ⟨aux_lem_5195 p, fun x => aux_lem_12690 p R.cut.2.1 aux_sym_6886, fun B α j ⟨u1, aux_sym_8753, aux_sym_10939⟩ => ?_, fun γ u => ?_⟩
  · obtain ⟨A, v⟩ := aux_lem_5195 p _ aux_sym_8753
    obtain ⟨aux_sym_7635, aux_sym_4725, -⟩ := aux_lem_29857 p v
    obtain ⟨k, aux_sym_5270, aux_sym_5336, aux_sym_5555⟩ := aux_le_lem_5732 aux_sym_10939
    obtain ⟨r, aux_sym_6612, r1, r2⟩ := aux_lem_15790.1 (R.den.2.2.2.2.2 j).2
    obtain ⟨-, -, -, e1, -, e2, aux_sym_7858⟩ := p.inv j
    have aux_sym_10896 : Commute (aux_sym_1372 (e j)) (aux_sym_1372 a) := Commute.map e2.symm aux_sym_8297
    have hm : Δ.natAbs • r • aux_sym_1372 (e j) ∈ Submodule.span ℤ (aux_sym_9917 ρ a d) ^ (m * m + 1) := by
      rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul, (W.eq _ (aux_sym_10896.smul_left r)).1]
      refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
      obtain ⟨Y, h⟩ := mul_mem r2 (aux_sym_7502 _ (W.mem i).2.1)
      rw [← h, trace_eq_lem_80, Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (W.mem i).1
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := submodule_eq_lem_35 (k := k) (r := 1) (d := d) v aux_sym_7635 (.inr rfl) (fun v => let ⟨y, h⟩ := aux_sym_5555 v; ⟨y - v, by
      rw [aux_eq_lem_9007, ← Nat.cast_smul_eq_nsmul ℝ, ← Rat.cast_natCast, ← aux_eq_lem_3820, ← h]
      exact funext fun i => by simp [aux_sym_8218, aux_sym_7755]⟩) (Δ.natAbs • r • aux_sym_1372 (e j)) (j := m * m + 1) hm
    have aux_sym_5404 : (k ^ (m * m + 1) * (Δ.natAbs * r)) • (A * aux_sym_1372 (e j) * A⁻¹) ∈ Submodule.span ℤ (aux_sym_9917 ρ a d) ^ (m * m + 1) := by
      refine Set.mem_of_eq_of_mem (Eq.trans ?_ aux_sym_6691) (add_mem hm (nsmul_mem aux_sym_8407 1))
      simp only [mul_smul, mul_smul_comm, smul_mul_assoc]
    have aux_sym_3759 : 0 < k ^ (m * m + 1) * (Δ.natAbs * r) := by have := Int.natAbs_pos.2 W.le.2.1; positivity
    have aux_sym_10678 : k ^ (m * m + 1) * (Δ.natAbs * r) ≤ (X + B + 2) ^ (8 * c + 8 * m + (m * m + 2)) := by
      have : Δ.natAbs ≤ (X + 2) ^ c := by
        have := W.le.2.2
        rw [← Int.cast_abs, ← Nat.cast_natAbs] at this
        exact_mod_cast this
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : k ≤ X + B + 2) _) (Nat.mul_le_mul (this.trans
        (Nat.pow_le_pow_left (by omega : _ ≤ X + B + 2) _)) (by omega : r ≤ X + B + 2))).trans ?_
      rw [← pow_succ, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    generalize k ^ (m * m + 1) * (Δ.natAbs * r) = N at aux_sym_5404 aux_sym_3759 aux_sym_10678
    obtain ⟨Y, hY⟩ := aux_sym_7502 _ aux_sym_5404
    have aux_sym_755 : aux_sym_1372 ((N : ℚ)⁻¹ • aux_sym_7836.aux_sym_3395 Y) = A * aux_sym_1372 (e j) * A⁻¹ := by
      rw [aux_eq_lem_6269, map_smul, ← aux_eq_lem_6269, aux_eq_lem_4940, hY, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 aux_sym_3759.ne')]
    have aux_sym_6595 := (congrArg (· * A) aux_sym_755).trans ((mul_assoc _ _ _).trans ((congrArg _ aux_sym_7635).trans (mul_one _)))
    refine ⟨_, ⟨A, v, aux_sym_6595⟩, aux_lem_15790.2 ⟨N, aux_sym_3759, aux_sym_10678, aux_sym_755 ▸ ⟨Y, hY⟩⟩, fun γ u h => ?_⟩
    obtain ⟨G, g1, g2⟩ := lv γ u
    obtain ⟨aux_sym_7167, aux_sym_4350, -⟩ := aux_lem_29857 p g1
    refine ⟨G * A, (congrArg (Lift ρ ψ a · (G * A)) ((map_mul aux_sym_8297 (aux_sym_3395 γ) α).trans (congrArg (· * aux_sym_1372 α) (aux_eq_lem_4940 γ.1)))).mpr
      (aux_lem_264 g1 v), ?_⟩
    let C := fun b => Commute b (aux_sym_1372 a) ∧ ∀ x, t j *ᵥ x = x → Commute b (aux_sym_248 ρ (aux_sym_8218 (α *ᵥ x)))
    have aux_sym_3836 : ∀ {G G' u v : aux_sym_5046 m ℝ} (i : G' * G = 1), G * u = v * G → aux_sym_4629 i u = v := fun i h =>
      (congrArg (· * _) h).trans ((mul_assoc _ _ _).trans ((congrArg _ (mul_eq_one_comm.1 i)).trans (mul_one _)))
    have c0 : ∀ x, aux_sym_4629 aux_sym_7635 (aux_sym_248 ρ (aux_sym_8218 x)) = aux_sym_248 ρ (aux_sym_8218 (α *ᵥ x)) := fun x => aux_sym_3836 aux_sym_7635 (aux_eq_lem_9007 α x ▸ v.2.2 _)
    have c1 : ∀ b, C b → Commute b (aux_sym_4629 aux_sym_7635 (aux_sym_1372 (e j))) := fun b k => by
      obtain ⟨b, rfl⟩ : ∃ b', aux_sym_4629 aux_sym_7635 b' = b := ⟨A⁻¹ * (b * A), aux_sym_3836 aux_sym_7635 (by rw [← mul_assoc, aux_sym_4725, one_mul])⟩
      have aux_sym_9412 : Function.Injective (aux_sym_4629 aux_sym_7635) := fun x y h => (IsUnit.of_mul_eq_one _ aux_sym_4725).mul_left_cancel
        ((IsUnit.of_mul_eq_one _ aux_sym_7635).mul_right_cancel h)
      refine Commute.map (mem_of_submodule_lem_122 (W := LinearMap.eqLocus (.mulRight ℝ (aux_sym_1372 (e j))) (.mulLeft ℝ (aux_sym_1372 (e j)))) (S := (fun b => (b, b)) ''
        insert a ((fun x => ∑ k, x k • ρ k) '' {x | t j *ᵥ x = x})) (fun c h => Commute.map (R.aux_sym_5619 j c (h _ ⟨_, .inl rfl, rfl⟩)
          fun x u => h _ ⟨_, .inr ⟨x, u, rfl⟩, rfl⟩) aux_sym_8297) (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨Commute.of_map aux_sym_9412 ?_,
            Set.forall_mem_image.2 fun x u => Commute.of_map aux_sym_9412 ?_⟩))) _
      exacts [(congrArg _ (aux_sym_3836 aux_sym_7635 v.2.1)).mpr k.1, (congrArg _ ((congrArg _ (sum_eq_lem_835 x)).trans (c0 x))).mpr (k.2 x u)]
    have aux_sym_8244 : aux_sym_3395 γ * aux_sym_3395 γ⁻¹ = 1 := (map_mul (Int.castRingHom ℚ).mapMatrix _ _).symm.trans (by rw [γ.mul_inv, map_one])
    have a1 := aux_decl_695 u1
    have := aux_sym_2757 aux_sym_7502 (aux_sym_4629 aux_sym_7167) g2 aux_sym_3759 aux_sym_5404 ((map_mul (aux_sym_4629 aux_sym_7635) _ _).symm.trans (congrArg _ ((map_mul aux_sym_8297 _ _).symm.trans (congrArg _ e1))))
      fun k => c1 _ (by
        induction k with
        | zero => exact ⟨(congrArg _ (aux_sym_3836 aux_sym_7635 v.2.1)).mp (aux_sym_10896.map (aux_sym_4629 aux_sym_7635)), fun x u => (congrArg _ ((congrArg _ (sum_eq_lem_835 x)).trans (c0 x))).mp
            ((Commute.map ((aux_sym_7858 x).1 u).symm aux_sym_8297).map (aux_sym_4629 aux_sym_7635))⟩
        | succ k ih =>
          rw [pow_succ']
          refine ⟨(congrArg _ (aux_sym_3836 aux_sym_7167 g1.2.1)).mp (ih.1.map (aux_sym_4629 aux_sym_7167)), fun x u => (congrArg _ (aux_sym_3836 aux_sym_7167 ((g1.2.2 _).trans ?_))).mp
            ((ih.2 ((α⁻¹ * aux_sym_3395 γ⁻¹ * α) *ᵥ x) ?_).map (aux_sym_4629 aux_sym_7167))⟩
          · rw [← aux_eq_lem_4940, aux_eq_lem_9007, mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, mul_assoc _ α, a1, mul_one]
            exact congrArg (fun b => aux_sym_248 ρ (aux_sym_8218 (b *ᵥ x)) * G) ((congrArg (· * α) aux_sym_8244).trans (one_mul α))
          · have := congrArg (α⁻¹ * aux_sym_3395 γ⁻¹ * · * aux_sym_3395 γ⁻¹ * α) h
            simp only [mul_assoc, ← mul_assoc (aux_sym_3395 γ⁻¹) (aux_sym_3395 γ), ← mul_assoc (aux_sym_3395 γ) (aux_sym_3395 γ⁻¹), ← mul_assoc α⁻¹ α, aux_sym_8244, mul_eq_one_comm.1 aux_sym_8244,
              mul_eq_one_comm.1 a1, one_mul, mul_one] at this
            simp only [mulVec_mulVec, mul_assoc, this]
            simp only [← mulVec_mulVec, u])
    rw [mul_assoc G, ← aux_sym_6595, aux_sym_755, ← mul_assoc _ G]
    exact (congrArg (· * G * A) this.symm).trans (congrArg (· * A) ((mul_assoc _ _ _).trans ((congrArg _ aux_sym_7167).trans (mul_one _))) |>.trans
      (mul_assoc _ _ _))
  obtain ⟨G, g1, g2⟩ := lv γ u
  obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := aux_lem_29857 p g1
  have aux_sym_5471 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have cm : ∀ {b c : aux_sym_5046 m ℚ}, Commute (aux_sym_1372 b) (aux_sym_1372 c) → b * c = c * b := Commute.of_map aux_injective_lem_332
  obtain ⟨κ, ⟨A, hA⟩, aux_sym_5270, aux_sym_5336, aux_sym_5555⟩ := aux_lem_356 aux_sym_5471 (Nat.pos_of_ne_zero fun z => a0 (Matrix.ext fun i => (Fin.cast z i).elim0)) W i aux_sym_4350 g1.2.1 aux_sym_725
    (fun b u => ⟨(Subring.mem_centralizer_iff.1 (aux_sym_7336 (R := Subring.centralizer {aux_sym_1372 a}) (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩) _ rfl
      exacts [Commute.one_right _, rfl, (aux_lem_7826 p _).symm.smul_right _]) u) _ rfl).symm, aux_sym_7502 b u,
        let ⟨b', u', h⟩ := g2 b u; h ▸ add_mem (aux_sym_7502 b u) (nsmul_mem (aux_sym_7502 b' u') 3)⟩) (by
      rintro _ ⟨Z, rfl⟩ h n
      rw [← aux_eq_lem_4940] at h n ⊢
      exact (aux_sym_4696 p.cm.2.2.2.1 (R.aux_sym_947 _ (cm (h _ (.refl _)).symm) fun k => cm (h _ (aux_eq_lem_2489 (ρ := ρ) k ▸ aux_lem_7826 p _)).symm)
        fun z => n (z ▸ map_zero aux_sym_8297)).map aux_sym_8297) fun u v h => by
      have st : ∀ s, a * s = s * a → ∀ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (aux_sym_7755 v)),
          s *ᵥ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (aux_sym_7755 v)) := by
        rintro s k _ ⟨b, m, rfl⟩
        exact ⟨s * b, (Subalgebra.centralizer ℚ {a}).mul_mem (fun _ z => z ▸ k) m, (mulVec_mulVec (aux_sym_7755 v) s b).symm⟩
      refine (aux_sym_6381 p aux_sym_6886 R.aux_sym_947 _ (st a rfl) fun k => st _ (p.lie k k).2.2).symm.imp (fun z => ?_) fun z => funext fun i => ?_
      · obtain ⟨b, m, e⟩ := z.ge (Submodule.mem_top (x := aux_sym_7755 u))
        have := h (aux_sym_1372 b) (Commute.map (m a rfl).symm aux_sym_8297)
        rw [show (fun i => (v i : ℝ)) = aux_sym_8218 (aux_sym_7755 v) from funext fun _ => (Rat.cast_intCast _).symm, aux_eq_lem_9007, show b *ᵥ aux_sym_7755 v = aux_sym_7755 u from e,
          show aux_sym_8218 (aux_sym_7755 u) = fun i => (u i : ℝ) from funext fun _ => Rat.cast_intCast _, dotProduct_self_eq_zero] at this
        exact funext fun i => Int.cast_eq_zero.1 (congrFun this i)
      · exact Int.cast_eq_zero.1 (congrFun (z.le ⟨1, (Subalgebra.centralizer ℚ {a}).one_mem, one_mulVec _⟩ : aux_sym_7755 v = 0) i)
  have a1 : aux_sym_7836.aux_sym_3395 A * a = a * aux_sym_7836.aux_sym_3395 A := cm (by rw [aux_eq_lem_4940, hA]; exact Commute.mul_left g1.2.1 (aux_sym_5336 _ (.refl _)).symm)
  have a2 : ∀ x, aux_sym_1372 (aux_sym_7836.aux_sym_3395 A) * aux_sym_248 ρ x = aux_sym_248 ρ (aux_sym_833 γ.1 *ᵥ x) * aux_sym_1372 (aux_sym_7836.aux_sym_3395 A) := fun x => by
    rw [aux_eq_lem_4940, hA, mul_assoc, ← (aux_sym_5336 _ (aux_lem_7826 p x)).eq, ← mul_assoc, g1.2.2, mul_assoc]
  refine ⟨A, fun z => ?_, Rat.cast_le (K := ℝ).1 ?_, a1, a2⟩
  · obtain ⟨v, v0, v1⟩ := (exists_mulVec_eq_zero_iff (M := aux_sym_7836.aux_sym_3395 A)).2 ((Int.cast_det A).symm.trans (Int.cast_eq_zero.2 z))
    have st : ∀ s s', aux_sym_7836.aux_sym_3395 A * s = s' * aux_sym_7836.aux_sym_3395 A → ∀ x ∈ LinearMap.ker (aux_sym_7836.aux_sym_3395 A).mulVecLin, s *ᵥ x ∈ LinearMap.ker (aux_sym_7836.aux_sym_3395 A).mulVecLin :=
      fun s s' k x (m : _ *ᵥ x = 0) => (mulVec_mulVec x _ s).trans (by rw [k, ← mulVec_mulVec, m, mulVec_zero])
    refine (aux_sym_6381 p aux_sym_6886 R.aux_sym_947 _ (st a a a1) fun k => st _ (∑ l, (aux_sym_3395 γ *ᵥ Pi.single k 1) l • ρ l) (aux_injective_lem_332 ?_)).elim (fun z => v0 (z.le v1))
      fun z => aux_sym_5270 ((IsUnit.of_mul_eq_one _ aux_sym_4350).mul_right_eq_zero.1 ?_)
    · rw [map_mul, map_mul, ← aux_eq_lem_6269, ← aux_eq_lem_6269, ← aux_eq_lem_6269, sum_eq_lem_835, ← aux_eq_lem_2489, a2, ← aux_eq_lem_9007, show aux_sym_1372 (aux_sym_3395 γ) = aux_sym_833 γ.1 from aux_eq_lem_4940 _,
        show aux_sym_8218 (Pi.single k 1) = Pi.single k 1 from funext fun i => by by_cases h : i = k <;> simp [aux_sym_8218, h]]
    · rw [← hA, ← aux_eq_lem_4940, toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z), aux_eq_lem_6269, map_zero]
  have aux_sym_5959 : aux_sym_1372 ψ * aux_sym_1372 ψ⁻¹ = 1 := (map_mul aux_sym_8297 _ _).symm.trans (by rw [mul_nonsing_inv _ p.cm.2.1.isUnit, map_one])
  have aux_sym_6145 := L.exp_eq_lem_88 ((Real.pi / 2) • aux_sym_3313 ρ z x)
  have := (trace_le_lem_2 (y := exp (-((Real.pi / 2) • aux_sym_3313 ρ z x)) * (aux_sym_1372 ψ⁻¹ * (κᵀ * aux_sym_1372 ψ)) * aux_sym_10634 ρ z x) i (by
    simp only [← aux_sym_1855, ← mul_assoc, mul_assoc (aux_sym_1372 ψ) _ (exp _), aux_sym_6145, aux_sym_5959, mul_one, one_mul]) aux_sym_5471 aux_sym_5555).trans
      (aux_sym_5684 aux_sym_5471 (by omega : _ ≤ 8 * c + 8 * m + (m * m + 2)))
  rw [mul_assoc, (aux_sym_5336 _ (aux_lem_6290 p (.refl _) (aux_lem_7826 p x).symm).symm).eq, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, aux_sym_6145, one_mul,
    ← g1.1] at this
  rw [show ∀ b : aux_sym_5046 m ℚ, (b.trace : ℝ) = (aux_sym_8297 b).trace from fun b => by simp [aux_sym_8297, trace], map_mul, map_mul, map_mul, aux_eq_lem_8090, ← aux_eq_lem_6269 (aux_sym_7836.aux_sym_3395 A),
    aux_eq_lem_4940, hA]
  simpa only [transpose_mul, mul_assoc, aux_eq_lem_6269, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] using this
end aux_sym_6671.aux_sym_6529.AuxStruct26
