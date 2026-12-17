import Proofs.NumberField.NumberFieldMatrixFinrank7
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldLe2

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs2637

open AuxNs2092.K AuxNs1944 AuxNs372 aux_sym_2950.T aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Filter Topology AuxNs4304

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem eq_of_matrix_complex_lem_215 (Ω : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_9092 (Fin g)) :
    AuxNs2092.K.aux_sym_5201 Ω (aux_sym_152 b) = Dual.aux_sym_5201 Ω (Sum.elim b.1 b.2) := by
  rw [Dual.aux_sym_5201, fromCols_mulVec, one_mulVec, AuxNs2092.K.aux_sym_5201]
  congr 2 <;> exact funext fun i => by simp [re, aux_sym_822]

theorem aux_mem_lem_2789 {a : V (Fin g)} (h : a ∈ aux_sym_5109 g) : AuxNs2092.K.aux_sym_5201 Ω a ∈ auxDef_170 Ω := by
  obtain ⟨l, rfl⟩ := aux_iff_lem_303.1 h
  exact ⟨Sum.elim l.1 l.2, (complex_eq_of_matrix_lem_102 Ω (Sum.elim l.1 l.2)).symm⟩

theorem aux_eq_lem_4191 {M : ℕ} (b : aux_sym_6119 (Fin g) M) : ∃ r : ℚ, complexDef_561 b = ex r :=
  ⟨∑ i, ((b.1 i : ℕ) : ℚ) / M * (((b.2 i : ℕ) : ℚ) / M), by
    simp [complexDef_561, aux_sym_283, aux_sym_822, dotProduct]⟩

theorem complex_ne_zero_lem_6 (s : aux_sym_4990 Ω) (z : Fin g → ℂ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b : aux_sym_6119 (Fin g) 4,
    aux_sym_3667 4 Ω ((4 : ℂ) • z) b = κ * (complexDef_561 b * aux_sym_7047 4 Ω z b) := by
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, d₀, hd⟩ := complex_ne_zero_lem_57 (M := 4) s ((4 : ℝ) • a)
  refine ⟨d * ex (4 ^ 2 * (aux_sym_822 a.1 ⬝ᵥ AuxNs2092.K.aux_sym_5201 Ω a)), mul_ne_zero d₀ (aux_sym_6445.aux_ne_zero_lem_866 _), fun b => ?_⟩
  have v := congrFun (s.aux_eq_lem_3278 4 a) b
  simp only [AuxNs2092.K.aux_sym_317, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at v
  rw [hP, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← complex_eq_lem_304, hd, aux_eq_lem_13289 s, v]
  push_cast
  ring

theorem of_ring_hom_complex_lem_6 {e : aux_sym_4014 →+* ℂ} {c : ℂ} {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 (Fin g) → aux_sym_4014} (aux_sym_5355 : aux_sym_6412 e Ω c E θ) {σ : RingAut ℂ}
    (h : ∀ x, σ (e x) = e x) (a : aux_sym_9092 (Fin g)) : complexDef_472 (aux_sym_7047 4 Ω) σ (AuxNs2092.K.aux_sym_5201 Ω (aux_sym_152 a)) (AuxNs2092.K.aux_sym_5201 Ω (aux_sym_152 a)) := by
  have c₀ : c ≠ 0 := (aux_ne_zero_lem_413 aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  have val (b) : aux_sym_317 4 Ω (aux_sym_152 a) b = c * e (aux_sym_10744 4 E θ a b) := by
    rw [← aux_sym_4814.aux_eq_lem_11672, aux_sym_1701.aux_sym_10744, aux_sym_1701.aux_sym_10744, map_mul, aux_sym_5355.ex, aux_sym_5355.aux_sym_5344, mul_left_comm]
  refine of_complex_lem_206 aux_sym_5355.sg (d := σ c / c) fun b => ?_
  rw [val, map_mul, h]
  field_simp

theorem of_complex_lem_374 (s : aux_sym_4990 Ω) {σ : RingAut ℂ} {z w w' : Fin g → ℂ} (h : complexDef_472 (aux_sym_7047 4 Ω) σ z w)
    (hw : w - w' ∈ auxDef_170 Ω) : complexDef_472 (aux_sym_7047 4 Ω) σ z w' := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨c, hc⟩ := ((aux_lem_1779 s (by decide) four_ne_zero).fibre w w').2 hw
  exact ⟨d * c, by rw [hd, hc, mul_smul]⟩

end aux_sym_5167.aux_sym_6953.Dual.AuxNs2637

namespace aux_sym_5167.aux_sym_6953.Dual

open AuxNs2092.K AuxNs1944 AuxNs372 aux_sym_2950.T aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Filter Topology AuxNs4304 AuxNs2637 AlgebraicGeometry

theorem aux_lem_2452 : AuxNs2637 := by
  intro _ K M _ A ε g X π aux_sym_8675
  obtain ⟨j, t, hπ⟩ := aux_sym_8675.aux_sym_5420
  obtain ⟨U, aux_sym_7758, u', N, hx, hN, h_step_47659⟩ := t.exp
  have s := t.sg
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  let u : (Fin g → ℂ) →+ A.aux_decl_252 ((algebraMap aux_sym_7787 ℂ).comp (algebraMap K aux_sym_7787)) :=
    u'.comp N.mulVecLin.toAddMonoidHom
  have hu (a) : j a = u (P a) := by rw [hP]; exact h_step_47659 a
  have h_step_32599 (z) : u z = j (P.symm z) := by rw [hu, P.apply_symm_apply]
  obtain ⟨m, m₀, hm⟩ := t.ker.2
  let B : AuxNs4256 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have inj := AuxNs372.injective_of_ring_hom_lem_3 B (i := algebraMap K aux_sym_4014) (algebraMap aux_sym_7787 ℂ) rfl
  refine ⟨m, u, Nat.pos_of_ne_zero m₀, ⟨fun z hz => ?_, ?_, fun O ⟨v⟩ => ?_, fun σ h z => ?_⟩, fun b => ?_⟩
  · rw [h_step_32599] at hz
    obtain ⟨l, hl⟩ := aux_iff_lem_303.1 (t.ker.1 hz)
    refine ⟨Sum.elim l.1 l.2, ?_⟩
    rw [← P.apply_symm_apply z, hl, hP]
    refine (complex_eq_of_matrix_lem_102 X.Ω (Sum.elim l.1 l.2)).trans ?_
    simp [Dual.aux_sym_5201]
  · rintro z ⟨n, rfl⟩
    have e : P.symm (Dual.aux_sym_5201 X.Ω fun j => (m : ℚ) * n j) = m • aux_sym_5846 (n ∘ Sum.inl, n ∘ Sum.inr) :=
      P.injective (by
        rw [P.apply_symm_apply, map_nsmul, hP, complex_eq_of_matrix_lem_102, Dual.aux_sym_5201, ← Nat.cast_smul_eq_nsmul ℂ, ← mulVec_smul]
        congr 1
        funext i
        simp)
    rw [h_step_32599, e]
    exact hm _ (aux_iff_lem_303.2 ⟨_, rfl⟩)
  · have hx' : AuxNs6036.complex_deriv_aux (A := A) aux_sym_7758 u' := ⟨hx.1, hx.2, hx.3, hx.4⟩
    let T := (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).toContinuousLinearEquiv
    have op : IsOpen {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := (hx'.aux_sym_4241 O 0).1
    have de : Dense {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := fun w =>
      mem_closure_iff_frequently.2 (frequently_nhds_le_of_ring_hom_lem hx' ⟨v.1, v.2⟩ w)
    exact residual_of_dense_open (op.preimage T.continuous) (de.preimage T.isOpenMap)
  · let τ : RingAut ℂ := σ.toRingEquiv
    have h₁ : ∀ x : aux_sym_4014, τ (algebraMap aux_sym_7787 ℂ x) = algebraMap aux_sym_7787 ℂ x := fun x => σ.commutes x
    have hσ : ∀ x ∈ K, τ (algebraMap aux_sym_7787 ℂ x) = algebraMap aux_sym_7787 ℂ x := fun x _ => h₁ x
    have aux_sym_6437 (n : ℕ) (a a' : V (Fin g)) (n₀ : n ≠ 0) (q : j (n • a) = 0) (p : aux_sym_4629 B hσ (j a) = j a') :
        complexDef_472 (aux_sym_7047 4 X.Ω) τ (AuxNs2092.K.aux_sym_5201 X.Ω a) (AuxNs2092.K.aux_sym_5201 X.Ω a') := by
      rw [eq_of_complex_lem_981 h₁ (isOfFinAddOrder_iff_nsmul_eq_zero.2
        ⟨n, Nat.pos_of_ne_zero n₀, by rw [← map_nsmul]; exact q⟩)] at p
      obtain ⟨a₀, rfl⟩ := AuxNs4764.aux_eq_lem_13947 ((aux_iff_lem_303.1 (t.ker.1 q)).elim fun l q' =>
        ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n _).trans q'⟩)
      refine of_complex_lem_374 s (of_ring_hom_complex_lem_6 X.aux_sym_5355 h₁ a₀) ?_
      rw [← hP, ← map_sub, hP]
      exact aux_mem_lem_2789 (t.ker.1 (by rw [AddMonoidHom.mem_ker, map_sub, p, sub_self]))
    obtain ⟨a', ha'⟩ := t.aux_sym_1139 (aux_sym_4629 B hσ (j (P.symm z)))
    refine ⟨P a', ?_, ?_⟩
    · rw [← hu, ha', h_step_32599]
      rfl
    · have aux_sym_3823 := aux_lem_31043 (hσ := hσ) t aux_sym_6437 ha'.symm
      rw [← hP, P.apply_symm_apply] at aux_sym_3823
      obtain ⟨d, hd⟩ := aux_sym_3823
      obtain ⟨κ, aux_sym_6518, hκ⟩ := complex_ne_zero_lem_6 s z
      obtain ⟨κ', h_step_21933, hκ'⟩ := complex_ne_zero_lem_6 s (P a')
      refine ⟨τ κ * d / κ', funext fun b => ?_⟩
      obtain ⟨r, hr⟩ := aux_eq_lem_4191 b
      have fix : τ (complexDef_561 b) = complexDef_561 b := by rw [hr, ← X.aux_sym_5355.ex, h₁]
      have hb := congrFun hd b
      simp only [Pi.smul_apply, smul_eq_mul] at hb ⊢
      change τ (aux_sym_3667 4 X.Ω ((4 : ℂ) • z) b) = _
      rw [hκ, hκ', map_mul, map_mul, fix, hb]
      field_simp
  · rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← eq_of_matrix_complex_lem_215, ← hP, ← hu, ← hπ]
    exact ⟨fun k => inj (k.trans (map_zero _).symm), fun k => by rw [k]; exact map_zero _⟩

end aux_sym_5167.aux_sym_6953.Dual
