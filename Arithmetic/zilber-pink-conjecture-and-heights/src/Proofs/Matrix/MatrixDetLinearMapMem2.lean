import Proofs.Polynomial.PolyMatrixDetEq56
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq7
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (aux_sym_10576)
open Lie (AuxNs120)
open E.AuxNs2752 (aux_decl_138 aux_sym_3892 aux_eq_lem_2242 aux_eq_lem_2951)
open IsUltrametricDist
variable {n : ℕ} {L : MatrixSumStruct n}

theorem aux_sym_3679 (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : auxDef_10840) (hk : (aux_sym_9261 L ℚ).det ≠ 0) {F : Type} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [CharZero F] {g : aux_sym_5046 n F} (a : AuxNs120 L g) {r : ℝ} (aux_sym_6612 : 0 ≤ r) (hr : ∀ l : ℕ, (l + 1).Prime → r ^ l < ‖(l + 1 : F)‖)
    (h : ∀ i j, ‖(g - 1) i j‖ ≤ r) : g ∈ U L F := by
  have r1 : r < 1 := ((pow_one r).symm.trans_lt (hr 1 Nat.prime_two)).trans_le (by
    rw [← Nat.cast_succ]; exact norm_natCast_le_one F _)
  have n1 : ∀ u : F, ‖u - 1‖ ≤ r → ‖u‖ = 1 := fun u e => by
    have := norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by rw [norm_one]; exact (e.trans_lt r1).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (e.trans r1.le)] at this
  let Γ : Subgroup Fˣ :=
    { carrier := {u | ‖u.1 - 1‖ ≤ r}
      one_mem' := by simpa using aux_sym_6612
      mul_mem' := fun {u v} a b => by
        rw [Set.mem_setOf_eq, Units.val_mul, show u.1 * v.1 - 1 = u.1 * (v.1 - 1) + (u.1 - 1) by ring]
        exact (norm_add_le_max _ _).trans (max_le (by rw [norm_mul, n1 _ a, one_mul]; exact b) a)
      inv_mem' := fun {u} a => by
        rw [Set.mem_setOf_eq, ← one_mul ‖_‖, ← n1 _ a, ← norm_mul, mul_sub, Units.mul_inv, mul_one, norm_sub_rev]
        exact a }
  haveI : IsMulTorsionFree Γ := .of_not_isOfFinOrder fun b aux_sym_8407 aux_sym_6691 => by
    obtain ⟨l, l1, aux_sym_1247⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 aux_sym_8407)
    have o := IsPrimitiveRoot.orderOf (b ^ (orderOf b / l))
    rw [orderOf_pow_orderOf_div aux_sym_6691.orderOf_pos.ne' aux_sym_1247] at o
    generalize b ^ (orderOf b / l) = c at o
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero l1.ne_zero
    refine (hr l l1).not_ge ?_
    rw [← (o.map_of_injective (f := (Units.coeHom F).comp Γ.subtype)
      (Units.val_injective.comp Subtype.val_injective)).prod_one_sub_pow_eq_order, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => r) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans_eq (by simp)
    rw [← map_pow, norm_sub_rev]
    exact (c ^ (i + 1)).2
  obtain ⟨s, e, -, -, s1, s2, -, e1, rfl, e2, -⟩ := aux_sym_9735 n L F hk g a
  refine mul_mem (aux_decl_202 aux_sym_3150 hk s1.2 s2.iSup_eigenspace_eq_top Γ fun μ ⟨v, o, c⟩ => ?_) (exp_mem_lem_26 e1)
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => ad L F e ^ k *ᵥ v = 0)
    (by rwa [pow_zero, one_mulVec]) (e1.imp fun k z => by rw [z, zero_mulVec])
  have c' : s *ᵥ ad L F e ^ k *ᵥ v = μ • ad L F e ^ k *ᵥ v := by
    rw [mulVec_mulVec, eq_of_matrix_lem_935 ((s1.2 e).trans (by rw [e2])), ← mulVec_mulVec, c, mulVec_smul]
  rw [pow_succ', ← mulVec_mulVec] at aux_sym_5555
  generalize ad L F e ^ k *ᵥ v = w at aux_sym_5336 aux_sym_5555 c'
  have t := exp_eq_of_matrix_lem_4 (A := (0 : aux_sym_5046 1 F)) (W := replicateCol (Fin 1) w) .zero e1 (by
    rw [Matrix.mul_zero, ← replicateCol_mulVec, aux_sym_5555, replicateCol_zero])
  rw [exp_zero, Matrix.mul_one, ← replicateCol_mulVec, replicateCol_inj] at t
  obtain ⟨j, hj⟩ := Function.ne_iff.1 aux_sym_5336
  haveI : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  have b : ‖∑ j, (s * exp (ad L F e) - 1) i j * w j‖ ≤ r * ‖w i‖ := norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i j) (hi j) (norm_nonneg _) aux_sym_6612)
  replace b : ‖((s * exp (ad L F e) - 1) *ᵥ w) i‖ ≤ r * ‖w i‖ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← t, c', one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, norm_mul] at b
  have b' := le_of_mul_le_mul_right b ((norm_pos_iff.2 hj).trans_le (hi j))
  exact ⟨⟨.mk0 μ (norm_ne_zero_iff.1 ((n1 _ b').trans_ne one_ne_zero)), b'⟩, rfl⟩

theorem aux_mem_lem_706 {D : AuxStruct54} (aux_sym_6833 : E.AuxStruct65 D) {α : aux_sym_5046 D.n ℚ} {h_step_565 : aux_sym_5046 D.n ℂ} (k : ∀ x, ∀ y ∈ D.X, D.aux_sym_905 y *ᵥ h_step_565 *ᵥ x = 0)
    (h : h_step_565 ∈ aux_decl_138 D.L ℂ ∧ h_step_565 * h_step_565 = h_step_565 ∧ ∃ u ∈ U D.L ℂ, (1 - h_step_565) * AuxNs6498.aux_decl_38 α = (1 - h_step_565) * u) : AuxNs6498.aux_decl_38 α ∈ U D.L ℂ := by
  obtain ⟨η, m, aux_sym_6281⟩ := (InvImage.wf (fun η : aux_sym_5046 D.n ℂ => LinearMap.range η.mulVecLin) wellFounded_lt).has_min
    {η | η ∈ aux_decl_138 D.L ℂ ∧ η * η = η ∧ ∃ u ∈ U D.L ℂ, (1 - η) * AuxNs6498.aux_decl_38 α = (1 - η) * u} ⟨h_step_565, h⟩
  obtain ⟨c, i, u, u1, aux_sym_8753⟩ := m
  have le : ∀ η', (η' ∈ aux_decl_138 D.L ℂ ∧ η' * η' = η' ∧ ∃ u ∈ U D.L ℂ, (1 - η') * AuxNs6498.aux_decl_38 α = (1 - η') * u) → η' * η = η := by
    rintro η' ⟨c', i', v, v1, v2⟩
    have cm := aux_eq_lem_2951 D.mem c c'
    obtain ⟨u', a1, a2, a3⟩ := aux_eq_lem_10072 (sub_mem (one_mem _) c) (by rw [sub_mul, one_mul, mul_sub, mul_one, i, sub_self, sub_zero]) u1
    obtain ⟨v', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_eq_lem_10072 c i v1
    rw [sub_sub_cancel] at a3
    have e := (LinearMap.range_comp_le_range η'.mulVecLin η.mulVecLin).eq_of_not_lt (mulVecLin_mul η η' ▸ aux_sym_6281 (η * η')
      ⟨mul_mem c c', by rw [mul_assoc, ← mul_assoc η', ← cm, mul_assoc, i', ← mul_assoc, i], _, mul_mem a1 aux_sym_8407, by
        have t := aux_eq_lem_3102 (sub_mem (one_mem _) c) u1
        linear_combination (norm := noncomm_ring) aux_sym_8753 - a2 * v' - t * v' - u * aux_sym_5404 + t + η * v2 - (1 - η') * a3 * v' - (1 - η') * aux_sym_6691
          + cm * (u' * v' - v)⟩)
    refine ext_iff_mulVec.2 fun x => ?_
    obtain ⟨y, hy⟩ := e.ge ⟨x, rfl⟩
    rw [← mulVec_mulVec, show η *ᵥ x = η *ᵥ η' *ᵥ y from hy.symm, mulVec_mulVec _ η, cm, mulVec_mulVec, ← mul_assoc, i']
  have aux_sym_4629 : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix η ∈ aux_decl_138 D.L ℂ ∧ σ.mapMatrix η * η = η := fun σ => by
    have c' : σ.mapMatrix η ∈ aux_decl_138 D.L ℂ := aux_sym_3892.2 fun x => by
      rw [show ad D.L ℂ x = σ.mapMatrix (ad D.L ℂ (σ.symm ∘ x)) from ((aux_eq_lem_10227 σ.toRingHom _).trans (congrArg _
        (funext fun i => σ.apply_symm_apply _))).symm, ← map_mul, ← map_mul, aux_sym_3892.1 c]
    refine ⟨c', le _ ⟨c', by rw [← map_mul, i], σ.mapMatrix u, mem_of_ring_hom_lem_28 σ.toRingHom u1, ?_⟩⟩
    rw [← map_one σ.mapMatrix, ← map_sub, ← map_mul, ← aux_sym_8753, map_mul]
    exact congrArg _ (Matrix.ext fun _ _ => (map_ratCast σ _).symm)
  choose a ha using fun j i => aux_sym_2962.AuxNs5446.eq_of_complex_lem_251 (aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728) (c := η i j) fun σ => by
    have := congrArg σ.mapMatrix (aux_sym_4629 σ.symm).2
    rw [map_mul, ← RingEquiv.mapMatrix_symm, RingEquiv.apply_symm_apply, aux_eq_lem_2951 D.mem c (aux_sym_4629 σ).1, (aux_sym_4629 σ).2] at this
    exact (congrFun₂ this i j).symm
  have z : η = 0 := Matrix.ext fun i j => by
    have e : η *ᵥ Pi.single j 1 = aux_sym_135 (aux_sym_8218 (a j)) := funext fun i => by simp [aux_sym_135, aux_sym_8218, ha]
    rw [← ha, aux_sym_6833 (a j) fun y m => funext fun i => Complex.ofReal_eq_zero.1 (by
      have := k (η *ᵥ Pi.single j 1) y m
      rw [mulVec_mulVec _ h_step_565, le _ h, e, AuxStruct54.aux_sym_905, aux_sym_6671.L.complex_eq_lem_106, ← aux_sym_6671.L.eq_of_matrix_lem_759] at this
      exact congrFun this i)]
    exact Rat.cast_zero
  rw [z, sub_zero, one_mul, one_mul] at aux_sym_8753
  exact aux_sym_8753 ▸ u1

theorem aux_sym_3546 : auxDef_8555 := fun rel aut n l H σ => by
  obtain ⟨c, -, rel⟩ := rel n l H σ
  obtain ⟨c', -, aut⟩ := aut n l H σ
  have ok : ∀ c, aux_sym_5566.AuxNs149 c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  obtain ⟨r1, r2, aux_sym_1252⟩ := rel ⊤ ℂ ⊤ (ok c)
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  let A : Subgroup (aux_sym_5046 n ℂ)ˣ := ⟨⟨⟨{g | aux_sym_10576 H.L g.1}, aux_sym_10576.mul⟩, aux_sym_5566.aux_lem_25729⟩, fun {g} h => aux_sym_10576.aux_decl_130 h g.mul_inv⟩
  let φ : A →* aux_sym_5046 n ℂ := (Units.coeHom _).comp A.subtype
  have aux_sym_9412 : Function.Injective φ := Units.val_injective.comp Subtype.val_injective
  have aux_sym_4565 : ∀ g, AuxNs120 H.L g → ∃ a, φ a = g := fun g h => ⟨⟨h.1.unit, h.2⟩, rfl⟩
  have aux_sym_1850 : ∀ a, (φ a)⁻¹ = φ a⁻¹ := fun a => (coe_units_inv a.1).symm
  let B : Subgroup A := ⟨(aux_sym_5566.G H ⊤ ⊤).comap φ, fun {a} h => let ⟨_, m, e⟩ := (r2 _ h).2.2
    show φ a⁻¹ ∈ aux_sym_5566.G H ⊤ ⊤ by rw [← aux_sym_1850, inv_eq_right_inv e]; exact m⟩
  choose δ d1 k aux_sym_5336 aux_sym_5555 using fun a : A => ((aut ℂ (ok c') (φ a)).1 ⟨a.1.isUnit, a.2⟩).exists
  rw [r1] at aux_sym_5336
  haveI : Finite (A ⧸ B) := .of_injective (fun x => (⟨δ x.out, d1 _⟩ : 𝒟)) fun x y e => by
    rw [← x.out_eq', ← y.out_eq']
    obtain ⟨k', m, i⟩ := (r2 _ (aux_sym_5336 x.out)).2.2
    suffices z : φ (x.out⁻¹ * y.out) = k' * k y.out from QuotientGroup.eq.2 (show φ _ ∈ aux_sym_5566.G H ⊤ ⊤ by
      rw [z]; exact mul_mem m (aux_sym_5336 y.out))
    refine x.out.1.isUnit.mul_left_cancel (smul_right_injective _ (Nat.cast_ne_zero.2 c'.factorial_ne_zero : (_ : ℂ) ≠ 0) ?_)
    show _ • (φ _ * _) = _ • (φ _ * _)
    rw [← map_mul, mul_inv_cancel_left, ← smul_mul_assoc, aux_sym_5555, aux_sym_5555, mul_assoc, ← mul_assoc (k _), i, one_mul,
      show δ x.out = δ y.out from congrArg Subtype.val e]
  haveI : B.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have aux_sym_3759 : B.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have aux_sym_9569 : ∀ h ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), h ^ B.normalCore.index ∈ B.normalCore.toSubmonoid.map φ := fun h m =>
    let ⟨a, e⟩ := aux_sym_4565 h (r2 h m).1; ⟨_, B.normalCore.pow_index_mem a, e ▸ map_pow φ a _⟩
  have le : aux_sym_5566.G H ⊤ (⊤ : Subring ℂ) ≤ B.normalCore.toSubmonoid.map φ := by
    generalize B.normalCore.index = N at aux_sym_3759 aux_sym_9569
    refine sup_le (Submonoid.closure_le.2 ?_) (Submonoid.closure_le.2 ?_)
    · rintro _ ⟨ν, z, -, -, rfl⟩
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq z.1 (Nat.pos_of_ne_zero aux_sym_3759)
      obtain ⟨r, rfl⟩ : IsUnit r := (ne_zero_pow aux_sym_3759 (hr.trans_ne z.ne_zero)).isUnit
      obtain rfl : r ^ N = z := Units.ext hr
      exact Set.mem_of_eq_of_mem (map_pow (⟨⟨H.aux_sym_9569 ν, aux_sym_5566.aux_lem_29525 ν⟩, fun a b => (aux_sym_5566.aux_sym_611 ν a b).symm⟩ : ℂˣ →* _) r N)
        (aux_sym_9569 _ (Submonoid.mem_sup_left (Submonoid.subset_closure ⟨ν, r, trivial, trivial, rfl⟩)))
    · rintro _ ⟨i, o, -, a, -, rfl⟩
      have e : ∀ (b : ℂ) (k : ℕ), aux_sym_5566.x H i (k * b) = aux_sym_5566.x H i b ^ k := fun b k => by
        induction k with
        | zero => rw [Nat.cast_zero, zero_mul, aux_sym_5566.aux_eq_lem_213, pow_zero]
        | succ k ih => rw [pow_succ, ← ih, (aux_sym_1252 i o).1, Nat.cast_succ, add_one_mul]
      rw [← mul_div_cancel₀ a (Nat.cast_ne_zero.2 aux_sym_3759), e]
      exact aux_sym_9569 _ (Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, o, trivial, _, trivial, rfl⟩))
  haveI nb : B.Normal := ⟨fun a m g => let ⟨_, m', e⟩ := le m; aux_sym_9412 e ▸ m' g⟩
  refine ⟨B.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g h => ?_, Function.extend φ
    (fun a => Finite.equivFin (A ⧸ B) a) fun _ => Finite.equivFin (A ⧸ B) 1, fun g g' h h' e => ?_⟩
  · obtain ⟨a, rfl⟩ := aux_sym_4565 g h
    refine ⟨map_pow φ a _ ▸ B.pow_index_mem a, fun k m => ?_⟩
    obtain ⟨b, rfl⟩ := aux_sym_4565 k (r2 k m).1
    rw [aux_sym_1850, ← map_mul, ← map_mul]
    exact nb.conj_mem b m a
  · obtain ⟨a, rfl⟩ := aux_sym_4565 g h
    obtain ⟨b, rfl⟩ := aux_sym_4565 g' h'
    replace e := (aux_sym_9412.extend_apply _ _ a).symm.trans (e.trans (aux_sym_9412.extend_apply _ _ b))
    rw [aux_sym_1850, ← map_mul]
    exact nb.mem_comm (QuotientGroup.eq.1 (Equiv.injective _ e).symm)

theorem aux_sym_9453 (aux_sym_3546 : aux_sym_10863) {l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} (σ : aux_sym_5566.Std H) : U H.L ℂ ≤ aux_sym_5566.G H ⊤ ⊤ := fun _ =>
  of_exp_lem_21 (P := (· ∈ aux_sym_5566.G H ⊤ ⊤)) (one_mem _) (fun x a => by
    obtain ⟨N, aux_sym_3759, h, -⟩ := aux_sym_3546 n l H σ
    have b : IsNilpotent (ad H.L ℂ ((N : ℂ)⁻¹ • x)) := by rw [aux_sym_6671.L.aux_sym_8511]; exact a.smul _
    have := (h _ (exp_lem_24 b)).1
    rwa [← exp_eq_lem_2 b, aux_sym_6671.L.aux_sym_8511, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 aux_sym_3759.ne')] at this)
    fun _ _ _ _ => mul_mem

end aux_sym_6671.aux_sym_4504.B
