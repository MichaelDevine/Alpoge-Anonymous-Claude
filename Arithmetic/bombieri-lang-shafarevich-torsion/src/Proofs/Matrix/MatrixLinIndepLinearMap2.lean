import Proofs.Matrix.MatrixLinearMapComplexDefs

namespace AuxNs4304

open AuxNs2092.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem lin_indep_complex_lem_7 {ι : Type} (y : ι → V (Fin g))
    (hy : ∀ i j, y i - y j ∈ auxDef_7210 Λ → i = j) :
    LinearIndependent ℂ fun i (l : Λ) => ex (2 * sym (y i) l.1) := by
  let χ : ι → Multiplicative Λ →* ℂ := fun i =>
    { toFun := fun l => ex (2 * sym (y i) l.toAdd.1)
      map_one' := by simp [sym, ex]
      map_mul' := fun l l' => by simp [aux_sym_6445.aux_eq_lem_11325, mul_add, aux_sym_6445.aux_lem_32162] }
  suffices inj : Function.Injective χ from (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp χ inj
  refine fun i j e => hy i j fun l hl => eq_of_complex_lem_481 (r := sym (y i - y j) l) ?_
  have e' : ex (2 * sym (y i) l) = ex (2 * sym (y j) l) := by
    simpa only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using DFunLike.congr_fun e (.ofAdd ⟨l, hl⟩)
  have sum : ((2 * sym (y i - y j) l : ℝ) : ℂ) + 2 * sym (y j) l = 2 * sym (y i) l := by
    rw [sub_eq_add_neg, aux_sym_6445.aux_eq_lem_12285, aux_sym_6445.aux_eq_lem_16444]
    push_cast
    ring
  exact mul_right_cancel₀ (aux_sym_6445.aux_ne_zero_lem_866 _) ((aux_sym_6445.aux_lem_32162 _ _).symm.trans ((congrArg ex sum).trans (e'.trans (one_mul _).symm)))

private noncomputable def aux_decl_9 (g δ : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ V (Fin g) :=
  .mk' (fun l => (δ : ℝ)⁻¹ • aux_sym_5846 l) fun l l' => by rw [aux_sym_6445.aux_lem_8507, smul_add]

private theorem aux_eq_lem_14998 (g δ : ℕ) :
    (nsmulAddMonoidHom (α := (Fin g → ℤ) × (Fin g → ℤ)) δ).range.index = δ ^ (2 * g) := by
  simp [AddSubgroup.index_range_nsmul, two_mul]

private theorem aux_le_lem_9492 (le : Λ ≤ auxDef_3356 g) : auxDef_3356 g ≤ auxDef_7210 Λ := by
  rintro _ ⟨l, rfl⟩ y hy
  obtain ⟨l', rfl⟩ := le hy
  exact ⟨_, aux_sym_6445.aux_eq_lem_5543 l l'⟩

private theorem comap_lem_41 (δ₀ : δ ≠ 0) (le : Λ ≤ auxDef_3356 g) (exponent : ∀ l, δ • aux_sym_5846 l ∈ Λ) :
    (auxDef_3356 g).relIndex (auxDef_7210 Λ) * ((auxDef_7210 Λ).comap (aux_decl_9 g δ)).index = δ ^ (2 * g) := by
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have h₁ : auxDef_7210 Λ ≤ (aux_decl_9 g δ).range := fun y hy => by
    obtain ⟨l, hl⟩ := aux_eq_lem_6472 (x := (δ : ℝ) • y) fun l => (hy _ (exponent l)).elim fun n e => ⟨-n, by
      rw [aux_sym_6445.aux_eq_lem_9227, ← aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_2536, Nat.cast_smul_eq_nsmul, e, Int.cast_neg]⟩
    exact ⟨l, ((eq_inv_smul_iff₀ δ₁).2 hl).symm⟩
  have h₂ : (auxDef_3356 g).comap (aux_decl_9 g δ) = (nsmulAddMonoidHom δ).range := by
    refine AddSubgroup.ext fun m => exists_congr fun l => ((eq_inv_smul_iff₀ δ₁).trans ?_)
    simp only [AddMonoidHom.mk'_apply, nsmulAddMonoidHom_apply, aux_sym_5846, Prod.ext_iff, funext_iff, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_cast
  rw [← aux_eq_lem_14998, ← h₂, ← AddSubgroup.relIndex_mul_index (AddSubgroup.comap_mono (aux_le_lem_9492 le)),
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self h₁]

theorem card_le_of_lin_indep_complex_lem (h : aux_sym_4990 Ω) (hN : Even N) (N₀ : N ≠ 0) (q₀ : q ≠ 0) (δ₀ : δ ≠ 0) (le : Λ ≤ auxDef_3356 g)
    (exponent : ∀ l, δ • aux_sym_5846 l ∈ Λ) {α : Type} [Fintype α] {F : α → V (Fin g) → ℂ} (aux_sym_5811 : ∀ i, aux_sym_8435 Ω q (F i))
    (period : ∀ i, ∀ l ∈ Λ, aux_sym_79 q ((N : ℝ) • l) (F i) = F i) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (q * N ^ 2) ^ g * (auxDef_3356 g).relIndex (auxDef_7210 Λ) := by
  classical
  have q₁ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have index := comap_lem_41 δ₀ le exponent
  set D := (auxDef_7210 Λ).comap (aux_decl_9 g δ)
  have D₀ : D.index ≠ 0 := right_ne_zero_of_mul (index ▸ pow_ne_zero _ δ₀)
  let := AddSubgroup.fintypeOfIndexNeZero D₀
  let y : _ ⧸ D → V (Fin g) := fun x => aux_decl_9 g δ x.out
  let G : (_ ⧸ D) × α → V (Fin g) → ℂ := fun p => aux_sym_79 q ((q * N : ℝ)⁻¹ • y p.1) (F p.2)
  have aux_sym_10938 : ∀ p, ∀ l ∈ Λ, aux_sym_79 q ((N : ℝ) • l) (G p) = ex (2 * sym (y p.1) l) • G p := fun p l hl => by
    simp only [G]
    conv_rhs => rw [← period p.2 l hl]
    rw [eq_of_complex_lem_1000, eq_of_complex_lem_1000, smul_smul, ← aux_sym_6445.aux_lem_32162, add_comm ((N : ℝ) • l), aux_sym_6445.aux_eq_lem_2536 ((N : ℝ) • l), aux_sym_6445.aux_eq_lem_6377,
      aux_sym_6445.aux_eq_lem_9227]
    congr 2
    push_cast
    field_simp
    ring
  have sec : ∀ p, AuxNs6166 (N * δ) Ω q (G p) := fun p => ⟨(aux_sym_5811 p.2).aux_sym_79 h _, fun l => by
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ, aux_sym_10938 p _ (exponent l), ← Nat.cast_smul_eq_nsmul ℝ δ,
      show y p.1 = (δ : ℝ)⁻¹ • aux_sym_5846 p.1.out from rfl, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227, inv_mul_cancel_left₀ δ₁,
      aux_sym_6445.aux_eq_lem_5543, Complex.ofReal_intCast, aux_eq_lem_6007, one_smul]⟩
  have indep : LinearIndependent ℂ G := Fintype.linearIndependent_iff.2 fun c hc => by
    have χ := lin_indep_complex_lem_7 (Λ := Λ) y fun x x' e => by
      rw [← x.out_eq, ← x'.out_eq]
      exact (QuotientAddGroup.eq.2 (by rwa [AddSubgroup.mem_comap, neg_add_eq_sub, map_sub])).symm
    have zero : ∀ a x, ∑ i, c (x, i) * G (x, i) a = 0 := fun a => Fintype.linearIndependent_iff.1 χ _ (funext fun l => by
      have e := congrArg (ex (q * sym ((N : ℝ) • l.1) a) * ·) (congrFun hc (a + (N : ℝ) • l.1))
      have e' : ∀ p, ex (q * sym ((N : ℝ) • l.1) a) * G p (a + (N : ℝ) • l.1) = ex (2 * sym (y p.1) l) * G p a :=
        fun p => congrFun (aux_sym_10938 p l l.2) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (ex _), e',
        Fintype.sum_prod_type, Pi.zero_apply, mul_zero] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, mul_comm (G _ a),
        Pi.zero_apply] using e)
    rintro ⟨x, i⟩
    refine Fintype.linearIndependent_iff.1 hi (fun i => c (x, i)) (funext fun a => ?_) i
    have e := zero (a - (q * N : ℝ)⁻¹ • y x) x
    simp only [G, aux_sym_79, sub_add_cancel, mul_left_comm (c _), ← Finset.mul_sum] at e
    simpa using (mul_eq_zero.1 e).resolve_left (aux_sym_6445.aux_ne_zero_lem_866 _)
  have count := AuxNs6166.aux_lem_451 h (hN.mul_right δ) (mul_ne_zero N₀ δ₀) q₀ sec indep
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, Fintype.card_fin, mul_pow N, ← mul_assoc,
    mul_pow, ← pow_mul, ← index, ← mul_assoc, mul_comm D.index] at count
  exact Nat.le_of_mul_le_mul_right count D₀.bot_lt

theorem aux_ne_zero_lem_464 (δ₀ : δ ≠ 0) (le : Λ ≤ auxDef_3356 g) (exponent : ∀ l, δ • aux_sym_5846 l ∈ Λ) :
    (auxDef_3356 g).relIndex (auxDef_7210 Λ) ≠ 0 ∧
      (auxDef_3356 g).relIndex (auxDef_7210 Λ) ^ 2 ≤ Λ.relIndex (auxDef_7210 Λ) := by
  have h₁ := left_ne_zero_of_mul ((comap_lem_41 δ₀ le exponent).trans_ne (pow_ne_zero _ δ₀))
  have h₂ : Λ.relIndex (auxDef_3356 g) ≠ 0 := by
    rw [auxDef_3356, ← AddSubgroup.index_comap]
    refine ne_zero_of_dvd_ne_zero ((aux_eq_lem_14998 g δ).trans_ne (pow_ne_zero _ δ₀)) (AddSubgroup.index_dvd_of_le ?_)
    rintro _ ⟨l, rfl⟩
    rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, map_nsmul]
    exact exponent l
  refine ⟨h₁, ?_⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ le (aux_le_lem_9492 le), sq]
  refine Nat.mul_le_mul_right _ ?_
  let := AddSubgroup.fintypeOfIndexNeZero h₁
  let := AddSubgroup.fintypeOfIndexNeZero h₂
  let L := auxDef_3356 g
  have χ := lin_indep_complex_lem_7 (Λ := L) (fun x : auxDef_7210 Λ ⧸ L.addSubgroupOf _ => x.out.1) fun x x' e => by
    rw [← x.out_eq, ← x'.out_eq]
    obtain ⟨l, hl⟩ := aux_eq_lem_6472 fun l => (e _ ⟨l, rfl⟩).elim fun n e => ⟨-n, by
      rw [aux_sym_6445.aux_eq_lem_2536, Int.cast_neg, ← e]
      rfl⟩
    refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
    exact ⟨l, by simpa [neg_add_eq_sub] using hl.symm⟩
  have indep : LinearIndependent ℂ fun (x : auxDef_7210 Λ ⧸ L.addSubgroupOf _) (z : L ⧸ Λ.addSubgroupOf L) =>
      ex (2 * sym x.out.1 z.out.1) := by
    refine .of_comp (LinearMap.funLeft ℂ ℂ QuotientAddGroup.mk) ?_
    convert χ using 1
    funext x l
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_out_eq_add (Λ.addSubgroupOf L) l
    obtain ⟨n, hn⟩ := x.out.2 _ m.2
    refine aux_sym_6445.eq_of_complex_lem_13 n ?_
    rw [hm, AddSubgroup.coe_add, aux_sym_6445.aux_eq_lem_11325, show sym x.out.1 m.1.1 = n from hn]
    push_cast
    ring
  simpa only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, AddSubgroup.relIndex, AddSubgroup.index]
    using indep.fintype_card_le_finrank

end AuxNs4304
