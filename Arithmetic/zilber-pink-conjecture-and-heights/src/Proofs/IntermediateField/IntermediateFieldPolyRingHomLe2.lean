import Proofs.IntermediateField.IntermediateFieldPadicPoly6
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_6671.aux_sym_6091.AuxNs3154
open IntermediateField IsUltrametricDist
noncomputable section
variable {C : Type} [NormedField C] [IsUltrametricDist C] {K : Subfield C} {p : ℕ} [hp : Fact p.Prime] [IsAlgClosed C] [CharZero C]

open Classical in
theorem aux_decl_33 (lt : ‖(p : C)‖ < 1) (hK : ∀ a ∈ K, (‖a‖ < 1 → ‖a‖ ≤ ‖(p : C)‖) ∧ (‖a‖ ≤ 1 → ∃ c ∈ K, ‖a - c ^ p‖ < 1))
    (iso : ∀ σ : C ≃+* C, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ‖σ a‖ = ‖a‖) {N : Subgroup (aux_sym_11009 K)} (h : N ∈ AuxNs231 K) :
    ∃ (n : ℕ) (x y : Fin n → C) (α : C), (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) →
      w ∈ algebraicClosure K C ∧ (∀ g ∈ N ⊓ (aux_sym_78 K p).ker, g.1 w = w) ∧ ‖w‖ ≤ p) ∧
      (∀ h ∈ (aux_sym_78 K p).ker, ∑ i, x i * h.1 (y i) = if h ∈ N then 1 else 0) ∧
      ∑ᶠ c : (aux_sym_78 K p).ker ⧸ N.subgroupOf (aux_sym_78 K p).ker, c.out.1.1 α = 1 := by
  obtain ⟨n1, aux_sym_6544, -⟩ := le_of_subgroup_lem h
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h
  have ker := aux_iff_lem_1100 (K := K) (p := p)
  have aux_sym_3546 : (aux_sym_78 K p).ker.Normal := inferInstance
  generalize (aux_sym_78 K p).ker = H at *
  letI := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card (H ⧸ N.subgroupOf H) = d + 1 := Nat.exists_eq_add_one_of_ne_zero Fintype.card_ne_zero
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
  obtain ⟨r, aux_sym_6612, r1, r2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (p : ℝ)⁻¹ ≤ r ^ d := by
    have a := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1) (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ)⁻¹)
    exact ⟨_, by positivity, a, (Real.rpow_inv_natCast_pow (by positivity) d.succ_ne_zero).symm.trans_le
      (pow_le_pow_of_le_one (by positivity) a.le d.le_succ)⟩
  obtain ⟨y, aux_sym_3129, aux_sym_2778, y2⟩ := aux_sym_3635 (NormedField.toAbsoluteValue C) K b r hp.1 norm_add_le_max lt hK iso aux_sym_8407 r1
  obtain ⟨F, hF⟩ : ∃ F : Subfield C, ∀ w, w ∈ F ↔ w ∈ algebraicClosure K C ∧ ∀ g ∈ N ⊓ H, g.1 w = w :=
    ⟨(algebraicClosure K C).toSubfield ⊓ ⨅ g ∈ N ⊓ H, RingHom.eqLocusField (g.1 : C →+* C) (RingHom.id C), fun w => by
      simp only [Subfield.mem_inf, Subfield.mem_iInf]; rfl⟩
  have aux_sym_7006 : y ∈ F := Subfield.closure_le.2 (by
    rintro a ((e | e) | ⟨j, e⟩)
    exacts [(hF a).2 ⟨IntermediateField.algebraMap_mem _ (⟨a, e⟩ : K), fun g _ => g.2.2 a e⟩,
      (hF a).2 ⟨mem_algebraicClosure_iff.2 (aux_sym_8407 a e), fun g hg => (aux_sym_5404 g).1 hg.1 a e⟩,
      (hF a).2 ⟨mem_algebraicClosure_iff.2 (aux_lem_31339 e), fun g hg => (ker g).1 hg.2 a j e⟩]) aux_sym_3129
  obtain ⟨Y, hY⟩ : ∃ Y : H ⧸ N.subgroupOf H → C, ∀ h : H, Y h = h.1.1 y := ⟨fun c => c.out.1.1 y, fun h => by
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf H) h
    beta_reduce
    rw [e]
    exact congrArg h.1.1 (((hF y).1 aux_sym_7006).2 n.1.1 ⟨n.2, n.1.2⟩)⟩
  have aux_sym_6754 : Y 1 = y := hY 1
  have act : ∀ (h : H) c, h.1.1 (Y c) = Y (h * c) := fun h c => QuotientGroup.induction_on c fun g => by
    rw [← QuotientGroup.mk_mul, hY, hY]; rfl
  have aux_sym_1251 : ∀ c c' : H ⧸ N.subgroupOf H, c.out.1.1 (Y c') = Y (c * c') := fun c c' => by rw [act, QuotientGroup.out_eq']
  have sep : ∀ c, c ≠ 1 → r < ‖y - Y c‖ := fun c => QuotientGroup.induction_on c fun g c => by
    rw [hY, norm_sub_rev]
    refine y2 g.1.1 g.1.2.2 ((ker _).1 g.2) (by_contra fun e => c ((QuotientGroup.eq_one_iff g).2 ((aux_sym_5404 _).2 fun a ha => ?_)))
    exact by_contra fun n => e ⟨a, ha, n⟩
  have inj : Function.Injective Y := fun c c' e => inv_mul_eq_one.1 (by_contra fun n => (sep _ n).not_ge (by
    rw [← aux_sym_1251, ← e, aux_sym_1251, inv_mul_cancel, aux_sym_6754, sub_self, norm_zero]; exact aux_sym_6612))
  let T := F.toSubring ⊓ AuxStruct4 C
  have YT : ∀ c, Y c ∈ T := fun c => QuotientGroup.induction_on c fun g => by
    rw [hY]
    exact ⟨(hF _).2 ⟨mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 ((hF y).1 aux_sym_7006).1).algHom (aux_sym_11009.aux_sym_299 g.1).toAlgHom),
      fun n hn => g.1.1.symm_apply_eq.1 (((hF y).1 aux_sym_7006).2 (g.1⁻¹ * n * g.1) ⟨n1.conj_mem' _ hn.1 _, aux_sym_3546.conj_mem' _ hn.2 _⟩)⟩,
      (g.1.2.1 y).trans_le aux_sym_2778⟩
  have cd : (Finset.univ.erase (1 : H ⧸ N.subgroupOf H)).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hd]; rfl
  obtain ⟨D, hD⟩ : ∃ D, D = ∏ c ∈ Finset.univ.erase 1, (y - Y c) := ⟨_, rfl⟩
  have D1 : (p : ℝ)⁻¹ ≤ ‖D‖ := r2.trans (by
    rw [hD, norm_prod, ← cd, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => aux_sym_6612) fun c hc => (sep c (Finset.ne_of_mem_erase hc)).le)
  have aux_sym_1531 : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) D1
  have aux_sym_3308 : ∀ w ∈ T, w / D ∈ F ∧ ‖w / D‖ ≤ p := fun w hw => ⟨div_mem hw.1 (hD ▸ prod_mem fun c _ => sub_mem aux_sym_7006 (YT c).1), by
    rw [norm_div, div_le_iff₀ aux_sym_1531]
    exact le_trans hw.2 ((inv_le_iff_one_le_mul₀' (by positivity)).1 D1)⟩
  have aux_sym_10145 : y ∈ T := ⟨aux_sym_7006, aux_sym_2778⟩
  refine ⟨d + 1, fun i => (Lagrange.nodal (Finset.univ.erase 1) Y).coeff i / D, fun i => y ^ i.1, y ^ d / D, fun w hw => ?_,
    fun h hh => ?_, ?_⟩
  · rw [← and_assoc, ← hF]
    obtain rfl | ⟨i, rfl | rfl⟩ := hw
    · exact aux_sym_3308 _ (pow_mem aux_sym_10145 d)
    · refine aux_sym_3308 _ ?_
      rw [show Lagrange.nodal (Finset.univ.erase 1) Y = (Lagrange.nodal (Finset.univ.erase 1) fun c => (⟨Y c, YT c⟩ : T)).map
        T.subtype by simp [Lagrange.nodal, Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · exact ⟨pow_mem aux_sym_7006 _, (aux_sym_32 aux_sym_2778 _).trans p1.le⟩
  · simp only [map_pow, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range fun i => (Lagrange.nodal (Finset.univ.erase 1) Y).coeff i * h.1 y ^ i,
      ← Polynomial.eval_eq_sum_range' (by rw [Lagrange.natDegree_nodal, cd]; exact d.lt_succ_self)]
    split_ifs with c
    · rw [((hF y).1 aux_sym_7006).2 h ⟨c, hh⟩, Lagrange.eval_nodal, ← hD, div_self (norm_pos_iff.1 aux_sym_1531)]
    · rw [← hY ⟨h, hh⟩, Lagrange.eval_nodal_at_node (Finset.mem_erase.2 ⟨mt (QuotientGroup.eq_one_iff (N := N.subgroupOf H) ⟨h, hh⟩).1 c,
        Finset.mem_univ _⟩), zero_div]
  · have := Lagrange.coeff_eq_sum (s := Finset.univ) inj.injOn (P := Polynomial.X ^ d) (by
      rw [Polynomial.degree_X_pow, Finset.card_univ, hd]; exact_mod_cast d.lt_succ_self)
    rw [Finset.card_univ, hd, Nat.add_sub_cancel, Polynomial.coeff_X_pow_self] at this
    rw [finsum_eq_sum_of_fintype, this]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hD, ← aux_sym_6754, map_div₀, map_pow, map_prod, aux_sym_1251, mul_one, Polynomial.eval_pow, Polynomial.eval_X]
    exact congrArg _ (Finset.prod_equiv (Equiv.mulLeft c) (fun i => by simp) fun i _ => by rw [map_sub, aux_sym_1251, aux_sym_1251, mul_one]; rfl)

end
end aux_sym_6671.aux_sym_6091.AuxNs3154
