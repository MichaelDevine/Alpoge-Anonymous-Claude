import Proofs.Derivation.DerivationAlgHomFinsetEq3

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem DerivationSubmoduleNs5.aux_decl_134 (cl : AuxNs2638) (co : algHomDef_52) (la : derivationDef_52) (lo : derivationDef_15) {k F : Type} [Field k] [Field F]
    [Algebra k F] [AuxNs699 k F] (X : Frame k F) (d : Derivation ℤ k k) {D : Finset (aux_sym_9762 k F)} (hD : D.Nonempty)
    {z : aux_sym_9762 k F → F} (hz : ∀ P ∈ D, P.aux_sym_61 (z P) = 1) (N₀ : ℕ) : ∃ a, ∃ N ≥ N₀, AuxNs1031 d a ∧ AuxNs1001 a D z N := by
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la k F X).1 d 0
  obtain ⟨D₁, N₁, hp⟩ := (lo k F X d a₀ ha₀).1
  obtain ⟨Q, hQ⟩ := hD
  obtain ⟨f, h1, h2⟩ := cl.fld_2416 k F ((D₁ ∪ X.K.support).erase Q) Q
    (fun P => -(a₀ P.aux_sym_350 / X.D P.aux_sym_350)) X.K (by simp)
  refine ⟨a₀ + aux_sym_31 X f, N₀ + 1 + ∑ x ∈ D, (x.aux_sym_61 ((a₀ + aux_sym_31 X f) (z x))).natAbs, by omega, of_derivation_lem_272 ha₀ f,
    fun P hP => ⟨hz P hP, Or.inr ?_⟩, fun P hP => ?_⟩
  · have := Finset.single_le_sum (f := fun x : aux_sym_9762 k F => (x.aux_sym_61 ((a₀ + aux_sym_31 X f) (z x))).natAbs)
      (fun _ _ => Nat.zero_le _) hP
    omega
  · have hp1 := P.aux_eq_lem_12895 cl.fld_1474
    have aux_sym_8036 : P ≠ Q := fun h => hP (h ▸ hQ)
    by_cases hS : P ∈ (D₁ ∪ X.K.support).erase Q
    · have h0 := X.aux_ne_zero_lem_598 cl.fld_124 cl.aux_sym_4124 cl.fld_949 P hp1
      convert (aux_iff_lem_778 (X := X) co hp1 0 _).1 (by simpa using h1 P hS) using 1
      simp only [Derivation.add_apply, aux_eq_lem_13599]
      field_simp
      ring
    · have h3 : P ∉ D₁ ∧ X.K P = 0 := by simpa [aux_sym_8036] using hS
      exact cl.aux_sym_3120 k F P _ _ _ (hp.2 P h3.1) ((aux_iff_lem_778 co hp1 0 f).1 (by simpa [h3.2] using h2 P hS aux_sym_8036))

theorem aux_lem_1244 : auxDef_11923 := by
  intro cl co la lo aux_sym_1168 rc aux_sym_8801 be fl L Ω F _ _ _ _ _ _ t ht hg X b S M hM d D hd hD
  obtain ⟨N₀, hN₀⟩ := fl L Ω F t ht hg X b S M hM D hD
  have hz : ∀ x ∈ D, x.aux_sym_61 (aux_sym_5619 M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  obtain ⟨i₁⟩ := S.pos
  obtain ⟨x₁, hx₁, -⟩ := hD.2.2 i₁
  obtain ⟨a₁, N, hN, ha₁, hp₁⟩ := DerivationSubmoduleNs5.aux_decl_134 cl co la lo X d ⟨x₁, hx₁⟩ hz N₀
  obtain ⟨w₀, hw₀, aux_sym_9131⟩ := be L Ω F t ht hg X b S M hM (X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)))
    (fun i => a₁ (M.z i)) (fun i => X.D (M.z i)) (cl.fld_1753 _ _ _)
  have hp : AuxNs1001 (a₁ + aux_sym_31 X (-w₀)) D (aux_sym_5619 M) N := hp₁.add cl ((finsupp_sum_iff_of_finset_lem cl co hz _).2 (neg_mem hw₀))
  have ha := of_derivation_lem_272 (X := X) ha₁ (-w₀)
  have ev : ∀ i, (a₁ + aux_sym_31 X (-w₀)) (M.z i) = a₁ (M.z i) - w₀ * X.D (M.z i) := fun i => by
    simp [sub_eq_add_neg]
  refine ⟨_, N, hd, ha, hD, hp, ?_⟩
  generalize a₁ + aux_sym_31 X (-w₀) = a at *
  simp only [← ev] at aux_sym_9131
  by_contra! h_step_34892
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => M.v i (a (M.z i))
  obtain ⟨c, hc⟩ := hM.group i₀ (a (M.z i₀))
  have le : ∀ i, M.v i (a (M.z i)) ≤ b.1 c := fun i => by
    rw [← hc, ← hi₀]
    exact Finset.le_sup (f := fun i => M.v i (a (M.z i))) (Finset.mem_univ i)
  have c1 : 1 < b.1 c := h_step_34892.elim fun i hi => hi.trans_le (le i)
  have cp : 0 < b.1 c := zero_lt_one.trans c1
  have c0 : c ≠ 0 := by simpa using cp.ne'
  have aux_sym_10448 : ∀ e, b.1 e ≤ 1 → b.1 (c⁻¹ * e) < 1 := fun e he => by
    rw [map_mul, map_inv₀, inv_mul_lt_iff₀ cp, mul_one]
    exact he.trans_lt c1
  have hI : Integral M b.1 (c⁻¹ • d) (algebraMap Ω F c⁻¹ • a) D N := by
    refine ⟨fun e => ?_, aux_lem_128 ha _, hD, hp.smul cl _, fun i => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ cp]
      exact (hd e).trans (le_mul_of_one_le_left' c1.le)
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, hM.ext, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact le i
  obtain ⟨hs, -, hn⟩ := aux_sym_8801 L Ω F t ht hg X b S M hM _ _ D N hI fun l => aux_sym_10448 _ ((hd _).trans (b.alg_hom_le_lem l))
  obtain ⟨w, hw, aux_sym_6589, hr⟩ := hN₀ N hN _ hs fun β hβ => by
    obtain ⟨e, e0, -, he⟩ := (hM.par β).2.2 hβ
    refine (aux_sym_1168 L Ω F t ht hg X b S M hM).2.1 _ _ _ (hn β hβ e he) ?_
    rw [aux_sym_7087, map_zero, sub_zero, Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
    refine aux_sym_10448 _ ?_
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 (by simpa using e0))]
    exact hd e
  refine absurd (aux_sym_9131 (w₀ + c • w) (add_mem hw₀ (Submodule.smul_mem _ _ ((finsupp_sum_iff_of_finset_lem cl co hz _).1 hw)))) ?_
  rw [not_le, hi₀, hc, Finset.sup_lt_iff cp]
  intro i _
  have h1 := (hM.toAuxStruct159.aux_iff_lem_1135 (hI.size i) (aux_sym_6589 i)).1 (congrFun hr i).symm
  have h2 : a₁ (M.z i) - (w₀ + c • w) * X.D (M.z i) =
      c • ((algebraMap Ω F c⁻¹ • a) (M.z i) - aux_sym_31 X w (M.z i)) := by
    have : algebraMap Ω F c ≠ 0 := by simpa using c0
    simp only [Derivation.smul_apply, ev, aux_eq_lem_13599, Algebra.smul_def, map_inv₀, Algebra.algebraMap_self,
      RingHom.id_apply]
    field_simp
    ring
  rw [h2, hM.toAuxStruct159.aux_eq_lem_1998]
  exact mul_lt_of_lt_one_right cp h1

end aux_sym_5167.AuxNs6291.AuxNs253
