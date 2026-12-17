import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_4575

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}

theorem aux_eq_lem_2278 (hM : AuxNs4937 b M) (β : S.aux_sym_10325) : M.v β.1 (M.par β) = 1 := by
  obtain ⟨h1, h2, -⟩ := hM.par β
  rw [hM.toAuxStruct159.aux_iff_lem_2068 h1.2.1]
  intro h0
  rw [h0, aux_sym_9762.aux_sym_210] at h2
  exact zero_ne_one h2

theorem aux_lem_28682 (hM : AuxNs4937 b M) (β : S.aux_sym_10325) : M.par β ≠ 0 := by
  intro h0
  have h := aux_eq_lem_2278 hM β
  rw [h0, map_zero] at h
  exact zero_ne_one h

theorem aux_lem_19577 (hM : AuxNs4937 b M) {β : S.aux_sym_10325} {c : Ω}
    (hc : M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c) :
    M.v (S.aux_sym_2786 β).1 (M.par β) = b c ∧ M.v β.1 (M.par (S.aux_sym_2786 β)) = b c := by
  have e1 := congrArg (M.v (S.aux_sym_2786 β).1) hc
  have e2 := congrArg (M.v β.1) hc
  rw [map_mul, hM.toAuxStruct159.ext, aux_eq_lem_2278 hM (S.aux_sym_2786 β), mul_one] at e1
  rw [map_mul, hM.toAuxStruct159.ext, aux_eq_lem_2278 hM β, one_mul] at e2
  exact ⟨e1, e2⟩

theorem eq_of_nnreal_lem_11 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_6360 x = aux_sym_6360 y) : x = y :=
  le_antisymm ((iff_of_nnreal_lem_7 hy hx).mp h.ge) ((iff_of_nnreal_lem_7 hx hy).mp h.le)

theorem aux_sym_118 (hM : AuxNs4937 b M) (s : S.ι → Ω) (k : S.aux_sym_10325 → ℤ) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.aux_decl_114, aux_sym_6360 (b (s (S.aux_sym_2786 β).1)) - aux_sym_6360 (b (s β.1)) = k β * M.aux_sym_272 β)
    {β : S.aux_sym_10325} (hβ : β ∈ S.aux_decl_114) {c : Ω} (hc0 : c ≠ 0) (hc1 : b c < 1)
    (hc : M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c) :
    k (S.aux_sym_2786 β) = -k β ∧ b (s (S.aux_sym_2786 β).1) = b (s β.1) * b c ^ k β := by
  obtain ⟨e1, e2⟩ := aux_lem_19577 hM hc
  have aux_sym_989 : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
  have aux_sym_2961 : M.aux_sym_272 β = aux_sym_6360 (b c) := by unfold AuxStruct121.aux_sym_272; rw [e1]
  have aux_sym_7560 : M.aux_sym_272 (S.aux_sym_2786 β) = aux_sym_6360 (b c) := by unfold AuxStruct121.aux_sym_272; rw [S.aux_sym_5386, e2]
  have hpos : 0 < aux_sym_6360 (b c) := (iff_of_nnreal_lem_11 aux_sym_989).mpr hc1
  have h1 := hk β hβ
  have h2 := hk (S.aux_sym_2786 β) (S.aux_sym_1375.mpr hβ)
  rw [S.aux_sym_5386, aux_sym_7560] at h2
  rw [aux_sym_2961] at h1
  refine ⟨?_, ?_⟩
  · have h3 : ((k (S.aux_sym_2786 β) + k β : ℤ) : ℝ) * aux_sym_6360 (b c) = 0 := by push_cast; linarith
    have h4 : ((k (S.aux_sym_2786 β) + k β : ℤ) : ℝ) = 0 := (mul_eq_zero.mp     h3).resolve_right hpos.ne'
    have h5 : k (S.aux_sym_2786 β) + k β = 0 := by exact_mod_cast h4
    omega
  · have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    have hj : b (s (S.aux_sym_2786 β).1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    refine eq_of_nnreal_lem_11 hj (mul_ne_zero hi (zpow_ne_zero _ aux_sym_989)) ?_
    rw [aux_lem_10854 hi (zpow_ne_zero _ aux_sym_989), aux_eq_lem_2543]
    linarith

theorem aux_eq_lem_5214 (Kv : M.toAuxStruct285.AuxStruct41 b) (β : S.aux_sym_10325) {a : F} (ha : a ≠ 0) (n : ℤ) :
    M.aux_sym_120 Ω β (a ^ n) = n * M.aux_sym_120 Ω β a := by
  have h1 : M.aux_sym_120 Ω β 1 = 0 := by simpa using Kv.aux_sym_5399 β 1 one_ne_zero
  have hp : ∀ m : ℕ, M.aux_sym_120 Ω β (a ^ m) = m * M.aux_sym_120 Ω β a := by
    intro m
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      rw [pow_succ, Kv.aux_sym_7718 β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hp]
  · have e := Kv.aux_sym_7718 β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, hp] at e
    rw [zpow_neg, zpow_natCast]
    linarith

section AuxNs6542

variable {s : S.ι → Ω} {k : S.aux_sym_10325 → ℤ} {G : S.aux_sym_10325 → F}

theorem aux_ne_zero_lem_708 (hM : AuxNs4937 b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.aux_decl_114 then M.par β ^ k β else 1) (β : S.aux_sym_10325) : G β ≠ 0 := by
  rw [hG β, Algebra.smul_def]
  refine mul_ne_zero ((map_ne_zero _).mpr (hs _)) ?_
  split_ifs
  · exact zpow_ne_zero _ (aux_lem_28682 hM β)
  · exact one_ne_zero

theorem aux_eq_lem_8591 (hM : AuxNs4937 b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.aux_decl_114 then M.par β ^ k β else 1) (β : S.aux_sym_10325) :
    M.v β.1 (G β) = b (s β.1) := by
  rw [hG β, hM.toAuxStruct159.aux_eq_lem_1998]
  split_ifs
  · rw [map_zpow₀, aux_eq_lem_2278 hM β, one_zpow, mul_one]
  · rw [map_one, mul_one]

theorem aux_eq_zero_lem_765 [AuxNs699 Ω F] (hC : AuxNs2638) (hM : AuxNs4937 b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.aux_decl_114 then M.par β ^ k β else 1) {x : aux_sym_9762 Ω F}
    {β : S.aux_sym_10325} (hx : M.Over x β) : x.aux_sym_61 (G β) = 0 := by
  rw [hG β, Algebra.smul_def, x.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 (hs _)]
  split_ifs with hβ
  · obtain ⟨c, hc0, -, hc⟩ := (hM.par β).2.2 hβ
    have g1 := (hM.par β).1.1 x hx
    have g2 := (hM.par (S.aux_sym_2786 β)).1.1 x (M.aux_sym_5876.mpr hx)
    rw [x.aux_iff_lem_967 (aux_lem_28682 hM β)] at g1
    rw [x.aux_iff_lem_967 (aux_lem_28682 hM (S.aux_sym_2786 β))] at g2
    have e := congrArg x.aux_sym_61 hc
    rw [hC.aux_sym_7194 Ω F x _ _ (aux_lem_28682 hM _) (aux_lem_28682 hM _), hC.fld_124 Ω F x c hc0] at e
    rw [x.aux_eq_lem_11419 hC.aux_sym_7194 (aux_lem_28682 hM β)]
    have h0 : x.aux_sym_61 (M.par β) = 0 := by omega
    rw [h0, mul_zero]
  · exact x.aux_lem_603 hC.aux_sym_7194

theorem aux_lem_9093 [AuxNs699 Ω F] (hC : AuxNs2638) (hM : AuxNs4937 b M) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.aux_decl_114, aux_sym_6360 (b (s (S.aux_sym_2786 β).1)) - aux_sym_6360 (b (s β.1)) = k β * M.aux_sym_272 β)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.aux_decl_114 then M.par β ^ k β else 1) (β : S.aux_sym_10325) :
    G (S.aux_sym_2786 β) / G β ∈ M.AuxStruct4 β := by
  by_cases hβ : β ∈ S.aux_decl_114
  · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨h_step_43452, hbs⟩ := aux_sym_118 hM s k hs hk hβ hc0 hc1 hc
    have hp := aux_lem_28682 hM β
    have hq : M.par (S.aux_sym_2786 β) = algebraMap Ω F c * (M.par β)⁻¹ := by
      rw [← hc]; field_simp
    have h1 := zpow_ne_zero (k β) hp
    have h2 : algebraMap Ω F (s β.1) ≠ 0 := (map_ne_zero _).mpr (hs _)
    have e : G (S.aux_sym_2786 β) / G β = algebraMap Ω F (s (S.aux_sym_2786 β).1 * c ^ (-k β) * (s β.1)⁻¹) := by
      rw [hG (S.aux_sym_2786 β), hG β, ite_eq_left (S.aux_sym_1375.mpr hβ), ite_eq_left hβ, h_step_43452, hq,
        Algebra.smul_def, Algebra.smul_def, mul_zpow, inv_zpow', neg_neg, map_mul, map_mul,
        map_inv₀, map_zpow₀]
      field_simp
    rw [e]
    refine M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hM.toAuxStruct159 β (le_of_eq ?_)
    have aux_sym_989 : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    rw [map_mul, map_mul, map_inv₀, map_zpow₀, hbs, zpow_neg, mul_assoc (b (s β.1)),
      mul_inv_cancel₀ (zpow_ne_zero _ aux_sym_989), mul_one, mul_inv_cancel₀ hi]
  · have ho := S.aux_iff_lem_272.mp hβ
    rw [ho, div_self (aux_ne_zero_lem_708 hM hs hG β), ← map_one (algebraMap Ω F)]
    exact M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hM.toAuxStruct159 β (by rw [map_one])

theorem aux_eq_lem_4448 (hM : AuxNs4937 b M) (Kv : M.toAuxStruct285.AuxStruct41 b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.aux_decl_114 then M.par β ^ k β else 1) (β : S.aux_sym_10325) :
    M.aux_sym_120 Ω β (G β) = if β ∈ S.aux_decl_114 then k β else 0 := by
  rw [hG β, Algebra.smul_def]
  split_ifs with hβ
  · rw [Kv.aux_sym_7718 β _ _ ((map_ne_zero _).mpr (hs _)) (zpow_ne_zero _ (aux_lem_28682 hM β)),
      Kv.aux_sym_5399 β _ (hs _), zero_add, aux_eq_lem_5214 Kv β (aux_lem_28682 hM β)]
    have h1 : M.aux_sym_120 Ω β (M.par β) = 1 := by
      rw [Kv.aux_sym_7887 β (M.par β) 1 (by rw [one_smul]; exact aux_eq_lem_2278 hM β), one_smul]
      exact (hM.par β).2.1
    rw [h1, mul_one]
  · rw [mul_one, Kv.aux_sym_5399 β _ (hs _)]

theorem sum_eq_lem_466 (hM : AuxNs4937 b M) (Kv : M.toAuxStruct285.AuxStruct41 b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.aux_decl_114 then M.par β ^ k β else 1) (i : S.ι) :
    auxDef_3817 M G i = -∑ β ∈ S.aux_decl_114 with β.1 = i, k β := by
  set T := S.aux_decl_114.filter (fun β : S.aux_sym_10325 => β.1 = i) with hT
  have hf : ∀ P, -M.aux_sym_120 Ω ⟨i, P⟩ (G ⟨i, P⟩) =
      -(if (⟨i, P⟩ : S.aux_sym_10325) ∈ S.aux_decl_114 then k ⟨i, P⟩ else 0) := fun P => by
    rw [aux_eq_lem_4448 hM Kv hs hG]
  have hsub : Function.support (fun P => -M.aux_sym_120 Ω ⟨i, P⟩ (G ⟨i, P⟩)) ⊆
      ↑(T.preimage (Sigma.mk (β := fun j => aux_sym_9762 L (S.K j)) i)
        sigma_mk_injective.injOn) := by
    intro P hP
    rw [Function.mem_support, hf] at hP
    rw [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, hT, Finset.mem_filter]
    by_contra h
    apply hP
    rw [ite_eq_right fun hn => h ⟨hn, rfl⟩, neg_zero]
  have hfin : (Function.support fun P => -M.aux_sym_120 Ω ⟨i, P⟩ (G ⟨i, P⟩)).Finite :=
    (Finset.finite_toSet (T.preimage (Sigma.mk (β := fun j => aux_sym_9762 L (S.K j)) i)
        sigma_mk_injective.injOn)).subset hsub
  have aux_sym_6589 : ∀ P, auxDef_3210 M G i P = -(if (⟨i, P⟩ : S.aux_sym_10325) ∈ S.aux_decl_114 then k ⟨i, P⟩ else 0) :=
    fun P => by unfold auxDef_3210; rw [AuxNs84.aux_eq_lem_7444 _ hfin, hf]
  have hsupp : (auxDef_3210 M G i).support ⊆ T.preimage (Sigma.mk (β := fun j => aux_sym_9762 L (S.K j)) i)
        sigma_mk_injective.injOn := by
    intro P hP
    rw [Finsupp.mem_support_iff, aux_sym_6589, ← hf] at hP
    exact hsub hP
  have hpre : ∀ P ∈ T.preimage (Sigma.mk (β := fun j => aux_sym_9762 L (S.K j)) i)
        sigma_mk_injective.injOn,
      auxDef_3210 M G i P = (fun β : S.aux_sym_10325 => -k β) (Sigma.mk i P) := by
    intro P hP
    rw [Finset.mem_preimage, hT, Finset.mem_filter] at hP
    rw [aux_sym_6589, ite_eq_left hP.1]
  unfold auxDef_3817 AuxNs84.aux_sym_377
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl), Finset.sum_congr rfl hpre,
    Finset.sum_preimage (Sigma.mk i) T _ (fun β : S.aux_sym_10325 => -k β), Finset.sum_neg_distrib]
  intro x hx hr
  rcases x with ⟨j, P⟩
  rw [hT, Finset.mem_filter] at hx
  obtain rfl : j = i := hx.2
  exact (hr ⟨P, rfl⟩).elim

theorem aux_eq_lem_13866 (hC : AuxNs2638) (hM : AuxNs4937 b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.aux_decl_114 then M.par β ^ k β else 1) (i : S.ι) :
    nnrealISupDef M G i = b (s i) := by
  have := hC.fld_2430 L (S.K i)
  have h : ∀ P, M.v i (G ⟨i, P⟩) = b (s i) := fun P => aux_eq_lem_8591 hM hG ⟨i, P⟩
  unfold nnrealISupDef
  simp only [h]
  exact ciSup_const

end AuxNs6542

end aux_sym_4575

theorem aux_sym_4575 : AuxNs1490 := by
  intro aux_sym_6199 _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM s k G hs hk hG
  have hC := aux_sym_6199.aux_sym_5632
  have Kv := aux_sym_6199.aux_decl_222 hB hM
  have hz : ∀ x : aux_sym_9762 Ω F, -x.aux_sym_61 (G (M.sp x)) = 0 := fun x => by
    rw [aux_sym_4575.aux_eq_zero_lem_765 hC hM hs hG (M.aux_sym_9276 x), neg_zero]
  refine ⟨⟨aux_sym_4575.aux_ne_zero_lem_708 hM hs hG, aux_sym_4575.aux_lem_9093 hC hM hs hk hG,
    fun i P P' => (aux_sym_4575.aux_eq_lem_8591 hM hG ⟨i, P⟩).trans (aux_sym_4575.aux_eq_lem_8591 hM hG ⟨i, P'⟩).symm,
    Set.finite_empty.subset fun x hx => hx (aux_sym_4575.aux_eq_zero_lem_765 hC hM hs hG (M.aux_sym_9276 x))⟩,
    ?_, fun i => ⟨aux_sym_4575.aux_eq_lem_13866 hC hM hG i, aux_sym_4575.sum_eq_lem_466 hM Kv hs hG i⟩⟩
  have hfin : (Function.support fun x : aux_sym_9762 Ω F => -x.aux_sym_61 (G (M.sp x))).Finite := by
    simp [hz]
  ext x
  unfold aux_sym_2075
  rw [AuxNs84.aux_eq_lem_7444 _ hfin, hz]
  simp

end aux_sym_5167.AuxNs6225.AuxNs36
