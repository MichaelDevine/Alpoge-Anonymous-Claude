module
public import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLt2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def aux_decl_138 (I : aux_sym_87 dep) : aux_sym_5392 p dep K N := (lcoeff K I).comp (aux_sym_8139 p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeff_eq_lem_92 (I : aux_sym_87 dep) (Q : aux_sym_8139 p dep K N) : aux_decl_138 p K N I Q = (Q : AuxStruct4 K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem iff_of_submodule_lem_23 {M : Submodule K (AuxStruct4 K dep)} {φ : aux_sym_5392 p dep K N} :
    φ ∈ aux_decl_558 p dep K N M ↔ ∀ Q : aux_sym_8139 p dep K N, (Q : AuxStruct4 K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aux_mem_lem_44 {I : aux_sym_87 dep} (hI : aux_sym_377 p 1 I < N) :
    (monomial I 1 : AuxStruct4 K dep) ∈ aux_sym_8139 p dep K N := by
  simp [submoduleDef_41, hI]

omit [DecidableEq ι] in
theorem aux_lt_lem_912 (N : ℝ) : {I : aux_sym_87 dep | aux_sym_377 p 1 I < N}.Finite :=
  (aux_le_lem_6122 (p := p) N).subset (Set.ofPred_subset_ofPred.2 fun _ => le_of_lt)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_12643 (s : Set (aux_sym_87 dep)) (J : s) :
    ((basisRestrictSupport K s J : restrictSupport K s) : AuxStruct4 K dep) = monomial J.1 1 := by
  classical
  rw [← Module.Basis.repr_symm_single_one, basisRestrictSupport]
  ext m
  change (AddMonoidAlgebra.ofCoeff ((Finsupp.supportedEquivFinsupp (M := K) (R := K) s).symm
    (Finsupp.single J 1) : aux_sym_87 dep →₀ K)).coeff m = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rw [coeff_monomial, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem sum_eq_lem_147 (φ : aux_sym_5392 p dep K N) :
    φ = ∑ I ∈ (aux_lt_lem_912 (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, aux_mem_lem_44 ((aux_lt_lem_912 N).mem_toFinset.1 I.2)⟩ •
        aux_decl_138 p K N I.1 := by
  classical
  let b : Module.Basis {a : aux_sym_87 dep | aux_sym_377 p 1 a < N} K (aux_sym_8139 p dep K N) :=
    basisRestrictSupport K _
  refine b.ext fun J => ?_
  have aux_sym_5952 : b J = ⟨monomial J.1 1, aux_mem_lem_44 J.2⟩ :=
    Subtype.ext (aux_eq_lem_12643 _ J)
  rw [aux_sym_5952]
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem ⟨J.1, (aux_lt_lem_912 N).mem_toFinset.2 J.2⟩
    (Finset.mem_attach _ _)]
  · simp [coeff_eq_lem_92]
  · intro I _ hI
    simp [coeff_eq_lem_92, coeff_monomial, show ¬(J : aux_sym_87 dep) = I.1 from fun h => hI (Subtype.ext h.symm)]

omit [DecidableEq ι] in
theorem submodule_eq_lem_57 (U : Set (aux_sym_87 dep)) :
    aux_decl_558 p dep K N (restrictSupport K U) = Submodule.span K (aux_decl_138 p K N '' Uᶜ) := by
  refine le_antisymm (fun φ hφ => ?_) (Submodule.span_le.2 ?_)
  · rw [sum_eq_lem_147 φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · simp [iff_of_submodule_lem_23.1 hφ ⟨monomial I.1 1, aux_mem_lem_44 ((aux_lt_lem_912 N).mem_toFinset.1 I.2)⟩
        ((monomial_mem_restrictSupport K).2 (Or.inl hI))]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rintro _ ⟨I, hI, rfl⟩
    exact iff_of_submodule_lem_23.2 fun Q hQ => not_not.1 fun h => hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_6953 : aux_decl_558 p dep K N (submoduleDef_41 p dep K 1 N) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hφ => LinearMap.ext fun Q => iff_of_submodule_lem_23.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_13314 : aux_decl_558 p dep K N (submoduleDef_52 p dep K 1 N) = ⊤ := by
  refine eq_top_iff.2 fun _ _ => iff_of_submodule_lem_23.2 fun Q hQ => ?_
  have h0 : (Q : AuxStruct4 K dep) = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem
    fun a ha => not_le.2 (aux_iff_lem_1151.1 Q.2 a ha) (aux_iff_lem_1923.1 hQ a ha)
  rw [show Q = 0 from Submodule.coe_eq_zero.1 h0, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem comap_eq_of_submodule_linear_map_lem {u u' : Module.End K (aux_sym_8139 p dep K N)} {g : AuxStruct4 K dep →ₗ[K] AuxStruct4 K dep}
    (hu : ∀ Q, (u Q : AuxStruct4 K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q)
    (M : Submodule K (AuxStruct4 K dep)) :
    (aux_decl_558 p dep K N M).map u.dualMap = aux_decl_558 p dep K N (M.comap g) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun φ hφ => Submodule.mem_comap.2 <|
    iff_of_submodule_lem_23.2 fun Q hQ => iff_of_submodule_lem_23.1 hφ (u Q) (by rwa [hu])) fun ψ hψ => ?_
  refine ⟨ψ.comp u', iff_of_submodule_lem_23.2 fun Q hQ => iff_of_submodule_lem_23.1 hψ _ ?_,
    LinearMap.ext fun Q => congrArg ψ (h' Q)⟩
  rwa [Submodule.mem_comap, ← hu, h]

def aux_decl_893 (p : ℕ) (a : aux_sym_87 dep) : ι → ℕ := aux_sym_8248 p (a.mapDomain aux_decl_442)

variable (p dep) in
def auxDef_11020 (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem aux_eq_lem_4878 (ω : ι → ℝ) (a : aux_sym_87 dep) : aux_sym_377 p ω a = auxDef_11020 p dep ω (aux_sym_8248 p a) := sum_eq_lem_677 ω a

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_14432 (a : aux_sym_87 dep) : (a.mapDomain (aux_decl_442 (dep := dep))).mapDomain aux_decl_442 = a := by
  rw [← Finsupp.mapDomain_comp, show (aux_decl_442 ∘ aux_decl_442 : aux_sym_384 dep → aux_sym_384 dep) = id from funext aux_eq_lem_37,
    Finsupp.mapDomain_id]

theorem aux_eq_lem_13825 (ω : ι → ℝ) (a : aux_sym_87 dep) : aux_sym_10383 p ω a = auxDef_11020 p dep ω (aux_decl_893 p a) :=
  (congrArg (aux_sym_10383 p ω) (aux_eq_lem_14432 a)).symm.trans
    ((aux_eq_lem_5132 ω _).trans (aux_eq_lem_4878 ω _))

omit [Fact p.Prime] [Fintype ι] in
theorem aux_eq_lem_7971 (a b : aux_sym_87 dep) : aux_sym_8248 p (a + b) = aux_sym_8248 p a + aux_sym_8248 p b :=
  funext fun _ => map_add (Finsupp.weight _) a b

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_9788 : aux_sym_8248 p (0 : aux_sym_87 dep) = 0 := funext fun _ => map_zero (Finsupp.weight _)

omit [Fact p.Prime] [Fintype ι] in
theorem finsupp_eq_lem_24 (v : aux_sym_384 dep) (s : ℕ) :
    aux_sym_8248 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  simp only [aux_sym_8248, Finsupp.weight_single, Pi.single_apply, eq_comm (a := l), smul_eq_mul]
  split_ifs <;> ring

omit [Fact p.Prime] [Fintype ι] in
theorem aux_eq_lem_14611 (a b : aux_sym_87 dep) : aux_decl_893 p (a + b) = aux_decl_893 p a + aux_decl_893 p b := by
  simp only [aux_decl_893, Finsupp.mapDomain_add, aux_eq_lem_7971]

omit [Fact p.Prime] [Fintype ι] in
theorem aux_eq_zero_lem_1271 : aux_decl_893 p (0 : aux_sym_87 dep) = 0 := by
  simp only [aux_decl_893, Finsupp.mapDomain_zero, aux_lem_9788]

omit [Fact p.Prime] [Fintype ι] in
theorem finsupp_eq_lem_99 (v : aux_sym_384 dep) (s : ℕ) :
    aux_decl_893 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (aux_decl_442 v).1.2 * s) :=
  (congrArg (aux_sym_8248 p) (Finsupp.mapDomain_single (f := aux_decl_442))).trans (finsupp_eq_lem_24 _ _)

omit [DecidableEq ι] in
theorem aux_lt_lem_1310 (N : ℝ) : {a : aux_sym_87 dep | aux_sym_10383 p 1 a < N}.Finite := by
  have hinj : Function.Injective (Finsupp.mapDomain (aux_decl_442 (dep := dep)) : aux_sym_87 dep → aux_sym_87 dep) :=
    Function.LeftInverse.injective (g := Finsupp.mapDomain aux_decl_442) aux_eq_lem_14432
  refine ((aux_lt_lem_912 (p := p) (dep := dep) N).preimage hinj.injOn).subset fun a ha => ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, ← aux_eq_lem_5132, aux_eq_lem_14432]
  exact ha

omit [DecidableEq ι] in
theorem aux_lem_21576 (N : ℝ) : Module.Finite K (submoduleDef_105 p dep K 1 N) := by
  rw [submoduleDef_105, restrictSupport_eq_span]
  exact Module.Finite.span_of_finite K ((aux_lt_lem_1310 N).image _)

theorem finrank_eq_lem_15 (N : ℝ) :
    Module.finrank K (submoduleDef_105 p dep K 1 N) = Module.finrank K (aux_sym_5392 p dep K N) := by
  rw [finrank_lem_2]
  exact (Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)).trans (Nat.card_coe_set_eq _)

theorem linear_map_eq_lem_4 (π : AuxStruct4 K dep →ₗ[K] aux_sym_5392 p dep K N) (hlt : (submoduleDef_105 p dep K 1 N).map π = ⊤)
    (aux_sym_1561 : (submoduleDef_126 p dep K 1 N).map π = ⊥) : LinearMap.ker π = submoduleDef_126 p dep K 1 N := by
  classical
  have := aux_lem_21576 (p := p) (dep := dep) (K := K) N
  have hle : submoduleDef_126 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 aux_sym_1561
  have hinj : Function.Injective (π.domRestrict (submoduleDef_105 p dep K 1 N)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_eq_lem_15 N)).2 <|
      LinearMap.range_eq_top.1 (by rw [LinearMap.range_domRestrict, hlt])
  have hdis : submoduleDef_105 p dep K 1 N ⊓ LinearMap.ker π = ⊥ := (Submodule.eq_bot_iff _).2 fun φ hφ =>
    congrArg Subtype.val (hinj (a₁ := ⟨φ, (Submodule.mem_inf.1 hφ).1⟩) (a₂ := 0)
      (by simpa using (Submodule.mem_inf.1 hφ).2))
  have htop : submoduleDef_126 p dep K 1 N ⊔ submoduleDef_105 p dep K 1 N = ⊤ := eq_top_iff.2 fun Q _ => by
    rw [Q.as_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rcases lt_or_ge (aux_sym_10383 p 1 a) N with ha | ha
    · exact Submodule.mem_sup_right (by simp [submoduleDef_105, ha])
    · exact Submodule.mem_sup_left (by simp [submoduleDef_126, ha])
  rw [← top_inf_eq (LinearMap.ker π), ← htop, sup_inf_assoc_of_le _ hle, hdis, sup_bot_eq]

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
