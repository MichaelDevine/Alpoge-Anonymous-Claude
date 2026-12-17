module
public import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def aux_decl_138 (I : aux_sym_87 dep) : aux_sym_5392 p dep K N := (lcoeff K I).comp (aux_sym_8139 p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeff_eq_lem_92 (I : aux_sym_87 dep) (Q : aux_sym_8139 p dep K N) : aux_decl_138 p K N I Q = (Q : AuxStruct4 K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem iff_of_submodule_lem_23 {M : Submodule K (AuxStruct4 K dep)} {φ : aux_sym_5392 p dep K N} :
    φ ∈ aux_decl_558 p dep K N M ↔ ∀ Q : aux_sym_8139 p dep K N, (Q : AuxStruct4 K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aux_mem_lem_44 {I : aux_sym_87 dep} (hI : aux_sym_377 p 1 I < N) : (monomial I 1 : AuxStruct4 K dep) ∈ aux_sym_8139 p dep K N :=
  (monomial_mem_restrictSupport K).2 (Or.inl hI)

omit [DecidableEq ι] in
theorem aux_lt_lem_912 (N : ℝ) : {I : aux_sym_87 dep | aux_sym_377 p 1 I < N}.Finite :=
  (aux_le_lem_6122 (p := p) N).subset fun a (h : aux_sym_377 p 1 a < N) => (h.le : aux_sym_377 p 1 a ≤ N)

omit [DecidableEq ι] in
theorem sum_eq_lem_147 (φ : aux_sym_5392 p dep K N) :
    φ = ∑ I ∈ (aux_lt_lem_912 (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, aux_mem_lem_44 ((aux_lt_lem_912 N).mem_toFinset.1 I.2)⟩ • aux_decl_138 p K N I.1 := by
  refine LinearMap.ext fun Q => ?_
  have hQ : Q = ∑ I ∈ (aux_lt_lem_912 (p := p) (dep := dep) N).toFinset.attach,
      (Q : AuxStruct4 K dep).coeff I.1 • (⟨monomial I.1 1, aux_mem_lem_44 ((aux_lt_lem_912 N).mem_toFinset.1 I.2)⟩ :
        aux_sym_8139 p dep K N) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach _ fun I => (monomial I ((Q : AuxStruct4 K dep).coeff I) : AuxStruct4 K dep)]
    conv_lhs => rw [(Q : AuxStruct4 K dep).as_sum]
    refine Finset.sum_subset (fun I hI => (Set.Finite.mem_toFinset _).2 (aux_iff_lem_1151.1 Q.2 I hI)) fun I _ hI => ?_
    rw [notMem_support_iff.1 hI, map_zero]
  conv_lhs => rw [hQ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, coeff_eq_lem_92, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
theorem submodule_eq_lem_57 (U : Set (aux_sym_87 dep)) :
    aux_decl_558 p dep K N (restrictSupport K U) = Submodule.span K (aux_decl_138 p K N '' Uᶜ) := by
  apply le_antisymm
  · intro φ hφ
    rw [sum_eq_lem_147 φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · rw [iff_of_submodule_lem_23.1 hφ _ ((monomial_mem_restrictSupport K).2 (Or.inl hI)), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    refine iff_of_submodule_lem_23.2 fun Q hQ => ?_
    rw [coeff_eq_lem_92]
    by_contra h
    exact hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_6953 : aux_decl_558 p dep K N (submoduleDef_41 p dep K 1 N) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  exact LinearMap.ext fun Q => iff_of_submodule_lem_23.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_13314 : aux_decl_558 p dep K N (submoduleDef_52 p dep K 1 N) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine iff_of_submodule_lem_23.2 fun Q hQ => ?_
  have : Q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun a ha => absurd (aux_iff_lem_1151.1 Q.2 a ha) (not_lt.2 (aux_iff_lem_1923.1 hQ a ha))
  rw [this, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem comap_eq_of_submodule_linear_map_lem {u u' : Module.End K (aux_sym_8139 p dep K N)} {g : AuxStruct4 K dep →ₗ[K] AuxStruct4 K dep}
    (hu : ∀ Q, (u Q : AuxStruct4 K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q) (M : Submodule K (AuxStruct4 K dep)) :
    (aux_decl_558 p dep K N M).map u.dualMap = aux_decl_558 p dep K N (M.comap g) := by
  apply le_antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    refine iff_of_submodule_lem_23.2 fun Q hQ => iff_of_submodule_lem_23.1 hφ (u Q) ?_
    rwa [hu]
  · intro ψ hψ
    refine ⟨u'.dualMap ψ, iff_of_submodule_lem_23.2 fun Q hQ => iff_of_submodule_lem_23.1 hψ (u' Q) ?_, LinearMap.ext fun Q => ?_⟩
    · rwa [Submodule.mem_comap, ← hu, h]
    · simp only [LinearMap.dualMap_apply, h']

def aux_decl_893 (p : ℕ) (a : aux_sym_87 dep) : ι → ℕ := aux_sym_8248 p (a.mapDomain aux_decl_442)

variable (p dep) in
def auxDef_11020 (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem aux_eq_lem_4878 (ω : ι → ℝ) (a : aux_sym_87 dep) : aux_sym_377 p ω a = auxDef_11020 p dep ω (aux_sym_8248 p a) := sum_eq_lem_677 ω a

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_14432 (a : aux_sym_87 dep) : (a.mapDomain (aux_decl_442 (dep := dep))).mapDomain aux_decl_442 = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (aux_decl_442 ∘ aux_decl_442 : aux_sym_384 dep → aux_sym_384 dep) = id := funext aux_eq_lem_37
  rw [this, Finsupp.mapDomain_id]

theorem aux_eq_lem_13825 (ω : ι → ℝ) (a : aux_sym_87 dep) : aux_sym_10383 p ω a = auxDef_11020 p dep ω (aux_decl_893 p a) := by
  rw [aux_decl_893, ← aux_eq_lem_4878, ← aux_eq_lem_5132, aux_eq_lem_14432]

omit [Fact p.Prime] [Fintype ι] in
theorem aux_eq_lem_7971 (a b : aux_sym_87 dep) : aux_sym_8248 p (a + b) = aux_sym_8248 p a + aux_sym_8248 p b := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_9788 : aux_sym_8248 p (0 : aux_sym_87 dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem finsupp_eq_lem_24 (v : aux_sym_384 dep) (s : ℕ) : aux_sym_8248 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  rw [aux_sym_8248, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [Fact p.Prime] [Fintype ι] in
theorem aux_eq_lem_14611 (a b : aux_sym_87 dep) : aux_decl_893 p (a + b) = aux_decl_893 p a + aux_decl_893 p b := by
  rw [aux_decl_893, Finsupp.mapDomain_add, aux_eq_lem_7971, aux_decl_893, aux_decl_893]

omit [Fact p.Prime] [Fintype ι] in
theorem aux_eq_zero_lem_1271 : aux_decl_893 p (0 : aux_sym_87 dep) = 0 := by
  rw [aux_decl_893, Finsupp.mapDomain_zero, aux_lem_9788]

omit [Fact p.Prime] [Fintype ι] in
theorem finsupp_eq_lem_99 (v : aux_sym_384 dep) (s : ℕ) :
    aux_decl_893 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (aux_decl_442 v).1.2 * s) := by
  rw [aux_decl_893, Finsupp.mapDomain_single, finsupp_eq_lem_24]
  rfl

omit [DecidableEq ι] in
theorem aux_lt_lem_1310 (N : ℝ) : {a : aux_sym_87 dep | aux_sym_10383 p 1 a < N}.Finite := by
  refine ((aux_lt_lem_912 (p := p) (dep := dep) N).image (Finsupp.mapDomain aux_decl_442)).subset fun a ha => ?_
  refine ⟨a.mapDomain aux_decl_442, ?_, aux_eq_lem_14432 a⟩
  rwa [Set.mem_ofPred_eq, ← aux_eq_lem_5132, aux_eq_lem_14432]

omit [DecidableEq ι] in
theorem aux_lem_21576 (N : ℝ) : Module.Finite K (submoduleDef_105 p dep K 1 N) :=
  have := (aux_lt_lem_1310 (p := p) (dep := dep) N).to_subtype
  Module.Finite.of_basis (basisRestrictSupport K _)

theorem finrank_eq_lem_15 (N : ℝ) : Module.finrank K (submoduleDef_105 p dep K 1 N) = Module.finrank K (aux_sym_5392 p dep K N) := by
  rw [finrank_lem_2]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)

theorem linear_map_eq_lem_4 (π : AuxStruct4 K dep →ₗ[K] aux_sym_5392 p dep K N) (hlt : (submoduleDef_105 p dep K 1 N).map π = ⊤)
    (aux_sym_1561 : (submoduleDef_126 p dep K 1 N).map π = ⊥) : LinearMap.ker π = submoduleDef_126 p dep K 1 N := by
  classical
  have hle : submoduleDef_126 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 aux_sym_1561
  refine le_antisymm (fun φ hφ => ?_) hle
  have := aux_lem_21576 (p := p) (dep := dep) (K := K) N
  have hinj : Function.Injective (π.domRestrict (submoduleDef_105 p dep K 1 N)) := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_eq_lem_15 N), ← LinearMap.range_eq_top,
      LinearMap.range_domRestrict, hlt]
  have hsup : submoduleDef_105 p dep K 1 N ⊔ submoduleDef_126 p dep K 1 N = ⊤ := by
    rw [submoduleDef_105, submoduleDef_126, restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, ← restrictSupport_univ]
    congr 1
    ext a
    simpa using lt_or_ge _ _
  obtain ⟨φ₁, h₁, φ₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : φ ∈ _ ⊔ _)
  have h0 : π φ₁ = 0 := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (hle h₂), add_zero] at hφ
    exact hφ
  have : (⟨φ₁, h₁⟩ : submoduleDef_105 p dep K 1 N) = 0 := hinj (by rw [map_zero]; exact h0)
  rw [show φ₁ = 0 from congrArg Subtype.val this, zero_add]
  exact h₂

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
