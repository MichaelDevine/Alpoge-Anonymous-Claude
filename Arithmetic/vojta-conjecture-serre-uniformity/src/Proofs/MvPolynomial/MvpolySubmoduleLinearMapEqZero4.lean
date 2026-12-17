module
public import Proofs.WittVector.WittMvpolySubmoduleEq2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

theorem aux_eq_zero_lem_935 {I : aux_sym_87 dep} (hI : N ≤ aux_sym_377 p 1 I) (Q : aux_sym_8139 p dep K N) : D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨b, hb, hab⟩ := aux_eq_lem_3130 ha
  have h1 : aux_sym_377 p 1 b = aux_sym_377 p 1 (a + I) := by rw [aux_eq_lem_4878, aux_eq_lem_4878, hab, aux_eq_lem_7971]
  have h2 := aux_iff_lem_1151.1 Q.2 b hb
  have h3 := aux_le_lem_931 (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [aux_lem_25787] at h1
  linarith

theorem aux_le_lem_2654 {I : aux_sym_87 dep} {l : ι} (h : p ^ dep l ≤ aux_sym_8248 p I l) : (p : ℝ) ≤ aux_sym_377 p 1 I := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [sum_eq_lem_677]
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => by simp only [Pi.one_apply]; positivity) (Finset.mem_univ l))
  have h' : (p : ℝ) ^ dep l ≤ aux_sym_8248 p I l := by exact_mod_cast h
  rw [Pi.one_apply, one_mul, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact mul_le_mul_of_nonneg_right h' hp.le

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : AuxStruct4 A dep} {ν : ι → ℕ → A}

theorem of_linear_map_coeff_lem (h : AuxNs1793 p T) (hν : ∀ l i, ν l i ∈ submoduleCoeffDef p K T (Pi.single l (p ^ i)))
    (hT : AuxNs427 p K ν T) (ε : A →ₗ[K] aux_sym_5392 p dep K N) (hε : ∀ I, ε (T.coeff I) = aux_decl_138 p K N I) (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : aux_sym_87 dep | S (aux_decl_893 p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      aux_decl_558 p dep K N (restrictSupport K {a : aux_sym_87 dep | ¬ S (aux_sym_8248 p a)}) := by
  rw [submodule_eq_lem_57]
  apply le_antisymm
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.map_span_le ε _ _).2 ?_ ⟨_, aux_mem_lem_92 h hν a, rfl⟩
    rintro _ ⟨I, hI, rfl⟩
    rw [hε]
    exact Submodule.subset_span ⟨I, fun h => h (hI ▸ ha), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, h_step_38556⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a ha => ?_) hφ, ?_⟩
    · rw [Set.mem_ofPred_eq, show aux_decl_893 p a = aux_sym_8248 p I from ha]
      exact not_not.1 hI
    · rw [LinearMap.comp_apply, h_step_38556, hε]
end image

variable (p K N) in
def aux_decl_632 : Module.End K (aux_sym_8139 p dep K N) →ₗ[K] aux_sym_5392 p dep K N := LinearMap.llcomp K _ _ _ (aux_decl_138 p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_13621 (u u' : Module.End K (aux_sym_8139 p dep K N)) :
    aux_decl_632 p K N (u * u') = u'.dualMap (aux_decl_632 p K N u) := rfl

theorem aux_lem_8729 [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : WittStruct2 p c) (hN : N ≤ p) :
    ∃ π : AuxStruct4 K dep →ₗ[K] aux_sym_5392 p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : aux_sym_87 dep | S (aux_decl_893 p a)}).map π =
        aux_decl_558 p dep K N (restrictSupport K {a : aux_sym_87 dep | ¬ S (aux_sym_8248 p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (AuxStruct4 K dep)), B.map π = aux_decl_558 p dep K N M →
        (B.map (LinearMap.mulLeft K (prodDef_70 p dep c K z))).map π =
          aux_decl_558 p dep K N (M.comap (aux_sym_79 dep K (wittDef_21 p K z)).toLinearMap) := by
  obtain ⟨t, ht, h_step_13995, aux_sym_6778⟩ := aux_lem_5800 (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, h_step_48527, aux_sym_1515⟩ := ht.aux_eq_lem_93
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have aux_sym_6647 : ∀ I l i, dep l ≤ i → p ^ i ≤ aux_sym_8248 p I l → T.coeff I = 0 := fun I l i hi h => by
    apply hf
    rw [h_step_48527, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [h_step_13995]
    exact aux_eq_zero_lem_935 (hN.trans (aux_le_lem_2654 ((Nat.pow_le_pow_right hp1 hi).trans h))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, aux_sym_8200⟩ := hT.aux_lem_7490 hc K (Finset.univ.sup dep) fun I l => aux_sym_6647 I l _ (hM l)
  have h_step_12390 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact aux_sym_6647 I l i hi (by rw [hI, Pi.single_eq_same])
  have hgr : AuxNs427 p K ν T := aux_sym_8200 ▸ prod_mem_lem_15 hp h_step_12390 _
  have hε : ∀ I, ((aux_decl_632 p K N).comp f.toLinearMap) (T.coeff I) = aux_decl_138 p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h_step_48527, coeff_eq_lem_92, ← coeff_eq_lem_158 (p := p), ← h_step_13995]
    rfl
  refine ⟨_, of_linear_map_coeff_lem hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (prodDef_70 p dep c K z)) = val t (wittDef_21 p K z) := by
    rw [finset_prod_mem_lem hc.zero h_step_12390 hM, ← aux_sym_8200, ← aux_sym_1515, aux_sym_3628.eq_of_ring_hom_lem_69]
  have hinv : ∀ y y' : aux_sym_3628 p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' h Q => by
    apply Subtype.ext
    rw [aux_sym_6778, aux_sym_6778, ← aux_eq_lem_2881, h, aux_eq_lem_9178, AlgHom.id_apply]
  rw [← comap_eq_of_submodule_linear_map_lem (aux_sym_6778 (wittDef_21 p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, aux_eq_lem_13621]

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
