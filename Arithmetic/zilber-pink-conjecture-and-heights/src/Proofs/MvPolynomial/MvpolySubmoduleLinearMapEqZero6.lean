module
public import Proofs.WittVector.WittMvpolySubmoduleEq65

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {N : ℝ}

theorem aux_eq_zero_lem_935 {I : aux_sym_87 dep} (hI : N ≤ aux_sym_377 p 1 I) (Q : aux_sym_8139 p dep K N) : D p K I Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  obtain ⟨b, hb, hab⟩ := aux_eq_lem_3130 ha
  refine (aux_iff_lem_1151.1 Q.2 b hb).not_ge (hI.trans ?_)
  rw [aux_eq_lem_4878 1 b, hab, ← aux_eq_lem_7971, ← aux_eq_lem_4878, aux_lem_25787]
  exact le_add_of_nonneg_left (aux_le_lem_931 (fun _ => zero_le_one) a)

theorem aux_le_lem_2654 {I : aux_sym_87 dep} {l : ι} (h : p ^ dep l ≤ aux_sym_8248 p I l) : (p : ℝ) ≤ aux_sym_377 p 1 I := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh : (p : ℝ) ^ dep l ≤ aux_sym_8248 p I l := by exact_mod_cast h
  simp only [sum_eq_lem_677, Pi.one_apply, one_mul]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => by positivity) (Finset.mem_univ l))
  rw [le_div_iff₀ (pow_pos hp _)]
  nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : AuxStruct4 A dep} {ν : ι → ℕ → A}

theorem of_linear_map_coeff_lem (h : AuxNs1793 p T) (hν : ∀ l i, ν l i ∈ submoduleCoeffDef p K T (Pi.single l (p ^ i)))
    (hT : AuxNs427 p K ν T) (ε : A →ₗ[K] aux_sym_5392 p dep K N) (hε : ∀ I, ε (T.coeff I) = aux_decl_138 p K N I)
    (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : aux_sym_87 dep | S (aux_decl_893 p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      aux_decl_558 p dep K N (restrictSupport K {a : aux_sym_87 dep | ¬ S (aux_sym_8248 p a)}) := by
  rw [submodule_eq_lem_57]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.span_le.2 ?_ : submoduleCoeffDef p K T (aux_decl_893 p a) ≤
      (Submodule.span K (aux_decl_138 p K N '' {I : aux_sym_87 dep | ¬ S (aux_sym_8248 p I)}ᶜ)).comap ε)
      (aux_mem_lem_92 h hν a)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.mem_comap.2 (Submodule.subset_span ⟨I, fun hn => hn (hI ▸ ha), (hε I).symm⟩)
  · rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, h_step_38556⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a (ha : aux_decl_893 p a = aux_sym_8248 p I) => ?_) hφ, ?_⟩
    · show S (aux_decl_893 p a)
      exact ha ▸ not_not.1 hI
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
  have h_step_47421 : (p : A) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap K A) (CharP.cast_eq_zero K p)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have aux_sym_6647 : ∀ I l i, dep l ≤ i → p ^ i ≤ aux_sym_8248 p I l → T.coeff I = 0 := fun I l i hi hle => by
    have aux_sym_8921 := hN.trans (aux_le_lem_2654 ((Nat.pow_le_pow_right hp1 hi).trans hle))
    refine hf ((h_step_48527 I).trans ((LinearMap.ext fun Q => Subtype.ext ?_).trans (map_zero f).symm))
    exact (h_step_13995 I Q).trans (aux_eq_zero_lem_935 aux_sym_8921 Q)
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, aux_sym_8200⟩ := hT.aux_lem_7490 hc K (Finset.univ.sup dep) fun I l => aux_sym_6647 I l _ (hM l)
  have h_step_12390 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    have hbot : submoduleCoeffDef p K T (Pi.single l (p ^ i)) = ⊥ := Submodule.span_eq_bot.2
      fun _ ⟨I, hI, e⟩ => e.trans (aux_sym_6647 I l i hi (by simp [hI]))
    simpa [hbot] using hν l i
  have hgr : AuxNs427 p K ν T := aux_sym_8200 ▸ prod_mem_lem_15 h_step_47421 h_step_12390 _
  have hε : ∀ I, ((aux_decl_632 p K N).comp f.toLinearMap) (T.coeff I) = aux_decl_138 p K N I := by
    intro I
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h_step_48527, coeff_eq_lem_92,
      ← coeff_eq_lem_158 (p := p) I (Q : AuxStruct4 K dep), ← h_step_13995]
    rfl
  refine ⟨_, of_linear_map_coeff_lem hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (prodDef_70 p dep c K z)) = val t (wittDef_21 p K z) := by
    rw [finset_prod_mem_lem hc.zero h_step_12390 hM, ← aux_sym_8200, ← aux_sym_1515, aux_sym_3628.eq_of_ring_hom_lem_69]
  have hinv : ∀ y y' : aux_sym_3628 p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q =>
    Subtype.ext (by rw [aux_sym_6778, aux_sym_6778, ← aux_eq_lem_2881, hy, aux_eq_lem_9178]; rfl)
  rw [← comap_eq_of_submodule_linear_map_lem (aux_sym_6778 (wittDef_21 p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
    mul_comm (prodDef_70 p dep c K z) φ, map_mul, he, aux_eq_lem_13621]

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
