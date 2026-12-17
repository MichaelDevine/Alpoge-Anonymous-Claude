import Proofs.WittVector.WittMvpolySubmodule79

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def auxDef_5219 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : aux_sym_384 fun _ : σ => n) : aux_sym_384 fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

private theorem aux_injective_lem_57 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (auxDef_5219 n e) := fun v w h => by
  have h₁ := congrArg (fun u : aux_sym_384 fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : aux_sym_384 fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem finsupp_eq_lem_122 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : aux_sym_87 fun _ : σ => n) : aux_sym_377 p ω (Finsupp.mapDomain (auxDef_5219 n e) a) = aux_sym_377 p (ω ∘ e) a := by
  simp only [aux_sym_377, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index
    (h := fun (i : aux_sym_384 fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * aux_sym_3308 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem finsupp_of_mvpoly_lem {R : Type} [CommRing R] {σ ι : Type} {n : ℕ}
    {e : σ → ι} (he : Function.Injective e) {A : MvPolynomial (aux_sym_384 fun _ : σ => n) R}
    {b : aux_sym_87 fun _ : ι => n} (hb : b ∈ (rename (auxDef_5219 n e) A).support) :
    ∃ a ∈ A.support, b = Finsupp.mapDomain (auxDef_5219 n e) a := by
  classical
  rw [support_rename_of_injective (aux_injective_lem_57 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem aux_mem_lem_1961 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : aux_sym_8528.auxDef_4972 K n σ} (hA : A ∈ submoduleDef_45 p _ K (ω ∘ e) γ) : rename (auxDef_5219 n e) A ∈ submoduleDef_45
        p _ K ω γ := by
  refine aux_sym_6919.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := finsupp_of_mvpoly_lem he hb
  rw [finsupp_eq_lem_122]
  exact aux_sym_6919.1 hA a ha

private theorem aux_mem_lem_1543 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : aux_sym_8528.auxDef_4972 K n σ} (hA : A ∈ submoduleDef_52 p _ K (ω ∘ e) γ) : rename (auxDef_5219 n e) A ∈ submoduleDef_52
        p _ K ω γ := by
  refine aux_iff_lem_1923.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := finsupp_of_mvpoly_lem he hb
  rw [finsupp_eq_lem_122]
  exact aux_iff_lem_1923.1 hA a ha

omit [Fact p.Prime] in
private theorem coeff_lem_79 {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (auxDef_5219 n e) ((aux_sym_3790 p (fun _ : σ => n) R s).coeff j) =
      (aux_sym_3790 p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
private theorem mvpoly_coeff_of_ring_hom_lem {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ)
    (j : ℕ) : MvPolynomial.map g ((aux_sym_3790 p (fun _ : σ => n) R s).coeff j) =
      (aux_sym_3790 p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem aux_eq_lem_10633 (e : σ → ι) : aux_sym_8528.aux_decl_258 p K n e = rename (auxDef_5219 n e) := by
  refine algHom_ext fun v => ?_
  have aux_sym_6589 : v.1.2 < n := v.2
  simp only [aux_sym_8528.aux_decl_258, ev, aeval_X, rename_X, aux_sym_3790, WittVector.coeff_mk, aux_sym_6589, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem aux_lem_13604 {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : aux_sym_3628 p ι S)
    (A : aux_sym_8528.auxDef_4972 K n σ) : ev K _ x (rename (auxDef_5219 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

private theorem aux_lem_3436 {κ : Type} (e : σ → ι) (r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n σ)) (F :
    aux_sym_8528.auxDef_4972 K n κ) :
    aux_sym_8528.aux_decl_258 p K n e (ev K _ r F) =
      ev K _ (fun i => WittVector.map (aux_sym_8528.aux_decl_258 p K n e).toRingHom (r i)) F := by
  have key : (aux_sym_8528.aux_decl_258 p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i =>
        WittVector.map (aux_sym_8528.aux_decl_258 p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

private def mvpolyRingHomDef_9 (e : σ → ι) :
    AuxStruct4 (aux_sym_8528.auxDef_4972 K n σ)
        (fun _ : σ => n) →+* AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) (fun _ : ι => n) :=
  (rename (R := aux_sym_8528.auxDef_4972 K n ι) (auxDef_5219 n e)).toRingHom.comp
    (MvPolynomial.map (rename (R := K) (auxDef_5219 n e)).toRingHom)

private theorem aux_eq_lem_7521 (e : σ → ι) (A : aux_sym_8528.auxDef_4972 K n σ) :
    aux_sym_1175 p _ K (rename (auxDef_5219 n e) A) = mvpolyRingHomDef_9 K e (aux_sym_1175 p _ K A) := by
  have h₁ (s : σ) : WittVector.map (mvpolyRingHomDef_9 K e)
      (aux_sym_3628.map (C : aux_sym_8528.auxDef_4972 K n σ →+* AuxStruct4 (aux_sym_8528.auxDef_4972 K n σ)
          (fun _ : σ => n)) (aux_sym_3790 p (fun _ : σ => n) K) s) =
      aux_sym_3628.map (C : aux_sym_8528.auxDef_4972 K n ι →+* AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι)
          (fun _ : ι => n)) (aux_sym_3790 p (fun _ : ι => n) K)
        (e s) := by
    ext j
    simp only [aux_sym_3628.map, WittVector.map_coeff, mvpolyRingHomDef_9, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_C, rename_C, coeff_lem_79]
  have h₂ (s : σ) : WittVector.map (mvpolyRingHomDef_9 K e) (aux_sym_3790 p
      (fun _ : σ => n) (aux_sym_8528.auxDef_4972 K n σ) s) =
      aux_sym_3790 p (fun _ : ι => n) (aux_sym_8528.auxDef_4972 K n ι) (e s) := by
    ext j
    simp only [WittVector.map_coeff, mvpolyRingHomDef_9, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [mvpoly_coeff_of_ring_hom_lem, coeff_lem_79]
  have key : (aux_sym_1175 p (fun _ : ι => n) K).toRingHom.comp (rename (auxDef_5219 n e)).toRingHom =
      (mvpolyRingHomDef_9 K e).comp (aux_sym_1175 p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [mvpolyRingHomDef_9, aux_sym_1175, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, aux_sym_1175, ev,
        aeval_X]
      rw [← WittVector.map_coeff (mvpolyRingHomDef_9 K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem finsupp_eq_lem_109 {e : σ → ι} (he : Function.Injective e) (I : aux_sym_87 fun _ : σ => n)
    (A : aux_sym_8528.auxDef_4972 K n σ) :
    aux_sym_8528.aux_decl_258 p K n e (D p K I A) = D p K (Finsupp.mapDomain (auxDef_5219 n e) I)
        (aux_sym_8528.aux_decl_258 p K n e A) := by
  rw [aux_eq_lem_10633]
  change rename (auxDef_5219 n e) ((aux_sym_1175 p _ K A).coeff I) = (aux_sym_1175 p _ K (rename (auxDef_5219 n e) A)).coeff _
  rw [aux_eq_lem_7521]
  simp only [mvpolyRingHomDef_9, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (aux_injective_lem_57 he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem eq_of_mvpoly_lem_95 (e : σ → ι) (h : MvPolynomial σ K) :
    aux_sym_8528.aux_decl_258 p K n e (aux_sym_2528 p _ K h) = aux_sym_2528 p _ K (rename e h) := by
  rw [aux_eq_lem_10633]
  have key : (rename (auxDef_5219 n e)).comp (aux_sym_2528 p (fun _ : σ => n) K) =
      (aux_sym_2528 p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, aux_sym_2528, aeval_X, rename_X, map_pow, coeff_lem_79]
  exact DFunLike.congr_fun key h

private theorem le_of_witt_lem_10 {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : aux_sym_3628 p κ
    (aux_sym_8528.auxDef_4972 K n σ))
    (r' : aux_sym_3628 p κ' (aux_sym_8528.auxDef_4972 K n ι)) (k : ℕ) (aux_sym_7719 : Function.Injective e')
    (hr : ∀ i, aux_sym_8528.wittCoeffDef_15 n (WittVector.map (aux_sym_8528.aux_decl_258 p K n e).toRingHom (r i)) (r'
        (e' i))) :
    (aux_sym_5167.aux_sym_8787 p K n k r).map (aux_sym_8528.aux_decl_258 p K n e).toLinearMap ≤ aux_sym_5167.aux_sym_8787 p
        K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  obtain ⟨hF₁, hF₂⟩ := Submodule.mem_inf.1 hF
  refine ⟨rename (auxDef_5219 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact aux_mem_lem_1543 p K aux_sym_7719 1 1 (by rwa [Pi.one_comp])
  · exact aux_mem_lem_1961 p K aux_sym_7719 1 k (by rwa [Pi.one_comp])
  · simp only [AlgHom.toLinearMap_apply]
    rw [aux_lem_13604, aux_lem_3436]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

theorem aux_sym_6574 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    aux_sym_8528.wittDef_13 p K n := by
  intro σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (auxDef_5219 n e) I, ?_, finsupp_eq_lem_109 p K he I⟩,
    fun S _ _ x A => by rw [aux_eq_lem_10633]; exact aux_lem_13604 p K e x A, eq_of_mvpoly_lem_95 p K e,
    fun e' r r' k aux_sym_7719 hr => le_of_witt_lem_10 p K e e' r r' k aux_sym_7719 hr⟩
  · rw [aux_eq_lem_10633]
    exact aux_mem_lem_1961 p K he τ γ hA
  · rw [finsupp_eq_lem_122, Pi.one_comp]

end aux_sym_4781.AuxNs5543
