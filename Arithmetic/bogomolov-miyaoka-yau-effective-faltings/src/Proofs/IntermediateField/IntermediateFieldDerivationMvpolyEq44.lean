module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5671
open MvPolynomial Module

private theorem aeval_eq_of_mvpoly_alg_hom_lem_11 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem lin_indep_lem_62 {F : Type} [Field F] {m g : ℕ} {e : Fin m → Fin g → F}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent F e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s'
  have := congrFun hc (σ s')
  simpa [Finset.sum_apply, h] using this

variable (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  {K₀ : Type} [Field K₀] [Algebra S.k K₀]

private theorem aux_lem_544 (ι : K₀ →ₐ[S.k] K) (D : Derivation S.k K₀ K₀) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (ι t) = ι (D t) := by
  letI : Algebra K₀ K := ι.toRingHom.toAlgebra
  haveI : IsScalarTower S.k K₀ K := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  obtain ⟨D₁, h_step_41229⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (E := S.k) (C := K₀) (K := K) D
  obtain ⟨D', hD'⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (E := S.k) (C := S.E) D₁ fun x =>
    IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 D₁ (Algebra.IsAlgebraic.isAlgebraic x).algebraMap
  exact ⟨D', fun t => (hD' _).trans (h_step_41229 t)⟩

private theorem eq_zero_of_intermediate_field_derivation_lem_9 {L : Type} [Field L] [Algebra S.k L] {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L}
    (hx : S.ω.auxDef_5983 o x) (hadj : IntermediateField.adjoin S.k (Set.range x) = ⊤) (D : Derivation S.k L L)
    (h : ∀ a, S.ω.aux_sym_42 a o x D = 0) : D = 0 := by
  have hl := S.spanning L o x hx D h
  ext t
  rw [Derivation.zero_apply]
  have ht : t ∈ IntermediateField.adjoin S.k (Set.range x) := hadj ▸ IntermediateField.mem_top
  exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (S := Set.range x) (by rintro _ ⟨l, rfl⟩; exact hl l)
    (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.k (Set.range x)))

private theorem aeval_sum_eq_of_derivation_lem_8 {P : S.G.AuxStruct13 K} (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → K₀} (hξ : S.ω.auxDef_5983 o ξ) (h_step_39708 : P.AuxNs346 fun l => ι (ξ l)) (D : Derivation S.E K K)
    (a : Fin S.ω.g) : S.derivationDef_128 D P a = ∑ l, ι (aeval ξ (S.ω.c a o l)) * D (ι (ξ l)) := by
  have h_step_28908 : S.ω.auxDef_5983 o fun l => ι (ξ l) :=
    ⟨hξ.1, show ι (ξ o) = 1 by rw [hξ.2.1, map_one], fun i => by rw [aeval_eq_of_mvpoly_alg_hom_lem_11, hξ.2.2 i, map_zero]⟩
  change S.G.aux_sym_198 S.homogeneous a (D.restrictScalars S.k) P = _
  rw [AuxNs3590.AuxNs4382.aux_lem_11449 S.G S.homogeneous a _ h_step_39708 h_step_28908]
  simp only [AuxNs3590.aux_sym_42, aeval_eq_of_mvpoly_alg_hom_lem_11, Derivation.coe_restrictScalars]

private theorem eq_of_derivation_lem_296 {P : S.G.AuxStruct13 K} (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → K₀} (hξ : S.ω.auxDef_5983 o ξ) (h_step_39708 : P.AuxNs346 fun l => ι (ξ l)) (D : Derivation S.k K₀ K₀)
    (D' : Derivation S.E K K) (hD' : ∀ t, D' (ι t) = ι (D t)) :
    S.derivationDef_128 D' P = fun a => ι (S.ω.aux_sym_42 a o ξ D) := by
  funext a
  rw [aeval_sum_eq_of_derivation_lem_8 S ι hξ h_step_39708 D' a]
  simp only [AuxNs3590.aux_sym_42, map_sum, map_mul, hD']

private theorem derivation_submodule_mem_of_intermediate_field_lem {P : S.G.AuxStruct13 K} (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → K₀} (hξ : S.ω.auxDef_5983 o ξ) (hadj : IntermediateField.adjoin S.k (Set.range ξ) = ⊤)
    (h_step_39708 : P.AuxNs346 fun l => ι (ξ l)) (D : Derivation S.E K K) :
    S.derivationDef_128 D P ∈ Submodule.span K (Set.range fun (D₀ : Derivation S.k K₀ K₀) a => ι (S.ω.aux_sym_42 a o ξ D₀)) := by
  classical
  letI : Algebra K₀ K := ι.toRingHom.toAlgebra
  haveI : IsScalarTower S.k K₀ K := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  obtain ⟨n, y, hy⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (E := S.k) (C := K₀) (K := K₀) hadj
  obtain ⟨b₀, hb₀⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (K := K₀) hy
  have hsum : ∀ (f : Fin n → Derivation S.k K₀ K) (t : K₀), (∑ i, f i) t = ∑ i, f i t := fun f t => by
    change ((∑ i, f i : Derivation S.k K₀ K) : K₀ →ₗ[S.k] K) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have h_step_50466 : ∀ t : K₀, D (ι t) = ∑ i, D (ι (y i)) * ι (b₀ i t) := by
    intro t
    let δ : Derivation S.k K₀ K := (D.restrictScalars S.k).compAlgebraMap K₀ -
      ∑ i, D (ι (y i)) • (Algebra.linearMap K₀ K).compDer (b₀ i)
    have hδ : ∀ t, δ t = D (ι t) - ∑ i, D (ι (y i)) * ι (b₀ i t) := fun t => by
      simp only [δ, Derivation.sub_apply, hsum, Derivation.smul_apply, smul_eq_mul]
      rfl
    have h0 : δ t = 0 := IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 δ (S := Set.range y) (by
        rintro _ ⟨j, rfl⟩
        rw [hδ, sub_eq_zero]
        simp only [hb₀, apply_ite ι, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]) (hy.isAlgebraic_field.isAlgebraic t)
    rw [hδ, sub_eq_zero] at h0
    exact h0
  have aux_sym_446 : ∀ l, D (ι (ξ l)) = ∑ i, D (ι (y i)) * ι (b₀ i (ξ l)) := fun l => h_step_50466 (ξ l)
  have aux_sym_6589 : S.derivationDef_128 D P = ∑ i, D (ι (y i)) • fun a => ι (S.ω.aux_sym_42 a o ξ (b₀ i)) := by
    funext a
    rw [aeval_sum_eq_of_derivation_lem_8 S ι hξ h_step_39708 D a]
    simp only [aux_sym_446, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AuxNs3590.aux_sym_42, map_sum, map_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  rw [aux_sym_6589]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b₀ i, rfl⟩)

private theorem alg_hom_mem_of_intermediate_field_derivation_lem_2 {P : S.G.AuxStruct13 K} (hA : S.AuxNs5559 P P) (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → K₀} (hξ : S.ω.auxDef_5983 o ξ) (hadj : IntermediateField.adjoin S.k (Set.range ξ) = ⊤)
    (h_step_39708 : P.AuxNs346 fun l => ι (ξ l)) {m : ℕ} (u : Fin m → Fin S.ω.g → K₀) (σ : Fin m → Fin S.ω.g)
    (h_step_42657 : ∀ s s', u s (σ s') = if s = s' then 1 else 0)
    (hu : ∀ s, ∃ D₀ : Derivation S.k K₀ K₀, (fun a => S.ω.aux_sym_42 a o ξ D₀) = u s)
    (hrep : ∀ D₀ : Derivation S.k K₀ K₀,
      (fun a => S.ω.aux_sym_42 a o ξ D₀) = ∑ s, S.ω.aux_sym_42 (σ s) o ξ D₀ • u s) :
    ∀ s a, ι (u s a) ∈ Set.range (algebraMap S.E K) := by
  classical
  obtain ⟨m', p', e', lam, -, hN, aux_sym_6910⟩ := S.submodule_lin_indep_iff_lem P
  let w : Fin m → Fin S.ω.g → K := fun s a => ι (u s a)
  have h_step_38512 : ∀ s s', w s (σ s') = if s = s' then 1 else 0 := by
    intro s s'
    simp only [w, h_step_42657, apply_ite ι, map_one, map_zero]
  have h_step_48668 : ∀ D : Derivation S.E K K,
      S.derivationDef_128 D P ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e' j a)) := by
    intro D
    refine (aux_sym_6910 K _).1 fun i => hA (lam i) (fun v aux_sym_6589 => ?_) D
    have h1 := (aux_sym_6910 S.E v).2 (by simpa using (hN v).1 aux_sym_6589)
    simpa [smul_eq_mul] using h1 i
  have h_step_45386 : ∀ D : Derivation S.E K K, S.derivationDef_128 D P ∈ Submodule.span K (Set.range w) := by
    intro D
    refine Submodule.span_le.2 ?_ (derivation_submodule_mem_of_intermediate_field_lem S ι hξ hadj h_step_39708 D)
    rintro _ ⟨D₀, rfl⟩
    have h2 : (fun a => ι (S.ω.aux_sym_42 a o ξ D₀)) = ∑ s, ι (S.ω.aux_sym_42 (σ s) o ξ D₀) • w s := by
      funext a
      have := congrFun (hrep D₀) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, map_sum]
      simp only [map_mul, w]
    show (fun a => ι (S.ω.aux_sym_42 a o ξ D₀)) ∈ Submodule.span K (Set.range w)
    rw [h2]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  let Φ : (Fin S.ω.g → K) →ₗ[K] (Fin S.ω.g → K) :=
    LinearMap.id - ∑ s, (LinearMap.proj (R := K) (φ := fun _ : Fin S.ω.g => K) (σ s)).smulRight (w s)
  have hΦ : ∀ x, Φ x = x - ∑ s, x (σ s) • w s := fun x => by
    simp [Φ, LinearMap.sub_apply, LinearMap.sum_apply]
  have aux_sym_4200 : ∀ x ∈ Submodule.span K (Set.range w), x = ∑ s, x (σ s) • w s := by
    intro x hx
    have hle : Submodule.span K (Set.range w) ≤ LinearMap.ker Φ := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hΦ, sub_eq_zero]
      funext a
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, h_step_38512, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have := hle hx
    rwa [LinearMap.mem_ker, hΦ, sub_eq_zero] at this
  have h_step_2799 : ∀ s, ∃ x : Fin S.ω.g → S.E, x ∈ Submodule.span S.E (Set.range e') ∧
      ∀ s', x (σ s') = if s = s' then 1 else 0 := by
    intro s
    let R' := Submodule.span S.E (Set.range fun j (s' : Fin m) => e' j (σ s'))
    have hδ : (fun s' : Fin m => if s = s' then (1 : S.E) else 0) ∈ R' := by
      by_contra hno
      obtain ⟨f, hf, hfR⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hno inferInstance
      have aux_sym_706 : ∀ j, f (fun s' => e' j (σ s')) = 0 := fun j => by
        have : f (fun s' => e' j (σ s')) ∈ R'.map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
        rw [hfR] at this
        exact (Submodule.mem_bot _).1 this
      obtain ⟨D₀, h_step_19176⟩ := hu s
      obtain ⟨D', hD'⟩ := aux_lem_544 S ι D₀
      have hws : w s ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e' j a)) := by
        have h1 := h_step_48668 D'
        rw [eq_of_derivation_lem_296 S ι hξ h_step_39708 D₀ D' hD'] at h1
        have hwe : w s = fun a => ι (S.ω.aux_sym_42 a o ξ D₀) :=
          funext fun a => by simp only [w, ← congrFun h_step_19176 a]
        rw [hwe]
        exact h1
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hws
      have h_step_44582 : ∀ t, (if s = t then (1 : K) else 0) = ∑ j, c j * algebraMap S.E K (e' j (σ t)) := by
        intro t
        have := congrFun hc (σ t)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [this, h_step_38512]
      have key : algebraMap S.E K (f fun s' => if s = s' then 1 else 0) = 0 := by
        rw [LinearMap.pi_apply_eq_sum_univ f, map_sum]
        calc ∑ t, algebraMap S.E K ((if s = t then (1 : S.E) else 0) • f fun j => if t = j then 1 else 0)
            = ∑ t, (∑ j, c j * algebraMap S.E K (e' j (σ t))) *
                algebraMap S.E K (f fun j => if t = j then 1 else 0) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← h_step_44582, smul_eq_mul, map_mul, apply_ite (algebraMap S.E K), map_one, map_zero]
          _ = ∑ j, c j * algebraMap S.E K (∑ t, e' j (σ t) * f fun j => if t = j then 1 else 0) := by
              simp only [Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
          _ = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have h3 := aux_sym_706 j
              rw [LinearMap.pi_apply_eq_sum_univ f] at h3
              simp only [smul_eq_mul] at h3
              rw [h3, map_zero, mul_zero]
      exact hf ((map_eq_zero_iff _ (algebraMap S.E K).injective).1 key)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.E).1 hδ
    refine ⟨∑ j, c j • e' j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
      fun s' => ?_⟩
    have := congrFun hc s'
    simpa [Finset.sum_apply] using this
  intro s a
  obtain ⟨x, h_step_14239, h_step_38859⟩ := h_step_2799 s
  obtain ⟨D, hD⟩ := (hN x).2 h_step_14239
  have hxw : (fun a => algebraMap S.E K (x a)) ∈ Submodule.span K (Set.range w) := hD ▸ h_step_45386 D
  have hd : w s - (fun a => algebraMap S.E K (x a)) ∈ Submodule.span K (Set.range w) :=
    Submodule.sub_mem _ (Submodule.subset_span ⟨s, rfl⟩) hxw
  have h0 := aux_sym_4200 _ hd
  have hz : ∀ t, (w s - fun a => algebraMap S.E K (x a)) (σ t) = 0 := fun t => by
    simp only [Pi.sub_apply, h_step_38512, h_step_38859, apply_ite (algebraMap S.E K), map_one, map_zero, sub_self]
  simp only [hz, zero_smul, Finset.sum_const_zero] at h0
  exact ⟨x a, (congrFun (sub_eq_zero.1 h0) a).symm⟩

theorem derivation_lin_indep_eq_of_intermediate_field_lem {P : S.G.AuxStruct13 K} (hA : S.AuxNs5559 P P)
    (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K₀}
    (hξ : S.ω.auxDef_5983 o ξ) (hadj : IntermediateField.adjoin S.k (Set.range ξ) = ⊤)
    (h_step_39708 : P.AuxNs346 fun l => ι (ξ l)) (halg : ∀ c : K₀, IsAlgebraic S.k c → c ∈ Set.range (algebraMap S.k K₀)) :
    ∃ (n : ℕ) (D : Basis (Fin n) K₀ (Derivation S.k K₀ K₀)) (e : Fin n → Fin S.ω.g → S.k),
      LinearIndependent S.k e ∧ (∀ i a, S.ω.aux_sym_42 a o ξ (D i) = algebraMap S.k K₀ (e i a)) ∧
      ∀ i, ∃ D' : Derivation S.E K K, ∀ t, D' (ι t) = ι (D i t) := by
  classical
  let val : Derivation S.k K₀ K₀ →ₗ[K₀] (Fin S.ω.g → K₀) :=
    { toFun := fun D a => S.ω.aux_sym_42 a o ξ D
      map_add' := fun D D' => by
        funext a
        simp [AuxNs3590.aux_sym_42, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext a
        simp [AuxNs3590.aux_sym_42, Finset.mul_sum, mul_left_comm] }
  obtain ⟨m, u, σ, huV, h_step_42657, hrep⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 (LinearMap.range val)
  choose D₀ h_step_19176 using fun s => LinearMap.mem_range.1 (huV s)
  have hinj : ∀ D, val D = 0 → D = 0 := fun D h => eq_zero_of_intermediate_field_derivation_lem_9 S hξ hadj D fun a => congrFun h a
  have hli : LinearIndependent K₀ D₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s'
    have := congrFun (congrArg val hc) (σ s')
    simpa [map_sum, h_step_19176, Finset.sum_apply, h_step_42657] using this
  have aux_sym_2720 : ⊤ ≤ Submodule.span K₀ (Set.range D₀) := by
    intro D _
    have h := hrep (val D) (LinearMap.mem_range_self val D)
    have hD : D = ∑ s, val D (σ s) • D₀ s := by
      refine sub_eq_zero.1 (hinj _ ?_)
      rw [map_sub, map_sum]
      simp only [map_smul, h_step_19176]
      rw [← h, sub_self]
    rw [hD]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hE := alg_hom_mem_of_intermediate_field_derivation_lem_2 S hA ι hξ hadj h_step_39708 u σ h_step_42657 (fun s => ⟨D₀ s, h_step_19176 s⟩)
    (fun D => hrep (val D) (LinearMap.mem_range_self val D))
  have hk : ∀ s a, u s a ∈ Set.range (algebraMap S.k K₀) := by
    intro s a
    obtain ⟨x, hx⟩ := hE s a
    refine halg _ ((isAlgebraic_algHom_iff ι ι.toRingHom.injective).1 ?_)
    rw [← hx]
    exact (Algebra.IsAlgebraic.isAlgebraic x).algebraMap
  choose e he using hk
  refine ⟨m, Basis.mk hli aux_sym_2720, e, lin_indep_lem_62 (σ := σ) fun s s' => ?_, fun i a => ?_, fun i => ?_⟩
  · apply (algebraMap S.k K₀).injective
    rw [he, h_step_42657, apply_ite (algebraMap S.k K₀), map_one, map_zero]
  · rw [Basis.mk_apply, he]
    exact congrFun (h_step_19176 i) a
  · rw [Basis.mk_apply]
    exact aux_lem_544 S ι (D₀ i)

end AuxNs3019.AuxNs3294.AuxNs5671
