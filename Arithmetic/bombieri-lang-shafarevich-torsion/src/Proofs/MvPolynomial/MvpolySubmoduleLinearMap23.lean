import Proofs.NumberField.NumberFieldMvpolyIdeal3
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem
set_option autoImplicit false

open MvPolynomial IsLocalRing
namespace aux_sym_7646.F
theorem aux_lem_30294 : AuxStruct136 → auxDef_14181 → mvpolyIdealDef_43 → idealDef_107 := by
  intro o aux_sym_6360 aux_sym_3081 N n K _ _ O π I aux_sym_7164 aux_sym_4779 aux_sym_10448 st hom h_step_29777 P ⟨hP, _, le, ⟨l, hl⟩, e, a, ha⟩ m
  have aux_sym_6695 : I.IsPrime := by
    obtain ⟨Q, p, q, -⟩ := aux_sym_10448.integral K (RingHom.id K)
    rw [show MvPolynomial.map (RingHom.id K) = RingHom.id (aux_sym_123 N K) from RingHom.ext MvPolynomial.map_id, Ideal.map_id] at q
    exact (show Q = I from (Ideal.ext q).trans st) ▸ p
  have h_step_6235 := aux_sym_6360 N n K O π I aux_sym_7164 aux_sym_4779 aux_sym_10448 st hom h_step_29777
  obtain ⟨J, aux_sym_5952⟩ : ∃ J, J = I.comap (MvPolynomial.map O.subtype) := ⟨_, rfl⟩
  have h_step_20234 : ∀ p, p ∈ J ↔ MvPolynomial.map O.subtype p ∈ I := fun p => aux_sym_5952 ▸ Iff.rfl
  have h_step_39042 : J.IsPrime := aux_sym_5952 ▸ Ideal.comap_isPrime _ I
  beta_reduce at h_step_6235
  rw [← aux_sym_5952] at h_step_6235 le ha ⊢
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  have aux_sym_5761 : ∀ j, G j ∈ J := fun j => hG.le (Submodule.subset_span ⟨j, rfl⟩)
  have gp : ∀ p, eval₂ ((algebraMap (aux_sym_123 N O) P.ResidueField).comp C) (algebraMap (aux_sym_123 N O) P.ResidueField ∘ X) p = 0 ↔ p ∈ P := fun p => by
    rw [← eval₂_comp_left, eval₂_eta, Ideal.algebraMap_residueField_eq_zero]
  obtain ⟨ι, κ, h, h1, h2⟩ := h_step_6235 q G hG _ _ _ ⟨fun z => hl (Ideal.algebraMap_residueField_eq_zero.1 (congrFun z l)), fun f u => (gp f).2 (le (Ideal.mem_sup_left (hG.le u)))⟩
  replace h2 := mt (gp _).2 h2
  have aux_sym_4502 : ∀ e, X l ^ e ∉ P := fun e u => hl (hP.mem_of_pow_mem e u)
  have hr : ∀ r : O, residue O r = 0 ↔ π ∣ r := fun r => by rw [residue_eq_zero_iff, aux_sym_4779.maximalIdeal_eq, Ideal.mem_span_singleton]
  refine aux_sym_5841.aux_decl_21 aux_sym_4779 (Subtype.val : {i // i ∉ Set.range κ} → Fin N) (fun u => aux_sym_6695.ne_top (I.eq_top_of_isUnit_mem ((h_step_20234 _).1 u) ?_)) le hl (fun U u => ?_) (fun L _ φ i F => ?_) m
  · rw [map_C]
    exact (IsUnit.mk0 (O.subtype π) fun z => aux_sym_4779.ne_zero (Subtype.ext z)).map C
  · have sj := MvPolynomial.map_surjective (σ := Fin N) (residue O) residue_surjective
    have aux_sym_6806 : RingHom.ker (MvPolynomial.map (σ := Fin N) (residue O)) ≤ P := fun f z => le (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ((C_dvd_iff_map_hom_eq_zero _ π hr f).2 z)))
    have aux_sym_8069 : ∀ f, MvPolynomial.map (residue O) f ∈ P.map (MvPolynomial.map (residue O)) → f ∈ P := fun f v => sup_le le_rfl aux_sym_6806 ((Ideal.comap_map_of_surjective _ sj P).le v)
    refine (C_dvd_iff_map_hom_eq_zero _ π hr U).2 (aux_sym_3081 N _ _ (fun j => MvPolynomial.map (residue O) (G (ι j))) κ _ (Ideal.map_isPrime_of_surjective sj aux_sym_6806)
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.mem_map_of_mem _ (le (Ideal.mem_sup_left (aux_sym_5761 _))))) (fun v => h2 (P.mul_mem_left h (aux_sym_8069 _ (aux_sym_5841.of_ring_hom_lem_107 (residue O) G ι κ ▸ v))))
      (fun f v => ?_) _ (by rw [← map_rename]; exact Ideal.mem_map_of_mem _ u))
    obtain ⟨f, rfl⟩ := sj f
    obtain ⟨r, w⟩ := (ha l).2.2 f (aux_sym_8069 f v) l
    obtain ⟨b, aux_sym_8407, _, c1, e1⟩ := Submodule.mem_sup.1 w
    refine ⟨MvPolynomial.map (residue O) (h * (X l ^ r * a l)), fun z => (hP.mem_or_mem (aux_sym_8069 _ z)).elim (fun z => h2 (P.mul_mem_right _ z)) fun z => (hP.mem_or_mem z).elim (aux_sym_4502 r)
      fun z => aux_sym_4502 e (by simpa using P.add_mem (ha l).2.1 z), ?_⟩
    rw [← map_mul, mul_assoc, mul_assoc, ← e1, mul_add, map_add, (C_dvd_iff_map_hom_eq_zero _ π hr _).1 ((Ideal.mem_span_singleton.1 c1).mul_left h), add_zero]
    exact (Ideal.span_le (I := (gen fun j => MvPolynomial.map (residue O) (G (ι j))).comap (MvPolynomial.map (residue O)))).2 (Set.range_subset_iff.2 fun j => Ideal.subset_span ⟨j, rfl⟩)
      ((Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ h) (gen (G ∘ ι)))).2 (Set.range_subset_iff.2 h1) (hG.ge aux_sym_8407))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K →+* L, ψ.comp O.subtype = φ := ⟨IsFractionRing.lift i, RingHom.ext fun c => IsFractionRing.lift_algebraMap i c⟩
  have mm : ∀ p : aux_sym_123 N O, MvPolynomial.map φ p = MvPolynomial.map ψ (MvPolynomial.map O.subtype p) := fun p => by rw [MvPolynomial.map_map, hψ]
  have _i : CharZero L := charZero_of_injective_ringHom ψ.injective
  obtain ⟨Q, hQ, mQ, -⟩ := aux_sym_10448.integral L ψ
  have aux_sym_6682 : I.map (MvPolynomial.map ψ) ≤ J.map (MvPolynomial.map φ) := Ideal.map_le_iff_le_comap.2 fun p u => by
    obtain ⟨d, c, d0, e⟩ := aux_sym_5841.den O.subtype (fun z => by
      obtain ⟨a, b, m, rfl⟩ := IsFractionRing.div_surjective O z
      have := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) m
      exact ⟨a, b, this, mul_div_cancel₀ _ this⟩) p
    have v := Ideal.mem_map_of_mem (MvPolynomial.map φ) ((h_step_20234 c).2 (e ▸ I.mul_mem_left _ u))
    rw [mm, ← e, map_mul] at v
    exact (Ideal.unit_mul_mem_iff_mem _ (((IsUnit.mk0 _ d0).map C).map (MvPolynomial.map ψ))).1 v
  rcases aux_sym_5841.aux_sym_299 o.aux_sym_7306 (fun j => MvPolynomial.map φ (G (ι j))) κ Q (fun j => (mQ _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (by rw [mm]; exact Ideal.mem_map_of_mem _ ((h_step_20234 _).1 (aux_sym_5761 _)))⟩) (fun u => by
    obtain ⟨r, w⟩ := (mQ _).1 u l
    rw [aux_sym_5841.of_ring_hom_lem_107, ← map_X φ, ← map_pow, ← map_mul, mm] at w
    exact (hP.mem_or_mem (le (Ideal.mem_sup_left ((h_step_20234 _).2 (aux_sym_5841.flat ψ I w))))).elim (aux_sym_4502 r) fun z => h2 (P.mul_mem_left h z)) F with u | ⟨u, u0, c, v⟩
  · exact ((mQ _).1 u l).imp fun _ w => .inl (aux_sym_6682 w)
  · exact ((mQ _).1 v l).imp fun _ w => .inr ⟨u, u0, c, aux_sym_6682 w⟩
end aux_sym_7646.F
