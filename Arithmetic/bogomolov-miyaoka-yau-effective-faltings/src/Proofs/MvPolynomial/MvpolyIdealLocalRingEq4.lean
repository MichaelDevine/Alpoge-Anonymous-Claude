module
public import Proofs.Derivation.DerivationMvpolyIdealDefs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs3260
variable (T : AuxNs3260 ρ)

private theorem aux_eq_lem_11290 {R : Type} [CommRing R] [Algebra k R] {P : T.aux_sym_3628 R} {j : Fin (r + 1)}
    {x y : Fin (r + 1) → R} (hx : T.aux_sym_6738 P j x) (hy : T.aux_sym_6738 P j y) : x = y := by
  have h := T.fld_2793 hx hy
  rwa [(T.aux_sym_4737 hx).1, one_smul] at h

private theorem of_alg_hom_lem_73 {R S S' : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] (f : R →ₐ[k] S) (g : S →ₐ[k] S') {P : T.aux_sym_3628 R} {j : Fin (r + 1)}
    {x : Fin (r + 1) → S} (h : T.aux_sym_6738 (T.map f P) j x) : T.aux_sym_6738 (T.map (g.comp f) P) j fun l => g (x l) := by
  rw [← T.map_map]
  exact T.aux_sym_8828 g h

private def mvpolyAlgHomAevalDef_32 {R : Type} [CommRing R] [Algebra k R] (P : T.aux_sym_3628 R) (b : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1)) k) {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) : Prop :=
  ∃ x, T.aux_sym_6738 (T.map f P) b x ∧ IsUnit (aeval x q)

end AuxNs3260

private theorem localization_iff_of_ideal_lem {S : Type} [CommRing S] [Algebra k S] (m : Ideal S) [m.IsMaximal] (s : S) :
    IsUnit (IsScalarTower.toAlgHom k S (Localization.AtPrime m) s) ↔ s ∉ m := by
  rw [IsScalarTower.coe_toAlgHom', IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m s]
  rfl

private theorem localization_ne_of_ideal_alg_hom_lem {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (m : Ideal S) [m.IsMaximal] (f : R →ₐ[k] S) (J : Ideal R) (aux_sym_5952 : ∀ a ∈ J, f a ∈ m) :
    J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≠ ⊤ := by
  intro h
  have hle : J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, AlgHom.comp_apply,
      localization_iff_of_ideal_lem (k := k) m]
    exact not_not.2 (aux_sym_5952 a ha)
  rw [h, top_le_iff] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle

private theorem localization_alg_hom_eq_lem_4 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (a : R)
    (f : R →ₐ[k] S) (ha : IsUnit (f a)) :
    ∃ g : Localization.Away a →ₐ[k] S, g.comp (IsScalarTower.toAlgHom k R (Localization.Away a)) = f := by
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := f) ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hy
    simpa using ha.pow n
  · refine AlgHom.ext fun x => ?_
    simp [IsLocalization.lift_eq]

private theorem localization_alg_hom_iff_of_submonoid_lem_2 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {a : R}
    {z : Localization.Away a} {d r' : R} (hd : d ∈ Submonoid.powers a)
    (hz : z * algebraMap R (Localization.Away a) d = algebraMap R (Localization.Away a) r')
    (g : Localization.Away a →ₐ[k] S) :
    IsUnit (g z) ↔ IsUnit (g (algebraMap R (Localization.Away a) r')) := by
  have hu : IsUnit (g (algebraMap R (Localization.Away a) d)) :=
    (IsLocalization.map_units (Localization.Away a) (⟨d, hd⟩ : Submonoid.powers a)).map g
  rw [← hz, map_mul, IsUnit.mul_iff]
  exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩

theorem AuxNs3260.ideal_alg_hom_iff_of_mvpoly_lem (T : AuxNs3260 ρ) {R : Type} [CommRing R] [Algebra k R]
    (P : T.aux_sym_3628 R) (b : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) k) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
      (∃ x, T.aux_sym_6738 (T.map f P) b x ∧ IsUnit (aeval x q)) ↔ I.map f = ⊤ := by
  obtain ⟨h_step_13743, h_step_7938⟩ := T.isOpen P b
  refine ⟨Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
    T.mvpolyAlgHomAevalDef_32 P b q f}, fun S _ _ f => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, hxq⟩
    by_contra aux_sym_8036
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
    have h_step_3127 : h_step_13743.map f = ⊤ := (h_step_7938 S f).1 ⟨x, hx⟩
    obtain ⟨a₀, ha₀, h_step_2542⟩ : ∃ a₀ ∈ h_step_13743, f a₀ ∉ m := by
      by_contra! H
      have h_step_54216 : h_step_13743.map f ≤ m := Ideal.map_le_iff_le_comap.2 fun a ha => H a ha
      rw [h_step_3127, top_le_iff] at h_step_54216
      exact hm.ne_top h_step_54216
    have hf₀ : IsUnit (IsScalarTower.toAlgHom k R (Localization.Away a₀) a₀) :=
      IsLocalization.Away.algebraMap_isUnit a₀
    obtain ⟨x₀, hx₀⟩ := (h_step_7938 _ (IsScalarTower.toAlgHom k R (Localization.Away a₀))).2
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha₀) hf₀)
    obtain ⟨⟨r₀, d, hd⟩, hz⟩ := IsLocalization.surj (Submonoid.powers a₀) (aeval x₀ q)
    have key : ∀ (S' : Type) [CommRing S'] [Algebra k S'] (f' : R →ₐ[k] S')
        (h : Localization.Away a₀ →ₐ[k] S'), h.comp (IsScalarTower.toAlgHom k R (Localization.Away a₀)) = f' →
        T.aux_sym_6738 (T.map f' P) b (fun l => h (x₀ l)) ∧
          (IsUnit (aeval (fun l => h (x₀ l)) q) ↔ IsUnit (f' r₀)) := by
      intro S' _ _ f' h hh
      subst hh
      refine ⟨T.of_alg_hom_lem_73 _ h hx₀, ?_⟩
      rw [← comp_aeval_apply]
      exact localization_alg_hom_iff_of_submonoid_lem_2 hd hz h
    have h_step_52168 : a₀ * r₀ ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
        T.mvpolyAlgHomAevalDef_32 P b q f} := by
      intro S' _ _ f' hu
      rw [map_mul, IsUnit.mul_iff] at hu
      obtain ⟨h, hh⟩ := localization_alg_hom_eq_lem_4 a₀ f' hu.1
      exact ⟨_, (key S' f' h hh).1, (key S' f' h hh).2.2 hu.2⟩
    haveI := hm
    obtain ⟨h, hh⟩ := localization_alg_hom_eq_lem_4 a₀ ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f)
      ((localization_iff_of_ideal_lem (k := k) m _).2 h_step_2542)
    obtain ⟨hat, hiff⟩ := key _ _ h hh
    have h_step_54247 := T.aux_eq_lem_11290 hat (T.of_alg_hom_lem_73 f _ hx)
    have hr₀ := hiff.1 (by rw [h_step_54247, ← comp_aeval_apply]; exact hxq.map _)
    have hmem : f (a₀ * r₀) ∈ m := hle (Ideal.mem_map_of_mem f (Ideal.subset_span h_step_52168))
    rw [map_mul] at hmem
    exact (hm.isPrime.mem_or_mem hmem).elim h_step_2542 ((localization_iff_of_ideal_lem (k := k) m _).1 hr₀)
  · have loc : ∀ (m : Ideal S) [m.IsMaximal],
        T.mvpolyAlgHomAevalDef_32 P b q ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) := by
      intro m hm
      obtain ⟨a, ha, ham⟩ : ∃ a ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
          IsUnit (f a) → T.mvpolyAlgHomAevalDef_32 P b q f}, f a ∉ m := by
        by_contra! H
        have hle : (Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
            IsUnit (f a) → T.mvpolyAlgHomAevalDef_32 P b q f}).map f ≤ m :=
          Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun a ha => H a ha)
        rw [h, top_le_iff] at hle
        exact hm.ne_top hle
      exact ha _ _ ((localization_iff_of_ideal_lem (k := k) m _).2 ham)
    obtain ⟨x, hx⟩ : ∃ x, T.aux_sym_6738 (T.map f P) b x := by
      refine (h_step_7938 S f).2 (by_contra fun aux_sym_8036 => ?_)
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
      haveI := hm
      obtain ⟨y, hy, -⟩ := loc m
      exact localization_ne_of_ideal_alg_hom_lem m f h_step_13743 (fun a ha => hle (Ideal.mem_map_of_mem f ha)) ((h_step_7938 _ _).1 ⟨y, hy⟩)
    refine ⟨x, hx, by_contra fun h_step_13830 => ?_⟩
    obtain ⟨m, hm, hqm⟩ := exists_max_ideal_of_mem_nonunits h_step_13830
    haveI := hm
    obtain ⟨y, hy, aux_sym_4921⟩ := loc m
    rw [T.aux_eq_lem_11290 hy (T.of_alg_hom_lem_73 f _ hx), ← comp_aeval_apply] at aux_sym_4921
    exact (localization_iff_of_ideal_lem (k := k) m _).1 aux_sym_4921 hqm

end AuxNs3019.AuxNs3294
