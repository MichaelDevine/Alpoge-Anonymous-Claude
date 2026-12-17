import Proofs.WittVector.WittNumberFieldPlace3

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

namespace AuxNs6482

variable {p : ℕ} {K : Type} [Field K]

theorem aux_lem_7174 [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    ev K dep (aux_sym_3628.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [aux_sym_3628.map, WittVector.map_coeff]

theorem aux_eq_lem_8218 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : aux_sym_3628 p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem witt_eq_of_mvpoly_prime_lem [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : aux_sym_3628 p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (wittMvpolyRingHomDef p K z P) = WittVector.truncate n (wittMvpolyRingHomDef p K z' P) := by
  unfold wittMvpolyRingHomDef
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem witt_of_mvpoly_alg_hom_lem [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : aux_sym_3628 p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (wittMvpolyRingHomDef p K z P) = wittMvpolyRingHomDef p K (aux_sym_3628.map f.toRingHom z) P := by
  unfold wittMvpolyRingHomDef
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem aux_lem_23598 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : aux_sym_3628 p ι S) (v : aux_sym_384 dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem witt_lem_63 [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : aux_sym_3628 p ι S) (l : ι) :
    WittVector.truncate n
        (aux_sym_3628.map (ev K (fun _ : ι => n) z).toRingHom (aux_sym_3790 p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, aux_sym_3628.map, WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk, j.2,
    dite_true]
  exact aux_lem_23598 _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def coeffDef_33 : AuxNs536 K n α := (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α => n) K) den).coeff 0

abbrev localizationDef_3 : Type := Localization.Away (coeffDef_33 p K n den)

def aux_sym_10398 : aux_sym_3628 p α (localizationDef_3 p K n den) :=
  aux_sym_3628.map (IsScalarTower.toAlgHom K (AuxNs536 K n α) (localizationDef_3 p K n den)).toRingHom
    (aux_sym_3790 p (fun _ : α => n) K)

theorem alg_hom_coeff_lem_3 :
    (wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) den).coeff 0 =
      algebraMap _ (localizationDef_3 p K n den) (coeffDef_33 p K n den) := by
  rw [aux_sym_10398, ← witt_of_mvpoly_alg_hom_lem, WittVector.map_coeff]
  rfl

def wittLocalizationDef [CharP (localizationDef_3 p K n den) p] : (WittVector p (localizationDef_3 p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (coeffDef_33 p K n den)).unit)
    (A := wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) den) (by
      rw [alg_hom_coeff_lem_3, IsUnit.unit_spec])

def auxDef_11781 [CharP (localizationDef_3 p K n den) p] : aux_sym_3628 p (α ⊕ β) (localizationDef_3 p K n den) :=
  Sum.elim (aux_sym_10398 p K n den) fun l =>
    ↑(wittLocalizationDef p K n den)⁻¹ * wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) (num l)

theorem coeff_eq_lem_188 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : aux_sym_3628 p α S) :
    ev K (fun _ : α => n) x (coeffDef_33 p K n den) = (wittMvpolyRingHomDef p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (witt_eq_of_mvpoly_prime_lem n _ x (witt_lem_63 (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← witt_of_mvpoly_alg_hom_lem, WittVector.map_coeff]
  rfl

def localizationAlgHomSubmonoidDef_2 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : aux_sym_3628 p α S)
    (h : IsUnit ((wittMvpolyRingHomDef p K x den).coeff 0)) : localizationDef_3 p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (coeffDef_33 p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, coeff_eq_lem_188 p K n den hn]
    exact h.pow k)

theorem alg_hom_eq_of_coeff_lem_2 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : aux_sym_3628 p α S)
    (h : IsUnit ((wittMvpolyRingHomDef p K x den).coeff 0)) (r : AuxNs536 K n α) :
    localizationAlgHomSubmonoidDef_2 p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [localizationAlgHomSubmonoidDef_2, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem eq_of_coeff_lem_9 [CharP (localizationDef_3 p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : aux_sym_3628 p (α ⊕ β) S) (h : IsUnit ((wittMvpolyRingHomDef p K (x ∘ .inl) den).coeff 0))
    (h_step_17762 : ∀ l, wittMvpolyRingHomDef p K (x ∘ .inl) den * x (.inr l) = wittMvpolyRingHomDef p K (x ∘ .inl) (num l))
    (A : AuxNs536 K n (α ⊕ β)) :
    ev K _ x A = localizationAlgHomSubmonoidDef_2 p K n den hn (x ∘ .inl) h (ev K _ (auxDef_11781 p K n den num) A) := by
  set ψ := localizationAlgHomSubmonoidDef_2 p K n den hn (x ∘ .inl) h
  have h_step_31574 : ∀ a, WittVector.truncate n (aux_sym_3628.map ψ.toRingHom (aux_sym_10398 p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : aux_sym_3628.map ψ.toRingHom (aux_sym_10398 p K n den) a =
        aux_sym_3628.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (aux_sym_3790 p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [aux_sym_3628.map, aux_sym_10398, WittVector.map_coeff]
      exact alg_hom_eq_of_coeff_lem_2 p K n den hn _ h _
    rw [e, witt_lem_63]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) P)) =
      WittVector.truncate n (wittMvpolyRingHomDef p K (x ∘ .inl) P) := fun P => by
    rw [witt_of_mvpoly_alg_hom_lem]
    exact witt_eq_of_mvpoly_prime_lem n _ _ h_step_31574 P
  have key : ∀ l, WittVector.truncate n (aux_sym_3628.map ψ.toRingHom (auxDef_11781 p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact h_step_31574 a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(wittLocalizationDef p K n den)⁻¹) *
          WittVector.truncate n (wittMvpolyRingHomDef p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(wittLocalizationDef p K n den) : WittVector p (localizationDef_3 p K n den)) =
            wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : aux_sym_3628.map ψ.toRingHom (auxDef_11781 p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(wittLocalizationDef p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← h_step_17762 l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← aux_lem_7174, aux_eq_lem_8218 n x (aux_sym_3628.map ψ.toRingHom (auxDef_11781 p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem aux_lem_28885 : AuxNs4162 := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 h_step_17762 hA
  have hu : IsUnit ((wittMvpolyRingHomDef p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (localizationDef_3 p K n den) :=
    (localizationAlgHomSubmonoidDef_2 p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (localizationDef_3 p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have aux_sym_6647 : ev K _ (auxDef_11781 p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (coeffDef_33 p K n den))
      (ev K _ (auxDef_11781 p K n den num) A)
    have h1 := congrArg (localizationAlgHomSubmonoidDef_2 p K n den hn _ hu) hrm
    rw [map_mul, ← eq_of_coeff_lem_9 p K n den num hn x hu h_step_17762 A, hA, zero_mul, alg_hom_eq_of_coeff_lem_2] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' h_step_51736 h_step_34879
  rw [eq_of_coeff_lem_9 p K n den num hn x' (isUnit_iff_ne_zero.mpr h_step_51736) h_step_34879 A, aux_sym_6647, map_zero]

end AuxNs6482

open AuxNs6482 in
theorem aux_lem_33290 : AuxNs6482 := fun _ => aux_lem_28885

end aux_sym_5167.AuxNs1036
