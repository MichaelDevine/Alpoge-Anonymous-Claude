module
public import Proofs.MvPolynomial.MvpolyAlgHomAeval3
public import Proofs.MvPolynomial.MvpolyAlgHomAevalIff2
public import Proofs.MvPolynomial.MvpolySubmoduleIdealEq13

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs4895

def idealDef_17 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    Ideal (MvPolynomial (Fin (n + 1)) k) :=
  Ideal.span (insert (MvPolynomial.X b - 1) (Set.range σ))

def mvpolyDef_248 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type} [CommRing R]
    [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0) :
    MvPolynomial (Fin (n + 1)) k ⧸ idealDef_17 σ b →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    have hle : idealDef_17 σ b ≤ RingHom.ker (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] R) := by
      rw [idealDef_17, Ideal.span_le]
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact RingHom.mem_ker.2 (by simp [hxb])
      · exact RingHom.mem_ker.2 (hx j)
    exact RingHom.mem_ker.1 (hle ha)

theorem ideal_aeval_eq_of_mvpoly_lem_4 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type}
    [CommRing R] [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0)
    (p : MvPolynomial (Fin (n + 1)) k) : mvpolyDef_248 σ b x hxb hx (Ideal.Quotient.mk _ p) = aeval x p :=
  rfl

theorem aux_sym_6358 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    (Ideal.Quotient.mk (idealDef_17 σ b) (MvPolynomial.X b) = 1) ∧
      ∀ j, aeval (fun l => Ideal.Quotient.mk (idealDef_17 σ b) (MvPolynomial.X l)) (σ j) = 0 := by
  refine ⟨?_, fun j => ?_⟩
  · rw [← map_one (Ideal.Quotient.mk (idealDef_17 σ b)), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [← AuxNs3541.ideal_aeval_eq_lem, aeval_X_left_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

theorem aux_lem_19667 {T : AuxNs3260 ρ} (hT : ∀ j, T.AuxStruct170 j) {t : ℕ} (E : AuxNs3328 T t)
    (b : Fin (r + 1)) : ∃ (m : ℕ) (g a : Fin m → MvPolynomial (Fin (r + 1)) k),
      (∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
        ∑ i, aeval x (a i) * aeval x (g i) = 1) ∧
      ∀ i (R : Type) [CommRing R] [Algebra k R] (P : T.aux_sym_3628 R) (x : Fin (r + 1) → R), T.aux_sym_6738 P b x →
        IsUnit (aeval x (g i)) → ∃ Q : E.aux_sym_3628 R, E.proj Q = P := by
  classical
  obtain ⟨h_step_35332, hx₀⟩ := aux_sym_6358 ρ b
  obtain ⟨P₀, hP₀⟩ := T.aux_sym_4273 (hT b) h_step_35332 hx₀
  obtain ⟨s, hs, hQ⟩ := E.lift P₀
  obtain ⟨t', aux_sym_1270, aux_sym_799⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hs)
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.1 aux_sym_799
  let e := t'.equivFin
  refine ⟨t'.card, fun i => (Ideal.Quotient.mk_surjective (e.symm i).1).choose,
    fun i => (Ideal.Quotient.mk_surjective (c (e.symm i))).choose, ?_, ?_⟩
  · intro R _ _ x hxb hx
    have key : ∀ p, aeval x p = mvpolyDef_248 ρ b x hxb hx (Ideal.Quotient.mk _ p) := fun p => rfl
    simp only [key, (Ideal.Quotient.mk_surjective _).choose_spec]
    rw [← map_one (mvpolyDef_248 ρ b x hxb hx), ← hc, map_sum]
    simp only [smul_eq_mul, map_mul]
    exact Fintype.sum_equiv e.symm _ _ fun i => rfl
  · intro i R _ _ P x hx hu
    obtain ⟨hxb, h_step_55536⟩ := T.aux_sym_4737 hx
    obtain ⟨Q, hQ'⟩ := hQ _ (aux_sym_1270 (e.symm i).2)
    have aux_sym_398 : IsUnit (mvpolyDef_248 ρ b x hxb h_step_55536 (e.symm i).1) := by
      rw [← (Ideal.Quotient.mk_surjective (e.symm i).1).choose_spec, ideal_aeval_eq_of_mvpoly_lem_4]
      exact hu
    let φ := IsLocalization.Away.liftAlgHom (S := Localization.Away (e.symm i).1) _ aux_sym_398
    have hφ : φ.comp (IsScalarTower.toAlgHom k _ (Localization.Away (e.symm i).1)) =
        mvpolyDef_248 ρ b x hxb h_step_55536 := by
      ext a
      simp [φ, IsLocalization.Away.liftAlgHom_apply]
    refine ⟨E.map φ Q, ?_⟩
    rw [E.proj_map, hQ', T.map_map, hφ]
    have h := T.aux_sym_8828 (mvpolyDef_248 ρ b x hxb h_step_55536) hP₀
    have hxx : (fun l => mvpolyDef_248 ρ b x hxb h_step_55536 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = x :=
      funext fun l => by rw [ideal_aeval_eq_of_mvpoly_lem_4, aeval_X]
    rw [hxx] at h
    exact T.ext h hx

def aux_decl_378 (F : AuxNs3541 ρ) (hρ : AuxNs70 ρ) {T : AuxNs3260 ρ} (hT : ∀ j, T.AuxStruct170 j) {t : ℕ}
    (E : AuxNs3328 T t) : AuxNs3328 (F.group hρ T hT) t where
  aux_sym_3628 := E.aux_sym_3628
  group := E.group
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  proj := E.proj
  proj_map := E.proj_map
  aux_sym_2624 := E.aux_sym_2624
  alg_hom_fld_16 := E.alg_hom_fld_16
  fld_2189 h := E.fld_2189 h
  exact := E.exact
  lift := E.lift

theorem of_aeval_lem_15 (F : AuxNs3541 ρ) (hρ : AuxNs70 ρ) {T : AuxNs3260 ρ} (hT : ∀ j, T.AuxStruct170 j)
    {t : ℕ} (E : AuxNs3328 T t)
    (hE : ∀ d (R : Type) [CommRing R] [Algebra k R] (P : T.aux_sym_3628 R) (x : Fin (r + 1) → R), T.aux_sym_6738 P (F.aux_sym_7565 d) x →
      IsUnit (aeval x (F.Φ d)) → ∃ Q : E.aux_sym_3628 R, E.proj Q = P) :
    (aux_decl_378 F hρ hT E).algHomDef_80 := by
  intro d
  obtain ⟨h_step_43703, hz⟩ := aux_sym_6358 F.aux_sym_359 d
  obtain ⟨P₀, hP₀⟩ := (F.group hρ T hT).aux_sym_4273 trivial h_step_43703 hz
  obtain ⟨-, x, u, hx, hzu⟩ := id hP₀
  have hu : IsUnit (aeval x (F.Φ d)) := IsUnit.of_mul_eq_one_right u (by rw [← hzu d]; exact h_step_43703)
  obtain ⟨Q₀, h_step_38679⟩ := hE d _ P₀ x hx hu
  refine ⟨fun R _ _ z => E.map (mvpolyDef_248 F.aux_sym_359 d z.1 z.2.1 z.2.2) Q₀, ?_, ?_⟩
  · intro R _ _ z
    change (F.group hρ T hT).aux_sym_6738 (E.proj (E.map _ Q₀)) d z.1
    rw [E.proj_map, h_step_38679]
    have h := (F.group hρ T hT).aux_sym_8828 (mvpolyDef_248 F.aux_sym_359 d z.1 z.2.1 z.2.2) hP₀
    have h_step_45611 : (fun l => mvpolyDef_248 F.aux_sym_359 d z.1 z.2.1 z.2.2 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = z.1 :=
      funext fun l => by rw [ideal_aeval_eq_of_mvpoly_lem_4, aeval_X]
    rw [h_step_45611] at h
    exact h
  · intro R S _ _ _ _ f z y hzy
    change E.map f (E.map _ Q₀) = E.map _ Q₀
    rw [E.map_map]
    have hcomp : f.comp (mvpolyDef_248 F.aux_sym_359 d z.1 z.2.1 z.2.2) = mvpolyDef_248 F.aux_sym_359 d y.1 y.2.1 y.2.2 := by
      apply Ideal.Quotient.algHom_ext k
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ideal_aeval_eq_of_mvpoly_lem_4, aeval_X, hzy l]
    rw [hcomp]

theorem nonempty_of_mvpoly_aeval_lem {T : AuxNs3260 ρ} {m : Fin (r + 1) → ℕ} (a g : ∀ b, Fin (m b) → MvPolynomial (Fin (r + 1)) k)
    (hga : ∀ b (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
      ∑ i, aeval x (a b i) * aeval x (g b i) = 1) : Nonempty (Σ b, Fin (m b)) := by
  obtain ⟨j, x, hx⟩ := T.cover (0 : T.aux_sym_3628 k)
  obtain ⟨hxj, h_step_55536⟩ := T.aux_sym_4737 hx
  have h := hga j k x hxj h_step_55536
  rcases Nat.eq_zero_or_pos (m j) with h0 | h0
  · haveI : IsEmpty (Fin (m j)) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact absurd h zero_ne_one
  · exact ⟨⟨j, ⟨0, h0⟩⟩⟩

end AuxNs4895

theorem AuxNs3328.mvpoly_alg_hom_eq_lem (hρ : AuxNs70 ρ) {T : AuxNs3260 ρ} (hT : ∀ j, T.AuxStruct170 j) {t : ℕ}
    (X : AuxNs3328 T t) :
    ∃ (r₁ n₁ : ℕ) (ρ₁ : Fin n₁ → MvPolynomial (Fin (r₁ + 1)) k) (T₁ : AuxNs3260 ρ₁) (X₁ : AuxNs3328 T₁ t)
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.aux_sym_3628 R ≃+ X₁.aux_sym_3628 R), AuxNs70 ρ₁ ∧ (∀ j, T₁.AuxStruct170 j) ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.aux_sym_3628 R),
        φ S (X.map f P) = X₁.map f (φ R P)) ∧ X₁.algHomDef_80 := by
  choose m g a hga hlift using AuxNs4895.aux_lem_19667 hT X
  obtain ⟨F, hF⟩ := aeval_eq_of_mvpoly_sum_lem hρ g a hga (AuxNs4895.nonempty_of_mvpoly_aeval_lem (T := T) a g hga)
  refine ⟨F.r₁, F.cardDef_20, F.aux_sym_359, F.group hρ T hT, AuxNs4895.aux_decl_378 F hρ hT X,
    fun R _ _ => AddEquiv.refl _, F.aux_lem_21767 hρ, fun _ => trivial, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  refine AuxNs4895.of_aeval_lem_15 F hρ hT X fun d R _ _ P x hx hu => ?_
  obtain ⟨i, hi⟩ := hF d
  obtain ⟨h, hh⟩ := hi R x (T.aux_sym_4737 hx).1
  exact hlift _ i R P x hx (isUnit_of_mul_isUnit_left (hh ▸ hu))

end AuxNs3019.AuxNs3294
