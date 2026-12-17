import Proofs.NumberField.NumberFieldMvpolyRingHom13

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial AuxNs3019.AuxNs3294

noncomputable section

namespace AuxNs1436

variable {K : aux_decl_563} {r : ℕ} {κ : Type} (ρ : κ → MvPolynomial (Fin (r + 1)) K) (o : Fin (r + 1))

abbrev aux_sym_9361 : Type := MvPolynomial (Fin (r + 1)) K ⧸ Ideal.span (insert (X o - 1) (Set.range ρ))

def auxDef_10787 (i : Fin (r + 1)) : aux_sym_9361 ρ o := Ideal.Quotient.mk _ (X i)

variable {ρ o}

theorem ideal_aeval_eq_of_mvpoly_lem_10 (p : MvPolynomial (Fin (r + 1)) K) :
    aeval (auxDef_10787 ρ o) p = Ideal.Quotient.mk _ p := by
  have : aeval (auxDef_10787 ρ o) = Ideal.Quotient.mkₐ K (Ideal.span (insert (X o - 1) (Set.range ρ))) :=
    MvPolynomial.algHom_ext fun i => by simp [auxDef_10787]
  rw [this, Ideal.Quotient.mkₐ_eq_mk]

theorem aux_eq_lem_15506 : auxDef_10787 ρ o o = 1 := by
  rw [auxDef_10787, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem aeval_eq_zero_lem_2 (i : κ) : aeval (auxDef_10787 ρ o) (ρ i) = 0 := by
  rw [ideal_aeval_eq_of_mvpoly_lem_10, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

variable {R : Type} [CommRing R] [Algebra K R]

def auxDef_10133 (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) : aux_sym_9361 ρ o →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
    refine Submodule.span_induction (fun q hq => ?_) (map_zero _) (fun a b _ _ ha hb => by
      rw [map_add, ha, hb, add_zero]) (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rcases hq with rfl | ⟨i, rfl⟩
    · simp [h₁]
    · exact h i

theorem eq_of_aeval_lem_5 (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) (i : Fin (r + 1)) :
    auxDef_10133 x h₁ h (auxDef_10787 ρ o i) = x i :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X x i)

theorem eq_of_alg_hom_lem_271 {f g : aux_sym_9361 ρ o →ₐ[K] R} (h : ∀ i, f (auxDef_10787 ρ o i) = g (auxDef_10787 ρ o i)) :
    f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

variable {G : AuxNs1624 K} (T : AuxNs3260 ρ)
  (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.aux_sym_3628 R ≃+ Additive (Over.mk (schemeRingHomDef_27 (algebraMap K R)) ⟶ G.X))

def AuxNs5742 : Prop :=
  ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.aux_sym_3628 R),
    (ψ S (T.map f P)).toMul.left = schemeRingHomDef_27 (f : R →+* S) ≫ (ψ R P).toMul.left

variable {T} (ho : T.AuxStruct170 o)

def auxDef_1411 : T.aux_sym_3628 (aux_sym_9361 ρ o) :=
  (T.aux_sym_4273 ho aux_eq_lem_15506 aeval_eq_zero_lem_2).choose

theorem aux_lem_10007 : T.aux_sym_6738 (auxDef_1411 ho) o (auxDef_10787 ρ o) :=
  (T.aux_sym_4273 ho aux_eq_lem_15506 aeval_eq_zero_lem_2).choose_spec

def auxDef_10895 : Spec (.of (aux_sym_9361 ρ o)) ⟶ G.X.left :=
  (ψ _ (auxDef_1411 ho)).toMul.left

theorem alg_hom_eq_lem_95 : auxDef_10895 ψ ho ≫ G.X.hom = schemeRingHomDef_27 (algebraMap K (aux_sym_9361 ρ o)) :=
  Over.w (ψ _ (auxDef_1411 ho)).toMul

variable {ψ}

theorem aux_eq_lem_4812 {P Q : T.aux_sym_3628 R} (h : (ψ R P).toMul.left = (ψ R Q).toMul.left) : P = Q :=
  (ψ R).injective (Additive.toMul.injective (Over.OverMorphism.ext h))

theorem ring_hom_eq_lem_40 (hψ : AuxNs5742 T ψ) {P : T.aux_sym_3628 R} {x} (h : T.aux_sym_6738 P o x) :
    (ψ R P).toMul.left = schemeRingHomDef_27 (auxDef_10133 x (T.aux_sym_4737 h).1 (T.aux_sym_4737 h).2 : aux_sym_9361 ρ o →+* R) ≫ auxDef_10895 ψ ho := by
  have e : T.map (auxDef_10133 x (T.aux_sym_4737 h).1 (T.aux_sym_4737 h).2) (auxDef_1411 ho) = P := by
    refine T.ext (T.aux_sym_8828 _ (aux_lem_10007 ho)) ?_
    convert h using 1
    exact funext fun i => eq_of_aeval_lem_5 _ _ _ i
  have := hψ _ R (auxDef_10133 x (T.aux_sym_4737 h).1 (T.aux_sym_4737 h).2) (auxDef_1411 ho)
  rw [e] at this
  exact this

theorem eq_of_scheme_lem_258 (hψ : AuxNs5742 T ψ) {R : CommRingCat} (g₁ g₂ : Spec R ⟶ Spec (.of (aux_sym_9361 ρ o)))
    (h : g₁ ≫ auxDef_10895 ψ ho = g₂ ≫ auxDef_10895 ψ ho) : g₁ = g₂ := by
  rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂]
  set φ₁ := (Spec.preimage g₁).hom
  set φ₂ := (Spec.preimage g₂).hom
  letI : Algebra K R := (φ₁.comp (algebraMap K (aux_sym_9361 ρ o))).toAlgebra
  have hc : φ₂.comp (algebraMap K (aux_sym_9361 ρ o)) = φ₁.comp (algebraMap K (aux_sym_9361 ρ o)) := by
    have := congrArg (· ≫ G.X.hom) h
    simp only [Category.assoc, alg_hom_eq_lem_95] at this
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂, schemeRingHomDef_27, ← Spec.map_comp, ← Spec.map_comp] at this
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective this)).symm
  let f₁ : aux_sym_9361 ρ o →ₐ[K] R := { φ₁ with commutes' := fun _ => rfl }
  let f₂ : aux_sym_9361 ρ o →ₐ[K] R := { φ₂ with commutes' := fun a => congrArg (· a) hc }
  have e : T.map f₁ (auxDef_1411 ho) = T.map f₂ (auxDef_1411 ho) := by
    refine aux_eq_lem_4812 (ψ := ψ) ?_
    rw [hψ, hψ]
    have h' := h
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂] at h'
    exact h'
  have a₁ := T.aux_sym_8828 f₁ (aux_lem_10007 ho)
  have a₂ := T.aux_sym_8828 f₂ (aux_lem_10007 ho)
  rw [e] at a₁
  have hx := T.fld_2793 a₁ a₂
  simp only [aux_eq_lem_15506, map_one, one_smul] at hx
  have : f₁ = f₂ := eq_of_alg_hom_lem_271 fun i => congrFun hx i
  congr 1
  ext1
  exact congrArg AlgHom.toRingHom this

end AuxNs1436

end

end AuxNs4536.AuxNs1624
