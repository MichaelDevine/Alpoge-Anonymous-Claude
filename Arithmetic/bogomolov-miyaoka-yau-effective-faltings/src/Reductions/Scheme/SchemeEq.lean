import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem eq_of_scheme_lem_103 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  simp
  rfl

private theorem eq_of_scheme_lem_533 {X Y : Scheme.{u}} (f : X ⟶ Y) (a b : Γ(Y, ⊤)) :
    f.appTop (a + b) = f.appTop a + f.appTop b :=
  map_add (CommRingCat.Hom.hom f.appTop) a b

private theorem eq_of_scheme_lem_206 {X Y : Scheme.{u}} (f : X ⟶ Y) (a b : Γ(Y, ⊤)) :
    f.appTop (a - b) = f.appTop a - f.appTop b :=
  map_sub (CommRingCat.Hom.hom f.appTop) a b

private theorem eq_of_scheme_lem_197 {X : Scheme.{u}} (x : Γ(X, ⊤)) :
    (𝟙 X : X ⟶ X).appTop x = x := by
  simp

private theorem eq_of_scheme_lem_307 {S : Scheme.{u}} (n m : ℕ)
    {Y : Scheme.{u}}
    (p : Y ⟶ S)
    (e₁ : Y ⟶ AffineSpace (ULift.{u} (Fin n)) S)
    (e₂ : Y ⟶ AffineSpace (ULift.{u} (Fin m)) S)
    (h₁ : e₁ ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S) = p)
    (h₂ : e₂ ≫ (AffineSpace (ULift.{u} (Fin m)) S ↘ S) = p)
    (F : Fin m → Γ(AffineSpace (ULift.{u} (Fin n)) S, ⊤))
    (hF : ∀ b : Fin m, e₁.appTop (F b)
      = e₂.appTop (AffineSpace.coord S (ULift.up b : ULift.{u} (Fin m))))
    (G : Fin n → Γ(AffineSpace (ULift.{u} (Fin m)) S, ⊤))
    (hG : ∀ a : Fin n, e₂.appTop (G a)
      = e₁.appTop (AffineSpace.coord S (ULift.up a : ULift.{u} (Fin n))))
    (L R : Y ⟶ AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S)
    (h_step_18669 : L ≫ (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S) = p)
    (h_step_39434 : R ≫ (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S) = p)
    (h_step_46899 : ∀ a : Fin n, L.appTop (AffineSpace.coord S
        (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)))
      = e₁.appTop (AffineSpace.coord S (ULift.up a : ULift.{u} (Fin n))))
    (h_step_46165 : ∀ b : Fin m, L.appTop (AffineSpace.coord S
        (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))) = 0)
    (h_step_9746 : ∀ a : Fin n, R.appTop (AffineSpace.coord S
        (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m))) = 0)
    (h_step_45545 : ∀ b : Fin m, R.appTop (AffineSpace.coord S
        (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m)))
      = e₂.appTop (AffineSpace.coord S (ULift.up b : ULift.{u} (Fin m)))) :
    ∃ Φ : AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ≅ AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S,
      Φ.hom ≫ (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S)
          = (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S) ∧ L ≫ Φ.hom = R := by
  obtain ⟨aux_sym_1502, h_step_37665, h_step_33227⟩ :
      ∃ q : AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ⟶ AffineSpace (ULift.{u} (Fin n)) S,
        q ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S)
            = (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S) ∧
          ∀ a : Fin n, q.appTop (AffineSpace.coord S (ULift.up a : ULift.{u} (Fin n)))
            = AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)) :=
    ⟨AffineSpace.homOfVector (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S)
        (fun a : ULift.{u} (Fin n) =>
          AffineSpace.coord S (ULift.up (Sum.inl a.down) : ULift.{u} (Fin n ⊕ Fin m))),
      AffineSpace.homOfVector_over _ _, fun a => AffineSpace.homOfVector_appTop_coord _ _ _⟩
  obtain ⟨aux_sym_6971, h_step_37140, h_step_8189⟩ :
      ∃ q : AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ⟶ AffineSpace (ULift.{u} (Fin m)) S,
        q ≫ (AffineSpace (ULift.{u} (Fin m)) S ↘ S)
            = (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S) ∧
          ∀ b : Fin m, q.appTop (AffineSpace.coord S (ULift.up b : ULift.{u} (Fin m)))
            = AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m)) :=
    ⟨AffineSpace.homOfVector (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S)
        (fun b : ULift.{u} (Fin m) =>
          AffineSpace.coord S (ULift.up (Sum.inr b.down) : ULift.{u} (Fin n ⊕ Fin m))),
      AffineSpace.homOfVector_over _ _, fun b => AffineSpace.homOfVector_appTop_coord _ _ _⟩
  have mkHom : ∀ v : ULift.{u} (Fin n ⊕ Fin m) → Γ(AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S, ⊤),
      ∃ w : AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S
            ⟶ AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S,
        w ≫ (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S)
            = (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S) ∧
          ∀ i : ULift.{u} (Fin n ⊕ Fin m), w.appTop (AffineSpace.coord S i) = v i :=
    fun v => ⟨AffineSpace.homOfVector (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S) v,
      AffineSpace.homOfVector_over _ _, fun i => AffineSpace.homOfVector_appTop_coord _ _ _⟩
  obtain ⟨σ, hσ, h_step_34771⟩ := mkHom (fun i : ULift.{u} (Fin n ⊕ Fin m) => Sum.elim
    (fun a : Fin n => AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)))
    (fun b : Fin m =>
      AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))
        + aux_sym_1502.appTop (F b)) i.down)
  obtain ⟨σ', hσ', h_step_31258⟩ := mkHom (fun i : ULift.{u} (Fin n ⊕ Fin m) => Sum.elim
    (fun a : Fin n => AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)))
    (fun b : Fin m =>
      AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))
        - aux_sym_1502.appTop (F b)) i.down)
  obtain ⟨τ, hτ, h_step_13612⟩ := mkHom (fun i : ULift.{u} (Fin n ⊕ Fin m) => Sum.elim
    (fun a : Fin n =>
      AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m))
        - aux_sym_6971.appTop (G a))
    (fun b : Fin m =>
      AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))) i.down)
  obtain ⟨τ', hτ', h_step_46784⟩ := mkHom (fun i : ULift.{u} (Fin n ⊕ Fin m) => Sum.elim
    (fun a : Fin n =>
      AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m))
        + aux_sym_6971.appTop (G a))
    (fun b : Fin m =>
      AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))) i.down)
  have h_step_49672 : ∀ a : Fin n,
      σ.appTop (AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)))
        = AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)) :=
    fun a => h_step_34771 _
  have h_step_49457 : ∀ b : Fin m,
      σ.appTop (AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m)))
        = AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))
            + aux_sym_1502.appTop (F b) := fun b => h_step_34771 _
  have h_step_3117 : ∀ a : Fin n,
      σ'.appTop (AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)))
        = AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)) :=
    fun a => h_step_31258 _
  have h_step_4444 : ∀ b : Fin m,
      σ'.appTop (AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m)))
        = AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))
            - aux_sym_1502.appTop (F b) := fun b => h_step_31258 _
  have h_step_50382 : ∀ a : Fin n,
      τ.appTop (AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)))
        = AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m))
            - aux_sym_6971.appTop (G a) := fun a => h_step_13612 _
  have h_step_112 : ∀ b : Fin m,
      τ.appTop (AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m)))
        = AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m)) :=
    fun b => h_step_13612 _
  have h_step_56162 : ∀ a : Fin n,
      τ'.appTop (AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)))
        = AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m))
            + aux_sym_6971.appTop (G a) := fun a => h_step_46784 _
  have h_step_46758 : ∀ b : Fin m,
      τ'.appTop (AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m)))
        = AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m)) :=
    fun b => h_step_46784 _
  have h_step_23875 : ∀ w : AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S
        ⟶ AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S,
      w ≫ (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S)
          = (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S) →
      (∀ a : Fin n,
        w.appTop (AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)))
          = AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m))) →
      ∀ x : Γ(AffineSpace (ULift.{u} (Fin n)) S, ⊤),
        w.appTop (aux_sym_1502.appTop x) = aux_sym_1502.appTop x := by
    intro w hw hwc x
    have hcomp : w ≫ aux_sym_1502 = aux_sym_1502 := by
      refine AffineSpace.hom_ext ?_ ?_
      · rw [Category.assoc, h_step_37665, hw]
      · rintro ⟨a⟩
        rw [eq_of_scheme_lem_103, h_step_33227 a, hwc a]
    rw [← eq_of_scheme_lem_103, hcomp]
  have h_step_3714 : ∀ w : AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S
        ⟶ AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S,
      w ≫ (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S)
          = (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S) →
      (∀ b : Fin m,
        w.appTop (AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m)))
          = AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))) →
      ∀ x : Γ(AffineSpace (ULift.{u} (Fin m)) S, ⊤),
        w.appTop (aux_sym_6971.appTop x) = aux_sym_6971.appTop x := by
    intro w hw hwc x
    have hcomp : w ≫ aux_sym_6971 = aux_sym_6971 := by
      refine AffineSpace.hom_ext ?_ ?_
      · rw [Category.assoc, h_step_37140, hw]
      · rintro ⟨b⟩
        rw [eq_of_scheme_lem_103, h_step_8189 b, hwc b]
    rw [← eq_of_scheme_lem_103, hcomp]
  have hσσ' : σ ≫ σ' = 𝟙 _ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, hσ', hσ, Category.id_comp]
    · rintro ⟨a | b⟩
      · rw [eq_of_scheme_lem_103, h_step_3117 a, h_step_49672 a, eq_of_scheme_lem_197]
      · rw [eq_of_scheme_lem_103, h_step_4444 b, eq_of_scheme_lem_206, h_step_49457 b,
          h_step_23875 σ hσ h_step_49672 (F b), eq_of_scheme_lem_197]
        ring
  have h_step_55871 : σ' ≫ σ = 𝟙 _ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, hσ, hσ', Category.id_comp]
    · rintro ⟨a | b⟩
      · rw [eq_of_scheme_lem_103, h_step_49672 a, h_step_3117 a, eq_of_scheme_lem_197]
      · rw [eq_of_scheme_lem_103, h_step_49457 b, eq_of_scheme_lem_533, h_step_4444 b,
          h_step_23875 σ' hσ' h_step_3117 (F b), eq_of_scheme_lem_197]
        ring
  have hττ' : τ ≫ τ' = 𝟙 _ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, hτ', hτ, Category.id_comp]
    · rintro ⟨a | b⟩
      · rw [eq_of_scheme_lem_103, h_step_56162 a, eq_of_scheme_lem_533, h_step_50382 a,
          h_step_3714 τ hτ h_step_112 (G a), eq_of_scheme_lem_197]
        ring
      · rw [eq_of_scheme_lem_103, h_step_46758 b, h_step_112 b, eq_of_scheme_lem_197]
  have h_step_13885 : τ' ≫ τ = 𝟙 _ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, hτ, hτ', Category.id_comp]
    · rintro ⟨a | b⟩
      · rw [eq_of_scheme_lem_103, h_step_50382 a, eq_of_scheme_lem_206, h_step_56162 a,
          h_step_3714 τ' hτ' h_step_46758 (G a), eq_of_scheme_lem_197]
        ring
      · rw [eq_of_scheme_lem_103, h_step_112 b, h_step_46758 b, eq_of_scheme_lem_197]
  obtain ⟨D, h_step_7505, h_step_3241⟩ :
      ∃ d : Y ⟶ AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S,
        d ≫ (AffineSpace (ULift.{u} (Fin n ⊕ Fin m)) S ↘ S) = p ∧
          ∀ i : ULift.{u} (Fin n ⊕ Fin m), d.appTop (AffineSpace.coord S i)
            = Sum.elim
                (fun a : Fin n =>
                  e₁.appTop (AffineSpace.coord S (ULift.up a : ULift.{u} (Fin n))))
                (fun b : Fin m =>
                  e₂.appTop (AffineSpace.coord S (ULift.up b : ULift.{u} (Fin m)))) i.down :=
    ⟨AffineSpace.homOfVector p (fun i : ULift.{u} (Fin n ⊕ Fin m) => Sum.elim
        (fun a : Fin n => e₁.appTop (AffineSpace.coord S (ULift.up a : ULift.{u} (Fin n))))
        (fun b : Fin m => e₂.appTop (AffineSpace.coord S (ULift.up b : ULift.{u} (Fin m))))
        i.down),
      AffineSpace.homOfVector_over _ _, fun i => AffineSpace.homOfVector_appTop_coord _ _ _⟩
  have h_step_53834 : ∀ a : Fin n,
      D.appTop (AffineSpace.coord S (ULift.up (Sum.inl a) : ULift.{u} (Fin n ⊕ Fin m)))
        = e₁.appTop (AffineSpace.coord S (ULift.up a : ULift.{u} (Fin n))) := fun a => h_step_3241 _
  have h_step_18056 : ∀ b : Fin m,
      D.appTop (AffineSpace.coord S (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m)))
        = e₂.appTop (AffineSpace.coord S (ULift.up b : ULift.{u} (Fin m))) := fun b => h_step_3241 _
  have h_step_22767 : L ≫ aux_sym_1502 = e₁ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, h_step_37665, h_step_18669, h₁]
    · rintro ⟨a⟩
      rw [eq_of_scheme_lem_103, h_step_33227 a, h_step_46899 a]
  have h_step_51169 : ∀ b : Fin m, L.appTop (aux_sym_1502.appTop (F b))
      = e₂.appTop (AffineSpace.coord S (ULift.up b : ULift.{u} (Fin m))) := by
    intro b
    rw [← eq_of_scheme_lem_103, h_step_22767, hF b]
  have h_step_9161 : D ≫ aux_sym_6971 = e₂ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, h_step_37140, h_step_7505, h₂]
    · rintro ⟨b⟩
      rw [eq_of_scheme_lem_103, h_step_8189 b, h_step_18056 b]
  have h_step_30293 : ∀ a : Fin n, D.appTop (aux_sym_6971.appTop (G a))
      = e₁.appTop (AffineSpace.coord S (ULift.up a : ULift.{u} (Fin n))) := by
    intro a
    rw [← eq_of_scheme_lem_103, h_step_9161, hG a]
  have hA : L ≫ σ = D := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, hσ, h_step_18669, h_step_7505]
    · rintro ⟨a | b⟩
      · rw [eq_of_scheme_lem_103, h_step_49672 a, h_step_46899 a, h_step_53834 a]
      · rw [eq_of_scheme_lem_103, h_step_49457 b, eq_of_scheme_lem_533, h_step_46165 b, h_step_51169 b, h_step_18056 b, zero_add]
  have hB : D ≫ τ = R := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, hτ, h_step_7505, h_step_39434]
    · rintro ⟨a | b⟩
      · rw [eq_of_scheme_lem_103, h_step_50382 a, eq_of_scheme_lem_206, h_step_53834 a, h_step_30293 a, h_step_9746 a, sub_self]
      · rw [eq_of_scheme_lem_103, h_step_112 b, h_step_18056 b, h_step_45545 b]
  refine ⟨⟨σ ≫ τ, τ' ≫ σ', ?_, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc τ τ' σ', hττ', Category.id_comp, hσσ']
  · rw [Category.assoc, ← Category.assoc σ' σ τ, h_step_55871, Category.id_comp, h_step_13885]
  · show (σ ≫ τ) ≫ _ = _
    rw [Category.assoc, hτ, hσ]
  · show L ≫ (σ ≫ τ) = R
    rw [← Category.assoc, hA, hB]

theorem aux_lem_11774 : schemeDef_123.{u} := by
  intro k hk Y hY p hp n m e₁ he₁ e₂ he₂ h₁ h₂
  have : IsAffine (schemeDef_223 k (ULift.{u} (Fin n))) := by
    unfold schemeDef_223; infer_instance
  have : IsAffine (schemeDef_223 k (ULift.{u} (Fin m))) := by
    unfold schemeDef_223; infer_instance
  choose F hF using fun b : Fin m =>
    (IsClosedImmersion.isAffine_surjective_of_isAffine e₁).2
      (e₂.appTop (AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up b : ULift.{u} (Fin m))))
  choose G hG using fun a : Fin n =>
    (IsClosedImmersion.isAffine_surjective_of_isAffine e₂).2
      (e₁.appTop (AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up a : ULift.{u} (Fin n))))
  exact eq_of_scheme_lem_307 n m p e₁ e₂ h₁ h₂ F hF G hG
    (AffineSpace.homOfVector p (schemeDef_96 n m e₁))
    (AffineSpace.homOfVector p (schemeDef_7 n m e₂))
    (AffineSpace.homOfVector_over _ _) (AffineSpace.homOfVector_over _ _)
    (fun a => AffineSpace.homOfVector_appTop_coord _ _ _)
    (fun b => AffineSpace.homOfVector_appTop_coord _ _ _)
    (fun a => AffineSpace.homOfVector_appTop_coord _ _ _)
    (fun b => AffineSpace.homOfVector_appTop_coord _ _ _)

end AuxNs6572
