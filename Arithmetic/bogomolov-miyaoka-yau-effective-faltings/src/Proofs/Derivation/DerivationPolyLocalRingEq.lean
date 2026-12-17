import Proofs.IntermediateField.IntermediateFieldDerivationPolyLe2
import Proofs.Polynomial.PolySubmoduleLinearMapEq4

namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing Polynomial AuxNs1801 TensorProduct
namespace AuxNs2821
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] {m k : ℕ} {Q : Fin m → aux_sym_360 K L} {d : Derivation K L L}
  {Δ : aux_sym_2482 K L m}

omit [Algebra K L] [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] in
theorem aux_eq_lem_2277 : Δ.φ false = Δ.f := rfl

omit [Algebra K L] [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] in
theorem aux_eq_lem_14211 : Δ.φ true = Δ.f⁻¹ := rfl

theorem aux_decl_184 (h : AuxStruct187) {R : Subring K} (hd : d ≠ 0) (hq : ∀ q : ℚ, (q : K) ∈ R)
    (g : Δ.aux_sym_8606 R Q d k) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (le : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2)) :
    Nontrivial (Ω ⊗[R] Δ.ring R false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] Δ.ring R b, Algebra.TensorProduct.map (AlgHom.id R Ω) (auxDef_11972 (le false)) (ε false) =
      Algebra.TensorProduct.map (AlgHom.id R Ω) (auxDef_11972 (le true)) (ε true) → ∃ ω : Ω, ∀ b, ε b = ω ⊗ₜ 1 := by
  obtain ⟨W, hR, ψ, h1, h2⟩ := (h.fld_2861 K).1 R Ω (algebraMap R Ω)
  have hW : ∀ q : ℚ, (q : K) ∈ W := fun q => hR (hq q)
  obtain ⟨_, c⟩ := eq_of_ring_hom_lem_427 ψ fun a => (h2 a).2
  replace c : ∀ a : R, algebraMap (ResidueField W) Ω (residue W ⟨a, hR a.2⟩) = algebraMap R Ω a :=
    fun a => (c _).trans (h1 a)
  obtain ⟨_, c'⟩ := alg_hom_eq_of_subring_lem_3 hR
  obtain ⟨s1, s2⟩ := (h.aux_sym_10485 K L).2 m Q d k Δ
  obtain ⟨s, hs, s1⟩ := s1 R g
  have eq := (h.canonical K L W hW m Q d k Δ hd (s1 _ (hs.trans hR))).1
  obtain ⟨-, ne, inv, -⟩ := h.closure K L W hW _ g.tr
  have aux_sym_3044 : ∀ b, aux_decl_481 W (Δ.φ b) = aux_decl_481 W Δ.f := fun b => by
    cases b
    · rw [aux_eq_lem_2277]
    · rw [aux_eq_lem_14211, inv]
  have hV : ∀ b, ∀ V ∈ aux_decl_481 W Δ.f, ∀ x ∈ Δ.ring W.toSubring b, x ∈ V.V := fun b V hV x hx =>
    aux_lem_18066 V.above ((aux_sym_3044 b).ge hV).1 ((eq b).le hx)
  refine mid hR c (aux_decl_481 W Δ.f) ne (fun b => Set.range fun i => Δ.e i / Δ.u b) _ le hV (fun V v x hx =>
    (aux_lem_7105 (C := V.V.toSubring)).2 ⟨fun a ha => (V.above a).2 (hR ha), by
      rintro _ ⟨⟨i, b⟩, rfl⟩; exact hV b V v _ (aux_sym_6336 ⟨i, rfl⟩)⟩ hx) (fun b => ?_) fun x hx y hy e => ?_
  · obtain ⟨e, he⟩ := s2 R W.toSubring g hR c' (Set.range fun i => Δ.e i / Δ.u b) (by
      cases b
      exacts [.inl rfl, .inr (.inl rfl)])
    refine aux_lem_92 hR c _ _ (hV b) (fun x hx r => ?_) c' e he
    obtain ⟨a, ha, y, hy, e⟩ := aux_lem_33464 h.1 hW (of_subring_lem_7 g b) ((eq b).le hx) fun V v => r V ((aux_sym_3044 b).le v)
    exact ⟨a, ha, y, (eq b).ge hy, e⟩
  · have hx := (eq false).le hx
    have hy := (eq true).le hy
    rw [aux_eq_lem_2277] at hx
    rw [aux_eq_lem_14211] at hy
    exact aux_lem_455 h.1 hW g.tr hx hy e

end AuxNs2821
open AuxNs2821

theorem aux_lem_5297 (h : AuxStruct187) : algHomSubringDef_9 := by
  intro K L _ _ _ _ _ _ m Q d k Δ R hd hq g Ω _ _ le
  obtain ⟨aux_sym_4826, H⟩ := aux_decl_184 h hd hq g (AlgebraicClosure Ω) le
  let ι := IsScalarTower.toAlgHom R Ω (AlgebraicClosure Ω)
  refine ⟨(Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R false))).toRingHom.domain_nontrivial,
    fun ε hε e => ?_⟩
  have nat : ∀ b x, Algebra.TensorProduct.map (AlgHom.id R _) (auxDef_11972 (le b))
      (Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R b)) x) = Algebra.TensorProduct.map ι (AlgHom.id R _)
        (Algebra.TensorProduct.map (AlgHom.id R Ω) (auxDef_11972 (le b)) x) := fun b x => by
    induction x with
    | tmul ω x => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨ω, hω⟩ := H (fun b => Algebra.TensorProduct.map ι (AlgHom.id R _) (ε b)) (by rw [nat, nat, e])
  have : IsIdempotentElem ω := (algebraMap _ (AlgebraicClosure Ω ⊗[R] Δ.ring R false)).injective (by
    have := (hε false).map (Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R false)))
    rw [hω] at this
    rw [map_mul]
    exact this)
  refine (IsIdempotentElem.iff_eq_zero_or_one.1 this).imp (fun e b => aux_lem_462 (Ω := AlgebraicClosure Ω) ?_)
    fun e b => aux_lem_462 (Ω := AlgebraicClosure Ω) ?_
  · rw [map_zero]; exact (hω b).trans (by rw [e, zero_tmul])
  · rw [map_one]; exact (hω b).trans (by rw [e]; rfl)

end aux_sym_5167.AuxNs99
