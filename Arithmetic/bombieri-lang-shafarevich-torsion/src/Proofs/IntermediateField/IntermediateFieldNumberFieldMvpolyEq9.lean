import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq4

set_option autoImplicit false

open MvPolynomial Set IntermediateField NumberField IsDedekindDomain aux_sym_7646.BirationalCaseInternal

namespace aux_sym_7646.B
open aux_sym_5021
theorem aux_sym_5021.aux_sym_205 (o : AlgHomStruct) (aux_sym_8248 : auxDef_7618) (sl : numberFieldIdealRingHomDef_2) {N n d : ℕ} {K Ω R : Type} [Field K] [NumberField K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra Ω R]
    [Algebra K R] [IsScalarTower K Ω R] (S : Finset (HeightOneSpectrum (𝓞 K))) : ∃ s : Finset (Ideal (aux_sym_123 N K)), ∀ I, (AuxNs168 n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      auxDef_3164 (I.map (map (algebraMap K Ω))) x ∧ x l = 1) → ∃ J ∈ s, AuxNs164 K I J := by
  refine by_contra fun c => c ⟨∅, fun I₀ ⟨g₀, x₀, l₀, h₀, e₀⟩ => (c ?_).elim⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Finite (R ≃ₐ[Ω] R) := o.fld_488 Ω R (o.sub K Ω R _ (adjoin K (range x₀)).val ((aux_sym_9054 h₀ e₀ rfl).elim (g₀.2.2.1 _)) ((congrArg FG (aux_decl_340 h₀.2)).mp (fg_adjoin_of_finite (finite_range x₀))) ⟨fun w =>
    isAlgebraic_algebraMap (⟨w, adjoin.mono Ω _ _ Subtype.range_coe.ge ((aux_sym_5862 h₀).ge trivial)⟩ : adjoin Ω (range (adjoin K (range x₀)).val))⟩)
  refine aux_sym_5928 (q := fun I W => ∃ (x : Fin N → R) (l : Fin N), auxDef_3164 (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x))
    (aux_sym_8248 K Ω R {((Nat.card (R ≃ₐ[Ω] R) * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K)⁻¹} {W | ∃ I, AuxNs168 n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      auxDef_3164 (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x)} (o.fld_736 K (fg_of_noetherian ⊤)) (finite_singleton _) this ?_ ?_)
    (fun I ⟨g, x, l, h, e⟩ => ⟨_, ⟨I, g, x, l, h, e, rfl⟩, x, l, h, e, rfl⟩) fun W J _ ⟨x, l, h, e, w⟩ => ⟨{J}, fun I _ ⟨x', l', h', e', w'⟩ => ⟨J, Finset.mem_singleton_self J, ?_⟩⟩
  · rintro _ ⟨I, -, x, l, h, e, rfl⟩
    obtain ⟨y, v⟩ := aux_sym_9054 h e rfl
    exact ⟨(congrArg FG (aux_decl_340 v.2)).mp (fg_adjoin_of_finite (finite_range y)), aux_sym_3431 h e, aux_sym_5862 h⟩
  · rintro _ ⟨I, g, x, l, h, e, rfl⟩ _ ⟨I', g', x', l', h', e', rfl⟩ O σ α β t i a u v
    exact sl N n d K Ω R S I I' x x' O σ α β g g' h h' (aux_sym_303 O (mul_ne_zero Nat.card_pos.ne' (Finset.prod_ne_zero_iff.2 fun w _ => mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot)) (t _ rfl)) i a
      fun i j => ⟨u _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩)), v _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩))⟩
  obtain ⟨y, v⟩ := aux_sym_9054 h e w
  obtain ⟨y', v'⟩ := aux_sym_9054 h' e' w'
  have k : ∀ I : Ideal (aux_sym_123 N K), I.map (map (algebraMap K K)) = I := fun I => (congrArg (Ideal.map · I) (RingHom.ext MvPolynomial.map_id)).trans I.map_id
  exact ⟨W, inferInstance, inferInstance, y', y, (k I).symm ▸ v', (k J).symm ▸ v⟩

theorem aux_lem_5746 : AlgHomStruct → auxDef_10629 → algHomDef_204 → auxDef_7618 → numberFieldIdealRingHomDef_2 → BirationalCaseInternal.AuxNs360 → BirationalCaseInternal.AuxNs3857 := by
  intro o _ _ aux_sym_8248 sl ge N n d K _ _ S
  obtain ⟨T, h⟩ := ge N n d K S
  refine aux_sym_5928 T.finite_toSet h ?_
  rintro J I₀ - ⟨R, _, _, -, z, -, v⟩
  let _ : Algebra K R := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq' rfl
  refine (aux_sym_5021.aux_sym_205 (N := N) (n := n) (d := d) (Ω := AlgebraicClosure K) (R := R) o aux_sym_8248 sl S).imp fun s u I g ⟨R', _, _, x, z', a, v'⟩ => u I ⟨g, ?_⟩
  obtain ⟨φ⟩ := aux_sym_369 v' v
  obtain ⟨P, p, q, -⟩ := g.1.integral _ (algebraMap K (AlgebraicClosure K))
  obtain ⟨l, m⟩ := not_forall.1 (mt (q 1).2 ((Ideal.ne_top_iff_one P).1 p.ne_top))
  obtain ⟨b, e⟩ := aux_sym_2804 (l := l) a fun y => m ⟨1, by rw [pow_one, mul_one, a.1 _ 1 (isHomogeneous_X _ l), aeval_X, y]⟩
  exact ⟨_, l, aux_sym_79 φ b e⟩
end aux_sym_7646.B
