import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly117
import Proofs.NumberField.NumberFieldMvpolyMatrix89

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs2633
open MvPolynomial AuxNs3151

theorem of_mvpoly_ring_hom_lem_31 {R S σ σ' : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {p : MvPolynomial (σ ⊕ σ') R} {M m : ℕ}
    (hp : p.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (M, m)) :
    (map f p).IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (1, 1))
      (M + m, m) := by
  have key : ∀ d : σ ⊕ σ' →₀ ℕ,
      Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (1, 1)) d =
        ((Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).1 +
          (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).2,
          (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).2) := by
    intro d
    refine Prod.ext ?_ ?_ <;>
      simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum,
        ← Finset.sum_add_distrib] <;>
      refine Finset.sum_congr rfl fun i _ => ?_ <;> rcases i with i | i <;> simp
  intro d hd
  rw [coeff_map] at hd
  rw [key, hp fun h => hd (by rw [h, map_zero])]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def algHomDef_265 (s : AuxNs134 ρ) (F : Type) [Field F] [Algebra k F] :
    AuxNs409.AuxNs134 F (∅ : Set (Fin (r + 1))) where
  m := s.m
  W := s.M + s.m
  k := 1
  N := s.N
  σ p := map (algebraMap k F) (s.σ p.1 p.2)
  pos := s.pos
  homogeneous p := by
    convert of_mvpoly_ring_hom_lem_31 (algebraMap k F) (s.homogeneous p.1 p.2) using 2
    funext l
    cases l
    all_goals simp

theorem aeval_eq_lem_133 (s : AuxNs134 ρ) (F : Type) [Field F] [Algebra k F] {L : Type}
    [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (a : Fin s.N) (b : Fin (r + 1))
    (x y : Fin (r + 1) → L) :
    (algHomDef_265 s F).aux_sym_42 a b x y = aeval (Sum.elim x y) (s.σ a b) := by
  simp only [AuxNs409.AuxNs134.aux_sym_42, algHomDef_265, Set.mem_empty_iff_false, ite_false]
  exact aeval_map_algebraMap F _ _

theorem mvpoly_alg_hom_iff_lem_9 {F L : Type} [Field F] [Algebra k F] [Field L] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] (x y : Fin (r + 1) → L) :
    AuxNs409.AuxNs410 (fun i => map (algebraMap k F) (ρ i)) x y ↔
      ∀ i, ∑ l, y l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [AuxNs409.AuxNs410, pderiv_map, aeval_map_algebraMap]

theorem alg_hom_of_mvpoly_aeval_lem_2 (s : AuxNs134 ρ) {g : MvPolynomial (Fin (r + 1)) k}
    (hs : s.mvpolyAevalDef_60 g) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (hz : z ≠ 0)
    (hρ : ∀ i, aeval z (ρ i) = 0)
    (hg : aeval z g ≠ 0) : (algHomDef_265 s F).MvpolyAlgHomStruct2 (fun i => map (algebraMap k F) (ρ i)) z := by
  have tan : ∀ y, AuxNs409.AuxNs410 (fun i => map (algebraMap k F) (ρ i)) z y →
      AuxNs3151.AuxNs332 ρ z y :=
    fun y hy => ⟨hz, fun i => ⟨hρ i, (mvpoly_alg_hom_iff_lem_9 z y).1 hy i⟩⟩
  refine ⟨fun y hy a b c => ?_, fun y hy a b t => ?_, fun y hy h => ?_⟩
  · rw [aeval_eq_lem_133 s F a, aeval_eq_lem_133 s F a]
    exact s.glue F z y (tan y hy) a b c
  · rw [aeval_eq_lem_133 s F a, aeval_eq_lem_133 s F a]
    exact s.aux_sym_931 F z y (tan y hy) a b t
  · have hz' : algebraMap F (AlgebraicClosure F) ∘ z ≠ 0 := fun h =>
      hz (funext fun i =>
        (algebraMap F (AlgebraicClosure F)).injective (by simpa using congrFun h i))
    refine hs (AlgebraicClosure F) _ y
      ⟨hz', fun i =>
        ⟨by rw [aeval_algebraMap_apply, hρ i, map_zero], (mvpoly_alg_hom_iff_lem_9 _ y).1 hy i⟩⟩
      (by rwa [aeval_algebraMap_apply, ne_eq, map_eq_zero]) fun a b => ?_
    rw [← aeval_eq_lem_133 s F]
    exact h a b

theorem alg_hom_lem_151 (s : AuxNs134 ρ) (F : Type) [Field F] [Algebra k F] :
    IntermediateFieldNumberFieldNs46.mvpolyAevalDef_110 (algHomDef_265 s F) (fun i => map (algebraMap k F) (ρ i)) := by
  intro x y hx _ hρ hy
  have tan : AuxNs3151.AuxNs332 ρ x y :=
    ⟨hx, fun i => ⟨by simpa [aeval_map_algebraMap] using hρ i, (mvpoly_alg_hom_iff_lem_9 x y).1 hy i⟩⟩
  refine ⟨fun a b c => ?_, fun a b t => ?_⟩
  · rw [aeval_eq_lem_133 s F a, aeval_eq_lem_133 s F a]
    exact s.glue _ x y tan a b c
  · rw [aeval_eq_lem_133 s F a, aeval_eq_lem_133 s F a]
    exact s.aux_sym_931 _ x y tan a b t

end aux_sym_5167.AuxNs890.AuxNs2633
