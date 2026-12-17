module
public import Proofs.MvPolynomial.MvpolyCardOption2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

namespace AuxNs2459

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, aux_sym_6589⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, aux_sym_6589⟩

theorem aux_sym_6756 (E : AuxNs1828) {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.AuxStruct302 g w) :
    E.AuxStruct302 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => aux_sym_10705 h (hw.2.2 l)⟩

theorem aux_lem_33265 {k K : Type} [Field k] [Field K] [Algebra k K] {S T : Subalgebra k K} {x : K}
    (hT : ∀ y ∈ T, IsIntegral S y) (hx : IsIntegral T x) : IsIntegral S x := by
  let M := integralClosure S K
  have h_step_9608 : ∀ y ∈ T, y ∈ M := fun y hy => (mem_integralClosure_iff S K).2 (hT y hy)
  let φ : T →+* M :=
    { toFun := fun y => ⟨y, h_step_9608 y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra T M := φ.toAlgebra
  have : IsScalarTower T M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isIntegral_trans (A := M) x (hx.tower_top (A := M))

theorem of_subalgebra_lem_53 {k K : Type} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x : K}
    (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (x := ⟨x, hx⟩)

theorem sum_exists_lem_5 (E : AuxNs1828) {γ ι : Type} [Fintype γ] [Fintype ι] {c : γ → E.K} {z : ι → E.K} {g g' : ℕ}
    (hg : g ≤ g') (hz : E.AuxStruct302 g z) (hi : AlgebraicIndependent (gen c) z) :
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.AuxStruct302 g' (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have aux_sym_4336 : (fun k => ∑ i, ((if e k = i then 1 else 0 : ℤ) : E.K) * z i) = z ∘ e := by
    funext k
    simp
  refine ⟨Fintype.card ι, fun k i => if e k = i then 1 else 0, ?_, ?_, ?_⟩
  · rw [aux_sym_4336]
    refine ⟨hz.1.trans hg, ?_, fun k => aux_sym_10705 hg (hz.2.2 (e k))⟩
    simpa using hz.2.1.trans hg
  · rw [aux_sym_4336]
    exact hi.comp e e.injective
  · intro i
    rw [aux_sym_4336]
    exact of_subalgebra_lem_53 (Algebra.subset_adjoin ⟨e.symm i, by simp⟩)

end AuxNs2459

open AuxNs2459

theorem aux_lem_13741 : AuxNs2459 := by
  classical
  intro F hF hle E step g γ ι _ _ c z hc hz
  have h_step_25556 : ∀ n b, b ≤ F^[n] b := fun n b => Function.id_le_iterate_of_id_le hle n b
  suffices key : ∀ (m g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), Fintype.card ι = m → E.AuxStruct302 g c → E.AuxStruct302 g z →
      ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.AuxStruct302 (F^[m] g) (fun k => ∑ i, ℓ k i * z i) ∧
        AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
        ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) from
    key _ g ι z rfl hc hz
  intro m
  induction m with
  | zero =>
    intro g ι _ z hcard hc hz
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    exact sum_exists_lem_5 E (h_step_25556 0 g) hz algebraicIndependent_empty_type
  | succ m ih =>
    intro g ι _ z hcard hc hz
    by_cases hi : AlgebraicIndependent (gen c) z
    · exact sum_exists_lem_5 E (h_step_25556 _ g) hz hi
    have aux_sym_8036 : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨j⟩ := aux_sym_8036
    obtain ⟨n, hn, hj⟩ := step g γ ι c z j hc hz hi
    let z' : {i // i ≠ j} → E.K := fun i => z i - (n i : E.K) * z j
    have h_step_24792 : Fintype.card {i // i ≠ j} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      simp
    have hc' : E.AuxStruct302 (F g) c := aux_sym_6756 E (hle g) hc
    have hz' : E.AuxStruct302 (F g) z' :=
      ⟨hz.1.trans (hle g), (Fintype.card_subtype_le _).trans (hz.2.1.trans (hle g)), fun i => (hn i).2⟩
    obtain ⟨r, aux_sym_3989, aux_sym_9871, hind, hint⟩ := ih (F g) {i // i ≠ j} z' h_step_24792 hc' hz'
    let ℓ : Fin r → ι → ℤ := fun k i =>
      if h : i = j then -∑ i' : {i // i ≠ j}, aux_sym_3989 k i' * (n i' : ℤ) else aux_sym_3989 k ⟨i, h⟩
    have aux_sym_4336 : (fun k => ∑ i, (ℓ k i : E.K) * z i) = fun k => ∑ i, (aux_sym_3989 k i : E.K) * z' i := by
      funext k
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
      simp only [ℓ, z', ↓reduceDIte]
      have : ∀ i : {i // i ≠ j}, (if h : (i : ι) = j then -∑ i' : {i // i ≠ j}, aux_sym_3989 k i' * (n i' : ℤ)
          else aux_sym_3989 k ⟨i, h⟩) = aux_sym_3989 k i := fun i => by simp [i.2]
      simp only [this]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib]
      have e : ∑ x : {i // i ≠ j}, (aux_sym_3989 k x : E.K) * ((n x : E.K) * z j) =
          (∑ x : {i // i ≠ j}, (aux_sym_3989 k x : E.K) * (n x : E.K)) * z j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      ring
    refine ⟨r, ℓ, ?_, ?_, ?_⟩
    · rw [aux_sym_4336, Function.iterate_succ_apply]
      exact aux_sym_9871
    · rw [aux_sym_4336]
      exact hind
    · rw [aux_sym_4336]
      set A := Algebra.adjoin (gen c) (Set.range fun k => ∑ i, (aux_sym_3989 k i : E.K) * z' i)
      have h_step_14430 : IsIntegral A (z j) := by
        refine aux_lem_33265 (T := Algebra.adjoin (gen c) (Set.range z')) ?_ hj
        intro y hy
        have hle' : Algebra.adjoin (gen c) (Set.range z') ≤ (integralClosure A E.K).restrictScalars (gen c) := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨i, rfl⟩
          exact (mem_integralClosure_iff A E.K).2 (hint i)
        exact (mem_integralClosure_iff A E.K).1 (hle' hy)
      intro i
      by_cases hij : i = j
      · subst hij
        exact h_step_14430
      · have hzi : z i = z' ⟨i, hij⟩ + (n i : E.K) * z j := by simp [z']
        rw [hzi]
        refine (hint ⟨i, hij⟩).add (IsIntegral.mul ?_ h_step_14430)
        simpa using isIntegral_algebraMap (R := A) (A := E.K) (x := (n i : A))

end aux_sym_5167.V.aux_sym_7037.AuxNs32
