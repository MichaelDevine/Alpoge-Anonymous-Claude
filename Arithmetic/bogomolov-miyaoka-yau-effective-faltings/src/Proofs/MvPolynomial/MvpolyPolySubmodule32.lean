import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix40
import Mathlib.RingTheory.Nullstellensatz
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs3199
open MvPolynomial V.aux_sym_956 AuxNs5782

def aux_sym_4537 {R : Type} (x y : ℕ → R) (i : ℕ) : R := if i % 2 = 0 then x (i / 2) else y (i / 2)

theorem aux_lem_23003 (x y : ℕ → ℂ) : aux_sym_4646 x y = aux_sym_4537 x y := rfl

theorem aux_eq_lem_13763 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : AuxNs44) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold AuxNs44.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem aux_eq_lem_3434 {R S : Type} (f : R → S) (x y : ℕ → R) :
    (fun i => f (aux_sym_4537 x y i)) = aux_sym_4537 (fun i => f (x i)) (fun i => f (y i)) := by
  funext i; unfold aux_sym_4537; split_ifs <;> rfl

theorem aux_eq_lem_4963 {R : Type} [CommRing R] (c : AuxNs44) (u v : ℕ → R) (h : ∀ m ∈ c, ∀ i ∈ m.2, u i = v i) :
    c.val u = c.val v := by
  unfold AuxNs44.val
  congr 1
  apply List.map_congr_left
  intro m hm
  congr 2
  exact List.map_congr_left (h m hm)

def aux_sym_4440 (E : List AuxNs44) : ℕ := (E.flatMap fun c => c.flatMap fun m => m.2).sum + 1

theorem lt_of_list_lem_7 (E : List AuxNs44) {c : AuxNs44} (hc : c ∈ E) {m : Bool × List ℕ} (hm : m ∈ c) {i : ℕ}
    (hi : i ∈ m.2) : i < aux_sym_4440 E := by
  have : i ∈ E.flatMap fun c => c.flatMap fun m => m.2 :=
    List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨m, hm, hi⟩⟩
  exact Nat.lt_succ_of_le (List.le_sum_of_mem this)

theorem eq_of_list_lem_69 {R : Type} [CommRing R] (E : List AuxNs44) {c : AuxNs44} (hc : c ∈ E) (x y y' : ℕ → R)
    (h : ∀ j < aux_sym_4440 E, y j = y' j) : c.val (aux_sym_4537 x y) = c.val (aux_sym_4537 x y') := by
  refine aux_eq_lem_4963 c _ _ fun m hm i hi => ?_
  unfold aux_sym_4537
  split_ifs
  · rfl
  · exact h _ (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_list_lem_7 E hc hm hi))

theorem transfer {F Ω₁ Ω₂ : Type} [Field F] [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₂] (f₁ : F →+* Ω₁)
    (f₂ : F →+* Ω₂) (a : ℕ → F) (E : List AuxNs44) (y : ℕ → Ω₁)
    (hy : ∀ c ∈ E, c.val (aux_sym_4537 (fun j => f₁ (a j)) y) = 0) :
    ∃ y' : ℕ → Ω₂, (∀ c ∈ E, c.val (aux_sym_4537 (fun j => f₂ (a j)) y') = 0) ∧
      ∀ i, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ f₂ (y' i) = 0 := by
  classical
  let m := aux_sym_4440 E
  let Y : ℕ → MvPolynomial (Fin m) F := fun j => if h : j < m then X ⟨j, h⟩ else 0
  let g : AuxNs44 → MvPolynomial (Fin m) F := fun c => c.val (aux_sym_4537 (fun j => C (a j)) Y)
  let I : Ideal (MvPolynomial (Fin m) F) := Ideal.span {p | ∃ c ∈ E, p = g c}
  have hI : I ≠ ⊤ := by
    intro htop
    let ev : MvPolynomial (Fin m) F →+* Ω₁ := eval₂Hom f₁ fun i => y i
    have hle : I ≤ RingHom.ker ev := by
      rw [Ideal.span_le]
      rintro p ⟨c, hc, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, g]
      rw [← aux_eq_lem_13763 ev, aux_eq_lem_3434]
      have e := eq_of_list_lem_69 (R := Ω₁) E hc (fun j => f₁ (a j)) (fun i => ev (Y i)) y fun j hj => by simp [ev, Y, show j < m from hj]
      rw [show (fun i => ev (C (a i))) = fun j => f₁ (a j) from funext fun i => by simp [ev], e]
      exact hy c hc
    have h1 := hle (htop ▸ Submodule.mem_top : (1 : MvPolynomial (Fin m) F) ∈ I)
    simp at h1
  obtain ⟨z, hz⟩ : (zeroLocus (AlgebraicClosure F) I).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    have := vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure F) I
    rw [h0, vanishingIdeal_empty, eq_comm, Ideal.radical_eq_top] at this
    exact hI this
  let _ := f₂.toAlgebra
  let σ : AlgebraicClosure F →ₐ[F] Ω₂ := IsAlgClosed.lift
  refine ⟨fun j => if h : j < m then σ (z ⟨j, h⟩) else 0, fun c hc => ?_, fun i => ?_⟩
  · have h0 : aeval z (g c) = 0 := (mem_zeroLocus_iff.mp hz) _ (Ideal.subset_span ⟨c, hc, rfl⟩)
    have h1 := congrArg σ h0
    rw [map_zero] at h1
    simp only [g] at h1
    rw [← aux_eq_lem_13763 (aeval (R := F) z), aux_eq_lem_3434, ← aux_eq_lem_13763 σ, aux_eq_lem_3434] at h1
    refine Eq.trans ?_ h1
    congr 1
    funext j
    unfold aux_sym_4537
    split_ifs with h2
    · simp [AlgHom.commutes, RingHom.algebraMap_toAlgebra]
    · simp only [Y]
      split_ifs with h3 <;> simp
  · by_cases h : i < m
    · obtain ⟨p, hp, hp0⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) (z ⟨i, h⟩)).algHom σ
      refine ⟨p, hp, ?_⟩
      simpa [h, Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp0
    · exact ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩

end AuxNs3199
end aux_sym_5167.aux_sym_7037
