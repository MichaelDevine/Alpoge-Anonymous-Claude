import Proofs.MvPolynomial.MvpolyPolyFinset27
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892
open aux_sym_5167 MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896
open Fintype (card)

namespace AuxNs2558

theorem eq_zero_of_ring_hom_sum_lem {ι K L : Type} [Fintype ι] [Field K] [Field L] (ψ : K →+* L) (T : Finset ι)
    (A : ι → ι → K) (hA : ∀ v : ι → K, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * A i l = 0) → v = 0)
    (w : ι → L) (hT : ∀ l ∈ T, w l = 0) (hw : ∀ i ∉ T, ∑ l, w l * ψ (A i l) = 0) : w = 0 := by
  classical
  have hsum : ∀ {R : Type} [CommRing R] (u c : ι → R), (∀ l ∈ T, u l = 0) →
      ∑ l, u l * c l = ∑ l : {l // l ∉ T}, u l * c l := by
    intro R _ u c hu
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by rw [hu l l.2, zero_mul]), zero_add]
  let B : Matrix {l // l ∉ T} {l // l ∉ T} K := fun i l => A i l
  have hB : B.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu0
    let v : ι → K := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have h_step_37996 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have aux_sym_6589 := hA v h_step_37996 fun i hi => by
      rw [hsum v _ h_step_37996]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, B, mul_comm]
    funext l
    have := congrFun aux_sym_6589 l
    simpa [v, l.2] using this
  have hB' : (B.map ψ).det ≠ 0 := by
    rw [show B.map ψ = ψ.mapMatrix B from rfl, ← RingHom.map_det]
    exact (map_ne_zero ψ).2 hB
  have hu : (fun l : {l // l ∉ T} => w l) = 0 := by
    by_contra aux_sym_8036
    refine hB' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, aux_sym_8036, ?_⟩)
    funext i
    have := hw i i.2
    rw [hsum w _ hT] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  funext l
  by_cases hl : l ∈ T
  · exact hT l hl
  · exact congrFun hu ⟨l, hl⟩

theorem eq_of_mvpoly_lem_156 {π σ τ F : Type} [CommRing F] (p : π → F) (f : σ → τ)
    (P : MvPolynomial (π ⊕ σ) ℤ) :
    AuxNs3157.AuxNs47.subst p (rename (Sum.map id f) P) = rename f
        (AuxNs3157.AuxNs47.subst p P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [AuxNs3157.AuxNs47.subst]
  | add P Q hP hQ => simp_all [AuxNs3157.AuxNs47.subst]
  | mul_X P i hP => cases i <;> simp_all [AuxNs3157.AuxNs47.subst]

end AuxNs2558

open AuxNs2558 in
theorem aux_lem_11920 : auxDef_8073 := by
  intro a G hG hE g s F K γ ι _ _ _ _ _ _ c e ρ x hι hρ hx
  classical
  let L := FractionRing (MvPolynomial ι K)
  let Φ : MvPolynomial ι K →ₐ[F] L := IsScalarTower.toAlgHom F (MvPolynomial ι K) L
  have hΦ : Function.Injective Φ := IsFractionRing.injective (MvPolynomial ι K) L
  let ψ : K →ₐ[F] L := Φ.comp (IsScalarTower.toAlgHom F K (MvPolynomial ι K))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let E : ι ⊕ Fin s ↪ ι ⊕ ι := Function.Embedding.sumMap (Function.Embedding.refl ι) e
  let T : Finset (ι ⊕ ι) := Finset.univ.map E
  let ρ' : ι ⊕ ι → MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ :=
      Sum.elim 0 fun i => rename (Sum.map id Sum.inr) (ρ i)
  let h : MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ := ∑ l, X (Sum.inr (Sum.inl l)) * X (Sum.inr (Sum.inr l))
  let x' : ι ⊕ ι → L := fun y => Φ (Sum.elim X (fun l => C (x l)) y)
  have h_step_19720 : a + g + 2 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    unfold aux_sym_6031
    calc a + g + 2 = (a + g + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))
  have h_step_39170 : ∀ i, aux_sym_388 (G g) (ρ' i) := by
    rintro (i | i)
    · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
        (by omega) (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (hρ i) _)
  have hh : aux_sym_388 (G g) h := by
    refine AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 ?_ (AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2
        Finset.univ _ fun l _ =>
        AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _)
            (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _))
    rw [Finset.card_univ]
    omega
  have hinl : ∀ l, Sum.inl l ∈ T := fun l => Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inl l))
  have hinr : ∀ i, Sum.inr i ∈ T ↔ i ∈ Finset.univ.map e := by
    intro i
    constructor
    · intro hi
      obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hi
      rcases y with l | j
      · exact absurd hy (by simp [E])
      · have hj : e j = i := Sum.inr_injective hy
        exact hj ▸ Finset.mem_map_of_mem e (Finset.mem_univ j)
    · intro hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inr j))
  have hxr : ∀ q : MvPolynomial ι F, aeval (fun l => x' (Sum.inr l)) q = ψ (aeval x q) := by
    intro q
    rw [comp_aeval_apply]
    rfl
  have hx' : mvpolyFinsetAevalDef_14 T (fun i => AuxNs3157.AuxNs47.subst c (ρ' i)) x' := by
    constructor
    · rintro (l | i) hi
      · exact absurd (hinl l) hi
      · simp only [ρ', Sum.elim_inr]
        rw [eq_of_mvpoly_lem_156, aeval_rename]
        change aeval (fun l => x' (Sum.inr l)) _ = 0
        rw [hxr, hx.1 i (fun hm => hi ((hinr i).2 hm)), map_zero]
    · intro v h_step_37996 aux_sym_6589
      have hw := eq_zero_of_ring_hom_sum_lem ψ.toRingHom (Finset.univ.map e)
        (fun i l => aeval x (pderiv l (AuxNs3157.AuxNs47.subst c (ρ i)))) hx.2
            (fun l => v (Sum.inr l))
        (fun l hl => h_step_37996 _ ((hinr l).2 hl)) fun i hi => by
          have := aux_sym_6589 (Sum.inr i) fun hm => hi ((hinr i).1 hm)
          rw [Fintype.sum_sum_type, Finset.sum_eq_zero
              (fun l _ => by rw [h_step_37996 _ (hinl l), zero_mul]),
            zero_add] at this
          rw [← this]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [ρ', Sum.elim_inr]
          rw [eq_of_mvpoly_lem_156, pderiv_rename Sum.inr_injective, aeval_rename]
          change _ = _ * aeval (fun l => x' (Sum.inr l)) _
          rw [hxr]
          rfl
      funext y
      rcases y with l | l
      · exact h_step_37996 _ (hinl l)
      · exact congrFun hw l
  obtain ⟨P₀, hP₀, aux_sym_8036, aux_sym_1515⟩ := hE (G g) F L γ (ι ⊕ ι) c T ρ' h x' (by simp; omega) h_step_39170 hh hx'
  let σ : T → ι ⊕ Fin s := fun t => (Finset.mem_map.1 t.2).choose
  have hσ : ∀ t : T, E (σ t) = t := fun t => (Finset.mem_map.1 t.2).choose_spec.2
  let φ : Option T → ι ⊕ Option (Fin s) :=
      fun o => o.elim (Sum.inr none) fun t => Sum.map id some (σ t)
  have hφ : Function.Injective φ := by
    rintro (_ | t) (_ | t') hφ
    · rfl
    · rcases h_step_44830 : σ t' with l | j <;> simp [φ, h_step_44830] at hφ
    · rcases h_step_44830 : σ t with l | j <;> simp [φ, h_step_44830] at hφ
    · have : σ t = σ t' := (Sum.map_injective.2 ⟨Function.injective_id, Option.some_injective _⟩) hφ
      have := congrArg E this
      rw [hσ, hσ] at this
      exact congrArg some (Subtype.ext this)
  refine ⟨rename (Sum.map id φ) P₀, AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 hP₀ _, ?_, ?_⟩
  · rw [eq_of_mvpoly_lem_156]
    exact fun h0 => aux_sym_8036 (rename_injective φ hφ (by rw [h0, map_zero]))
  · rw [eq_of_mvpoly_lem_156, aeval_rename]
    apply hΦ
    rw [map_zero, comp_aeval_apply, ← aux_sym_1515]
    refine congrArg (fun f => aeval f (AuxNs3157.AuxNs47.subst c P₀)) (funext fun o => ?_)
    rcases o with _ | t
    · simp [φ, aux_sym_174, AuxNs3157.AuxNs47.subst, h, x', mul_comm]
    · obtain ⟨y, hy⟩ : ∃ y, σ t = y := ⟨_, rfl⟩
      have ht : (t : ι ⊕ ι) = E y := by rw [← hy, hσ]
      simp only [Function.comp_apply, φ, hy, Option.elim]
      rw [ht]
      rcases y with l | j <;> simp [E, aux_sym_174, x']

end aux_sym_4781.aux_sym_9190.aux_sym_2892
