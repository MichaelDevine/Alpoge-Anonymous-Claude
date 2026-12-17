module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.Measure.MeasureDerivationMvpolyEq2
import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 aux_sym_5167.AuxStruct51 aux_sym_5167.aux_sym_6953 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem of_ring_hom_alg_hom_lem_34 {A₁ A₂ B₁ B₂ : Type} [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra A₁ B₁] [Algebra A₂ B₂] (e : A₁ ≃+* A₂) (f : B₁ ≃+* B₂)
    (hf : ∀ a, f (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (e a)) [Algebra.Smooth A₁ B₁] :
    Algebra.Smooth A₂ B₂ := by
  let _ : Algebra A₂ A₁ := e.symm.toRingHom.toAlgebra
  let _ : Algebra A₂ B₁ := ((algebraMap A₁ B₁).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower A₂ A₁ B₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e' : A₂ ≃ₐ[A₂] A₁ := AlgEquiv.ofRingEquiv (f := e.symm) fun _ => rfl
  have : Algebra.Smooth A₂ A₁ :=
    { formallySmooth := Algebra.FormallySmooth.of_equiv e'
      finitePresentation := Algebra.FinitePresentation.equiv e' }
  have : Algebra.Smooth A₂ B₁ := Algebra.Smooth.comp A₂ A₁ B₁
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := f) fun a => by
    change f (algebraMap A₁ B₁ (e.symm a)) = _
    rw [hf, RingEquiv.apply_symm_apply])

private theorem of_alg_hom_lem_53 {K A₁ A₂ : Type} [Field K] [CommRing A₁] [CommRing A₂] [Algebra A₁ K]
    [Algebra A₂ K] (h₁ : Function.Injective (algebraMap A₁ K)) (h₂ : Function.Injective (algebraMap A₂ K))
    (hr : ∀ x : K, (∃ a, algebraMap A₁ K a = x) ↔ ∃ b, algebraMap A₂ K b = x) (S : Set K)
    (hs : Algebra.Smooth A₁ (Algebra.adjoin A₁ S)) : Algebra.Smooth A₂ (Algebra.adjoin A₂ S) := by
  choose toB h_step_26747 using fun a : A₁ => (hr (algebraMap A₁ K a)).1 ⟨a, rfl⟩
  choose toA h_step_7270 using fun b : A₂ => (hr (algebraMap A₂ K b)).2 ⟨b, rfl⟩
  let e : A₁ ≃+* A₂ :=
    { toFun := toB
      invFun := toA
      left_inv := fun a => h₁ (by rw [h_step_7270, h_step_26747])
      right_inv := fun b => h₂ (by rw [h_step_26747, h_step_7270])
      map_mul' := fun a b => h₂ (by rw [h_step_26747, map_mul, map_mul, h_step_26747, h_step_26747])
      map_add' := fun a b => h₂ (by rw [h_step_26747, map_add, map_add, h_step_26747, h_step_26747]) }
  have hR : Set.range (algebraMap A₁ K) = Set.range (algebraMap A₂ K) := Set.ext fun y => hr y
  have hS : ∀ x : K, x ∈ Algebra.adjoin A₁ S ↔ x ∈ Algebra.adjoin A₂ S := fun x => by
    rw [Algebra.mem_adjoin_iff, Algebra.mem_adjoin_iff, hR]
  let f : Algebra.adjoin A₁ S ≃+* Algebra.adjoin A₂ S :=
    { toFun := fun x => ⟨x, (hS x).1 x.2⟩
      invFun := fun x => ⟨x, (hS x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact of_ring_hom_alg_hom_lem_34 e f fun a => Subtype.ext (h_step_26747 a).symm

private theorem aeval_mem_lem_25 {σ K : Type} [CommRing K] (v : σ → K) (F : MvPolynomial σ ℤ) :
    aeval v F ∈ Subring.closure (Set.range v) := by
  induction F using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subring.subset_closure ⟨i, rfl⟩)

private theorem aeval_eq_of_mvpoly_lem_86 (T : AuxNs4691 g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    localizationRingHomDef_4 g (T.ρ F) = aeval (fun l => localizationRingHomDef_4 g (T.ρ (X l))) F := by
  have h : (localizationRingHomDef_4 g).comp T.ρ =
      (aeval fun l => localizationRingHomDef_4 g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] auxDef_9557 g).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (((localizationRingHomDef_4 g).comp T.ρ).comp C)
      ((aeval fun l => localizationRingHomDef_4 g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] auxDef_9557 g).toRingHom.comp C)) n)
      (fun l => (aeval_X (fun l => localizationRingHomDef_4 g (T.ρ (X l))) l).symm)
  exact RingHom.congr_fun h F

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : aux_sym_9536 a y x) : aux_sym_9536 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (aux_lem_31905 _ (Option τ) a b H H).1 h hb, he⟩

theorem aux_lem_18485 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hA : auxDef_3832 G) {s : ℕ} {T : AuxNs4691 g M} (hL : auxDef_2144 g M)
    (hs : AuxNs2363 T s) {N : ℕ} (aux_sym_6804 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r) :
    auxDef_2636 (T.auxDef_8912 N k) (algHomDef_256 (g := g) M) := by
  classical
  obtain ⟨-, hM, h4, -, ht, -⟩ := hL
  have h2 : 2 ∣ M := (by norm_num : (2 : ℕ) ∣ 4).trans h4
  obtain ⟨⟨h_step_4500, -⟩, -, h_step_42898⟩ := hA
  have h_step_50180 : AuxNs32.aux_sym_309 G := h_step_4500.2.1
  have hSA : auxDef_8685 G := h_step_42898.2.2.2.1
  have h_step_22058 : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  have aux_sym_8526 : id ≤ G := fun b => (Nat.le_add_right b 2).trans (h_step_22058 b)
  have aux_sym_6565 : Monotone fun n => G^[n] s := fun i j hij => Function.monotone_iterate_of_id_le aux_sym_8526 hij s
  have hs1 : 1 ≤ s := by have := hs.level; omega
  have h_step_46964 : G s ≤ G^[10] s := aux_sym_6565 (by norm_num : 1 ≤ 10)
  have aux_sym_7803 : G (G s) ≤ G^[10] s := aux_sym_6565 (by norm_num : 2 ≤ 10)
  have hfac : (s + 2)! ∣ N := (Nat.factorial_dvd_factorial ((h_step_22058 s).trans h_step_46964)).trans hN
  have h_step_16116 : 2 * T.N₀ ∣ N := by
    have h1 : s ! * 2 ∣ (s + 2)! := Nat.factorial_mul_factorial_dvd_factorial_add s 2
    have h3 : T.N₀ * 2 ∣ s ! * 2 := mul_dvd_mul_right hs.aux_sym_9480.2.2.2.2 2
    rw [mul_comm]
    exact h3.trans (h1.trans hfac)
  have h_step_28175 : (G (G s))! ∣ N := (Nat.factorial_dvd_factorial aux_sym_7803).trans hN
  obtain ⟨τ, _, y, hy, aux_sym_9871⟩ := hs.sized
  let E : AuxNs1828 := AuxNs1828.mk (auxDef_9557 g) τ y hy
  have h_step_16047 : E.AuxStruct302 s (aux_sym_2772 T) := aux_sym_9871
  have hN' : (N : auxDef_9557 g) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_6804.ne'
  have h_step_30991 : localizationRingHomDef_4 g (T.ρ (T.ch k)) ≠ 0 := T.alg_hom_ne_zero_lem_7 k
  have h_step_48452 : algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)) = localizationRingHomDef_4 g (T.ρ (T.ch k)) :=
    rfl
  have h_step_47145 := aeval_eq_of_mvpoly_lem_86 T
  have hx : ∀ l, aux_sym_9536 s E.y (localizationRingHomDef_4 g (T.ρ (X l))) := fun l => h_step_16047.2.2 (.inl l)
  have hB1 : aux_sym_388 s (1 : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) := by
    simpa using (aux_lem_31905 _ (T.cone.θ ⊕ T.cone.η) s s 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hBX : ∀ (σ : Type) (i : σ), aux_sym_388 s (X i : MvPolynomial σ ℤ) := fun σ i =>
    (aux_lem_31905 σ σ 1 s (X i) 0).1 hs1 ((aux_lem_31905 σ σ 1 s 0 0).2.2.1 i)
  let w : Option (T.cone.θ ⊕ T.cone.η) → auxDef_9557 g :=
    fun o => o.elim (localizationRingHomDef_4 g (T.ρ (T.ch k)))⁻¹ fun l => localizationRingHomDef_4 g (T.ρ (X l))
  have h_step_40115 : ∀ o, aux_sym_9536 (G s) E.y (w o) := by
    rintro (_ | l)
    · refine (h_step_50180 E s (T.cone.θ ⊕ T.cone.η)).1 _ _ hx ⟨1, T.ch k, hB1, hs.aux_sym_4531.2.2.1 k, ?_, ?_⟩
      · rw [← h_step_47145]; exact h_step_30991
      · rw [← h_step_47145, map_one]; exact mul_inv_cancel₀ h_step_30991
    · exact aux_sym_10705 (aux_sym_8526 s) (hx l)
  have h_step_35565 : E.AuxStruct302 (G s) w := by
    refine ⟨h_step_16047.1.trans (aux_sym_8526 s), ?_, h_step_40115⟩
    have hc := h_step_16047.2.1
    have := h_step_22058 s
    simp only [Fintype.card_option, Fintype.card_sum] at hc ⊢
    omega
  have hI : ∀ t : auxDef_9557 g, t ∈ aux_decl_45 (auxDef_9557 g) (T.aux_decl_360 N k) ↔ t ∈ subringDef_8 N w := by
    intro t
    constructor
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        rw [Set.mem_singleton_iff] at hu
        subst hu
        rw [T.alg_hom_lem_156, mul_inv]
        exact mul_mem (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨none, rfl⟩))
      | algebraMap r =>
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
        change localizationRingHomDef_4 g (T.ρ F) ∈ _
        rw [h_step_47145]
        refine Subring.closure_mono ?_ (aeval_mem_lem_25 _ F)
        rintro u ⟨l, rfl⟩
        exact Set.mem_insert_of_mem _ ⟨some l, rfl⟩
      | add u v _ _ hu aux_sym_6589 => exact add_mem hu aux_sym_6589
      | mul u v _ _ hu aux_sym_6589 => exact mul_mem hu aux_sym_6589
    · intro ht
      refine (Subring.closure_le (t := (aux_decl_45 (auxDef_9557 g) (T.aux_decl_360 N k)).toSubring)).2 ?_ ht
      rintro u (rfl | ⟨o, rfl⟩)
      · have e : (N : auxDef_9557 g)⁻¹ = algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)) *
            (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.aux_decl_360 N k))⁻¹ := by
          rw [T.alg_hom_lem_156, h_step_48452]
          field_simp
        change (N : auxDef_9557 g)⁻¹ ∈ aux_decl_45 (auxDef_9557 g) (T.aux_decl_360 N k)
        rw [e]
        exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rcases o with _ | l
        · have e : (localizationRingHomDef_4 g (T.ρ (T.ch k)))⁻¹ = (N : auxDef_9557 g) *
              (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.aux_decl_360 N k))⁻¹ := by
            rw [T.alg_hom_lem_156, h_step_48452]
            field_simp
          change (localizationRingHomDef_4 g (T.ρ (T.ch k)))⁻¹ ∈ aux_decl_45 (auxDef_9557 g) (T.aux_decl_360 N k)
          rw [e]
          exact mul_mem (natCast_mem _ N) (Algebra.subset_adjoin rfl)
        · exact Subalgebra.algebraMap_mem _ (T.cone.aux_sym_4193 (X l))
  have hsub : ∀ t, t ∈ subringDef_8 N w → t ∈ subalgebraDef_35 w := fun t ht => by
    refine (Subring.closure_le (t := (subalgebraDef_35 w).toSubring)).2 ?_ ht
    rintro u (rfl | ⟨o, rfl⟩)
    · have e : (N : auxDef_9557 g)⁻¹ = algebraMap ℚ (auxDef_9557 g) (N : ℚ)⁻¹ := by simp
      change (N : auxDef_9557 g)⁻¹ ∈ subalgebraDef_35 w
      rw [e]
      exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin ⟨o, rfl⟩
  have h_step_41930 : ∀ t : auxDef_9557 g, t ∈ auxDef_3188 (T.auxDef_8912 N k) (auxDef_9557 g) ↔ t ∈ subalgebraDef_35 w := by
    intro t
    constructor
    · intro ht
      obtain ⟨n, b, hn, hb⟩ := (alg_hom_iff_lem_49 _ _).1 ht
      have hb' : (b : auxDef_9557 g) ∈ subalgebraDef_35 w := hsub _ ((hI _).1 b.2)
      have hn' : (n : auxDef_9557 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have e : t = algebraMap ℚ (auxDef_9557 g) (n : ℚ)⁻¹ * (b : auxDef_9557 g) := by
        rw [map_inv₀, map_natCast]
        change t = (n : auxDef_9557 g)⁻¹ * algebraMap (T.auxDef_8912 N k) (auxDef_9557 g) b
        rw [← hb]
        field_simp
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) hb'
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨o, rfl⟩ := hu
        exact Subalgebra.algebraMap_mem (auxDef_3188 (T.auxDef_8912 N k) (auxDef_9557 g))
          (⟨w o, (hI _).2 (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨o, rfl⟩))⟩ : T.auxDef_8912 N k)
      | algebraMap q =>
        refine (alg_hom_iff_lem_49 _ _).2 ⟨q.den, (q.num : T.auxDef_8912 N k), q.den_pos, ?_⟩
        rw [map_intCast, eq_ratCast, Rat.cast_def]
        have hd : (q.den : auxDef_9557 g) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
        field_simp
      | add u v _ _ hu aux_sym_6589 => exact add_mem hu aux_sym_6589
      | mul u v _ _ hu aux_sym_6589 => exact mul_mem hu aux_sym_6589
  obtain ⟨aux_sym_5197⟩ := T.aux_nonempty_lem_108 aux_sym_6804 h_step_16116 k
  obtain ⟨P, hP, -⟩ := aux_sym_5197.measure_deriv_eq_lem hM h2
  intro c
  have hc0 : algHomDef_256 (g := g) M c ≠ 0 := aux_ne_zero_lem_680 M c
  let z : aux_sym_10374 g M → auxDef_9557 g := fun a => algHomDef_256 (g := g) M a / algHomDef_256 M c
  have h_step_10735 : E.AuxStruct302 (G s) z := by
    refine ⟨h_step_16047.1.trans (aux_sym_8526 s), ?_, fun a => ?_⟩
    · have hc := h_step_16047.2.1
      have := h_step_22058 s
      simp only [Fintype.card_sum] at hc
      omega
    · refine (h_step_50180 E s (aux_sym_10374 g M)).1 (algHomDef_256 M) _ (fun a => h_step_16047.2.2 (.inr a))
        ⟨X a, X c, hBX _ a, hBX _ c, ?_, ?_⟩
      · rw [aeval_X]; exact hc0
      · rw [aeval_X, aeval_X]
        change algHomDef_256 M c * (algHomDef_256 M a / algHomDef_256 M c) = _
        field_simp
  have hQ := (T.of_deriv_lem_6 hM h2 ht aux_sym_6804 h_step_16116 k P hP).1 c
  have hQ' : Algebra.Smooth (subalgebraDef_35 w) (Algebra.adjoin (subalgebraDef_35 w) (Set.range z)) :=
    of_alg_hom_lem_53 Subtype.val_injective Subtype.val_injective
      (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (h_step_41930 u).1 (ha ▸ a.2)⟩, rfl⟩,
        fun ⟨a, ha⟩ => ⟨⟨u, (h_step_41930 u).2 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) hQ
  have aux_sym_5944 := hSA E (G s) _ _ w z h_step_35565 h_step_10735 hQ'.formallySmooth N aux_sym_6804.ne' h_step_28175
  exact of_alg_hom_lem_53 Subtype.val_injective Subtype.val_injective
    (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (hI u).2 (ha ▸ a.2)⟩, rfl⟩,
      fun ⟨a, ha⟩ => ⟨⟨u, (hI u).1 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) aux_sym_5944

end aux_sym_5167.aux_sym_6953.AuxNs5683
