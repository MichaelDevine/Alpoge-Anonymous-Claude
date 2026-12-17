import Proofs.WittVector.WittMvpolyPoly73
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4
import Proofs.WittVector.WittNumberFieldPlaceEqZero

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_280
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial

variable {γ ι : Type}

theorem eq_of_ring_hom_lem_290 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (aux_sym_636 c x) = aux_sym_636 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [aux_sym_636]) fun i => by cases i <;> simp [aux_sym_636]

theorem of_mvpoly_ideal_lem_41 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : AuxNs1139 I c) : AuxNs1139 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) :=
      fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem alg_hom_coeff_ne_zero_of_mvpoly_lem_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω]
    [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : aux_sym_3628 p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x))
    {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (aux_sym_636 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → AuxStruct4 K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* AuxStruct4 K fun _ : ι => n := aux_sym_636 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : AuxStruct4 K (fun _ : ι => n) →ₐ[K] Polynomial (AuxStruct4 K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : AuxStruct4 K (fun _ : ι => n) →+* Polynomial (AuxStruct4 K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, aux_sym_636]) fun i => ?_
    rcases i with g | l
    · simp [h, aux_sym_636, φ]
    · have aux_sym_8036 : (⟨(e l, 0), hn⟩ : aux_sym_384 fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : aux_sym_384 fun _ : ι => n => w.1.1) h')
      simp only [h, aux_sym_636, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg aux_sym_8036)
  have hQ : (φ : AuxStruct4 K (fun _ : ι => n) →+* Polynomial (AuxStruct4 K fun _ : ι => n)) (W.eval₂ h (v θ)) =
      W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : AuxStruct4 K (fun _ : ι => n) →+* Polynomial (AuxStruct4 K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have aux_sym_8036 : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have aux_sym_398 : (ev K (fun _ : ι => n) x : AuxStruct4 K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (aux_sym_636 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, aux_sym_636]) fun i => ?_
      rcases i with g | l
      · simp [h, aux_sym_636, ev]
      · simp only [h, aux_sym_636, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← aux_sym_398]
  exact (map_ne_zero_iff _ hx).2 aux_sym_8036

def optionDef_106 {ζ : Type} (n : ℕ) (v : aux_sym_384 fun _ : ζ => n) : aux_sym_384 fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem aux_injective_lem_306 {ζ : Type} (n : ℕ) : Function.Injective (optionDef_106 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [optionDef_106, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem mvpoly_mem_of_prime_lem_5 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : AuxStruct4 K fun _ : ζ => n} (hR : R ∈ submoduleDef_45 p _ K 1 k) :
        MvPolynomial.rename (optionDef_106 n) R ∈ submoduleDef_45 p _ K 1 k := by
  classical
  refine aux_sym_6919.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (aux_injective_lem_306 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (aux_sym_6919.1 hR a ha)
  rw [aux_sym_377, aux_sym_377, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (aux_injective_lem_306 n)]
  rfl

theorem eq_of_prime_lem_31 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem aux_mem_lem_1147 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n)
    (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : AuxStruct4 K fun _ : ζ => n) ^ p ^ (n - 1) ∈ submoduleDef_45 p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : AuxStruct4 K fun _ : ζ => n) ∈ submoduleDef_45 p _ K 1
      ((p : ℝ) / (p : ℝ) ^ n) := by
    refine aux_sym_6919.2 fun a ha => le_of_eq ?_
    rw [aux_iff_lem_956.1 (AuxNs2845.aux_mem_lem_440 (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [aux_sym_3308]
  have := aux_mem_lem_1507 h1 (p ^ (n - 1))
  rwa [eq_of_prime_lem_31 p hn] at this

theorem sum_eq_lem_60 {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (aux_sym_5944 : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← aux_sym_5944 j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem coeff_ne_zero_of_witt_prime_lem (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (aux_sym_257 ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (aux_sym_257 ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (aux_sym_257 ε i) = _
    rw [aux_sym_257, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
        ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end aux_sym_5167.V.aux_sym_280

end

end

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_280
open aux_sym_4249 aux_sym_5167.V Polynomial NumberField

theorem poly_coeff_eq_lem_4 {S : Type} [CommRing S] (m : ℕ) (j : Fin (m + 1)) :
    ((X - C 1) * X ^ m : S[X]).coeff j = if (j : ℕ) + 1 = m + 1 then -1 else 0 := by
  have hj := j.isLt
  rw [sub_mul, coeff_sub, ← pow_succ', coeff_X_pow, coeff_C_mul, coeff_X_pow]
  by_cases h : (j : ℕ) = m
  · simp [h]
  · have h' : (j : ℕ) ≠ m + 1 := by omega
    simp [h, h']

theorem mvpoly_aeval_eq_lem_104 {N E : ℕ} (hN : 0 < N) (hE : 0 < E) {τ : MvPolynomial (Fin N) ℤ}
    (hτ : mvpolyCoeffAevalDef_4 E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    rw [Fin.prod_univ_succ]
    simp [ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, poly_coeff_eq_lem_4]
  have h0 : aux_sym_257 ε 0 = 1 := by
    rw [aux_sym_257, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, aux_sym_257 ε i.succ = 0 := fun i => by
    simp [aux_sym_257, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem aux_sym_810 {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem le_of_number_field_place_lem_2 {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

end aux_sym_5167.V.aux_sym_280

end

end

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_280
open Polynomial

namespace AuxNs1542

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]

theorem coeff_eval_lem_4 (g : (WittVector p Ω)[X]) (x : WittVector p Ω) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom WittVector.constantCoeff x).symm

theorem witt_coeff_eq_zero_lem [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X])
    (hg : g.Monic) (a : Ω)
    (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have := aux_sym_5167.AuxNs5397.aux_lem_277 p (k := Ω)
  have := IsAdicComplete.henselianRing (WittVector p Ω) (Ideal.span {(p : WittVector p Ω)})
  have h1 : ∀ z : WittVector p Ω, z ∈ Ideal.span {(p : WittVector p Ω)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p Ω), aux_sym_5167.AuxNs5397.witt_coeff_iff_lem]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨θ, hθ, h_step_2607⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a) (by
      rw [h1, coeff_eval_lem_4, WittVector.teichmuller_coeff_zero]; exact ha) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := Ω) _ ?_)
      rw [coeff_eval_lem_4, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map];
          exact hd)
  refine ⟨θ, hθ, ?_⟩
  have e : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (h1 _).1 h_step_2607
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (WittVector.teichmuller_coeff_zero p a)

end AuxNs1542

theorem aux_sym_8529 : AuxNs1542 := by
  classical
  intro p _ Ω _ _ _ W hW hsep
  set w := W.map WittVector.constantCoeff
  have h_step_36184 : w.natDegree = W.natDegree := hW.natDegree_map _
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        IsAlgClosed.card_roots_eq_natDegree,
      h_step_36184]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have aux_sym_5102 : ∀ i, ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    intro i
    have hm : (e i : Ω) ∈ w.roots := Multiset.mem_toFinset.1 (e i).2
    have ha : w.eval (e i : Ω) = 0 := (Polynomial.mem_roots (hW.map _).ne_zero).1 hm
    refine AuxNs1542.witt_coeff_eq_zero_lem W hW _ ha ?_
    have h2 := hsep.aeval_derivative_ne_zero (x := (e i : Ω))
        (by rwa [Polynomial.coe_aeval_eq_eval])
    rwa [Polynomial.coe_aeval_eq_eval] at h2
  choose Θ hΘ h_step_23845 using aux_sym_5102
  have hinj : Function.Injective fun i => (Θ i).coeff 0 := by
    intro i j hij
    simp only [h_step_23845] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨Θ, ?_, hinj⟩
  have h_step_19347 : Function.Injective Θ := fun i j h => hinj (congrArg (fun t => t.coeff 0) h)
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map h_step_19347 Finset.univ.nodup)).2 fun t ht => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      exact (Polynomial.mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using Polynomial.card_roots' W)
  have h_step_6503 : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW h_step_6503]
  rw [← heq, Multiset.map_map]
  rfl

end aux_sym_5167.V.aux_sym_280

end

end
