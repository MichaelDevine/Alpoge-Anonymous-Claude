import Proofs.MvPolynomial.MvpolyDetLinearMap
import Proofs.WittVector.WittDerivationMvpolyEq9

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem coeff_eq_of_mvpoly_lem {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have aux_sym_8036 : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [aux_sym_8036]
  | add G H hG hH => simp [hG, hH]

private theorem aux_eq_lem_8657 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem sum_eq_lem_169 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (a : aux_sym_87 dep) :
    weight (fun v : aux_sym_384 dep => p ^ v.1.2) a = ∑ l, aux_sym_8248 p a l := by
  simp only [aux_sym_8248, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem aux_lem_27817 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {a b c : aux_sym_87 dep}
    (h : aux_sym_8248 p b = aux_sym_8248 p a + aux_sym_8248 p c) :
    weight (fun v : aux_sym_384 dep => p ^ v.1.2) b =
      weight (fun v : aux_sym_384 dep => p ^ v.1.2) a + weight (fun v : aux_sym_384 dep => p ^ v.1.2) c := by
  rw [sum_eq_lem_169, sum_eq_lem_169, sum_eq_lem_169, h, ← Finset.sum_add_distrib]
  rfl

private theorem aux_le_lem_7095 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : aux_sym_87 dep} {u : aux_sym_384 dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ aux_sym_8248 p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : aux_sym_384 dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [aux_sym_8248] using h

private theorem finsupp_eq_lem_24 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : aux_sym_384 dep) (l : ι) :
    aux_sym_8248 p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [aux_sym_8248, weight_single]

private theorem finsupp_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
    {I a : aux_sym_87 dep} {v : aux_sym_384 dep} (ha : a ∈ (D p K I (X v)).support) :
    aux_sym_8248 p (Finsupp.single v 1) = aux_sym_8248 p a + aux_sym_8248 p I := by
  obtain ⟨b, hb, e⟩ := aux_eq_lem_3130 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def auxDef_3437 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} (S : Set (aux_sym_384 dep)) :
    AuxStruct4 K dep →ₐ[K] MvPolynomial {v // v ∉ S} (AuxStruct4 K dep) :=
  ((killCompl (R := AuxStruct4 K dep) Subtype.val_injective).restrictScalars K).comp (aux_sym_1175 p dep K)

private theorem coeff_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (aux_sym_384 dep)) (Q : AuxStruct4 K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (auxDef_3437 p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  coeff_eq_of_mvpoly_lem _ _ _

theorem aux_lem_14354 : mvpolyAlgHomPrimeDef := by
  intro p _ K _ r n S hS
  classical
  refine ⟨auxDef_3437 p K S, ⟨fun v aux_sym_6589 => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, coeff_eq_of_prime_lem_8 S⟩
  · have h_step_36671 : v ∈ S := by
      by_contra h
      exact aux_sym_6589 ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeff_eq_of_prime_lem_8, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, aux_lem_13119]
      rfl
    · by_contra aux_sym_8036
      obtain ⟨a, ha⟩ := ne_zero_iff.1 aux_sym_8036
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (finsupp_eq_of_prime_lem_8 (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := aux_le_lem_7095 p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [finsupp_eq_lem_24, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v h_step_36671 u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_eq_of_prime_lem_8] at hβ
    rw [← aux_eq_lem_8657]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (finsupp_eq_zero_lem_9 (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (AuxStruct4 K (auxDef_2553 r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := aux_lem_27817 p (finsupp_eq_of_prime_lem_8 (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, coeff_eq_lem_158, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : aux_sym_384 (auxDef_2553 r n) => p ^ v.1.2) (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeff_eq_of_prime_lem_8] at ha
    obtain ⟨b, hb, e⟩ := aux_eq_lem_3130 ha
    rw [← aux_eq_lem_8657, ← aux_lem_27817 p e]
    exact hQ b hb

end aux_sym_5167.aux_sym_9444
