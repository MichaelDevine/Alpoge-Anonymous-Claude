import Proofs.MvPolynomial.MvpolyDetLinearMap4
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.WittVector.WittMvpolyIdeal3
import Proofs.WittVector.WittMvpolyRingHom7
import Proofs.WittVector.WittMvpolyLinearMapEq

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

namespace WittMvpolyNs14

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

def auxDef_671 : AuxStruct4 K dep →ₐ[K] MvPolynomial (aux_sym_384 dep) (AuxStruct4 K dep) := aeval fun v => C (X v) + X v

omit [Fact p.Prime] in
theorem coeff_eq_lem_126 (F : AuxStruct4 K dep) : (auxDef_671 F).coeff 0 = F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C k => simp [auxDef_671]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, map_mul, hf]; simp [auxDef_671]

theorem aux_eq_lem_12944 {G : AuxStruct4 K dep} (hG : G ∈ supported K {v : aux_sym_384 dep | v.1.2 = 0}) :
    aux_sym_1175 p dep K G = auxDef_671 G := by
  obtain ⟨G', rfl⟩ := (AlgHom.mem_range _).1
    (show G ∈ (rename ((↑) : {v : aux_sym_384 dep | v.1.2 = 0} → aux_sym_384 dep)).range by
        rwa [← supported_eq_range_rename])
  suffices e : (aux_sym_1175 p dep K).comp (rename Subtype.val) = auxDef_671.comp (rename Subtype.val) from
    DFunLike.congr_fun e G'
  refine algHom_ext fun v => ?_
  obtain ⟨v, aux_sym_6589⟩ := v
  have hv' : v.1.2 = 0 := aux_sym_6589
  have hu := AuxNs5079.coeff_lem_88 (p := p) (K := K) v
  have hu' := AuxNs5079.coeff_lem_88 (p := p) (K := AuxStruct4 K dep) v
  rw [hv'] at hu hu'
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, AuxNs5079.witt_ring_hom_lem_10, hv',
      WittVector.add_coeff_zero,
    WittVector.map_coeff, hu, hu', auxDef_671, aeval_X]

omit [Fact p.Prime] in
theorem coeff_ne_zero_lem_7 (β : aux_sym_87 dep) :
    (∀ j, (auxDef_671 (monomial β (1 : K))).coeff j ≠ 0 → j ≤ β) ∧
        (auxDef_671 (monomial β (1 : K))).coeff β = 1 := by
  classical
  have step : ∀ (γ : aux_sym_87 dep) (a : aux_sym_384 dep),
      ((∀ j, (auxDef_671 (monomial γ (1 : K))).coeff j ≠ 0 → j ≤ γ) ∧
          (auxDef_671 (monomial γ (1 : K))).coeff γ = 1) →
      ((∀ j, (auxDef_671 (monomial (γ + single a 1) (1 : K))).coeff j ≠ 0 → j ≤ γ + single a 1) ∧
        (auxDef_671 (monomial (γ + single a 1) (1 : K))).coeff (γ + single a 1) = 1) := by
    intro γ a ⟨hs, ht⟩
    have hc : ∀ j, (auxDef_671 (monomial (γ + single a 1) (1 : K))).coeff j =
        (auxDef_671 (monomial γ (1 : K))).coeff j * X a +
          if a ∈ j.support then (auxDef_671 (monomial γ (1 : K))).coeff (j - single a 1) else 0 := by
      intro j
      rw [monomial_add_single, pow_one, map_mul, auxDef_671, aeval_X, ← auxDef_671, mul_add,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm,
        coeff_C_mul, mul_comm, coeff_mul_X']
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hc] at hj
      by_cases h1 : (auxDef_671 (monomial γ (1 : K))).coeff j = 0
      · rw [h1, zero_mul, zero_add] at hj
        split_ifs at hj with ha
        · have := hs _ hj
          rw [tsub_le_iff_right] at this
          exact this
        · exact absurd rfl hj
      · exact (hs j h1).trans le_self_add
    · have hn : ¬ γ + single a 1 ≤ γ := fun h => by
        have := h a
        simp at this
      have ha : a ∈ (γ + single a 1).support := by simp
      rw [hc, add_tsub_cancel_right, by_contra fun h => hn (hs _ h), zero_mul, zero_add]
      simp only [ha, ite_true, ht]
  induction β using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one]
    refine ⟨fun j hj => ?_, AddMonoidAlgebra.coeff_one_zero⟩
    rw [coeff_one] at hj
    split_ifs at hj with h
    · exact h ▸ le_rfl
    · exact absurd rfl hj
  | single_add a b f _ hb ih =>
    clear hb
    rw [add_comm]
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rw [single_add, ← add_assoc]
      exact step _ a ihb

omit [Fact p.Prime] in
theorem coeff_of_mvpoly_lem_18 {σ A : Type} [CommSemiring A] {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (P Q : MvPolynomial σ A) (hQ : ∀ k ∈ Q.support, ∀ v, q ∣ k v) : (P * Q).coeff β =
        P.coeff β * Q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β, 0)]
  · rintro ⟨j, k⟩ hjk aux_sym_8036
    have hjk : j + k = β := by simpa using hjk
    by_cases hk : k = 0
    · subst hk
      exact absurd (by simpa using hjk) aux_sym_8036
    by_cases hc : Q.coeff k = 0
    · rw [hc, mul_zero]
    obtain ⟨v, aux_sym_6589⟩ := Finsupp.ne_iff.1 hk
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_6589) (hQ k (MvPolynomial.mem_support_iff.2 hc) v)
    have h2 : k v ≤ β v := by rw [← hjk]; simp
    exact absurd (hβ v) (by omega)
  · intro h
    simp at h

theorem aux_lem_8356 [CharP K p] (i : ℕ) (b : aux_sym_87 dep) (c : K) {k : aux_sym_87 dep}
    (hk : k ∈ (auxDef_671 (monomial (aux_sym_9444.up id (fun _ => p ^ i) b) c)).support)
    (v : aux_sym_384 dep) :
    p ^ i ∣ k v := by
  let φK : AuxStruct4 K dep →ₐ[K] AuxStruct4 K dep := aeval fun v => X v ^ p ^ i
  let h_step_33103 : MvPolynomial (aux_sym_384 dep) (AuxStruct4 K dep) →ₐ[AuxStruct4 K dep] MvPolynomial (aux_sym_384 dep) (AuxStruct4 K dep) :=
    aeval fun v => X v ^ p ^ i
  let χ : AuxStruct4 K dep →ₐ[K] MvPolynomial (aux_sym_384 dep) (AuxStruct4 K dep) := aeval fun v => C (X v ^ p ^ i) + X v
  have hK : monomial (aux_sym_9444.up id (fun _ => p ^ i) b) c = φK (monomial b c) :=
    (aux_sym_9444.eq_of_mvpoly_alg_hom_lem_2 (f := id) (fun v => aeval_X _ _) b c).symm
  have hc : auxDef_671.comp φK = (h_step_33103.restrictScalars K).comp χ := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φK, h_step_33103, χ, aeval_X, map_pow,
        auxDef_671, map_add,
      aeval_C, algebraMap_eq]
    rw [add_pow_char_pow, ← map_pow]
  rw [hK, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hk
  obtain ⟨a, -, rfl⟩ := aux_sym_9444.aux_lem_6521 (f := id) (e := fun _ => p ^ i) (φ := h_step_33103)
    (fun v => aeval_X _ _) hk
  rw [show v = id v from rfl, aux_sym_9444.aux_eq_lem_5247 Function.injective_id]
  exact dvd_mul_right _ _

def auxDef_10298 (q : ℕ) (a : aux_sym_87 dep) : aux_sym_87 dep := a.mapRange (· % q) (Nat.zero_mod q)

omit [Fact p.Prime] in
theorem aux_le_lem_8995 (q : ℕ) (a : aux_sym_87 dep) : auxDef_10298 q a ≤ a := fun v => by
  simp only [auxDef_10298, mapRange_apply]
  exact Nat.mod_le _ _

theorem coeff_lem_33 [Finite ι] [CharP K p] {m : ℕ} {β : aux_sym_87 dep} (hβ : ∀ v, β v < p ^ m)
    (a : aux_sym_87 dep) (c : K) :
    (auxDef_671 (monomial a c)).coeff β =
      (auxDef_671 (monomial (auxDef_10298 (p ^ m) a) (1 : K))).coeff β * monomial
          (a - auxDef_10298 (p ^ m) a) c := by
  obtain ⟨b, hb⟩ := aux_sym_9444.aux_lem_18408 (f := id) (e := fun _ => p ^ m)
      (b := a - auxDef_10298 (p ^ m) a)
    Function.injective_id (fun w hw => absurd ⟨w, rfl⟩ hw) fun v => by
      simp only [id, tsub_apply, auxDef_10298, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hm : monomial a c = monomial (auxDef_10298 (p ^ m) a) (1 : K) * monomial
      (a - auxDef_10298 (p ^ m) a) c := by
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (aux_le_lem_8995 _ a), one_mul]
  rw [hm, map_mul, ← hb, coeff_of_mvpoly_lem_18 hβ _ _ fun k hk v =>
      aux_lem_8356 m b c hk v,
    coeff_eq_lem_126]

end WittMvpolyNs14

open WittMvpolyNs14 in
theorem aux_decl_741 : mvpolyDef_202 := by
  classical
  intro p _ K _ _ r m G γ hG hs hγ
  have aux_sym_2439 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have aux_sym_8976 : ∀ a ∈ G.support, ∀ w : aux_sym_384 (auxDef_2553 r (m + 1)), w.1.2 ≠ 0 → a w = 0 := fun a ha w hw =>
    by_contra fun h => hw (mem_supported.1 hs
        (Finset.mem_coe.2 ((mem_vars_iff_mem_support w).2 ⟨a, ha, Finsupp.mem_support_iff.2 h⟩)))
  obtain ⟨β, h_step_13205, h_step_30458⟩ := Finset.exists_maximal ((support_nonempty.2 hG).image (auxDef_10298 (p ^ m)))
  obtain ⟨a₀, ha₀, h_step_17811⟩ := Finset.mem_image.1 h_step_13205
  have h_step_49909 : ∀ v, β v < p ^ m := fun v => by
    rw [← h_step_17811]
    simp only [auxDef_10298, mapRange_apply]
    exact Nat.mod_lt _ aux_sym_2439
  have h_step_3022 : ∀ {a}, auxDef_10298 (p ^ m) a = β → β ≤ a := fun h => h ▸ aux_le_lem_8995 _ _
  set H := ∑ a ∈ G.support.filter (fun a => auxDef_10298 (p ^ m) a = β),
      monomial (a - β) (G.coeff a) with h_step_41540
  have hD : D p K β G = H := by
    rw [aux_eq_lem_4613, aux_eq_lem_12944 hs]
    conv_lhs => rw [G.as_sum]
    rw [map_sum, coeff_sum, h_step_41540, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [coeff_lem_33 h_step_49909]
    split_ifs with h
    · rw [h, (coeff_ne_zero_lem_7 β).2, one_mul]
    · rw [by_contra fun h' => h ((h_step_30458 (Finset.mem_image_of_mem _ ha)
          ((coeff_ne_zero_lem_7 _).1 β h')).antisymm
        ((coeff_ne_zero_lem_7 _).1 β h')), zero_mul]
  have hHs : ∀ b ∈ H.support, ∃ a ∈ G.support, auxDef_10298 (p ^ m) a = β ∧ b = a - β := fun b hb => by
    obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2,
      Finset.mem_singleton.1 (support_monomial_subset hb')⟩
  have h_step_8519 : H ≠ 0 := by
    have hc : H.coeff (a₀ - β) = G.coeff a₀ := by
      rw [h_step_41540, coeff_sum, Finset.sum_eq_single a₀]
      · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
      · intro a ha aux_sym_8036
        refine (coeff_monomial _ _ _).trans (ite_eq_right fun he => aux_sym_8036 ?_)
        rw [← tsub_add_cancel_of_le (h_step_3022 (Finset.mem_filter.1 ha).2), he,
            tsub_add_cancel_of_le (h_step_3022 h_step_17811)]
      · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, h_step_17811⟩) h
    exact fun h => MvPolynomial.mem_support_iff.1 ha₀ (by rw [← hc, h]; simp)
  have h0 : ∀ l, 1 ≤ auxDef_2553 r (m + 1) l := fun _ => Nat.le_add_left 1 m
  have h_step_36098 : ∀ l, aux_sym_2528 p (auxDef_2553 r (m + 1)) K (X l) =
      X (aux_sym_9444.aux_decl_417 h0 l) ^ (fun l => p ^ (auxDef_2553 r (m + 1) l - 1)) l := fun l => by
    rw [aux_sym_2528, aeval_X, ← aux_sym_9444.coeff_lem_88 (p := p) (aux_sym_9444.aux_decl_417 h0 l)]
    rfl
  obtain ⟨h, hh, hsupp⟩ := aux_sym_9444.aux_lem_25906 h_step_36098 (R := H) fun b hb => by
    obtain ⟨a, ha, aux_sym_10627, rfl⟩ := hHs b hb
    refine aux_sym_9444.aux_lem_18408 (fun l l' hl =>
        congrArg (fun w : aux_sym_384 (auxDef_2553 r (m + 1)) => w.1.1) hl)
      (fun w hw => ?_) fun l => ?_
    · have hw0 : w.1.2 ≠ 0 := fun h => hw ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      rw [tsub_apply, aux_sym_8976 a ha w hw0, zero_tsub]
    · rw [tsub_apply, ← aux_sym_10627]
      simp only [auxDef_2553, Nat.add_sub_cancel, auxDef_10298, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have aux_sym_8921 : ∀ b ∈ H.support, aux_sym_377 p 1 b = γ - aux_sym_377 p 1 β := fun b hb => by
    obtain ⟨a, ha, aux_sym_10627, rfl⟩ := hHs b hb
    have e : aux_sym_377 p 1 a = aux_sym_377 p 1 (a - β) + aux_sym_377 p 1 β := by
      conv_lhs => rw [← tsub_add_cancel_of_le (h_step_3022 aux_sym_10627)]
      exact map_add _ _ _
    have := aux_iff_lem_956.1 hγ a ha
    linarith
  have h_step_40172 : ∀ a ∈ h.support, (Finsupp.weight (1 : Fin r → ℕ) a : ℝ) = γ - aux_sym_377 p 1 β :=
      fun a ha => by
    rw [← aux_sym_9444.finsupp_lem_33 (p := p) h0]
    exact aux_sym_8921 _ (hsupp a ha)
  have aux_sym_8036 : h ≠ 0 := by
    rintro rfl
    exact h_step_8519 (by rw [← hh, map_zero])
  obtain ⟨a₁, ha₁⟩ := support_nonempty.2 aux_sym_8036
  refine ⟨β, h, Finsupp.weight (1 : Fin r → ℕ) a₁, ?_, aux_sym_8036, fun b hb => ?_, ?_, hh.trans hD.symm⟩
  ·
    have h_step_25486 : ∀ v ∈ β.support, v.1.2 = 0 := fun v aux_sym_6589 => by_contra fun h =>
      Finsupp.mem_support_iff.1 aux_sym_6589 (Nat.eq_zero_of_le_zero
          ((h_step_3022 h_step_17811 v).trans (aux_sym_8976 a₀ ha₀ v h).le))
    have h_step_12338 : ∀ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * aux_sym_3308 p v) ≤ 1 := fun v aux_sym_6589 => by
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have hle : (β v : ℝ) * p ≤ (p : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        exact_mod_cast Nat.mul_le_mul_right p (h_step_49909 v).le
      simp only [Pi.one_apply, one_mul, aux_sym_3308, h_step_25486 v aux_sym_6589, zero_add, pow_one, auxDef_2553]
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hle
    have hcard : β.support.card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun v => v.1.1) (t := Finset.univ)
          (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) fun v aux_sym_6589 v' hv' he => Subtype.ext (Prod.ext he ?_)).trans (by simp)
      rw [h_step_25486 v (Finset.mem_coe.1 aux_sym_6589), h_step_25486 v' (Finset.mem_coe.1 hv')]
    calc aux_sym_377 p 1 β = ∑ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * aux_sym_3308 p v) := by
          rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_congr rfl fun v _ => nsmul_eq_mul _ _
      _ ≤ ∑ _v ∈ β.support, (1 : ℝ) := Finset.sum_le_sum h_step_12338
      _ ≤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
  · exact_mod_cast (h_step_40172 b (MvPolynomial.mem_support_iff.2 hb)).trans (h_step_40172 a₁ ha₁).symm
  · rw [h_step_40172 a₁ ha₁]
    linarith [aux_sym_9444.aux_le_lem_1892 (p := p) β]

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private def auxDef_6143 (m : ℕ) : aux_sym_384 (auxDef_2553 1 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

private theorem aux_eq_lem_8244 {m : ℕ} {v : aux_sym_384 (auxDef_2553 1 (m + 1))} (h : v.1.2 = 0) : v = auxDef_6143 m := by
  obtain ⟨⟨l, j⟩, aux_sym_6589⟩ := v
  simp only at h
  subst h
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rfl

private theorem poly_coeff_lem_13 {K : Type} [Field K] (m : ℕ) (g : Polynomial K) (k : ℕ) :
    (Polynomial.aeval (X (auxDef_6143 m) : AuxStruct4 K (auxDef_2553 1 (m + 1))) g).coeff (single (auxDef_6143 m) k) =
        g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Pi.add_apply, Finsupp.coe_add, hf, hg,
        Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
      Polynomial.coeff_monomial, mul_one]
    exact if_congr (Finsupp.single_injective _).eq_iff rfl rfl

private theorem eq_of_prime_lem_142 (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    aux_sym_377 p 1 (single (auxDef_6143 m) k) = k / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, weight_single, aux_sym_3308, nsmul_eq_mul, Pi.one_apply, one_mul]
  simp only [auxDef_6143, auxDef_2553, zero_add, pow_succ]
  field_simp

theorem aux_lem_7128 : primeDef_78 := by
  intro p _ K _ _ m B θ R hB hθ hR aux_sym_8921 hind
  set v0 := auxDef_6143 m
  set f : Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X) R with h_step_3303
  have h_step_50592 : Polynomial.aeval (X v0 : AuxStruct4 K (auxDef_2553 1 (m + 1))) f = R := by
    have := hom_congr_vars (f₁ := ((Polynomial.aeval (X v0 : AuxStruct4 K (auxDef_2553 1 (m + 1)))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X) :
          AuxStruct4 K (auxDef_2553 1 (m + 1)) →ₐ[K] AuxStruct4 K (auxDef_2553 1 (m + 1))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := R) (p₂ := R) (by ext; simp) (fun i hi _ => ?_) rfl
    · simpa [h_step_3303] using this
    · have hi' : i.1.2 = 0 := (mem_supported.1 hR) hi
      rw [aux_eq_lem_8244 hi']
      simp [v0]
  by_contra aux_sym_8036
  have hf : f ≠ 0 := fun h => aux_sym_8036 (by rw [← h_step_50592, h, map_zero])
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have h_step_2615 : (f.natDegree : ℝ) ≤ (p : ℝ) ^ m * (B * θ) := by
    have hmem : single v0 f.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, ← h_step_50592, poly_coeff_lem_13]
      exact Polynomial.leadingCoeff_ne_zero.2 hf
    have := ((mem_restrictSupport_iff _).1 aux_sym_8921) hmem
    rw [Set.mem_ofPred_eq, eq_of_prime_lem_142, div_le_iff₀ hq] at this
    linarith
  set k : ℕ := ⌊(p : ℝ) ^ m * θ⌋₊ + 1 with h_step_51917
  have hk : (p : ℝ) ^ m * θ < k := by rw [h_step_51917, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hdvd : ∀ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    intro i
    have hi := hind (fun _ => ((i : ℕ) : ℤ)) fun _ =>
        ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    rw [submoduleComapDef, Submodule.mem_comap] at hi
    have aux_sym_6778 : aux_sym_79 _ K (wittDef_21 p K fun _ => ((i : ℕ) : ℤ)) R =
        Polynomial.aeval (X v0 : AuxStruct4 K (auxDef_2553 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f) := by
      rw [← h_step_50592, ← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
      refine congrArg (Polynomial.aeval · f) ?_
      have hc : (wittDef_21 p K (fun _ : Fin 1 => ((i : ℕ) : ℤ)) 0).coeff 0 = ((i : ℕ) : K) := by
        rw [wittDef_21]
        exact (map_intCast (WittVector.constantCoeff (p := p) (R := K)) _).trans (by push_cast; rfl)
      rw [aux_sym_79, ev, aeval_X]
      change ((aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_2553 1 (m + 1))) (wittDef_21 p K fun _ => ((i : ℕ) : ℤ)) +
        aux_sym_3790 p (auxDef_2553 1 (m + 1)) K : aux_sym_3628 p (Fin 1) (AuxStruct4 K (auxDef_2553 1 (m + 1)))) 0).coeff 0 = _
      rw [Pi.add_apply, WittVector.add_coeff_zero, aux_sym_3628.map, WittVector.map_coeff, hc,
          Polynomial.aeval_add,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
        add_comm (C ((i : ℕ) : K))]
      rfl
    rw [AlgHom.toLinearMap_apply, aux_sym_6778] at hi
    have hT : Polynomial.taylor ((i : ℕ) : K) f ≠ 0 := mt (Polynomial.taylor_eq_zero _ _).1 hf
    have h_step_5457 : k ≤ f.rootMultiplicity ((i : ℕ) : K) := by
      rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
      have hmem : single v0 (Polynomial.taylor ((i : ℕ) : K) f).natTrailingDegree ∈
          (Polynomial.aeval (X v0 : AuxStruct4 K (auxDef_2553 1 (m + 1)))
              (Polynomial.taylor ((i : ℕ) : K) f)).support := by
        rw [MvPolynomial.mem_support_iff, poly_coeff_lem_13]
        exact mt Polynomial.trailingCoeff_eq_zero.1 hT
      have := ((mem_restrictSupport_iff _).1 hi) hmem
      rw [Set.mem_ofPred_eq, eq_of_prime_lem_142, lt_div_iff₀ hq] at this
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by linarith))
    exact (pow_dvd_pow _ h_step_5457).trans (Polynomial.pow_rootMultiplicity_dvd f _)
  have aux_sym_8200 : ∏ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) hdvd
    refine IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C
        (s := fun i : Fin (B + 1) => ((i : ℕ) : K))
      (fun a b h => ?_) hab)
    have := (CharP.natCast_eq_natCast K p).1 h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega))
  have hle := Polynomial.natDegree_le_of_dvd aux_sym_8200 hf
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow k] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hle' : ((B + 1 : ℕ) : ℝ) * k ≤ f.natDegree := by exact_mod_cast hle
  have h_step_5445 : 0 ≤ (p : ℝ) ^ m * θ := by positivity
  push_cast at hle'
  nlinarith

end aux_sym_5167.aux_sym_9444

end

end
