import Proofs.MvPolynomial.MvpolyDetLinearMap4
import Proofs.WittVector.WittMvpolyRingHom19
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe2

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079

private abbrev mvpolySubalgebraDef_2 (K : Type) [Field K] {r n : ℕ} (S : Set (aux_sym_384 (auxDef_2553 r n))) :
    Subalgebra K (AuxStruct4 (AuxStruct4 K (auxDef_2553 r n)) (auxDef_2553 r n)) :=
  (MvPolynomial.mapAlgHom (σ := aux_sym_384 (auxDef_2553 r n)) (supported K S).val).range

private theorem aux_sym_3253 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ}
    {S : Set (aux_sym_384 (auxDef_2553 r n))}
    (hS : AuxNs311 S) {u : aux_sym_384 (auxDef_2553 r n)} (hu : u ∈ S) :
    aux_sym_1175 p (auxDef_2553 r n) K (X u) ∈ mvpolySubalgebraDef_2 K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ mvpolySubalgebraDef_2 K S := fun t ht =>
    ⟨C ⟨X t, mvpoly_mem_lem_8 ht⟩, by simp⟩
  have hX : ∀ t, (X t : AuxStruct4 (AuxStruct4 K (auxDef_2553 r n)) (auxDef_2553 r n)) ∈ mvpolySubalgebraDef_2 K S :=
      fun t => ⟨X t, by simp⟩
  have hc : aux_decl_454 p K u ∈ mvpolySubalgebraDef_2 K S :=
    mem_of_subring_lem_14 u (mvpolySubalgebraDef_2 K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : aux_sym_1175 p (auxDef_2553 r n) K (X u) = aux_decl_454 p K u + C (X u) + X u := by rw [aux_decl_454]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem aux_lem_5495 : primeDef_154 := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (mvpolySubalgebraDef_2 K S).comap (aux_sym_1175 p (auxDef_2553 r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact aux_sym_3253 p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = aux_sym_1175 p (auxDef_2553 r n) K F := hG
  change ((aux_sym_1175 p (auxDef_2553 r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end aux_sym_5167.aux_sym_9444

end

end

section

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
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial,
          coeff_monomial]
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

private theorem sum_eq_lem_169 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (a : aux_sym_87 dep) :
    weight (fun v : aux_sym_384 dep => p ^ v.1.2) a = ∑ l, aux_sym_8248 p a l := by
  simp only [aux_sym_8248, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem aux_lem_27817 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {a b c : aux_sym_87 dep}
    (h : aux_sym_8248 p b = aux_sym_8248 p a + aux_sym_8248 p c) :
    weight (fun v : aux_sym_384 dep => p ^ v.1.2) b =
      weight (fun v : aux_sym_384 dep => p ^ v.1.2) a + weight (fun v : aux_sym_384 dep => p ^ v.1.2) c := by
  rw [sum_eq_lem_169, sum_eq_lem_169, sum_eq_lem_169, h, ← Finset.sum_add_distrib]
  rfl

private theorem aux_le_lem_7095 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : aux_sym_87 dep}
    {u : aux_sym_384 dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ aux_sym_8248 p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : aux_sym_384 dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [aux_sym_8248] using h

private theorem finsupp_eq_lem_24 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : aux_sym_384 dep) (l : ι) :
    aux_sym_8248 p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [aux_sym_8248, weight_single]

private theorem finsupp_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type}
    [Field K]
    {I a : aux_sym_87 dep} {v : aux_sym_384 dep} (ha : a ∈ (D p K I (X v)).support) :
    aux_sym_8248 p (Finsupp.single v 1) = aux_sym_8248 p a + aux_sym_8248 p I := by
  obtain ⟨b, hb, e⟩ := aux_eq_lem_3130 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def auxDef_3437 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (aux_sym_384 dep)) :
    AuxStruct4 K dep →ₐ[K] MvPolynomial {v // v ∉ S} (AuxStruct4 K dep) :=
  ((killCompl (R := AuxStruct4 K dep) Subtype.val_injective).restrictScalars K).comp (aux_sym_1175 p dep K)

private theorem coeff_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (aux_sym_384 dep)) (Q : AuxStruct4 K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (auxDef_3437 p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  coeff_eq_of_mvpoly_lem _ _ _

theorem aux_lem_14354 : mvpolyAlgHomPrimeDef := by
  intro p _ K _ r n S hS
  classical
  refine ⟨auxDef_3437 p K S, ⟨fun v aux_sym_6589 => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩,
      coeff_eq_of_prime_lem_8 S⟩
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
      have h1 := le_weight_of_ne_zero' (fun v : aux_sym_384 (auxDef_2553 r n) => p ^ v.1.2)
          (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeff_eq_of_prime_lem_8] at ha
    obtain ⟨b, hb, e⟩ := aux_eq_lem_3130 ha
    rw [← aux_eq_lem_8657, ← aux_lem_27817 p e]
    exact hQ b hb

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem mem_of_mvpoly_lem_39 {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem le_of_prime_lem_79 {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : aux_sym_384 (auxDef_2553 r n)} (aux_sym_6589 : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * aux_sym_3308 p v ≤ aux_sym_3308 p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [aux_sym_3308, auxDef_2553, aux_sym_6589, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem le_of_prime_lem_65 {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : aux_sym_384 (auxDef_2553 r n)} {a : aux_sym_87 (auxDef_2553 r n)}
    (ha : a y ≠ 0) : aux_sym_3308 p y ≤ aux_sym_377 p 1 a := by
  have h := aux_lem_25787 (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, aux_sym_9444.finsupp_eq_lem_38] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := aux_sym_9444.aux_le_lem_1892 (p := p) (a.erase y)
  have h3 := aux_lt_lem_377 (p := p) y
  nlinarith

theorem aux_lem_3964 : auxDef_3135 := by
  intro aux_sym_1508 dvd two ext pow h_step_55448 h_step_48314 aux_sym_2375 p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ h_step_36383 he hp h_step_31735
  classical
  by_contra hnot
  let M : Submonoid (AuxStruct4 K (auxDef_2553 r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (aux_sym_7393 p (c + 2 * δ) Q : Set (AuxStruct4 K (auxDef_2553 r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx h_step_42628 => hnot ⟨x, hx, h_step_42628.2, h_step_42628.1⟩
  obtain ⟨q, hq, h_step_53014, h_step_44009⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 h_step_44009 hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, h_step_12408, hRS, h_step_25421, h_step_51560⟩ := pow p K r m S Q c γ δ e hS hQ hδ h_step_36383 he h_step_31735
  have h_step_13923 : idealPrimeDef_5 p q (ρ * δ) R := by
    refine h_step_55448 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ h_step_25421
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact h_step_53014
  have h_step_31068 : R ∈ submoduleDef_45 p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have aux_sym_4918 : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have h_step_1707 : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast aux_sym_4918
    exact aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h_step_51560 a ha).trans h_step_1707
  obtain ⟨F, h_step_48329, h_step_41516, h_step_4494⟩ := h_step_48314 p K r (m + 1) q R (ρ * δ) hq h_step_12408 h_step_31068 h_step_13923
  have hF0 : F ≠ 0 := h_step_48329.ne_zero
  have h_step_49295 : F ∈ supported K S := dvd _ K S F R h_step_12408 hRS h_step_41516
  have aux_sym_8036 : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2
      (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_11503 : F ∈ q := by
    obtain ⟨a, ha⟩ := aux_sym_8036
    have h := h_step_4494 a ha 0 (by
      rw [aux_sym_9444.aux_lem_3835]
      exact div_nonneg (aux_sym_9444.aux_le_lem_1892 a) hp0.le)
    rwa [aux_lem_13119, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F h_step_11503 (mem_of_mvpoly_lem_39 h_step_49295 h))
  obtain ⟨v, aux_sym_10642, h_step_41509⟩ := aux_sym_2375 p K r (m + 1) F h_step_48329
  set G := D p K (Finsupp.single v 1) F with hG
  have h_step_37899 : aux_sym_377 p 1 (Finsupp.single v 1) = aux_sym_3308 p v := by
    rw [aux_sym_9444.finsupp_eq_lem_38, Nat.cast_one, one_mul]
  have h_step_17067 : G ∈ q := by
    refine h_step_4494 a ha _ ?_
    rw [h_step_37899, le_div_iff₀ hp0, mul_comm]
    exact (le_of_prime_lem_79 aux_sym_10642 hy).trans (le_of_prime_lem_65 hay)
  have h_step_39906 : G ∈ supported K S := aux_sym_1508 p K r (m + 1) S hS _ F h_step_49295
  have h_step_52251 : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' aux_sym_8036 (aux_sym_377 p 1)
    have h_step_25088 : F ∈ submoduleDef_45 p _ K 1 (F.support.sup' aux_sym_8036 (aux_sym_377 p 1)) :=
      aux_sym_6919.2 fun b hb => Finset.le_sup' (aux_sym_377 p 1) hb
    have h_step_51441 := aux_mem_lem_2196 (Finsupp.single v 1) h_step_25088
    have h_step_8519 : H ≠ 0 := by
      rintro rfl
      exact h_step_41509 (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_step_8519)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * aux_sym_3308 p u) F H a₁ ha₁ b hb).2
    change aux_sym_377 p 1 a₁ + aux_sym_377 p 1 b ≤ aux_sym_377 p 1 d at hle
    rw [← hH] at hd
    have h_step_27260 := aux_sym_6919.1 h_step_51441 d hd
    rw [h_step_37899, ht] at h_step_27260
    have := aux_sym_9444.aux_le_lem_1892 (p := p) b
    have := aux_lt_lem_377 (p := p) v
    linarith
  obtain ⟨H, h_step_48716, h_step_8519, h_step_8873⟩ := two _ K S y F G h_step_48329 h_step_49295 h_step_39906 h_step_52251
  have h_step_16007 : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h_step_11503, h_step_17067⟩)) h_step_48716
  exact h_step_8519 (hout H h_step_16007 h_step_8873)

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private def auxDef_10587 (r m : ℕ) :
    ({v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0}ᶜ : Set (aux_sym_384 (auxDef_2553 r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [auxDef_2553] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [auxDef_2553]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, aux_sym_6589⟩ := v
    have h₂ : j ≠ 0 := aux_sym_6589
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem aux_eq_zero_lem_154 (r m : ℕ) :
    ({v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0}ᶜ : Set (aux_sym_384 (auxDef_2553 r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (auxDef_10587 r m), Nat.card_prod, Nat.card_fin,
      Nat.card_fin]

private theorem aux_eq_zero_lem_985 (r m : ℕ) : AuxNs311 {v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0} := by
  intro v aux_sym_6589 u _ hu
  simp only [Set.mem_ofPred_eq] at aux_sym_6589 ⊢
  omega

private theorem aux_lem_32253 {r m : ℕ} {S : Set (aux_sym_384 (auxDef_2553 r (m + 1)))} (hS : AuxNs311 S)
    {y : aux_sym_384 (auxDef_2553 r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) :
        AuxNs311 (S \ {y}) := by
  intro v aux_sym_6589 u hu₁ hu₂
  refine ⟨hS v aux_sym_6589.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨aux_sym_6589.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact aux_sym_6589.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem eq_zero_of_prime_lem_9 (h_step_31071 : primeDef_93) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : AuxStruct4 K (auxDef_2553 r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ submoduleDef_45 p _ K 1 γ)
        (hδ : 0 < δ)
    (h_step_36383 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (aux_sym_384 (auxDef_2553 r (m + 1)))) (c : ℝ), AuxNs311 S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → AuxNs3584 (aux_sym_7393 p c Q) S →
      AuxNs3584 (aux_sym_7393 p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ h_step_55214
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using h_step_55214
  | succ n ih =>
    intro S c hS hsub hn hc h_step_55214
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have aux_sym_8036 : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2)
        (hfin.toFinset_nonempty.mpr aux_sym_8036)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have h_step_5434 : ∀ v ∈ S \ {v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v aux_sym_6589 =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr aux_sym_6589)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega))
          (Nat.pow_le_pow_right he0 (by omega))) hp
    have aux_sym_5024 := h_step_31071 p K r m S y Q c γ δ e hS hy0 hγ hδ h_step_36383 he hpk h_step_55214
    have h_step_31628 := Set.ncard_add_ncard_compl S
    have h_step_24709 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have h_step_49122 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (aux_lem_32253 hS hy0 h_step_5434)
      (fun v aux_sym_6589 => ⟨hsub aux_sym_6589, by rintro rfl; exact hy0 aux_sym_6589⟩) hn' (by omega) aux_sym_5024
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem aux_lem_27652 : auxDef_2245 := by
  intro aux_sym_5406 h_step_31071 p _ K _ _ _ r m Q γ δ e hQ hγ hδ h_step_36383 he hp
  have hstart : AuxNs3584 (aux_sym_7393 p 0 Q) (Set.univ : Set (aux_sym_384 (auxDef_2553 r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [aux_sym_377], by rw [aux_lem_13119]; rfl⟩,
        hQ, by simp [MvPolynomial.supported_univ]⟩
  have h_step_55214 := eq_zero_of_prime_lem_9 h_step_31071 p K r m Q γ δ e hγ hδ h_step_36383 he hp (r * m) Set.univ 0
      (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, aux_eq_zero_lem_154]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, aux_sym_8921⟩ :=
    aux_sym_5406 p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e
        (aux_eq_zero_lem_985 r m) hγ hδ h_step_36383 he h_step_55214
  rw [aux_eq_zero_lem_154] at aux_sym_8921
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, aux_sym_8921⟩

end aux_sym_5167.aux_sym_9444

end

end
