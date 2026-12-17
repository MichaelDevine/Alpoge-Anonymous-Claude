import Proofs.NumberField.NumberFieldDerivationMvpoly64
import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.aux_sym_8648.N
open Set Function aux_sym_6671.aux_sym_7961.P aux_sym_6671.AuxNs6506
open MvPolynomial (aeval X eval₂Hom)
open aux_sym_4702 (aux_sym_4014 aux_sym_6157 AuxNs895 Is)
open Algebra (adjoin)
open aux_sym_2206 (aux_sym_10607)

section
variable {F A B B' ι τ : Type} [CommRing A] [CommRing B] [CommRing B'] {N N' n : ℕ}
theorem den (κ : A →+* B) {s : Set B} (h : ∀ c ∈ s, ∃ b, κ b = N * c) {c : B} (p : c ∈ Subring.closure s) :
    ∃ a, ∀ a' ≥ a, ∃ b, κ b = N ^ a' * c := by
  suffices ∃ a b, κ b = N ^ a * c by
    obtain ⟨a, b, e⟩ := this
    refine ⟨a, fun a' l => ⟨N ^ (a' - a) * b, ?_⟩⟩
    rw [map_mul, map_pow, map_natCast, e, ← mul_assoc, ← pow_add, Nat.sub_add_cancel l]
  induction p using Subring.closure_induction with
  | mem x hx => exact ⟨1, by simpa using h x hx⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add x y _ _ p q =>
    obtain ⟨a, b, e⟩ := p
    obtain ⟨a', b', e'⟩ := q
    exact ⟨a + a', N ^ a' * b + N ^ a * b', by simp only [map_add, map_mul, map_pow, map_natCast, e, e']; ring⟩
  | neg x _ p => obtain ⟨a, b, e⟩ := p; exact ⟨a, -b, by rw [map_neg, e, mul_neg]⟩
  | mul x y _ _ p q =>
    obtain ⟨a, b, e⟩ := p
    obtain ⟨a', b', e'⟩ := q
    exact ⟨a + a', b * b', by rw [map_mul, e, e']; ring⟩
theorem eq_of_ring_hom_subring_lem (κ : A →+* B) {s E : Set B} (h : ∀ c ∈ s, ∃ b, κ b = N * c) (f : E.Finite) (p : E ⊆ Subring.closure s) :
    ∃ a, ∀ c ∈ E, ∃ b, κ b = (N ^ (a + 1) : ℕ) * c := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((Filter.eventually_all_finite f).2 fun c q =>
    Filter.eventually_atTop.2 (den κ h (p q)))
  exact ⟨a, fun c q => by rw [Nat.cast_pow]; exact ha _ (Nat.le_succ a) c q⟩
theorem alg_hom_of_localization_lem [Algebra A B] [Algebra A B'] [IsLocalization.Away (N : A) B] [IsLocalization.Away (N' : A) B'] (d : N ∣ N')
    {t : Fin n → A} (h : aux_sym_10607 (algebraMap A B ∘ t)) : aux_sym_10607 (algebraMap A B' ∘ t) := by
  have u : IsUnit (algebraMap A B' N) :=
    isUnit_of_dvd_unit (map_dvd _ (Nat.cast_dvd_cast d)) (IsLocalization.Away.algebraMap_isUnit (N' : A))
  let := (IsLocalization.Away.lift (S := B) (N : A) u).toAlgebra
  have e : ∀ a, algebraMap B B' (algebraMap A B a) = algebraMap A B' a := IsLocalization.Away.lift_eq (N : A) u
  have := IsScalarTower.of_algebraMap_eq fun a => (e a).symm
  have : Algebra.Etale A B := .of_isLocalizationAway (N : A)
  have : Algebra.Etale A B' := .of_isLocalizationAway (N' : A)
  have := RingHom.Etale.stableUnderComposition _ _ h (RingHom.etale_algebraMap.2 (Algebra.Etale.of_restrictScalars A B B'))
  rwa [show (algebraMap B B').comp (eval₂Hom (Int.castRingHom B) (algebraMap A B ∘ t)) =
    eval₂Hom (Int.castRingHom B') (algebraMap A B' ∘ t) from MvPolynomial.ringHom_ext (by simp) (by simp [e])] at this
theorem injective_of_ring_hom_lem_9 [IsDomain A] [Nontrivial B] {φ : A →+* B} (h : φ.Etale) : Injective φ := by
  let := φ.toAlgebra
  have : Algebra.Etale A B := h
  refine (injective_iff_map_eq_zero φ).2 fun a e => by_contra fun z => one_ne_zero
    (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) (mem_nonZeroDivisors_of_ne_zero z) (a₁ := 1) (a₂ := 0) ?_)
  change φ a * 1 = φ a * 0
  rw [e, zero_mul, zero_mul]
theorem aux_sym_10120 [IsDomain A] [IsIntegrallyClosed A] : ∀ n, IsIntegrallyClosed (MvPolynomial (Fin n) A)
  | 0 => .of_equiv (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm
  | n + 1 => have := aux_sym_10120 n; .of_equiv (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv
theorem eval_of_ring_hom_lem_4 [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] [IsDomain B] (κ : A →+* B) {t : Fin n → B} (h : aux_sym_10607 t)
    (i : Injective (eval₂Hom κ t)) : (eval₂Hom κ t).Etale := by
  let := (eval₂Hom κ t).toAlgebra
  let := (eval₂Hom (Int.castRingHom B) t).toAlgebra
  let := (MvPolynomial.map (σ := Fin n) (Int.castRingHom A)).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) A) B := .of_algebraMap_eq'
    (show eval₂Hom (Int.castRingHom B) t = (eval₂Hom κ t).comp (MvPolynomial.map (Int.castRingHom A)) from
      MvPolynomial.ringHom_ext (by simp) (by simp))
  have : Algebra.Etale (MvPolynomial (Fin n) ℤ) B := h
  have : FaithfulSMul (MvPolynomial (Fin n) A) B := (faithfulSMul_iff_algebraMap_injective _ _).2 i
  have := Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) A) B
  have := Algebra.FinitePresentation.of_finiteType.1
    (Algebra.FiniteType.of_restrictScalars_finiteType (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) A) B)
  have := aux_sym_10120 (A := A) n
  exact (aux_lem_28211 : Algebra.Etale (MvPolynomial (Fin n) A) B)
variable [Field F] [CharZero F]
theorem aux_decl_45 {S : Subring F} {w : ι → F} (aux_sym_3759 : 0 < N) (le : S ≤ aux_sym_4990 w N) (hw : ∀ i, w i ∈ S) :
    @IsLocalization.Away _ _ (N : S) (aux_sym_4990 w N) _ (Subring.inclusion le).toAlgebra := by
  let := (Subring.inclusion le).toAlgebra
  refine .mk _ (by rw [map_natCast]; exact aux_lem_25281 w aux_sym_3759) (fun s => ?_) fun a b e =>
    ⟨0, congrArg _ (Subtype.ext (congrArg Subtype.val e :))⟩
  obtain ⟨a, h⟩ := den (N := N) S.subtype (s := insert (N : F)⁻¹ (range w)) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨1, (mul_inv_cancel₀ (Nat.cast_ne_zero.2 aux_sym_3759.ne')).symm⟩, ⟨N * ⟨_, hw i⟩, rfl⟩]) s.2
  obtain ⟨b, e⟩ := h a le_rfl
  exact ⟨a, b, Subtype.ext ((mul_comm _ _).trans e.symm)⟩
theorem aux_lem_23215 (aux_sym_3759 : 0 < N) (s : Set F) (x : F) (a : ℕ) : Subring.closure (s ∪ {(N : F)⁻¹, (N * x)⁻¹}) =
    Subring.closure (s ∪ {(N : F)⁻¹, ((N ^ (a + 1) : ℕ) * x)⁻¹}) := by
  have n0 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have k : ∀ {y z : F}, (∀ S : Subring F, (N : F)⁻¹ ∈ S → z ∈ S → y ∈ S) →
      Subring.closure (s ∪ {(N : F)⁻¹, y}) ≤ Subring.closure (s ∪ {(N : F)⁻¹, z}) := fun h => Subring.closure_le.2 (by
    rintro _ (p | rfl | rfl)
    exacts [Subring.subset_closure (.inl p), Subring.subset_closure (.inr (.inl rfl)),
      h _ (Subring.subset_closure (.inr (.inl rfl))) (Subring.subset_closure (.inr (.inr rfl)))])
  refine le_antisymm (k fun S _ q => ?_) (k fun S p q => ?_)
  · refine (congrArg (· ∈ S) ?_).mp (mul_mem (pow_mem (natCast_mem S N) a) q)
    rw [Nat.cast_pow, pow_succ, mul_assoc, mul_inv (_ ^ a), mul_inv_cancel_left₀ (pow_ne_zero a n0)]
  · refine (congrArg (· ∈ S) ?_).mp (mul_mem (pow_mem p a) q)
    rw [Nat.cast_pow, pow_succ, mul_assoc, mul_inv (_ ^ a), inv_pow]
end

section
open aux_sym_4729 aux_sym_4729.C
variable {σ σ' B : Type} [CommRing B] {ρ : σ → B} {R R' N : ℕ} {s : AuxNs6498.AuxNs38} {P : aux_sym_6279 B s.N s.m} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)}
theorem aux_lem_26132 (e : σ' → σ) (h : mvpolyIdealRingHomDef_9 N R ρ P 𝒬) : mvpolyIdealRingHomDef_9 N R (ρ ∘ e) P 𝒬 := fun 𝔪 a b =>
  let ⟨U, aux_sym_7635, aux_sym_4725, ι, g, n, υ, q, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h 𝔪 a b
  ⟨U, aux_sym_7635, aux_sym_4725, ι, g, n, υ, q, h1, h2, h3, h4, h5, aux_sym_10106, fun i => h7 (e i), h_step_21241⟩
variable (l : R ≤ R')
include l
theorem aux_lem_30014 {Q : MvPolynomial σ ℤ} (h : aux_sym_1601 R Q) : aux_sym_1601 R' Q := ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem aux_lem_15261 {a : B} (h : aux_sym_10005 R ρ a) : aux_sym_10005 R' ρ a := h.imp fun _ h => ⟨aux_lem_30014 l h.1, h.2⟩
theorem aux_lem_16168 [Fintype σ] (h : aux_sym_5771 R ρ) : aux_sym_5771 R' ρ := ⟨h.1.trans l, h.2.1, fun w a w' a' e => h.2.2 w a w' a' fun P Q p q =>
  e P Q (AuxNs924.aux_sym_2248 p l) (AuxNs924.aux_sym_2248 q l)⟩
theorem aux_lem_25691 [Fintype σ] (h : mvpolyFinsetCoeffDef_7 R ρ P 𝒬) : mvpolyFinsetCoeffDef_7 R' ρ P 𝒬 := ⟨aux_lem_16168 l h.1, fun b => ⟨aux_lem_15261 l (h.2.1 b).1, fun i => aux_lem_15261 l ((h.2.1 b).2.1 i),
    fun i => ⟨aux_lem_15261 l ((h.2.1 b).2.2 i).1, fun j => aux_lem_15261 l (((h.2.1 b).2.2 i).2 j)⟩⟩,
  fun i => ⟨aux_lem_15261 l (h.2.2.1 i).1, fun j k => aux_lem_15261 l ((h.2.2.1 i).2 j k)⟩,
  fun Q q => ⟨(h.2.2.2 Q q).1.trans l, fun e => aux_lem_15261 l ((h.2.2.2 Q q).2 e)⟩⟩
theorem aux_lem_21924 (h : mvpolyIdealRingHomDef_9 N R ρ P 𝒬) : mvpolyIdealRingHomDef_9 N R' ρ P 𝒬 := fun 𝔪 a b =>
  let ⟨U, aux_sym_7635, aux_sym_4725, ι, g, n, υ, q, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h 𝔪 a b
  ⟨U, aux_sym_7635, aux_sym_4725, ι, g, n, υ, q, h1, h2, h3, h4, h5, aux_lem_16168 l aux_sym_10106, fun i => aux_lem_15261 l (h7 i), fun b d a p q =>
    ⟨fun i => aux_lem_15261 l ((h_step_21241 b d a p q).1 i), fun i => aux_lem_15261 l ((h_step_21241 b d a p q).2 i)⟩⟩
theorem aux_lem_22512 {k : ℕ} {H : aux_sym_7836.AuxNs4060 s.N k} {μ} (h : MvpolyPrimeFinsetStruct R s H μ 𝒬) : MvpolyPrimeFinsetStruct R' s H μ 𝒬 :=
  have l' := Int.ofNat_le.2 l
  ⟨h.toAuxStruct242, ⟨⟨h.sz.1.1.trans l, fun i j k => (h.sz.1.2 i j k).trans l'⟩, h.sz.2.1.trans l, fun i a => (h.sz.2.2.1 i a).trans l',
    fun a => (h.sz.2.2.2.1 a).trans l', fun Q q => aux_lem_30014 l (h.sz.2.2.2.2 Q q)⟩,
    h.out.imp fun _ p => ⟨fun δ q i j => AuxNs924.aux_sym_8505 (p.1 δ q i j) l, p.2⟩, fun p e k _ _ _ a b => h.lang p e k a (l.trans_lt b)⟩
end

variable {T : aux_sym_6157} {m : T.aux_sym_6412} {O : Subring aux_sym_4014} {n : ℕ} {f g : T.R} {ι κ : Type}
variable (m O) in
def aux_sym_4569 (f g : T.R) : Prop := ∃ k, ∃ q ∈ adjoin O (range m.z), g ^ k = f * q
theorem aux_sym_7081 (i : m.κ) : m.z i ∈ adjoin O (range m.z) := Algebra.subset_adjoin ⟨i, rfl⟩
theorem aux_sym_4569.aux_decl_100 {s : Finset ι} {f : ι → T.R} (h : ∀ i ∈ s, aux_sym_4569 m O (f i) g) : aux_sym_4569 m O (∏ i ∈ s, f i) g :=
  Finset.prod_induction f (aux_sym_4569 m O · g) (fun _ _ ⟨k, q, a, b⟩ ⟨k', q', a', b'⟩ =>
    ⟨k + k', _, mul_mem a a', by rw [pow_add, b, b', mul_mul_mul_comm]⟩) ⟨0, 1, one_mem _, by simp⟩ h
theorem aux_sym_4569.trans {u : T.R} : aux_sym_4569 m O f g → aux_sym_4569 m O g u → aux_sym_4569 m O f u := fun ⟨k, _, a, b⟩ ⟨k', _, a', b'⟩ =>
  ⟨k' * k, _, mul_mem a (pow_mem a' k), by rw [pow_mul, b', mul_pow, b, mul_assoc]⟩
theorem prod_mem_of_finset_lem_26 {s : Finset ι} {f : ι → T.R} (h : ∀ i, f i ∈ adjoin O (range m.z)) {i : ι} (p : i ∈ s) :
    aux_sym_4569 m O (f i) (∏ i ∈ s, f i) := by
  classical
  exact ⟨1, _, prod_mem fun i _ => h i, by rw [pow_one, Finset.mul_prod_erase _ _ p]⟩

variable (O) in
theorem aux_sym_4076 {D : AuxStruct54} {C : D.AuxNs171} {o : AuxNs895 T D} {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m) (li : AuxNs3532.aux_sym_9993 C o m ε) :
    (∀ c ∈ m.χ, ∃ A ∈ C.𝒯 3, ∀ l ∈ A, aux_sym_4569 m O (m.z (ε.symm l)) (m.aux_sym_176 c)) ∧
      ∀ A ∈ C.𝒯 3, ∀ i, ∃ c ∈ m.χ, aux_sym_4569 m O (m.aux_sym_176 c) (∏ l ∈ insert i A, m.z (ε.symm l)) := by
  classical
  obtain ⟨a, e, v1, v2, v3⟩ := is.aux_sym_7313
  obtain ⟨-, b, hb⟩ := li
  have rel : ∀ i, m.z i ^ (a + 2) = m.z (e.symm fun _ => ε i) * ∏ j, m.z (ε.symm (e i j)) := fun i => aux_sym_6157.aux_eq_lem_11073 fun x => by
    obtain ⟨s, p⟩ := v1 x
    obtain ⟨t, q⟩ := (o.im.2 _ _).1 (o.sc _ (aux_mem_lem_2199 o x)).1
    have r : ∀ i, T.ev x (m.z i) = t * b * C.θ 3 (o.pr x) (ε i) := fun i => (congrArg (T.ev · _) q).trans (by
      rw [complex_iff_lem_18.1 (m.aux_sym_7014 i), hb _ (aux_mem_lem_2199 o x), pow_one, mul_assoc])
    rw [show AuxNs6498.aux_sym_79 1 (o.pr x) = o.pr x from (congrArg (Matrix.mulVec · _) L.aux_eq_lem_4667).trans (Matrix.one_mulVec _)] at p
    rw [pow_succ, map_mul, map_pow, map_mul, map_prod, p (e.symm _), congrArg₂ (· ^ (a + 1) * ·) (r i) (p i)]
    simp only [r, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  refine ⟨fun c h => ((v3 c).1 h).2.imp fun A h => ⟨h.1, fun l p => ?_⟩, fun A h i => ⟨.single (e.symm fun _ => i) (m.e - A.card) +
    ∑ l ∈ A, .single (e.symm fun _ => l) 1, (v3 _).2 ⟨by
      simp only [map_add, map_sum, Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.sub_add_cancel (v2 A h)],
      A, h, fun l p => ⟨e.symm fun _ => l,
      Finsupp.mem_support_iff.2 (Nat.pos_iff_ne_zero.1 (Nat.add_pos_right _ ?_)), 0, by simp⟩⟩, aux_sym_4569.aux_decl_100 fun k p => ?_⟩⟩
  · obtain ⟨i, q, j, rfl⟩ := h.2 l p
    exact ((prod_mem_of_finset_lem_26 (f := fun j => m.z (ε.symm (e i j))) (fun _ => aux_sym_7081 _) (Finset.mem_univ j)).trans
      ⟨_, _, aux_sym_7081 _, (rel i).trans (mul_comm _ _)⟩).trans (aux_sym_4569.trans ⟨1, _, pow_mem (aux_sym_7081 i) (c i - 1), by
        rw [pow_one, mul_pow_sub_one (Finsupp.mem_support_iff.1 q)]⟩ (prod_mem_of_finset_lem_26 (fun i => pow_mem (aux_sym_7081 i) (c i)) q))
  · rw [Finsupp.finset_sum_apply]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨l, p, by simp⟩
  · obtain ⟨l, q, rfl⟩ : ∃ l ∈ insert i A, k = e.symm fun _ => l := by
      by_contra! z
      rw [Finset.forall_mem_insert] at z
      exact Finsupp.mem_support_iff.1 p (by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne z.1, Finsupp.finset_sum_apply,
          Finset.sum_eq_zero fun l q => Finsupp.single_eq_of_ne (z.2 l q), add_zero])
    exact aux_sym_4569.trans ⟨_, 1, one_mem _, (mul_one _).symm⟩ (aux_sym_4569.trans ⟨_, _, prod_mem fun _ _ => aux_sym_7081 _,
      ε.apply_symm_apply l ▸ rel (ε.symm l)⟩ (prod_mem_of_finset_lem_26 (f := fun l => m.z (ε.symm l)) (fun _ => aux_sym_7081 _) q))
theorem aux_eq_lem_5891 (ε : m.κ ≃ κ) (h : f ∈ adjoin O (range m.z)) : 
    ∃ Q : MvPolynomial κ aux_sym_4014, (∀ e, Q.coeff e ∈ O) ∧ aeval (m.z ∘ ε.symm) Q = f := by
  obtain ⟨Q, e⟩ := (aux_lem_16176 (O := O) (z := m.z ∘ ε.symm)).1 (by rwa [ε.symm.surjective.range_comp])
  exact ⟨MvPolynomial.map (algebraMap O aux_sym_4014) Q, fun e => by rw [MvPolynomial.coeff_map]; exact Subtype.prop _,
    (MvPolynomial.aeval_map_algebraMap aux_sym_4014 _ Q).trans e⟩
theorem mvpoly_aeval_eq_lem_2 (ε : m.κ ≃ κ) {j e : ℕ} (a : T.aux_sym_235 j f) (b : T.aux_sym_235 e g) (p : g ∈ adjoin O (range m.z)) (h : aux_sym_4569 m O f g) :
    ∃ (k d : ℕ) (Q : MvPolynomial κ aux_sym_4014), (∀ e, Q.coeff e ∈ O) ∧ Q.IsHomogeneous d ∧ f * aeval (m.z ∘ ε.symm) Q = g ^ (k + 1) := by
  obtain ⟨k, q, aux_sym_1323, aux_sym_1492⟩ := h
  obtain ⟨Q, aux_sym_5078, hQ⟩ := aux_eq_lem_5891 ε (mul_mem aux_sym_1323 p)
  have r := fun i => aux_sym_6157.aux_eq_lem_15515 ((congrArg (T.aux_sym_235 i) (MvPolynomial.aeval_rename ε.symm m.z (MvPolynomial.homogeneousComponent i Q))).mp
    (mvpoly_aeval_lem_3 m (MvPolynomial.homogeneousComponent_isHomogeneous i Q).rename_isHomogeneous))
  have := aux_sym_6157.aux_eq_lem_15515 (aux_sym_6157.aux_lem_17953 b (k + 1))
  conv_lhs at this => rw [pow_succ, aux_sym_1492, mul_assoc, ← hQ, map_mul, aux_sym_6157.aux_eq_lem_15515 a, ← Q.sum_homogeneousComponent]
  replace this := congrArg (·.coeff (e * (k + 1))) this
  simp only [map_sum, r, ← Polynomial.C_mul_X_pow_eq_monomial (a := f), mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at this
  split_ifs at this
  exacts [⟨k, _, _, fun e => by rw [MvPolynomial.coeff_homogeneousComponent]; split_ifs; exacts [aux_sym_5078 e, zero_mem O],
      MvPolynomial.homogeneousComponent_isHomogeneous _ Q, this⟩,
    ⟨k, 0, 0, fun _ => zero_mem O, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩,
    ⟨k, 0, 0, fun _ => zero_mem O, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩]
theorem mvpoly_aeval_eq_lem_78 (ε : m.κ ≃ κ) [Fintype ι] {u b : ι → T.R} (hu : ∀ j, u j ∈ adjoin O (range m.z)) 
    (hb : ∀ j, b j ∈ adjoin O (range m.z)) {k : ℕ}
    (e : f ^ k = ∑ j, b j * u j) (p : g ∈ adjoin O (range m.z)) (h : aux_sym_4569 m O f g) (r : ι → ℕ) :
    ∃ (M : ℕ) (c : ι → MvPolynomial κ aux_sym_4014), (∀ j e, (c j).coeff e ∈ O) ∧ g ^ M = ∑ j, aeval (m.z ∘ ε.symm) (c j) * u j ^ r j := by
  obtain ⟨l, q, aux_sym_1323, aux_sym_1492⟩ := h
  let I : Ideal (adjoin O (range m.z)) := .span (range fun j => ⟨u j, hu j⟩ ^ r j)
  obtain ⟨M, hM⟩ := Ideal.mem_radical_of_pow_mem (I := I) (x := ⟨g, p⟩) (m := l * k) ((congrArg (· ∈ I.radical) (Subtype.ext (by
    simp [pow_mul, aux_sym_1492, mul_pow, e]))).mp (I.radical.mul_mem_right (⟨q, aux_sym_1323⟩ ^ k) (I.radical.sum_mem (t := .univ) fun j _ =>
      I.radical.mul_mem_left ⟨_, hb j⟩ (b := ⟨u j, hu j⟩) ⟨r j, Ideal.subset_span ⟨j, rfl⟩⟩)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hM
  choose Q aux_sym_5078 hQ using fun j => aux_eq_lem_5891 ε (c j).2
  exact ⟨M, Q, aux_sym_5078, by simpa [hQ] using congrArg Subtype.val hc.symm⟩

theorem aux_lem_7351 (a : AuxStruct8 m n) (cs : ∀ q ∈ a.cs, q ∈ O) : a.u ∈ adjoin O (range m.z) ∧
    ∃ c ∈ m.χ, aux_sym_4569 m O (m.z (a.I 0)) a.u ∧ aux_sym_4569 m O (m.aux_sym_176 c) a.u ∧ (a.u ≠ 0 → m.z (a.I 0) ≠ 0) := by
  obtain ⟨c, p, u, e, s⟩ := a.hu.2
  have z := fun i => Subring.subset_closure (s := algebraMap aux_sym_4014 T.R '' a.cs ∪ range m.z) (.inr ⟨i, rfl⟩)
  have l := (Subring.closure_le (t := (adjoin O (range m.z)).toSubring) (s := algebraMap aux_sym_4014 T.R '' a.cs ∪ range m.z)).2 (by
    rintro _ (⟨q, v, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ (⟨q, cs q v⟩ : O), aux_sym_7081 i])
  have k : m.aux_sym_176 c ∈ _ := prod_mem fun i _ => pow_mem (z i) _
  exact ⟨l (aux_sym_8648.aux_lem_7351 a).1, c, p,
    ⟨1, _, l (mul_mem (mul_mem (s (.inr rfl)) k) (s (.inl rfl))), by rw [e]; ring⟩,
    ⟨1, _, l (mul_mem (mul_mem (z (a.I 0)) (s (.inr rfl))) (s (.inl rfl))), by rw [e]; ring⟩, fun h z => h (by simp [e, z])⟩

end aux_sym_6671.aux_sym_7961.aux_sym_8648.N
