module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial AuxNs3590

namespace AuxNs855
variable (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

abbrev AuxNs67 (S : AuxNs1802) : Type :=
  (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) × MvPolynomial (Fin (S.r + 1)) S.k

def auxDef_13857 (n : ℤ) (Φ : Set (AuxNs67 S)) : Prop :=
  ∀ (M : Type) [Field M] [Algebra S.k M] (p : S.G.AuxStruct13 M) (x : Fin (S.r + 1) → M), p.AuxNs346 x →
    (∃ φ ∈ Φ, aeval x φ.2 ≠ 0) ∧ ∀ φ ∈ Φ, aeval x φ.2 ≠ 0 → (n • p).AuxNs346 fun l => aeval x (φ.1 l)

def auxDef_471 (Φ Ψ : Set (AuxNs67 S)) : Set (AuxNs67 S) :=
  {χ | ∃ φ ∈ Φ, ∃ ψ ∈ Ψ, ∃ j l, χ = (fun l' => bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l'),
    φ.2 * ψ.2 * bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l))}

private theorem aeval_eq_of_mvpoly_lem_155 {M : Type} [Field M] [Algebra S.k M] (x : Fin (S.r + 1) → M)
    (f g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) (q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval x (bind₁ (Sum.elim f g) q) = aeval (Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l)) q := by
  have h : (fun i => aeval x (Sum.elim f g i)) = Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l) := by
    funext i
    cases i <;> rfl
  rw [aeval_bind₁, h]

theorem aux_lem_28512 {n m : ℤ} {Φ Ψ : Set (AuxNs67 S)} (hΦ : auxDef_13857 S n Φ) (hΨ : auxDef_13857 S m Ψ) :
    auxDef_13857 S (n - m) (auxDef_471 S Φ Ψ) := by
  intro M _ _ p x hx
  obtain ⟨⟨φ, hφ, h_step_1004⟩, h_step_30061⟩ := hΦ M p x hx
  obtain ⟨⟨ψ, hψ, h_step_43690⟩, h_step_52619⟩ := hΨ M p x hx
  refine ⟨?_, ?_⟩
  · obtain ⟨j, l, hjl⟩ := S.G.complete M _ _ _ _ (h_step_30061 φ hφ h_step_1004) (h_step_52619 ψ hψ h_step_43690)
    refine ⟨_, ⟨φ, hφ, ψ, hψ, j, l, rfl⟩, ?_⟩
    simp only [map_mul, aeval_eq_of_mvpoly_lem_155]
    exact mul_ne_zero (mul_ne_zero h_step_1004 h_step_43690) hjl
  · rintro _ ⟨φ', hφ', ψ', hψ', j, l, rfl⟩ h0
    simp only [map_mul, aeval_eq_of_mvpoly_lem_155] at h0
    have h1 := S.G.sound M _ _ _ _ (h_step_30061 φ' hφ' (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
      (h_step_52619 ψ' hψ' (right_ne_zero_of_mul (left_ne_zero_of_mul h0))) j l (right_ne_zero_of_mul h0)
    simp only [sub_zsmul, ← sub_eq_add_neg, aeval_eq_of_mvpoly_lem_155]
    exact h1

theorem aux_lem_23601 : auxDef_13857 S 1 {((fun l => X l), 1)} := by
  intro M _ _ p x hx
  refine ⟨⟨_, rfl, by simp⟩, ?_⟩
  rintro _ rfl -
  simpa using hx

theorem aux_exists_lem_82 (n : ℤ) : ∃ Φ, auxDef_13857 S n Φ := by
  have h1 := aux_lem_23601 S
  have h0 := aux_lem_28512 S h1 h1
  rw [sub_self] at h0
  have hm := aux_lem_28512 S h0 h1
  rw [zero_sub] at hm
  induction n using Int.induction_on with
  | zero => exact ⟨_, h0⟩
  | succ i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    have h := aux_lem_28512 S hΦ hm
    rw [sub_neg_eq_add] at h
    exact ⟨_, h⟩
  | pred i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    exact ⟨_, aux_lem_28512 S hΦ h1⟩

private theorem aeval_iff_of_mvpoly_lem_7 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.AuxStruct13 M}
    {x y : Fin (S.r + 1) → M} (hx : P.AuxNs346 x) (hy : P.AuxNs346 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.aux_lem_11091 hy
  rw [AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem aeval_eq_zero_of_mvpoly_lem_28 {A : Set (S.G.AuxStruct13 S.E)} {P : S.G.AuxStruct13 K} (hA : S.mvpolyAevalDef_87 A P)
    {ξ : Fin (S.r + 1) → K} {b : Fin (S.r + 1)} (hξ : P.AuxNs346 ξ) (hb : ξ b = 1) (Q : MvPolynomial (Fin (S.r + 1)) S.E)
    (hQ : ∀ p ∈ A, ∀ x, p.AuxNs346 x → x b = 1 → aeval x Q = 0) : aeval ξ Q = 0 := by
  obtain ⟨q, hq, aux_sym_398⟩ := mvpoly_aeval_eq_lem_117 Q b Q.totalDegree le_rfl
  have h_step_55377 := (isHomogeneous_X S.E b).mul hq
  have h := hA _ _ h_step_55377 fun p hp => by
    by_cases h0 : p.1.rep b = 0
    · simp [h0]
    · have hx := (AuxStruct13.aux_lem_21389 p).smul (inv_ne_zero h0)
      have hxb : ((p.1.rep b)⁻¹ • p.1.rep) b = 1 := by simp [h0]
      rw [aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 p) hx h_step_55377, map_mul, aux_sym_398 S.E _ hxb, hQ p hp _ hx hxb, mul_zero]
  rw [aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 P) hξ h_step_55377, map_mul, aux_sym_398 K ξ hb, aeval_X, hb, one_mul] at h
  exact h

theorem aux_lem_31425 {A : Set (S.G.AuxStruct13 S.E)} {P : S.G.AuxStruct13 K} (hA : S.mvpolyAevalDef_87 A P) (n : ℤ) :
    S.mvpolyAevalDef_87 ((n • ·) '' A) (n • P) := by
  intro q e hq h_step_17180
  obtain ⟨Φ, hΦ⟩ := aux_exists_lem_82 S n
  obtain ⟨o, ξ, ho, hξ⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous P
  obtain ⟨⟨φ, hφ, h_step_1004⟩, h_step_27087⟩ := hΦ K P ξ hξ
  set Q : MvPolynomial (Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) φ.2 * bind₁ (fun l => map (algebraMap S.k S.E) (φ.1 l)) q with hQ
  have h_step_18299 : ∀ {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (x : Fin (S.r + 1) → M), aeval x Q = aeval x φ.2 * aeval (fun l => aeval x (φ.1 l)) q := by
    intro M _ _ _ _ x
    simp only [hQ, map_mul, aeval_map_algebraMap, aeval_bind₁]
  have h0 : aeval ξ Q = 0 := aeval_eq_zero_of_mvpoly_lem_28 S hA hξ ho.2.1 Q fun p hp x hx _ => by
    rw [h_step_18299]
    by_cases hg : aeval x φ.2 = 0
    · rw [hg, zero_mul]
    · have hnp := (hΦ S.E p x hx).2 φ hφ hg
      rw [(aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 _) hnp hq).1 (h_step_17180 _ ⟨p, hp, rfl⟩), mul_zero]
  rw [h_step_18299, mul_eq_zero, or_iff_right h_step_1004] at h0
  exact (aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 _) (h_step_27087 φ hφ h_step_1004) hq).2 h0

private theorem aux_mem_lem_395 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {P : S.G.AuxStruct13 K} {p : S.G.AuxStruct13 L} (h : P.AuxNs3351 S.E p) :
    ∃ J : AddSubgroup (S.G.AuxStruct13 K × S.G.AuxStruct13 L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.AuxNs3351 S.E q := by
  obtain ⟨b, ξ, x, h_step_39708, hpx, -, -, hs⟩ := h.aux_lem_7012 S.homogeneous
  obtain ⟨φ, hφ⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, aux_sym_5952, hc⟩ := S.aux_lem_8981 A.val Subtype.val_injective φ
  refine ⟨J, (aux_sym_5952 P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, h_step_39708, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (aux_sym_5952 Q q).1 hQ
    exact AuxStruct13.aux_sym_1130 A.val Subtype.val_injective φ z h1 h2

theorem aux_lem_4870 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {P : S.G.AuxStruct13 K} {p : S.G.AuxStruct13 L} (h : P.AuxNs3351 S.E p) (c : S.G.AuxStruct13 S.E) :
    (P + S.const K c).AuxNs3351 S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, aux_sym_5952⟩ := aux_mem_lem_395 S h
  exact aux_sym_5952 _ _ (J.add_mem hP (hc c))

theorem aux_eq_lem_9235 (c : S.G.AuxStruct13 S.E) : S.const S.E c = c :=
  (S.G.aux_lem_17408 S.homogeneous _ (AuxStruct13.aux_lem_21389 c)).ext (by simpa using AuxStruct13.aux_lem_21389 c)

theorem aux_le_lem_10583 {P : S.G.AuxStruct13 K} (hP : S.AuxNs48 P) {S₀ : AddSubgroup (S.G.AuxStruct13 S.E)}
    (h_step_11691 : S₀ ≤ S.aux_sym_9847 P) (aux_sym_2075 : AuxNs53 S₀) {R : ℕ} (hR : R ≠ 0) : S₀ ≤ S.aux_sym_9847 (R • P) := by
  intro s hs
  obtain ⟨s', hs', rfl⟩ := aux_sym_2075 R hR s hs
  obtain ⟨τ, hτ⟩ := AuxNs1802.AuxNs48.aux_lem_14754 S hP
  rw [S.aux_iff_lem_1318]
  intro p hp
  set b : S.aux_sym_9847 P := ⟨s', h_step_11691 hs'⟩
  have hb : (b : S.G.AuxStruct13 S.E) = s' := rfl
  have aux_sym_5060 : S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) (R • P) =
      R • P + S.const K (R • s') := by
    rw [map_nsmul, hτ, hb, nsmul_add, ← map_nsmul]
  rw [← S.eq_of_alg_hom_lem_17 (τ (.ofAdd b) : K →ₐ[S.E] K) (R • P), aux_sym_5060]
  have h := aux_lem_4870 S (P := R • P) (p := p) hp (R • s')
  rwa [aux_eq_lem_9235] at h

theorem eq_of_derivation_lem_233 (D : Derivation S.E K K) (P : S.G.AuxStruct13 K) (n : ℕ) :
    S.derivationDef_128 D (n • P) = n • S.derivationDef_128 D P := by
  funext a
  simp only [AuxNs1802.derivationDef_128, map_nsmul, Pi.smul_apply]

end AuxNs855

open AuxNs855 in
theorem aux_lem_20663 : AuxNs855 := by
  intro h1 R hR S K _ _ _ _ P hP S₀ h_step_11691 aux_sym_2075 F hF T A hA hx
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨K₀, P₀, hP₀, aux_sym_5060⟩ := S.aux_lem_2460 (R • P)
  have hloc : S.aux_sym_2671 P₀ = S.aux_sym_2671 (R • P) := by rw [← aux_sym_5060, S.eq_of_alg_hom_lem_17]
  have hstab : S.aux_sym_9847 P₀ = S.aux_sym_9847 (R • P) := by
    unfold AuxNs1802.aux_sym_9847
    rw [hloc]
  have hspec : (R • P).AuxNs3351 S.E P₀ := by
    rw [← aux_sym_5060]
    exact AuxStruct13.aux_sym_1130 K₀.val K₀.val.toRingHom.injective (AlgHom.id S.E K₀) P₀.1.rep
      (S.G.aux_lem_17408 S.homogeneous _ (AuxStruct13.aux_lem_21389 P₀)) (AuxStruct13.aux_lem_21389 P₀)
  have h_step_39047 : S.auxDef_7163 P₀ ((R • ·) '' A) := by
    refine ⟨?_, fun q e hq h_step_17180 => hspec q e hq ?_⟩
    · rintro _ ⟨x, hxA, rfl⟩
      show R • x ∈ S.aux_sym_2671 P₀
      rw [hloc]
      have h := S.aux_lem_25160 (P := P) (p := x) (hA.1 hxA) R
      have h' : (R • P).AuxNs3351 S.E (R • x) := by simpa only [natCast_zsmul] using h
      exact h'
    · have h := aux_lem_31425 S hA.2 R
      simp only [natCast_zsmul] at h
      exact h q e hq h_step_17180
  have h_step_7740 := h1 S K₀ P₀ hP₀ S₀ (by rw [hstab]; exact aux_le_lem_10583 S hP h_step_11691 aux_sym_2075 hR) aux_sym_2075 F hF T _ h_step_39047
    (by
      rintro _ ⟨x, hxA, rfl⟩
      refine ⟨fun τ hτ => ?_, fun O hO => ?_⟩
      · rw [one_smul]
        exact (hx x hxA).1 τ hτ
      · rw [one_smul]
        exact (hx x hxA).2 O hO)
  intro lam aux_sym_6910 D
  have h_step_12408 : (R : K) ≠ 0 := Nat.cast_ne_zero.2 hR
  have h_step_36378 : ∀ v : Fin S.ω.g → S.E,
      (∃ D₀ : Derivation S.E K₀ K₀, S.derivationDef_128 D₀ P₀ = fun a => algebraMap S.E K₀ (v a)) → ∑ a, lam a * v a = 0 := by
    rintro v aux_sym_6589
    obtain ⟨D₁, h_step_41229⟩ := (S.derivation_alg_hom_iff_lem_2 K₀.val P₀ v).2 aux_sym_6589
    rw [aux_sym_5060, eq_of_derivation_lem_233] at h_step_41229
    have hv' := aux_sym_6910 (fun a => v a / R) ⟨D₁, funext fun a => by
      have h := congrFun h_step_41229 a
      simp only [Pi.smul_apply, nsmul_eq_mul] at h
      show S.derivationDef_128 D₁ P a = algebraMap S.E K (v a / R)
      rw [map_div₀, map_natCast, eq_div_iff h_step_12408, ← h, mul_comm]⟩
    have h_step_50001 : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    simp only [mul_div_assoc', ← Finset.sum_div, div_eq_zero_iff, h_step_50001, or_false] at hv'
    exact hv'
  have hD := h_step_7740 lam h_step_36378
  have key : ∀ v ∈ Submodule.span K
      (Set.range fun (D₀ : Derivation S.E K₀ K₀) (_ : Unit) a => K₀.val (S.derivationDef_128 D₀ P₀ a)),
      ∑ a, lam a • v () a = 0 := by
    intro v aux_sym_6589
    induction aux_sym_6589 using Submodule.span_induction with
    | mem v aux_sym_6589 =>
      obtain ⟨D₀, rfl⟩ := aux_sym_6589
      have h := congrArg K₀.val (hD D₀)
      simp only [Algebra.smul_def, map_sum, map_mul, AlgHom.commutes, map_zero] at h ⊢
      exact h
    | zero => simp
    | add v w _ _ aux_sym_6589 hw => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, aux_sym_6589, hw, add_zero]
    | smul c v _ aux_sym_6589 =>
      have h : ∑ a, lam a • (c • v) () a = c * ∑ a, lam a • v () a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h, aux_sym_6589, mul_zero]
  have hmem := (S.derivation_submodule_iff_of_alg_hom_lem K₀.val (fun _ : Unit => P₀) fun _ => S.derivationDef_128 D (R • P)).1
    ⟨D, fun _ => by rw [aux_sym_5060]⟩
  have h : ∑ a, lam a • S.derivationDef_128 D (R • P) a = 0 := key _ hmem
  have hsplit : ∑ a, lam a • S.derivationDef_128 D (R • P) a = (R : K) * ∑ a, lam a • S.derivationDef_128 D P a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : S.derivationDef_128 D (R • P) a = (R : K) * S.derivationDef_128 D P a := by
      rw [eq_of_derivation_lem_233, Pi.smul_apply, nsmul_eq_mul]
    rw [h2, Algebra.smul_def, Algebra.smul_def]
    ring
  rw [hsplit] at h
  exact (mul_eq_zero.1 h).resolve_left h_step_12408

end AuxNs3019.AuxNs3294
