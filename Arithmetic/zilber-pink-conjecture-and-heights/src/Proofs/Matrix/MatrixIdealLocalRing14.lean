import Proofs.MvPolynomial.MvpolyPolyPowerSeries18
import Proofs.Polynomial.PolyMatrixDet61
import Proofs.Derivation.DerivationMvpolySubmoduleEqZero3
import Proofs.Matrix.MatrixLinearMapLocalRing

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs4163
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open aux_sym_5566 (G AuxStruct242 aux_sym_8465)
variable {n l p c : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B] {g g' : aux_sym_5046 n A}

theorem of_prime_lem_152 (hp : p.Prime) (h : c < p) (j : (p : A) ∈ (⊥ : Ideal A).jacobson) : IsUnit (c.factorial : A) := by
  obtain ⟨u, v, e⟩ : IsCoprime (p : A) c.factorial :=
    Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt h)
  have := Ideal.mem_jacobson_bot.1 j (-u)
  rw [show (p : A) * -u + 1 = v * c.factorial by linear_combination -e] at this
  exact isUnit_of_mul_isUnit_right this
theorem aux_lem_14268 {c' : ℕ} (h : c' ≤ c) (u : IsUnit (c.factorial : A)) : IsUnit (c'.factorial : A) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem of_ring_hom_lem_134 (u : IsUnit (c.factorial : A)) (f : A →+* B) : IsUnit (c.factorial : B) := map_natCast f _ ▸ u.map f
theorem aux_decl_7 (u : IsUnit (c.factorial : A)) : aux_sym_5566.AuxNs149 c (⊤ : Subring A) := let ⟨b, e⟩ := u.exists_left_inv; ⟨b, trivial, e⟩
theorem aux_sym_211 (P : AuxNs4262 p A) : (p : A) ∈ (⊥ : Ideal A).jacobson :=
  haveI := P.2; IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem aux_iff_lem_1595 : auxDef_3608 H ⊤ g ↔ AuxNs120 H.L g := ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => trivial⟩⟩
theorem aux_lem_16091 (a : AuxNs120 H.L g) (f : A →+* B) : AuxNs120 H.L (g.map f) := (of_ring_hom_lem_48 (aux_iff_lem_1595.2 a) f).1
theorem aux_iff_lem_1332 {S} : g ∈ AuxStruct242 H A S ↔ aux_sym_5458 H S g := forall₂_congr fun _ _ => not_imp_comm
theorem aux_iff_lem_1787 {v} : v ∈ aux_sym_5566.aux_sym_1389 ⊤ μ ↔ v ⬝ᵥ μ = 0 := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
theorem aux_lem_26682 (γ : aux_sym_5566.AuxStruct77 H A) (h : g ∈ G H Λ ⊤) : g⁻¹ ∈ G H Λ ⊤ :=
  let ⟨_, a, e, _⟩ := γ.aux_lem_3476 h; inv_eq_right_inv e ▸ a
theorem aux_lem_5729 (γ : aux_sym_5566.AuxStruct77 H A) (h : g ∈ G H Λ ⊤) : auxDef_3608 H Λ g := ⟨γ.aux_lem_22736 h, aux_iff_lem_1332.1 (γ.aux_le_lem_5300 h).2⟩

structure aux_sym_3755 (H : AuxNs4060 n l) (c : ℕ) : Prop where
  aux_sym_9587 : ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → aux_sym_8465 H R ∧ aux_sym_5566.aux_sym_10.AuxNs1249 H R
  loc : ∀ (R : Type) [CommRing R] [IsLocalRing R], IsUnit (c.factorial : R) → ∀ g : aux_sym_5046 n R, AuxNs120 H.L g →
    ∀ (F : Type) [Field F] (f : R →+* F), g.map f ∈ G H ⊤ (⊤ : Subring F) → g ∈ G H ⊤ (⊤ : Subring R)
theorem aux_sym_8905 (h : aux_sym_5566.auxDef_11238) (σ : aux_sym_5566.Std H) : ∃ c, 0 < c ∧ aux_sym_3755 H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, aux_sym_9587⟩ := σ.aux_sym_9587
  refine ⟨c + c', by omega, aux_sym_9587 _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (aux_sym_9587 _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := aux_lem_14268 (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (aux_decl_7 v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (aux_decl_7 v) 1).1 (aux_lem_28096 (Λ := ⊤)).1
  rw [aux_sym_5566.aux_sym_8422 γ.two] at hk hk₁
  have t : ∀ {δ : aux_sym_5046 n ℤ} {g k : aux_sym_5046 n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (aux_decl_7 (of_ring_hom_lem_134 v f)) _).1 (aux_lem_16091 a f)).unique
    ⟨d, _, aux_sym_5566.aux_sym_8422 (γ.map f).two ▸ aux_sym_5566.aux_sym_6413 f γ.two hk, t e⟩
    ⟨d₁, _, aux_sym_5566.aux_sym_8422 (γ.map f).two ▸ mul_mem (aux_sym_5566.aux_sym_6413 f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.toAuxStruct77.aux_lem_3476 hk₁
  have : g = k' * k := aux_eq_lem_12856 v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem aux_sym_3755.mono (κ : aux_sym_3755 H c) {c' : ℕ} (h : c ≤ c') : aux_sym_3755 H c' :=
  ⟨fun R _ u => κ.aux_sym_9587 R (aux_lem_14268 h u), fun R _ _ u => κ.loc R (aux_lem_14268 h u)⟩
theorem aux_sym_5807 [IsLocalRing A] (γ : aux_sym_8465 H A) (δ : aux_sym_5566.aux_sym_10.AuxNs1249 H A) (h : g ∈ G H ⊤ ⊤) (a : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g) :
    g ∈ G H (aux_sym_5566.aux_sym_1389 ⊤ μ) ⊤ := by
  have s := aux_iff_lem_1332.2 a.2
  obtain ⟨u, hu, u', hu', m, hm, e⟩ := γ.aux_lem_17084 δ h (aux_sym_5566.aux_sym_10551 (ν := μ) (mul_nonsing_inv _ (det_lem_27 a))
    (.inr (aux_sym_5566.aux_mem_lem_1906 (aux_sym_5566.aux_sym_449 s fun v z => (aux_iff_lem_1787.1 z).ge)).2))
  obtain ⟨v, aux_sym_6589, -, e'⟩ := γ.toAuxStruct77.aux_lem_11867 hu
  have aux_sym_10448 := (γ.toAuxStruct77.aux_le_lem_5300 hm).2
  have : g - m = m * (u' - 1) - (v - 1) * g := by
    rw [sub_mul, e, ← mul_assoc, ← mul_assoc, e']; noncomm_ring
  rw [sub_eq_zero.1 (aux_sym_5566.aux_sym_9410 (S' := {w | w ⬝ᵥ μ ≠ 0}) (sub_mem s aux_sym_10448) (this ▸ sub_mem
    (aux_sym_5566.aux_mem_lem_1909 aux_sym_10448 (γ.toAuxStruct77.aux_sym_2245.1 hu').2 fun x a y b => ?_) (aux_sym_5566.aux_mem_lem_1909 (γ.toAuxStruct77.aux_sym_2245.1 aux_sym_6589).2 s fun x a y b => ?_))
    fun v a b => b (aux_iff_lem_1787.1 a))]
  · exact hm
  · have := aux_iff_lem_1787.1 a; have := b.2; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
  · have := aux_iff_lem_1787.1 b; have := a.2; rw [dotProduct_neg] at this; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
theorem aux_sym_3755.aux_sym_94 [IsDomain A] (κ : aux_sym_3755 H c) (u : IsUnit (c.factorial : A)) (a : AuxNs120 H.L g) {F : Type} [Field F] (f : A →+* F) :
    g.map f ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A (FractionRing A)) ∈ G H ⊤ ⊤ := by
  haveI := RingHom.ker_isPrime f
  let R := Localization.AtPrime (RingHom.ker f)
  have v := of_ring_hom_lem_134 u (algebraMap A R)
  have t : ∀ (K : Type) [Field K] (s : A →+* K), (∀ y : (RingHom.ker f).primeCompl, IsUnit (s y)) →
      (g.map s ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A R) ∈ G H ⊤ ⊤) := fun K _ s hs => by
    have e : (g.map (algebraMap A R)).map (IsLocalization.lift hs) = g.map s := Matrix.ext fun i j => IsLocalization.lift_eq hs _
    exact e ▸ ⟨κ.loc R v _ (aux_lem_16091 a _) K _, aux_sym_5566.aux_sym_6413 _ (κ.aux_sym_9587 R v).1.two⟩
  exact (t F f fun y => Ne.isUnit y.2).trans (t _ _ fun y => Ne.isUnit fun z => y.2 (by
    rw [(injective_iff_map_eq_zero _).1 (IsFractionRing.injective A _) _ z]; exact zero_mem _)).symm
theorem aux_sym_3755.aux_sym_9431 (κ : aux_sym_3755 H c) (u : IsUnit (c.factorial : A)) (a : AuxNs120 H.L g) {Q : Ideal A} (q : Q.IsPrime) {F F' : Type} [Field F]
    [Field F'] {f : A →+* F} {f' : A →+* F'} (e : ∀ x ∈ Q, f x = 0) (e' : ∀ x ∈ Q, f' x = 0) (h : g.map f ∈ G H ⊤ ⊤) :
    g.map f' ∈ G H ⊤ ⊤ :=
  (κ.aux_sym_94 (of_ring_hom_lem_134 u (Ideal.Quotient.mk Q)) (aux_lem_16091 a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f' e')).2
    ((κ.aux_sym_94 (of_ring_hom_lem_134 u (Ideal.Quotient.mk Q)) (aux_lem_16091 a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f e)).1 h)

theorem aux_decl_62 (h : aux_sym_5566.auxDef_11238) : ringHomDef_184 := fun _ _ _ σ => let ⟨c, c0, κ⟩ := aux_sym_8905 h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.aux_sym_94 (of_prime_lem_152 hp hc j) a f').2 ((κ.aux_sym_94 (of_prime_lem_152 hp hc j) a f).1 hf)⟩⟩

end aux_sym_6671.aux_sym_6390.AuxNs4163
