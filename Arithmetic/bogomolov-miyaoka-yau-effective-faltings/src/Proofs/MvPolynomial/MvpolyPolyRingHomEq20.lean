module
public import Proofs.Galois.GaloisIntermediateFieldNumberField24
public import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

section AuxNs1889
variable {e : ℕ} {ι τ E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

private theorem aeval_eval_of_mvpoly_lem_13 {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft R σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem AuxNs1889.mono {e' : ℕ} {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : AuxNs1889 e W T w) (he : e' ≤ e) :
    AuxNs1889 e' W T w :=
  ⟨h.1, fun hx => h.2 (hx.mono he)⟩

theorem of_mvpoly_finset_lem_15 [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (hs : AuxNs2546 E W w)
    (hind : AlgebraicIndependent E fun t : T => W t)
    (h : ∀ H : MvPolynomial ι ℤ, aux_sym_388 e H → aeval W H ≠ 0 → aeval w H ≠ 0) : AuxNs1889 e W T w := by
  refine ⟨hs, ?_⟩
  rintro ⟨H, h_step_8519, h_step_53716, h_step_21811⟩
  refine h (rename Subtype.val H) (h_step_53716.rename _) ?_ ?_
  · rw [aeval_rename]
    intro h0
    apply h_step_8519
    have h1 : aeval (fun t : T => W t) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h0
    have h2 := algebraicIndependent_iff.1 hind _ h1
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h2, map_zero])
  · rw [aeval_rename]; exact h_step_21811

theorem AuxNs2546.option_aeval_of_mvpoly_lem_11 {W : ι → Ω} {w : ι → E} (hs : AuxNs2546 E W w) (B : MvPolynomial ι E)
    (hB : aeval w B ≠ 0) :
    AuxNs2546 E (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (fun o : Option ι => o.elim (aeval w B)⁻¹ w) := by
  classical
  have hB' : aeval W B ≠ 0 := fun h0 => hB (hs B h0)
  intro Q hQ
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft E ι Q := ⟨_, rfl⟩
  have key : ∀ {A : Type} [Field A] [Algebra E A] (v : ι → A), aeval v B ≠ 0 →
      aeval (fun o : Option ι => o.elim (aeval v B)⁻¹ v) Q * aeval v B ^ p.natDegree =
        aeval v (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * B ^ (p.natDegree - i)) := by
    intro A _ _ v aux_sym_6589
    rw [aeval_eval_of_mvpoly_lem_13, ← hp, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have aux_sym_11024 : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [map_mul, map_pow]
    change aeval v (p.coeff i) * ((aeval v) B)⁻¹ ^ i * (aeval v) B ^ p.natDegree = _
    rw [mul_assoc, inv_pow, pow_sub₀ _ aux_sym_6589 aux_sym_11024, mul_comm (_⁻¹)]
  have h1 := key W hB'
  rw [hQ, zero_mul] at h1
  have h2 := key w hB
  rw [hs _ h1.symm] at h2
  exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB)

theorem aeval_ne_zero_of_mvpoly_lem_5 [CharZero E] {W : ι → Ω} {w : ι → E} (hs : AuxNs2546 E W w) (j : τ → ι)
    (hind : AlgebraicIndependent E (W ∘ j)) (hw : ¬ aux_sym_6190 e (w ∘ j)) (A : MvPolynomial ι E)
    (hA : aux_sym_9536 e (W ∘ j) (aeval W A)) (h0 : aeval W A ≠ 0) : aeval w A ≠ 0 := by
  classical
  intro h_step_4910
  obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := hA
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft ℤ τ H := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := fun h => h_step_8519 ((optionEquivLeft ℤ τ).injective (by rw [← hp, h, map_zero]))
  obtain ⟨m, hm⟩ : ∃ m, m = p.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : Polynomial.X ^ m ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm ▸ hd)
  have aux_sym_2439 : q.coeff 0 = p.trailingCoeff := by
    rw [Polynomial.trailingCoeff, ← hm, hq]
    simp [Polynomial.coeff_X_pow_mul']
  have hqa : q.eval₂ (aeval (W ∘ j)).toRingHom (aeval W A) = 0 := by
    rw [aeval_eval_of_mvpoly_lem_13, ← hp, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h_step_21811
    exact (mul_eq_zero.1 h_step_21811).resolve_left (pow_ne_zero _ h0)
  have key : ∀ {B : Type} [CommRing B] [Algebra E B] (v : ι → B),
      aeval v ((q.map ((MvPolynomial.map (algebraMap ℤ E)).comp (rename j).toRingHom)).eval A) =
        q.eval₂ (aeval (v ∘ j)).toRingHom (aeval v A) := by
    intro B _ _ v
    rw [Polynomial.eval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
  have h1 := hs _ ((key W).trans hqa)
  rw [key, h_step_4910, Polynomial.eval₂_at_zero, aux_sym_2439] at h1
  refine hw ⟨p.trailingCoeff, mt Polynomial.trailingCoeff_eq_zero.1 hp0, ?_, h1⟩
  rw [Polynomial.trailingCoeff, hp]
  exact h_step_53716.coeff_of_mvpoly_option_lem_3 _

theorem AuxNs1889.aeval_ne_zero_lem_27 [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : AuxNs1889 e W T w)
    (hind : AlgebraicIndependent E fun t : T => W t) {a : Ω} (A B : MvPolynomial ι E) (hB : aeval w B ≠ 0)
    (ha : a * aeval W B = aeval W A) (hsize : aux_sym_9536 e (fun t : T => W t) a) (h0 : a ≠ 0) :
    aeval w A ≠ 0 := by
  have hB' : aeval W B ≠ 0 := fun h0 => hB (h.1 B h0)
  have aux_sym_398 : ∀ {F : Type} [Field F] [Algebra E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (X none * rename some A) = u * aeval v A := by
    intro F _ _ v u
    rw [map_mul, aeval_X, aeval_rename]
    rfl
  have ha' : aeval (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (X none * rename some A) = a := by
    rw [aux_sym_398, ← ha]
    field_simp
  have key := aeval_ne_zero_of_mvpoly_lem_5 (h.1.option_aeval_of_mvpoly_lem_11 B hB) (fun t : T => some (t : ι)) hind h.2
    (X none * rename some A) (by rw [ha']; exact hsize) (by rw [ha']; exact h0)
  exact fun hA => key (by rw [aux_sym_398, hA, mul_zero])

end AuxNs1889

theorem AuxNs6548.mono {g g' : ℕ} {E : Type} [Field E] {V : Finset E} (h : AuxNs6548 g V) (hg : g ≤ g') :
    AuxNs6548 g' V :=
  ⟨h.1.trans hg, fun t ht => (h.2 t ht).mono hg⟩

theorem AuxNs6548.aux_lem_9 {g g' : ℕ} {E : Type} [Field E] [DecidableEq E] {V V' : Finset E} (h : AuxNs6548 g V)
    (h' : AuxNs6548 g' V') : AuxNs6548 (g + g') (V ∪ V') := by
  refine ⟨(Finset.card_union_le V V').trans (Nat.add_le_add h.1 h'.1), fun t ht => ?_⟩
  rcases Finset.mem_union.1 ht with ht | ht
  · exact (h.2 t ht).mono (Nat.le_add_right g g')
  · exact (h'.2 t ht).mono (Nat.le_add_left g' g)

namespace AuxNs1802

theorem AuxNs3915.mono {S : AuxNs1802} {g g' : ℕ} {θ : S.k} (h : S.AuxNs3915 g θ) (hg : g ≤ g') : S.AuxNs3915 g' θ := by
  obtain ⟨hι, hD, hL⟩ := h
  obtain ⟨h1, ⟨μ, hμ, hb, hz⟩, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := hD
  refine ⟨hι, ⟨h1, ⟨μ, hμ, hb.mono hg, hz⟩, h3.trans hg, h4.trans hg, h5.trans hg, aux_sym_10106.trans hg, fun i => ?_,
    fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := h_step_21241 a b l; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := hL j l; exact ⟨q, hq.mono hg, e⟩

theorem AuxNs3565.mono {S : AuxNs1802} {g g' : ℕ} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {δ : S.G.AuxStruct13 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (h : S.AuxNs3565 g δ o b T) (hg : g ≤ g') : S.AuxNs3565 g' δ o b T :=
  ⟨h.1, h.2.1, h.2.2.1, fun l => (h.2.2.2 l).mono hg⟩

theorem AuxNs87.mono {S : AuxNs1802} {g g' : ℕ} {θ : S.k} (h : S.AuxNs87 g θ) (hg : g ≤ g') : S.AuxNs87 g' θ := by
  obtain ⟨hS, hΛ, K₀, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, Z, h_step_41578, ζ, T₀, aux_sym_5944, hloc⟩ := h
  exact ⟨hS.mono hg, hΛ, K₀, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, Z, h_step_41578, ζ, T₀, aux_sym_5944.mono hg, hloc⟩

def AuxNs1184.mono {S : AuxNs1802} {g g' : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (Ψ : S.AuxNs1184 g P o ξ T) (hg : g ≤ g') : S.AuxNs1184 g' P o ξ T where
  H := Ψ.H
  Q := Ψ.Q
  η := Ψ.η
  p := Ψ.p
  lam := Ψ.lam
  n := Ψ.n
  V := Ψ.V
  sized := Ψ.sized.mono hg
  basis := Ψ.basis
  aux_sym_10975 := ⟨Ψ.aux_sym_10975.1, Ψ.aux_sym_10975.2.1, fun l => (Ψ.aux_sym_10975.2.2 l).mono hg⟩
  fld_1642 := Ψ.fld_1642
  aux_sym_8302 := by obtain ⟨o', b, T', h⟩ := Ψ.aux_sym_8302; exact ⟨o', b, T', h.mono hg⟩
  le := Ψ.le
  aux_sym_1817 := Ψ.aux_sym_1817
  index := ⟨Ψ.index.1, Ψ.index.2.1.trans hg, Ψ.index.2.2⟩
  constants := ⟨Ψ.constants.1.mono hg, Ψ.constants.2.1.trans hg, Ψ.constants.2.2⟩
  frame := Ψ.frame
  aux_sym_1057 := Ψ.aux_sym_1057
  aux_sym_3575 := Ψ.aux_sym_3575

end AuxNs1802
end AuxNs3019.AuxNs3294
