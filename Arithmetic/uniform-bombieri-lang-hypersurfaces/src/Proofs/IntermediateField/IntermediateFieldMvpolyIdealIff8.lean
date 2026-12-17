import Proofs.IntermediateField.IntermediateFieldMvpolyPoly120
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyIff3
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly58
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe22
set_option autoImplicit false
namespace AuxNs2186.AuxNs2661.S
open MvPolynomial Set
theorem aux_sym_816 {k L W σ : Type} [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {w : Option σ → W} {r : Option σ → L} {R : MvPolynomial (Option σ) k}
    (h : ∀ P, aeval w P = 0 ↔ R ∣ P) (p : Prime R) (i : AlgebraicIndependent k fun s => r (some s)) (y : aeval r R = 0) (P : MvPolynomial (Option σ) k) : aeval r P = 0 ↔ aeval w P = 0 := by
  obtain ⟨Q, -, -, aux_sym_1323, aux_sym_1492⟩ := aux_sym_9017.AuxNs3543.aux_sym_6819 r i R p.ne_zero y
  refine ⟨fun u => (h P).2 (((p.irreducible.dvd_iff.1 (aux_sym_1492 R y)).resolve_left fun v => (v.map (aeval r)).ne_zero aux_sym_1323).dvd.trans (aux_sym_1492 P u)), fun u => ?_⟩
  obtain ⟨S, rfl⟩ := (h P).1 u
  rw [map_mul, y, zero_mul]
theorem aux_decl_176 (aux_sym_6154 : AuxNs2186.S.mvpolyCardEvalDef) (aux_sym_6970 : AuxNs2186.S.mvpolyIdealOptionDef_3) (aux_sym_5510 : AuxNs2186.S.mvpolyAlgHomOptionDef_2) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.S.TM := by
  intro va mp aux_sym_7758 k L _ _ _ _ _ N δ X ξ aux_sym_1945 id top
  refine ⟨aux_sym_7758 va k L N δ X ξ aux_sym_1945 id top, fun W _ _ gt => ?_⟩
  classical
  obtain e | ⟨⟨j₀⟩⟩ := isEmpty_or_nonempty (W →ₐ[k] L)
  · exact ((ENat.card_eq_zero_iff_empty _).2 e).trans_le zero_le
  have fg := aux_sym_9017.AuxStruct38.aux_lem_433 top
  have := mp k L W fg gt
  obtain ⟨d, aux_sym_2809, w, tb, aux_sym_8248, h⟩ := aux_sym_5510 va k L N δ X ξ aux_sym_1945 id top W gt ⟨j₀⟩
  obtain ⟨c, aux_sym_4538⟩ : ∃ c, (δ + 2) ^ 2 ^ (N + 16) = c := ⟨_, rfl⟩
  obtain ⟨n1, aux_sym_6544⟩ := aux_sym_225 aux_sym_2809 aux_sym_4538
  refine le_trans ?_ (Nat.cast_le.2 aux_sym_6544)
  rw [aux_sym_4538] at h
  clear aux_sym_6544 aux_sym_4538
  choose a b a1 aux_sym_8407 aux_sym_3389 e using h
  have aux_sym_7117 : ∀ (j : W →ₐ[k] L) (P : MvPolynomial (Option (Fin d)) k), aeval (fun o => j (w o)) P = 0 ↔ aeval w P = 0 := fun j P => by rw [← comp_aeval_apply, map_eq_zero]
  have aux_sym_2268 : ¬ AlgebraicIndependent k w := fun q => (AlgebraicIndependent.option_iff.1
    ((_root_.funext fun o => by cases o <;> rfl : w = fun o : Option (Fin d) => o.elim (w none) (w ∘ some)) ▸ q :)).2 (tb.isAlgebraic.1 _)
  have aux_sym_5436 : ∀ j : W →ₐ[k] L, AlgebraicIndependent k fun s => j (w (some s)) := fun j => tb.1.map' j.injective
  have r := aux_sym_6970 k L N δ X ξ aux_sym_1945 id top c n1 (Fin d) (a j₀) (b j₀) (a1 j₀) (aux_sym_8407 j₀)
  rw [← (_root_.funext (e j₀) : (fun o => j₀ (w o)) = _)] at r
  obtain ⟨R, r1, -, r2⟩ := r (aux_sym_5436 j₀) fun q => aux_sym_2268 (.of_comp j₀ q)
  have aux_sym_1252 : ∀ P, aeval w P = 0 ↔ R ∣ P := fun P => (aux_sym_7117 j₀ P).symm.trans ((SetLike.ext_iff.1 r1 P).trans Ideal.mem_span_singleton)
  have aux_sym_6612 : R ≠ 0 := fun q => aux_sym_2268 (algebraicIndependent_iff.2 fun P z => zero_dvd_iff.1 (q ▸ (aux_sym_1252 P).1 z))
  have aux_sym_5381 : Prime R := (Ideal.span_singleton_prime aux_sym_6612).1 (r1 ▸ (RingHom.ker_isPrime _ : (aux_sym_10583.aux_sym_407 k fun o => j₀ (w o)).IsPrime))
  obtain ⟨β, hβ⟩ : ∃ β : (Fin N → Fin (c + 1)) → L, ∀ a : MvPolynomial (Fin N) k, a.totalDegree ≤ c → ∃ t : _ → k, ∑ l, t l • β l = aeval ξ a := ⟨_, aux_sym_176 ξ⟩
  have : ∀ j : W →ₐ[k] L, ∃ p : Option (Option (Fin d)) × (Fin N → Fin (c + 1)) → k, ev p (aux_sym_4565 β none) ≠ 0 ∧ ∀ o, ev p (aux_sym_4565 β (some o)) / ev p (aux_sym_4565 β none) = j (w o) := fun j => by
    choose t ht using fun o => hβ _ (a1 j o)
    obtain ⟨u, hu⟩ := hβ _ (aux_sym_8407 j)
    refine ⟨fun q => q.1.elim u t q.2, ?_, fun o => ?_⟩
    · rw [sum_eq_lem_826]
      exact hu.trans_ne (aux_sym_3389 j)
    · rw [sum_eq_lem_826, sum_eq_lem_826, e, ← ht, ← hu]
      rfl
  choose p p0 hp using this
  obtain ⟨H, h1, h2⟩ := hom R r2 (aux_sym_4565 β) (mvpoly_le_lem_309 β)
  obtain ⟨T, t1, t2⟩ := aux_sym_9845 k fun _ : Unit => H
  obtain ⟨𝒵, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_6154 k _ _ T fun A m => (t1 A m).elim fun _ l => l.trans h1
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] at aux_sym_7014
  choose Z m1 aux_sym_1112 using fun j => mem_sUnion.1 (aux_sym_619.ge ((t2 (p j)).1 fun _ => (h2 _ (p0 j)).2 (by
    rw [_root_.funext (hp j)]
    exact (aux_sym_7117 j R).2 ((aux_sym_1252 R).2 dvd_rfl))))
  refine (ENat.card_le_card_of_injective (f := fun j => (⟨Z j, m1 j⟩ : 𝒵)) fun j j' q => ?_).trans aux_sym_7014
  obtain ⟨κ, _, z, aux_sym_3795⟩ := aux_exists_lem_236 fg (aux_sym_5436 j)
  obtain ⟨D, aux_sym_4243, -⟩ := (aux_sym_7649 k L fg _ _ aux_sym_3795).1
  obtain ⟨g, hg⟩ := aux_sym_62 β (w := w) (aux_sym_2634 _ (m1 j)) (fun x m n i => aux_sym_7063 w aux_sym_8248 _
    (aux_sym_816 (r := fun o => ev x (aux_sym_4565 β (some o)) / ev x (aux_sym_4565 β none)) aux_sym_1252 aux_sym_5381 i ((h2 _ n).1 ((t2 x).2 (aux_sym_619.le (mem_sUnion.2 ⟨_, m1 j, m⟩)) ())))) (aux_sym_1112 j) (p0 j) (fun s => D (.inl s)) fun s t => by
      rw [hp]
      exact (aux_sym_4243.dual (.inl s) (.inl t)).trans (if_congr Sum.inl_injective.eq_iff rfl rfl)
  have u : ∀ i : W →ₐ[k] L, p i ∈ Z j → ∀ o, i (w o) = g (w o) := fun i m o => by rw [← hp, hg _ m, mul_div_cancel_right₀ _ (p0 i)]
  refine AlgHom.ext fun x => ?_
  obtain ⟨s, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k w x).1 (aux_sym_8248.ge trivial)
  rw [map_div₀, map_div₀, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, _root_.funext (u j (aux_sym_1112 j)),
    _root_.funext (u j' ((congrArg Subtype.val q : Z j = Z j').ge (aux_sym_1112 j')))]
end AuxNs2186.AuxNs2661.S
