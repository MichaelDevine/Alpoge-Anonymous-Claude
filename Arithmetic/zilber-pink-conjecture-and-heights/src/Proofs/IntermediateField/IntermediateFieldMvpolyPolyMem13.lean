import Proofs.NumberField.NumberFieldMvpolyMatrix135
import Proofs.General.AuxLemmas242
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem2
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation8
import Proofs.NumberField.NumberFieldMatrixFinrank25
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankLe2
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation3
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq7
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField

section
variable {L κ σ : Type} [Field L]
theorem aux_lem_25380 [CharZero L] (F : Subfield L) {s : Set L} (h : s ⊆ F) {a : L} (ha : a ∈ IntermediateField.adjoin ℚ s) : a ∈ F :=
  (IntermediateField.adjoin_le_iff (T := F.toIntermediateField fun q => SubfieldClass.ratCast_mem F q)).2 h ha
theorem aux_sym_4293 [CharZero L] [Fintype σ] {T : σ → L} (b : IsTranscendenceBasis ℚ T) : Countable L := by
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := b.isAlgebraic_field
  have aux_sym_1123 : Countable (AuxNs187 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  exact Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (AuxNs187 T) L).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem aux_mem_lem_2198 (A : Subring L) {x : κ → L} {N Y : ℕ} (h : ∀ i, N * x i ∈ A) {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ Y) : N ^ Y * aeval x f ∈ A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine sum_mem fun μ hμ => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((MvPolynomial.le_totalDegree hμ).trans hf)
  rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
    (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h i) _)
theorem poly_coeff_eq_zero_of_mvpoly_lem {x : κ → L} {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : L} (e : p.eval₂ (aux_sym_1037 x) a = 0) (s : L) :
    ∃ q : Polynomial L, q.Monic ∧ q.natDegree = p.natDegree ∧ q.eval (s * a) = 0 ∧
      ∀ k < q.natDegree, q.coeff k = s * aeval x (p.coeff k) * s ^ (q.natDegree - (k + 1)) := by
  refine ⟨(p.map (aux_sym_1037 x)).scaleRoots s, (Polynomial.monic_scaleRoots_iff s).2 (hp.map _),
    by rw [Polynomial.natDegree_scaleRoots, hp.natDegree_map],
    by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero], fun k h => ?_⟩
  rw [Polynomial.natDegree_scaleRoots] at h ⊢
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h
  rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hr, show k + r + 1 - k = r + 1 by omega,
    show k + r + 1 - (k + 1) = r by omega]
  show aeval x (p.coeff k) * _ = _
  ring
theorem aux_mem_lem_2657 {x : κ → L} {T : σ → L} {N : ℕ} (h : ∀ i, N * x i ∈ aux_decl_700 T) {a : L} (ha : a ∈ aux_decl_700 x) : ∃ k, N ^ k * a ∈ aux_decl_700 T := by
  obtain ⟨p, hp, e⟩ := aux_iff_lem_1957.1 ha
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := poly_coeff_eq_zero_of_mvpoly_lem hp e ((N : L) ^ ∑ k ∈ Finset.range p.natDegree, (p.coeff k).totalDegree)
  refine ⟨_, mem_of_poly_coeff_lem_13 aux_sym_1323 (fun k => ?_) aux_sym_4257⟩
  rcases lt_trichotomy k q.natDegree with c | rfl | c
  · rw [aux_sym_9620 k c]
    exact mul_mem (aux_mem_lem_2198 _ h (Finset.single_le_sum (f := fun k => (p.coeff k).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (aux_sym_1492 ▸ c)))) (pow_mem (pow_mem (natCast_mem _ N) _) _)
  · rw [aux_sym_1323.coeff_natDegree]; exact one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt c]; exact zero_mem _
theorem aux_le_lem_10005 {x : κ → L} {T : σ → L} (h : ∀ i, x i ∈ aux_sym_4464 T) : aux_decl_700 x ≤ aux_sym_4464 T :=
  fun _ ha => aux_iff_lem_386.2 fun O h1 h2 => aux_iff_lem_131.1 ha O fun i => aux_iff_lem_386.1 (h i) O h1 h2
theorem aux_lem_12568 [CharZero L] {x : κ → L} (h : ∀ i, IsAlgebraic ℚ (x i)) {a : L} (ha : a ∈ aux_decl_700 x) : IsAlgebraic ℚ a :=
  IsIntegral.isAlgebraic ((aux_sym_10118 (algebraMap ℚ L)).2 fun O c => aux_iff_lem_131.1 ha O fun i => (aux_sym_10118 _).1 (h i).isIntegral O c)
theorem aux_sym_9274 [CharZero L] [Fintype κ] {m X Y Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L} {ev : aux_sym_4464 T →+* ℂ}
    (h : AuxNs400 S X Z T ξ ev N) (e : κ → Fin m) {f : MvPolynomial κ ℤ} (hf : aux_sym_4958 f Y (2 ^ Y)) :
    aux_sym_4240 T (N ^ Y * aeval (fun c => ξ (e c)) f) (X * Y) (2 ^ (X * Y + (Y + X * Y))) := by
  refine ⟨aux_mem_lem_2198 _ (fun c => (h.hs (e c)).1) (aux_sym_2249.aux_decl_233 _ f _ _ hf).1, fun φ ρ h1 h2 => ?_⟩
  have a1 := fun c => aux_sym_9078.aux_sym_6091.I.aux_mem_lem_80 h (e c)
  have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1)) fun c => aux_sym_9078.aux_sym_6091.I.norm_le_of_ring_hom_complex_lem_18 h φ h1 h2 (e c)
  rw [aux_lem_585 φ (pow_mem (natCast_mem _ N) _) (aux_sym_8037 _ a1 f), aux_lem_531 φ (natCast_mem _ N), aux_sym_10227 φ a1, aux_eq_lem_4,
    norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc, mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _) (by positivity)
theorem intermediate_field_mvpoly_eq_lem [CharZero L] [IsAlgClosed L] {T : σ → L} (b : IsTranscendenceBasis ℚ T) {x x' : κ → L}
    (hT : ∀ i, ∃ P : MvPolynomial κ ℤ, aeval x P = T i ∧ aeval x' P = T i)
    (h : ∀ P : MvPolynomial κ ℤ, aeval x P = 0 ↔ aeval x' P = 0) : ∃ (τ : L ≃ₐ[AuxNs187 T] L) (E : IntermediateField (AuxNs187 T) L),
      (∀ P : MvPolynomial κ ℤ, τ (aeval x P) = aeval x' P ∧ aeval x P ∈ E) ∧
        ∀ a ∈ E, ∃ P Q : MvPolynomial κ ℤ, a = aeval x P / aeval x Q := by
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := b.isAlgebraic_field
  have := RingHom.ker_isPrime (aux_sym_1037 x)
  let F := FractionRing (MvPolynomial κ ℤ ⧸ RingHom.ker (aux_sym_1037 x))
  have aux_sym_7635 := RingHom.kerLift_injective (aux_sym_1037 x)
  have aux_sym_4725 := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker (aux_sym_1037 x)) (f := aux_sym_1037 x') (fun P => (h P).1) fun P => (h P).2
  obtain ⟨α, e1⟩ : ∃ α : F →+* L, ∀ P, α (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x P :=
    ⟨IsFractionRing.lift aux_sym_7635, fun P => IsFractionRing.lift_algebraMap aux_sym_7635 _⟩
  obtain ⟨β, e2⟩ : ∃ β : F →+* L, ∀ P, β (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x' P :=
    ⟨IsFractionRing.lift aux_sym_4725, fun P => IsFractionRing.lift_algebraMap aux_sym_4725 _⟩
  have hK : ∀ y : AuxNs187 T, (y : L) ∈ α.fieldRange := fun y => aux_lem_25380 _ (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨P, e, -⟩ := hT i
    exact ⟨_, (e1 P).trans e⟩) y.2
  obtain ⟨ψ, e⟩ := AuxNs4558.ext F L L α β (fun a => (aux_sym_10118 α).2 fun O c => (aux_sym_10118 (algebraMap (AuxNs187 T) L)).1
    (al.isAlgebraic a).isIntegral O fun y => by obtain ⟨z, e⟩ := hK y; exact (congrArg (· ∈ O) e).mp (c z))
    (((RingHom.injective_iff_ker_eq_bot α).1 α.injective).trans_le bot_le)
  have aux_sym_7858 : ∀ P, ψ (aeval x P) = aeval x' P := fun P => by rw [← e1, ← e2, ← e]; rfl
  refine ⟨.ofBijective ⟨ψ, fun y => aux_lem_25380 (ψ.eqLocusField (RingHom.id L)) ?_ y.2⟩ (Algebra.IsAlgebraic.algHom_bijective _),
    α.fieldRange.toIntermediateField hK, fun P => ⟨aux_sym_7858 P, _, e1 P⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨P, a, c⟩ := hT i
    exact (congrArg ψ a.symm).trans ((aux_sym_7858 P).trans c)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial κ ℤ ⧸ RingHom.ker (aux_sym_1037 x)) z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨P, Q, by rw [map_div₀, e1, e1]⟩
end

variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m m₀ l Y : ℕ} {I : AuxStruct7 C m} {Λ : aux_sym_899 C ζ m₀ l Y} {L : Type} [Field L] [CharZero L]
  {G : aux_sym_9917 Λ L} {ξ : Fin m → L}
theorem aux_sym_1011 (z : aux_sym_2361 C ζ) {s : ℂ ≃+* ℂ} (h : s ζ = ζ) : s (C.ζ 3) = C.ζ 3 :=
  aux_lem_25380 ((s : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) (Set.singleton_subset_iff.2 h) z.2
theorem aux_sym_196 (ok : G.AuxNs149 I ξ) : ∃ p, mvpolyPolyCoeffDef_5 p Y ∧ ∀ j a, p.eval₂ (aux_sym_1037 fun c => ξ (I.u j c)) (G.U j a) = 0 := by
  obtain ⟨p, s, h⟩ := Λ.small I.c₀
  refine ⟨p, s, fun j a => G.j.injective ?_⟩
  obtain ⟨x1, aux_sym_9368, aux_sym_9616⟩ := ok.1.2 j
  have e : G.j.comp (aux_sym_1037 fun c => ξ (I.u j c)) = aux_sym_1037 (aux_sym_138 (C.θ 3) I.c₀ (G.x j)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun c => by simpa [aux_sym_1037] using aux_sym_9616 c
  rw [Polynomial.hom_eval₂, map_zero, ok.2 j a, e]
  exact h _ x1 aux_sym_9368 a
theorem aux_mem_lem_628 (ok : G.AuxNs149 I ξ) (j : Bool) (a : Λ.A) : G.U j a ∈ aux_decl_700 ξ := by
  obtain ⟨p, s, e⟩ := aux_sym_196 ok
  exact aux_iff_lem_131.2 fun O h => aux_iff_lem_131.1 (aux_iff_lem_1957.2 ⟨p, s.1, e j a⟩) O fun c => h _
theorem mem_of_complex_lem_142 {x : Bool → aux_sym_3583 D.n ℝ} {S : Fin m → ℂ} (h : aux_sym_6738 I ζ x S) (j : Bool) (a : Λ.A) : Λ.U I.c₀ (x j) a ∈ aux_decl_700 S :=
  aux_mem_lem_628 (G := ⟨fun j => Λ.U I.c₀ (x j), RingHom.id ℂ, x⟩) ⟨h, fun _ _ => rfl⟩ j a
theorem eq_of_ring_hom_complex_lem_20 (aux_sym_6922 : auxDef_5028) (z : aux_sym_2361 C ζ) (ok : G.AuxNs149 I ξ) {s : ℂ ≃+* ℂ} (fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i)) (j : Bool) :
    ∃ g, ∀ a, s (G.j (G.U j a)) = G.j (Λ.aux_sym_8248 g (G.U j) a) := by
  obtain ⟨x1, aux_sym_9368, aux_sym_9616⟩ := ok.1.2 j
  have e := fx I.ζ
  rw [show G.j (ξ I.ζ) = ζ from ok.1.1] at e
  obtain ⟨u, mk⟩ := aux_sym_6922 D C ζ z s I.c₀ _ x1 _ x1 aux_sym_9368 e fun c => by rw [← aux_sym_9616 c]; exact fx _
  obtain ⟨g, -, h⟩ := Λ.aux_sym_7594 s _ _ u e mk
  exact ⟨g, fun a => by rw [ok.2 j a, aux_sym_899.aux_sym_8248, ok.2 j]; exact h I.c₀ a.1 a.2⟩
theorem aux_sym_8552 {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {X X' : ℕ} {y : Fin m → E} (h : Is I X y) (hX : X ≤ X') :
    Is I X' fun i => φ (y i) := by
  obtain ⟨⟨T, a, A, b, c, d⟩, e, f⟩ := h
  exact ⟨⟨T, a, A, b.trans hX, c, fun j => by simpa using congrArg φ (d j)⟩, fun t => ⟨(e t).1.imp fun c h => by
    simpa using congrArg φ h, fun c => by simpa using congrArg φ ((e t).2 c)⟩, fun t T a => by simpa using congrArg φ (f t T a)⟩
theorem aux_lem_9130 {y : aux_sym_3583 D.n ℝ} {A B : ℝ} (h : aux_sym_270 D y A) (e : A ≤ B) : aux_sym_270 D y B :=
  let ⟨U, X, a, b, c, d, f⟩ := h; ⟨U, X, a, b, c, d, f.trans e⟩

end aux_sym_6671.H.U
